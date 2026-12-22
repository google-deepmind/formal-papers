module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Cast

/-!
# Edge-Critical Graphs, Erdős–Simonovits Stability, and Simonovits's Exact Turán Theorem

This module develops **edge-critical graphs**, **Erdős–Simonovits edge- and degree-stability**,
and **Simonovits's exact Turán theorem**:

1. **Edge-critical graphs (`SimpleGraph.IsEdgeCritical`)**: `F` has an edge whose deletion strictly
   lowers `F.chromaticNumber`, characterized at `χ(F) = ℓ + 1` via `ℓ`-colorability of
   `F.deleteEdges {s(u, v)}`, with positive (`⊤ : SimpleGraph (Fin 3)`) and negative
   (`cycleGraph 4`, `K_3 ⊕g K_3`) witnesses and `K_ℓ^+(s)` / apex embedding lemmas.
2. **Erdős–Simonovits edge-stability**: for finite `F` with `χ(F) = ℓ + 1 ≥ 2` and `ε > 0`, large
   `F`-free graphs with `≥ (1 - 1 / ℓ - δ) * C(|V|, 2)` edges become `ℓ`-colorable after deleting
   `≤ ε * |V| ^ 2` edges, via hypergraph Turán, `graph_removal`, and Turán stability.
3. **Erdős–Simonovits degree-stability (1973)**: every finite edge-critical `F` with
   `χ(F) = ℓ + 1 ≥ 3` is degree-stable: large `F`-free graphs with
   `δ(G) ≥ (1 - 1 / ℓ - ζ) * (|V| - 1)` are `ℓ`-colorable.
4. **Simonovits's exact Turán theorem (1968)**: for finite edge-critical `F` with
   `χ(F) = ℓ + 1 ≥ 3` and all large `n`, `turanGraph n ℓ` is the unique extremal `F`-free graph
   on `Fin n`.

## Main declarations

- `SimpleGraph.IsEdgeCritical`, `SimpleGraph.isEdgeCritical_def`, `SimpleGraph.isEdgeCritical_iff`,
  `SimpleGraph.isEdgeCritical_congr`, `SimpleGraph.isEdgeCritical_iff_exists_adj_colorable`,
  `SimpleGraph.IsEdgeCritical.exists_adj`
- `SimpleGraph.isEdgeCritical_top_fin_three`, `SimpleGraph.not_isEdgeCritical_cycleGraph_four`,
  `SimpleGraph.not_isEdgeCritical_sum_top_fin_three`
- `SimpleGraph.isContained_of_colorable_deleteEdges`,
  `SimpleGraph.isContained_of_colorable_deleteEdges_apex`
- `SimpleGraph.exists_colorable_sub_of_free_card_edgeFinset_ge`
- `SimpleGraph.exists_completeBetween_subsets_of_card_ge_of_missing_le`,
  `SimpleGraph.exists_colorable_of_isEdgeCritical_minDegree_ge`
- `SimpleGraph.free_turanGraph_of_chromaticNumber_eq`,
  `SimpleGraph.exists_isIso_turanGraph_of_isEdgeCritical`

## References

- M. Simonovits, *A method for solving extremal problems in graph theory, stability problems*,
  Theory of Graphs (Proc. Colloq., Tihany, 1966), Academic Press (1968), 279–319.
- P. Erdős and M. Simonovits, *On a valence problem in extremal graph theory*, Discrete Math. **5**
  (1973), 323–334.
* Jianfeng Hou, Heng Li, Xizhi Liu, Long-Tu Yuan, Yixiao Zhang, *A step towards a general
  density Corr\'{a}di--Hajnal Theorem*, arXiv:2302.09849 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Edge-Critical Graphs and `K_ℓ^+(s)` Embeddings -/

section EdgeCritical

/-- A simple graph `F` is **edge-critical** if deleting some edge strictly decreases its
chromatic number. -/
@[expose] def IsEdgeCritical {W : Type*} (F : SimpleGraph W) : Prop :=
  ∃ e, F.IsCriticalEdge e

/-- Definitional unfolding of `F.IsEdgeCritical`. -/
lemma isEdgeCritical_def {W : Type*} (F : SimpleGraph W) :
    F.IsEdgeCritical =
      ∃ e ∈ F.edgeSet, (F.deleteEdges {e}).chromaticNumber < F.chromaticNumber := rfl

/-- Characterization of `F.IsEdgeCritical`. -/
@[simp, grind =]
lemma isEdgeCritical_iff {W : Type*} (F : SimpleGraph W) :
    F.IsEdgeCritical ↔
      ∃ e ∈ F.edgeSet, (F.deleteEdges {e}).chromaticNumber < F.chromaticNumber := Iff.rfl

private def isoDeleteEdgesSingleton {W W' : Type*} {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') (u v : W) :
    F.deleteEdges {s(u, v)} ≃g F'.deleteEdges {s(e u, e v)} where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv, e.map_rel_iff,
      Sym2.eq_iff, e.injective.eq_iff, implies_true]

/-- Edge-criticality is invariant under graph isomorphism. -/
theorem isEdgeCritical_congr {W W' : Type*} {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') : F.IsEdgeCritical ↔ F'.IsEdgeCritical := by
  constructor
  · rintro ⟨x, hx, hlt⟩
    induction x using Sym2.ind with | _ u v =>
    refine ⟨s(e u, e v), (e.map_mem_edgeSet_iff).mpr hx, ?_⟩
    rwa [← chromaticNumber_congr (isoDeleteEdgesSingleton e u v), ← chromaticNumber_congr e]
  · rintro ⟨x, hx, hlt⟩
    induction x using Sym2.ind with | _ u' v' =>
    refine ⟨s(e.symm u', e.symm v'), (e.symm.map_mem_edgeSet_iff).mpr hx, ?_⟩
    have hiso := isoDeleteEdgesSingleton e (e.symm u') (e.symm v')
    simp only [RelIso.apply_symm_apply] at hiso
    rwa [chromaticNumber_congr hiso, chromaticNumber_congr e]

/-- If `F` has finite chromatic number `ℓ + 1`, then `F` is edge-critical if and only if there is
an edge `u ~ v` of `F` whose deletion leaves an `ℓ`-colorable graph. -/
theorem isEdgeCritical_iff_exists_adj_colorable {W : Type*} {F : SimpleGraph W} {ℓ : ℕ}
    (hχ : F.chromaticNumber = (ℓ + 1 : ℕ)) :
    F.IsEdgeCritical ↔ ∃ u v : W, F.Adj u v ∧ (F.deleteEdges {s(u, v)}).Colorable ℓ := by
  constructor
  · rintro ⟨e, he, hlt⟩
    induction e using Sym2.ind with | _ u v =>
    refine ⟨u, v, by simpa using he, ?_⟩
    rw [← chromaticNumber_le_iff_colorable]; rw [hχ] at hlt
    cases h : (F.deleteEdges {s(u, v)}).chromaticNumber with
    | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe k => rw [h] at hlt; norm_cast at hlt ⊢; omega
  · rintro ⟨u, v, huv, hcol⟩
    refine ⟨s(u, v), by simpa using huv, ?_⟩
    rw [hχ]; exact lt_of_le_of_lt hcol.chromaticNumber_le (Nat.cast_lt.mpr (Nat.lt_succ_self ℓ))

/-- Every edge-critical graph contains at least one edge. -/
lemma IsEdgeCritical.exists_adj {W : Type*} {F : SimpleGraph W} (hF : F.IsEdgeCritical) :
    ∃ u v : W, F.Adj u v := by
  rcases hF with ⟨e, he, -⟩
  induction e using Sym2.ind with | _ u v => exact ⟨u, v, by simpa using he⟩

/-- Positive witness: the triangle `⊤ : SimpleGraph (Fin 3)` is edge-critical. -/
theorem isEdgeCritical_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsEdgeCritical :=
  exists_isCriticalEdge_top_fin_three

/-- Negative witness: the 4-cycle `cycleGraph 4` is not edge-critical. -/
theorem not_isEdgeCritical_cycleGraph_four : ¬ (cycleGraph 4).IsEdgeCritical := by
  have hχ : (cycleGraph 4).chromaticNumber = (1 + 1 : ℕ) := by
    simpa using chromaticNumber_cycleGraph_of_even 4 (by omega) (by decide)
  rw [isEdgeCritical_iff_exists_adj_colorable hχ]
  rintro ⟨u, v, huv, hcol⟩
  have hbot : (cycleGraph 4).deleteEdges {s(u, v)} = ⊥ := colorable_one_iff.mp hcol
  have hadj : ∃ a b : Fin 4, ((cycleGraph 4).deleteEdges {s(u, v)}).Adj a b := by
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | exact ⟨0, 1, by decide⟩ | exact ⟨1, 2, by decide⟩
  rcases hadj with ⟨a, b, hab⟩; rw [hbot] at hab; exact hab

/-- Negative witness with chromatic number `3`: the disjoint union `K_3 ⊕g K_3` is not
edge-critical. -/
theorem not_isEdgeCritical_sum_top_fin_three :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsEdgeCritical :=
  not_exists_isCriticalEdge_top_sum_top

private lemma isContained_of_coloring_completeBetween {W V : Type*} [Fintype W]
    {F : SimpleGraph W} {G : SimpleGraph V} {ℓ : ℕ} (C : F.Coloring (Fin ℓ))
    (A : Fin ℓ → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcard : ∀ i, Fintype.card W ≤ (A i).card)
    (hcomp : ∀ i j, i ≠ j → G.IsCompleteBetween (A i) (A j)) : F ⊑ G := by
  classical
  let S (i : Fin ℓ) : Finset W := univ.filter (fun w ↦ C w = i)
  have hEmb (i : Fin ℓ) : Nonempty (S i ↪ A i) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_coe, Fintype.card_coe]
    exact (card_filter_le _ _).trans ((card_univ (α := W)).symm ▸ hcard i)
  let φ (i : Fin ℓ) : S i ↪ A i := Classical.arbitrary (S i ↪ A i)
  let f : W → V := fun w ↦ (φ (C w) ⟨w, mem_filter.mpr ⟨mem_univ w, rfl⟩⟩ : V)
  have hf_mem (w : W) : f w ∈ A (C w) := (φ (C w) _).property
  have h_inj_color : ∀ {i j : Fin ℓ}, i = j → ∀ (x : S i) (y : S j),
      (φ i x : V) = (φ j y : V) → (x : W) = (y : W) := by
    rintro i j rfl x y hEq; exact congrArg Subtype.val ((φ i).injective (Subtype.ext hEq))
  have hf_inj : Function.Injective f := fun w₁ w₂ hEq ↦ by
    have hc : C w₁ = C w₂ := by
      by_contra hne; exact (Finset.disjoint_left.mp (hdisj hne) (hf_mem w₁)) (hEq ▸ hf_mem w₂)
    exact h_inj_color hc _ _ hEq
  exact ⟨⟨⟨f, fun {a b} hab ↦ hcomp (C a) (C b) (C.valid hab) (hf_mem a) (hf_mem b)⟩, hf_inj⟩⟩

/-- **Embedding into `K_ℓ^+(s)`.** If `F` is a finite graph on `W` with an edge `u ~ v` whose
deletion leaves an `ℓ`-colorable graph, and `G` contains `ℓ` pairwise disjoint vertex subsets `A i`
of size at least `|W|`, completely joined between distinct parts, together with at least one edge
`x ~ y` inside some part `A i₀`, then `F ⊑ G`. -/
theorem isContained_of_colorable_deleteEdges
    {W V : Type*} [Fintype W] {F : SimpleGraph W} {G : SimpleGraph V}
    {ℓ : ℕ} {u v : W} (huv : F.Adj u v) (hcol : (F.deleteEdges {s(u, v)}).Colorable ℓ)
    (A : Fin ℓ → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcard : ∀ i, Fintype.card W ≤ (A i).card)
    (hcomp : ∀ i j, i ≠ j → G.IsCompleteBetween (A i) (A j))
    {i₀ : Fin ℓ} {x y : V} (hx : x ∈ A i₀) (hy : y ∈ A i₀) (hxy : G.Adj x y) :
    F ⊑ G := by
  classical
  obtain ⟨C₀⟩ := hcol
  by_cases hC_diff : C₀ u ≠ C₀ v
  · let C : F.Coloring (Fin ℓ) := Coloring.mk C₀ fun {a b} hab ↦ by
      by_cases hpair : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hC_diff; exact hC_diff.symm]
      · exact C₀.valid (by simp [deleteEdges_adj, hab, hpair])
    exact isContained_of_coloring_completeBetween C A hdisj hcard hcomp
  · push Not at hC_diff
    let σ : Equiv.Perm (Fin ℓ) := Equiv.swap (C₀ u) i₀
    let C : (F.deleteEdges {s(u, v)}).Coloring (Fin ℓ) := recolorOfEquiv _ σ C₀
    have hCu : C u = i₀ := by simp [C, σ]
    have hCv : C v = i₀ := by simp [C, σ, ← hC_diff]
    let S (i : Fin ℓ) : Finset W := univ.filter (fun w ↦ C w = i)
    let S₀ : Finset W := (S i₀) \ {u, v}
    let A₀ : Finset V := (A i₀) \ {x, y}
    have huv_sub : ({u, v} : Finset W) ⊆ S i₀ :=
      insert_subset (mem_filter.mpr ⟨mem_univ u, hCu⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ v, hCv⟩))
    have hxy_sub : ({x, y} : Finset V) ⊆ A i₀ := insert_subset hx (singleton_subset_iff.mpr hy)
    have hEmb₀ : Nonempty (S₀ ↪ A₀) := by
      rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_coe, Fintype.card_coe,
        card_sdiff_of_subset huv_sub, card_sdiff_of_subset hxy_sub, card_pair huv.ne,
        card_pair hxy.ne]
      have hS_le : (S i₀).card ≤ Fintype.card W := (card_filter_le _ _).trans_eq card_univ
      have hW_le := hcard i₀; omega
    let φ₀ : S₀ ↪ A₀ := Classical.arbitrary (S₀ ↪ A₀)
    have hEmb (i : Fin ℓ) : Nonempty (S i ↪ A i) := by
      rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_coe, Fintype.card_coe]
      exact (card_filter_le _ _).trans ((card_univ (α := W)).symm ▸ hcard i)
    let φ (i : Fin ℓ) : S i ↪ A i := Classical.arbitrary (S i ↪ A i)
    have h_inj_color : ∀ {i j : Fin ℓ}, i = j → ∀ (w₁ : S i) (w₂ : S j),
        (φ i w₁ : V) = (φ j w₂ : V) → (w₁ : W) = (w₂ : W) := by
      rintro i j rfl w₁ w₂ hEq; exact congrArg Subtype.val ((φ i).injective (Subtype.ext hEq))
    let f : W → V := fun w ↦
      if hu : w = u then x
      else if hv : w = v then y
      else if hw : C w = i₀ then
        (φ₀ ⟨w, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ w, hw⟩, by simp [hu, hv]⟩⟩ : V)
      else (φ (C w) ⟨w, mem_filter.mpr ⟨mem_univ w, rfl⟩⟩ : V)
    have hfu : f u = x := by simp [f]
    have hfv : f v = y := by simp [f, huv.ne.symm]
    have hf_S₀ {w : W} (h1 : w ≠ u) (h2 : w ≠ v) (h3 : C w = i₀) : f w ∈ A₀ := by
      simp only [f, h1, h2, h3, ↓reduceDIte]; exact (φ₀ _).property
    have hf_mem (w : W) : f w ∈ A (C w) := by
      by_cases h1 : w = u
      · subst h1; rwa [hfu, hCu]
      · by_cases h2 : w = v
        · subst h2; rwa [hfv, hCv]
        · by_cases h3 : C w = i₀
          · exact h3 ▸ sdiff_subset (hf_S₀ h1 h2 h3)
          · simp only [f, h1, h2, h3, ↓reduceDIte]; exact (φ (C w) _).property
    have hfu_iff (w : W) : f w = x ↔ w = u := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hfu⟩
      by_contra hnu
      by_cases hnv : w = v
      · exact hxy.ne (hfv ▸ hnv ▸ h).symm
      · by_cases hci : C w = i₀
        · exact (mem_sdiff.mp (hf_S₀ hnu hnv hci)).2 (h ▸ mem_insert_self _ _)
        · exact Finset.disjoint_left.mp (hdisj hci) (h ▸ hf_mem w) hx
    have hfv_iff (w : W) : f w = y ↔ w = v := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hfv⟩
      by_contra hnv
      by_cases hnu : w = u
      · exact hxy.ne (hfu ▸ hnu ▸ h)
      · by_cases hci : C w = i₀
        · exact (mem_sdiff.mp (hf_S₀ hnu hnv hci)).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact Finset.disjoint_left.mp (hdisj hci) (h ▸ hf_mem w) hy
    have hf_inj : Function.Injective f := fun w₁ w₂ hEq ↦ by
      by_cases h1u : w₁ = u
      · exact h1u.trans ((hfu_iff w₂).mp (hEq.symm.trans (h1u ▸ hfu))).symm
      · by_cases h2u : w₂ = u
        · exact ((hfu_iff w₁).mp (hEq.trans (h2u ▸ hfu))).trans h2u.symm
        · by_cases h1v : w₁ = v
          · exact h1v.trans ((hfv_iff w₂).mp (hEq.symm.trans (h1v ▸ hfv))).symm
          · by_cases h2v : w₂ = v
            · exact ((hfv_iff w₁).mp (hEq.trans (h2v ▸ hfv))).trans h2v.symm
            · have hc : C w₁ = C w₂ := by
                by_contra hne
                exact (Finset.disjoint_left.mp (hdisj hne) (hf_mem w₁)) (hEq ▸ hf_mem w₂)
              by_cases hi : C w₁ = i₀
              · have hi2 : C w₂ = i₀ := hc.symm.trans hi
                have hEq' :
                    (φ₀ ⟨w₁, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ w₁, hi⟩,
                      by simp [h1u, h1v]⟩⟩ : V) =
                    (φ₀ ⟨w₂, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ w₂, hi2⟩,
                      by simp [h2u, h2v]⟩⟩ : V) := by
                  simpa [f, h1u, h1v, hi, h2u, h2v, hi2] using hEq
                exact congrArg Subtype.val (φ₀.injective (Subtype.ext hEq'))
              · have hi2 : C w₂ ≠ i₀ := fun h ↦ hi (hc.trans h)
                have hEq' : (φ (C w₁) ⟨w₁, mem_filter.mpr ⟨mem_univ w₁, rfl⟩⟩ : V) =
                    (φ (C w₂) ⟨w₂, mem_filter.mpr ⟨mem_univ w₂, rfl⟩⟩ : V) := by
                  simpa [f, h1u, h1v, hi, h2u, h2v, hi2] using hEq
                exact h_inj_color hc _ _ hEq'
    refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩⟩
    by_cases hpair : s(a, b) = s(u, v)
    · rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rwa [hfu, hfv]; exact hfu ▸ hfv ▸ hxy.symm]
    · exact hcomp (C a) (C b) (C.valid (by simp [deleteEdges_adj, hab, hpair]))
        (hf_mem a) (hf_mem b)

/-- **Apex embedding for edge-critical graphs.** If `F` is a finite graph on `W` with vertices
`u, v` such that `F.deleteEdges {s(u, v)}` is `ℓ`-colorable, and `G` contains `ℓ` pairwise disjoint
vertex subsets `A i` of size at least `|W|`, completely joined between distinct parts, together
with a vertex `z ∉ A i` adjacent to every vertex of every `A i`, then `F ⊑ G`. -/
theorem isContained_of_colorable_deleteEdges_apex
    {W V : Type*} [Fintype W] {F : SimpleGraph W} {G : SimpleGraph V}
    {ℓ : ℕ} {u v : W} (hcol : (F.deleteEdges {s(u, v)}).Colorable ℓ)
    (A : Fin ℓ → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcard : ∀ i, Fintype.card W ≤ (A i).card)
    (hcomp : ∀ i j, i ≠ j → G.IsCompleteBetween (A i) (A j))
    {z : V} (hz_not : ∀ i, z ∉ A i) (hz_adj : ∀ i, ∀ w ∈ A i, G.Adj z w) :
    F ⊑ G := by
  classical
  obtain ⟨C⟩ := hcol
  let S (i : Fin ℓ) : Finset W := univ.filter (fun w ↦ C w = i)
  have hEmb (i : Fin ℓ) : Nonempty (S i ↪ A i) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_coe, Fintype.card_coe]
    exact (card_filter_le _ _).trans ((card_univ (α := W)).symm ▸ hcard i)
  let φ (i : Fin ℓ) : S i ↪ A i := Classical.arbitrary (S i ↪ A i)
  have h_inj_color : ∀ {i j : Fin ℓ}, i = j → ∀ (w₁ : S i) (w₂ : S j),
      (φ i w₁ : V) = (φ j w₂ : V) → (w₁ : W) = (w₂ : W) := by
    rintro i j rfl w₁ w₂ hEq; exact congrArg Subtype.val ((φ i).injective (Subtype.ext hEq))
  let f : W → V := fun w ↦ if w = u then z else (φ (C w) ⟨w, mem_filter.mpr ⟨mem_univ w, rfl⟩⟩ : V)
  have hf_mem (w : W) (hw : w ≠ u) : f w ∈ A (C w) := by simp [f, hw]
  have hf_inj : Function.Injective f := fun w₁ w₂ hEq ↦ by
    by_cases h1 : w₁ = u <;> by_cases h2 : w₂ = u
    · exact h1.trans h2.symm
    · exfalso; have hmem := hf_mem w₂ h2
      rw [← hEq, show f w₁ = z by simp [f, h1]] at hmem; exact hz_not (C w₂) hmem
    · exfalso; have hmem := hf_mem w₁ h1
      rw [hEq, show f w₂ = z by simp [f, h2]] at hmem; exact hz_not (C w₁) hmem
    · have hc : C w₁ = C w₂ := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hdisj hne) (hf_mem w₁ h1)) (hEq ▸ hf_mem w₂ h2)
      exact h_inj_color hc _ _ (by simpa [f, h1, h2] using hEq)
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩⟩
  by_cases ha : a = u
  · have hb : b ≠ u := fun h ↦ by simp [ha, h] at hab
    rw [show f a = z by simp [f, ha]]; exact hz_adj (C b) (f b) (hf_mem b hb)
  · by_cases hb : b = u
    · rw [show f b = z by simp [f, hb]]; exact (hz_adj (C a) (f a) (hf_mem a ha)).symm
    · have hpair : s(a, b) ≠ s(u, v) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> [exact ha rfl; exact hb rfl]
      exact hcomp (C a) (C b) (C.valid (by simp [deleteEdges_adj, hab, hpair]))
        (hf_mem a ha) (hf_mem b hb)

end EdgeCritical

/-! ### 2. Erdős–Simonovits Edge-Stability Theorem -/

section ErdosSimonovitsEdgeStability

private lemma labelledCopyCount_top_fin_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.labelledCopyCount (⊤ : SimpleGraph (Fin k)) = k.factorial * #(G.cliqueFinset k) := by
  classical
  let eEquiv : {f : (⊤ : SimpleGraph (Fin k)) →g G // Function.Injective f} ≃
      Σ t : G.cliqueFinset k, (Fin k ≃ t.val) :=
    { toFun := fun ⟨f, hf⟩ ↦
        have hcl : univ.image f ∈ G.cliqueFinset k := by
          rw [SimpleGraph.mem_cliqueFinset_iff]
          refine ⟨fun x hx y hy hxy ↦ ?_, by
            rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]⟩
          rcases mem_image.mp (mem_coe.mp hx) with ⟨a, _, rfl⟩
          rcases mem_image.mp (mem_coe.mp hy) with ⟨b, _, rfl⟩
          exact f.map_rel fun hab ↦ hxy (congrArg f hab)
        ⟨⟨univ.image f, hcl⟩,
          Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
            ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),
             fun ⟨v, hv⟩ ↦ by rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩⟩
      invFun := fun ⟨⟨t, ht⟩, e⟩ ↦
        ⟨⟨fun i ↦ (e i).val, fun {a b} hab ↦
            (SimpleGraph.mem_cliqueFinset_iff.mp ht).isClique (e a).property (e b).property
              fun h ↦ hab (e.injective (Subtype.ext h))⟩,
          Subtype.val_injective.comp e.injective⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; rfl)
      right_inv := fun ⟨⟨t, ht⟩, e⟩ ↦ by
        have himg : univ.image (fun i : Fin k ↦ (e i).val) = t := by
          ext v; simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
        have hsig : ∀ (s : Finset V) (hs : s ∈ G.cliqueFinset k) (_ : s = t) (e' : Fin k ≃ s),
            (∀ i, (e' i : V) = (e i : V)) →
              (⟨⟨s, hs⟩, e'⟩ : Σ u : G.cliqueFinset k, Fin k ≃ u.val) = ⟨⟨t, ht⟩, e⟩ := by
          rintro _ _ rfl e' h; congr 1; ext i; exact h i
        exact hsig _ _ himg _ fun _ ↦ rfl }
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount, Nat.card_congr eEquiv,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ t : G.cliqueFinset k, Fintype.card (Fin k ≃ t.val) = k.factorial := fun t ↦ by
    have ht : Fintype.card t.val = k := by
      rw [Fintype.card_coe, (SimpleGraph.mem_cliqueFinset_iff.mp t.property).card_eq]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) (Fintype.equivFinOfCardEq ht)),
      Fintype.card_perm, Fintype.card_fin]
  simp_rw [hfiber]; rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

private def cliqueHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : TauCeti.UniformHypergraph r V where
  edges := G.cliqueFinset r
  edge_card _ he := (mem_cliqueFinset_iff.mp he).card_eq

private lemma not_embeds_completeMultipartite_cliqueHypergraph
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r m : ℕ} (hm : 1 ≤ m) (hfree : ¬ completeEquipartiteGraph r m ⊑ G) :
    ¬ (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin r ↦ m)).Embeds
        (cliqueHypergraph G r) := by
  rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff]
  rintro ⟨f, hf_inj, hf_edges⟩
  let φ : Fin r × Fin m → V := fun p ↦ f ⟨p.1, p.2⟩
  have hφ_inj : Function.Injective φ := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
    have hp := hf_inj h; injection hp with hi hj; subst hi; exact Prod.ext rfl hj
  refine hfree ⟨⟨⟨φ, fun {p₁ p₂} hp ↦ ?_⟩, hφ_inj⟩⟩
  rw [completeEquipartiteGraph_adj] at hp
  let g : Fin r → Fin m := fun i ↦ if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else ⟨0, hm⟩
  exact (mem_cliqueFinset_iff.mp (hf_edges g)).isClique
    (mem_image.mpr ⟨p₁.1, mem_univ _, by simp [φ, g]⟩)
    (mem_image.mpr ⟨p₂.1, mem_univ _, by simp [φ, g, hp.symm]⟩)
    (hφ_inj.ne (fun h ↦ hp (congrArg Prod.fst h)))

private lemma rpow_inv_le_of_pow_le {M m n : ℕ} (hm : 1 ≤ m) (hM_le : M ^ m ≤ n) :
    (M : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM_le : ((M ^ m : ℕ) : ℝ) ≤ n)
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have h3 : (((M ^ m : ℕ) : ℝ)) ^ (1 / (m : ℝ)) = (M : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) m, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rwa [h3] at h2

/-- **Erdős–Simonovits edge-stability theorem.** For every finite graph `F` with
`F.chromaticNumber = ℓ + 1` (`1 ≤ ℓ`) and every `ε > 0`, there exist `δ > 0` and `N₀ : ℕ` such
that every `F`-free finite graph `G` on `|V| ≥ N₀` vertices with at least
`(1 - 1 / ℓ - δ) * (|V|.choose 2)` edges has an `ℓ`-colorable spanning subgraph `G' ≤ G`
obtained by deleting at most `ε * |V| ^ 2` edges. -/
theorem exists_colorable_sub_of_free_card_edgeFinset_ge.{u, w}
    {W : Type w} [Finite W] (F : SimpleGraph W) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hχ : F.chromaticNumber = (ℓ + 1 : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      F.Free G →
      (1 - 1 / (ℓ : ℝ) - δ) * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧ G'.Colorable ℓ ∧
        (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨CF⟩ := chromaticNumber_le_iff_colorable.mp hχ.le
  let m : ℕ := max 1 (Fintype.card W)
  have hm : 1 ≤ m := le_max_left 1 _
  have hF_in_K : F ⊑ completeEquipartiteGraph (ℓ + 1) m :=
    isContained_completeEquipartiteGraph_of_colorable CF m
      fun _ ↦ (Fintype.card_subtype_le _).trans (le_max_right 1 _)
  obtain ⟨C, hC_nonneg, hHT⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
      (ℓ + 1) (by omega) (fun _ ↦ m) (fun _ ↦ hm)
  obtain ⟨δ_rem, hδ_rem_pos, hrem⟩ :=
    graph_removal.{u, 0} (⊤ : SimpleGraph (Fin (ℓ + 1))) ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
      simp [Fin.ext_iff]⟩ (by positivity : 0 < ε / 4)
  obtain ⟨M, hM⟩ := exists_nat_ge (((ℓ + 1).factorial : ℝ) * C / δ_rem)
  let N₀ : ℕ := max (max 1 (M ^ (m ^ ℓ))) (⌈2 / ε⌉₊ + 1)
  refine ⟨ε / 4, by positivity, N₀, fun {V} _ _ G _ hn hfree hedges ↦ ?_⟩
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (le_trans (le_max_left 1 _) (le_max_left _ _)).trans hn
  have hM_le_n : M ^ (m ^ ℓ) ≤ n := (le_trans (le_max_right 1 _) (le_max_left _ _)).trans hn
  have hceil_le_n : 2 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn))
  have hn_half_le : (n : ℝ) / 2 ≤ (ε / 4) * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hceil_le_n (by positivity : 0 ≤ ε / 4)
    have hcancel : (ε / 4) * (2 / ε) = 1 / 2 := by field_simp; norm_num
    nlinarith
  have hH_free := not_embeds_completeMultipartite_cliqueHypergraph G hm
    (fun h ↦ hfree (hF_in_K.trans h))
  have hclique_bound : (#(G.cliqueFinset (ℓ + 1)) : ℝ) ≤
      C * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) - 1 / ((m : ℝ) ^ ℓ)) := by
    have h := hHT (cliqueHypergraph G (ℓ + 1)) hH_free
    have hprod : (∏ _i : Fin ((ℓ + 1) - 1), (m : ℝ)) = (m : ℝ) ^ ℓ := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simpa [cliqueHypergraph, hprod] using h
  have hrpow_M : (M : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ) ^ ℓ) := by
    have h := rpow_inv_le_of_pow_le (Nat.one_le_pow ℓ m hm) hM_le_n; rwa [Nat.cast_pow] at h
  have hcopy_bound : (G.labelledCopyCount (⊤ : SimpleGraph (Fin (ℓ + 1))) : ℝ) ≤
      δ_rem * (n : ℝ) ^ Fintype.card (Fin (ℓ + 1)) := by
    rw [labelledCopyCount_top_fin_eq, Fintype.card_fin, Nat.cast_mul]
    have hfac_C : ((ℓ + 1).factorial : ℝ) * C ≤ δ_rem * (n : ℝ) ^ (1 / (m : ℝ) ^ ℓ) := by
      have hdiv := (div_le_iff₀ hδ_rem_pos).mp (hM.trans hrpow_M); linarith
    calc ((ℓ + 1).factorial : ℝ) * (#(G.cliqueFinset (ℓ + 1)) : ℝ)
        ≤ (((ℓ + 1).factorial : ℝ) * C) *
            (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) - 1 / (m : ℝ) ^ ℓ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hclique_bound (by positivity)
      _ ≤ (δ_rem * (n : ℝ) ^ (1 / (m : ℝ) ^ ℓ)) *
            (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) - 1 / (m : ℝ) ^ ℓ) := by gcongr
      _ = δ_rem * (n : ℝ) ^ (ℓ + 1) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast]
  obtain ⟨G₁, _, hG₁_le, hG₁_del, hG₁_free⟩ := hrem G hcopy_bound
  have hG₁_cf : G₁.CliqueFree (ℓ + 1) := by
    rw [← Fintype.card_fin (ℓ + 1)]
    exact (cliqueFree_card_iff_free_top (G := G₁) (β := Fin (ℓ + 1))).mpr hG₁_free
  let k : ℕ := (turanGraph n ℓ).edgeFinset.card - G₁.edgeFinset.card
  obtain ⟨s, hs_sub, hs_card, hs_col⟩ := exists_deleteEdges_colorable_of_cliqueFree G₁ ℓ k hG₁_cf
    (by dsimp only [k, n]; omega)
  let G₂ : SimpleGraph V := G₁.deleteEdges s
  refine ⟨G₂, inferInstance, (deleteEdges_le s).trans hG₁_le, hs_col, ?_⟩
  have hsub_union : G.edgeFinset \ G₂.edgeFinset ⊆
      (G.edgeFinset \ G₁.edgeFinset) ∪ (G₁.edgeFinset \ G₂.edgeFinset) := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨heG, heG₂⟩
    exact if heG₁ : e ∈ G₁.edgeFinset then mem_union_right _ (mem_sdiff.mpr ⟨heG₁, heG₂⟩)
      else mem_union_left _ (mem_sdiff.mpr ⟨heG, heG₁⟩)
  have hcard_sdiff_G₁ : (#(G₁.edgeFinset \ G₂.edgeFinset) : ℝ) ≤ (k : ℝ) := by
    have hG₂_edges : G₂.edgeFinset = G₁.edgeFinset \ s := by simp [G₂]
    rw [hG₂_edges, Finset.sdiff_sdiff_eq_self hs_sub]; exact_mod_cast hs_card
  have hG₁_edges_real : (G₁.edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ) - (#(G.edgeFinset \ G₁.edgeFinset) : ℝ) := by
    have hsub : G₁.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG₁_le
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]; ring
  have hchoose_real : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by
    rw [Nat.cast_choose_two]; ring
  have hturan_le := card_edgeFinset_turanGraph_le_real n ℓ (by omega)
  have hk_real : (k : ℝ) ≤ (5 / 8 : ℝ) * ε * (n : ℝ) ^ 2 := by
    dsimp only [k]
    by_cases hle : G₁.edgeFinset.card ≤ (turanGraph n ℓ).edgeFinset.card
    · rw [Nat.cast_sub hle, hG₁_edges_real]
      have h_one_sub_le : 1 - 1 / (ℓ : ℝ) ≤ 1 := by
        linarith [show 0 ≤ 1 / (ℓ : ℝ) by positivity]
      have h2 : (1 - 1 / (ℓ : ℝ)) * ((n : ℝ) / 2) ≤ (n : ℝ) / 2 :=
        mul_le_of_le_one_left (by positivity) h_one_sub_le
      have h5 : (ε / 4) * ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 2) ≤ (ε / 4) * ((n : ℝ) ^ 2 / 2) := by
        gcongr; linarith
      have h_id : (1 - 1 / (ℓ : ℝ) - ε / 4) * ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 2) =
          (1 - 1 / (ℓ : ℝ)) * ((n : ℝ) ^ 2 / 2) - (1 - 1 / (ℓ : ℝ)) * ((n : ℝ) / 2) -
            (ε / 4) * ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 2) := by ring
      rw [hchoose_real] at hedges; linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]; positivity
  have hdel_total : (#(G.edgeFinset \ G₂.edgeFinset) : ℝ) ≤
      (#(G.edgeFinset \ G₁.edgeFinset) : ℝ) + (#(G₁.edgeFinset \ G₂.edgeFinset) : ℝ) := by
    exact_mod_cast (card_le_card hsub_union).trans (card_union_le _ _)
  linarith

end ErdosSimonovitsEdgeStability

/-! ### 3. Dense Multipartite Embedding and Erdős–Simonovits Degree-Stability (1973) -/

section ErdosSimonovitsDegreeStability

/-- **Dense multipartite embedding lemma.** For all `r ≥ 2`, `m ≥ 1`, and `c₀ > 0`, there exist
`ε > 0` and `N₀ : ℕ` such that whenever a finite graph `G` on `|V| ≥ N₀` vertices has `r`
pairwise disjoint subsets `B_0, …, B_{r-1}` each of size at least `c₀ * |V|` with at most
`ε * |V| ^ 2` missing cross-edges between distinct parts, there exist subsets `A_i ⊆ B_i` of
size `m` that are pairwise completely joined in `G`. -/
theorem exists_completeBetween_subsets_of_card_ge_of_missing_le
    {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      ∀ (B : Fin r → Finset V),
        (Pairwise fun i j ↦ Disjoint (B i) (B j)) →
        (∀ i, c₀ * (Fintype.card V : ℝ) ≤ ((B i).card : ℝ)) →
        ((∑ i : Fin r, ∑ j ∈ univ.filter (fun j ↦ i < j),
            ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
          ε * (Fintype.card V : ℝ) ^ 2) →
        ∃ A : Fin r → Finset V,
          (∀ i, A i ⊆ B i) ∧ (∀ i, (A i).card = m) ∧
          (Pairwise fun i j ↦ G.IsCompleteBetween (A i) (A j)) := by
  classical
  obtain ⟨C, hC_nonneg, hHT⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
      r hr (fun _ ↦ m) (fun _ ↦ hm)
  let ε : ℝ := (1 / 2 : ℝ) * c₀ ^ r
  have hε_pos : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (C / ε + 1)
  let N₀ : ℕ := max 1 (M ^ (m ^ (r - 1)))
  refine ⟨ε, hε_pos, N₀, fun {V} _ _ G _ hn B hdisj hB_card hmiss ↦ ?_⟩
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_left 1 _).trans hn
  have hM_le_n : M ^ (m ^ (r - 1)) ≤ n := (le_max_right 1 _).trans hn
  let goodTuples : Finset ((i : Fin r) → V) :=
    (Fintype.piFinset B).filter (fun f ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))
  have h_inj_on_pi : ∀ f ∈ Fintype.piFinset B, Function.Injective f := fun f hf i j hEq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) ((Fintype.mem_piFinset.mp hf) i)
      (hEq ▸ (Fintype.mem_piFinset.mp hf) j)
  have h_toSet_inj : Set.InjOn (fun f : Fin r → V ↦ univ.image f) (Fintype.piFinset B) := by
    intro f₁ hf₁ f₂ hf₂ hEq; funext i
    have hEq' : univ.image f₁ = univ.image f₂ := hEq
    have hmem : f₁ i ∈ univ.image f₂ := hEq' ▸ mem_image_of_mem f₁ (mem_univ i)
    rcases mem_image.mp hmem with ⟨j, -, hj⟩
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) ((Fintype.mem_piFinset.mp hf₁) i)
        (hj ▸ (Fintype.mem_piFinset.mp hf₂) j)
    exact hij ▸ hj.symm
  let H : TauCeti.UniformHypergraph r V :=
    { edges := goodTuples.image (fun f ↦ univ.image f)
      edge_card := fun _ he ↦ by
        rcases mem_image.mp he with ⟨f, hf, rfl⟩
        rw [card_image_of_injective _ (h_inj_on_pi f (mem_filter.mp hf).1), card_univ,
          Fintype.card_fin] }
  have hH_card : #H.edges = goodTuples.card :=
    card_image_of_injOn (h_toSet_inj.mono (filter_subset _ _))
  let badTuples := (Fintype.piFinset B).filter (fun f ↦ ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j))
  have h_pi_split : goodTuples.card + badTuples.card = (Fintype.piFinset B).card :=
    card_filter_add_card_filter_not _
  let badForPair (i j : Fin r) := (Fintype.piFinset B).filter (fun f ↦ ¬ G.Adj (f i) (f j))
  have h_bad_sub : badTuples ⊆ univ.biUnion (fun i : Fin r ↦
      (univ.filter (fun j : Fin r ↦ i < j)).biUnion (badForPair i)) := by
    intro f hf; rw [mem_filter] at hf; push Not at hf
    rcases hf.2 with ⟨i, j, hij, hnadj⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hlt⟩,
        mem_filter.mpr ⟨hf.1, hnadj⟩⟩⟩
    · exact (hij rfl).elim
    · exact mem_biUnion.mpr ⟨j, mem_univ j, mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hgt⟩,
        mem_filter.mpr ⟨hf.1, fun h ↦ hnadj h.symm⟩⟩⟩
  have h_badPair_card (i j : Fin r) (hij : i < j) :
      (badForPair i j).card ≤
        ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card * n ^ (r - 2) := by
    let Rest := {k : Fin r // k ≠ i ∧ k ≠ j}
    have hRest_card : Fintype.card Rest = r - 2 := by
      have hRest_eq : Fintype.card Rest = (univ \ ({i, j} : Finset (Fin r))).card := by
        rw [Fintype.card_subtype]; congr 1; ext k; simp
      rw [hRest_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair hij.ne]
    let pack : ((k : Fin r) → V) → (V × V) × (Rest → V) := fun f ↦ ((f i, f j), fun k ↦ f k.val)
    have hpack_inj : Set.InjOn pack (badForPair i j) := fun f₁ _ f₂ _ hEq ↦ by
      funext k; by_cases hki : k = i
      · subst hki; exact congrArg (fun p ↦ p.1.1) hEq
      · by_cases hkj : k = j
        · subst hkj; exact congrArg (fun p ↦ p.1.2) hEq
        · exact congrArg (fun p ↦ p.2 ⟨k, hki, hkj⟩) hEq
    have hpack_maps : ∀ f ∈ badForPair i j, pack f ∈
        ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)) ×ˢ (univ : Finset (Rest → V)) := by
      intro f hf; rw [mem_filter] at hf; have hfpi := Fintype.mem_piFinset.mp hf.1
      rw [mem_product, mem_filter, mem_product]; exact ⟨⟨⟨hfpi i, hfpi j⟩, hf.2⟩, mem_univ _⟩
    exact (card_le_card_of_injOn pack hpack_maps hpack_inj).trans_eq
      (by rw [card_product, card_univ, Fintype.card_fun, hRest_card])
  have h_bad_card : badTuples.card ≤ (∑ i : Fin r, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card) * n ^ (r - 2) := by
    refine (card_le_card h_bad_sub).trans (card_biUnion_le.trans ?_)
    rw [sum_mul]; refine sum_le_sum fun i _ ↦ card_biUnion_le.trans ?_
    rw [sum_mul]; exact sum_le_sum fun j hj ↦ h_badPair_card i j (mem_filter.mp hj).2
  have hpi_card : (c₀ * (n : ℝ)) ^ r ≤ ((Fintype.piFinset B).card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod, show (c₀ * (n : ℝ)) ^ r = ∏ _ : Fin r, (c₀ * n) by
      simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hB_card i
  have hbad_real : (badTuples.card : ℝ) ≤ ε * (n : ℝ) ^ r := by
    have h1 : (badTuples.card : ℝ) ≤ (∑ i : Fin r, ∑ j ∈ univ.filter (fun j ↦ i < j),
        ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) * (n : ℝ) ^ (r - 2) := by
      exact_mod_cast h_bad_card
    exact h1.trans ((mul_le_mul_of_nonneg_right hmiss (by positivity)).trans_eq
      (by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hr]))
  have hH_lb : ε * (n : ℝ) ^ r ≤ (#H.edges : ℝ) := by
    have hsplit : (goodTuples.card : ℝ) + (badTuples.card : ℝ) =
        ((Fintype.piFinset B).card : ℝ) := by exact_mod_cast h_pi_split
    have hmul_pow : (c₀ * (n : ℝ)) ^ r = 2 * ε * (n : ℝ) ^ r := by
      dsimp only [ε]; rw [mul_pow]; ring
    rw [hH_card]; linarith
  have h_strict : C * (n : ℝ) ^ ((r : ℝ) - 1 / ((m : ℝ) ^ (r - 1))) < (#H.edges : ℝ) := by
    have hM_rpow : (M : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ) ^ (r - 1)) := by
      simpa [Nat.cast_pow] using rpow_inv_le_of_pow_le (Nat.one_le_pow (r - 1) m hm) hM_le_n
    have hC_lt : C < ε * (n : ℝ) ^ (1 / (m : ℝ) ^ (r - 1)) := by
      have hlt := (show C / ε < (M : ℝ) by linarith).trans_le hM_rpow
      rwa [div_lt_iff₀ hε_pos, mul_comm] at hlt
    calc C * (n : ℝ) ^ ((r : ℝ) - 1 / ((m : ℝ) ^ (r - 1)))
        < (ε * (n : ℝ) ^ (1 / (m : ℝ) ^ (r - 1))) *
            (n : ℝ) ^ ((r : ℝ) - 1 / ((m : ℝ) ^ (r - 1))) := by gcongr
      _ = ε * (n : ℝ) ^ r := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast]
      _ ≤ (#H.edges : ℝ) := hH_lb
  have hH_embeds :
      (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin r ↦ m)).Embeds H := by
    by_contra hno; have hbound := hHT H hno
    rw [show (∏ _i : Fin (r - 1), (m : ℝ)) = (m : ℝ) ^ (r - 1) by simp] at hbound; linarith
  rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff] at hH_embeds
  rcases hH_embeds with ⟨f, hf_inj, hf_edges⟩
  let j₀ : Fin m := ⟨0, hm⟩
  rcases mem_image.mp (hf_edges (fun _ ↦ j₀)) with ⟨g₀, hg₀, hg₀_eq⟩
  have hg₀_pi := Fintype.mem_piFinset.mp (mem_filter.mp hg₀).1
  have hb_ex : ∀ p : Fin r, ∃ i : Fin r, f ⟨p, j₀⟩ = g₀ i := fun p ↦ by
    rcases mem_image.mp (hg₀_eq.symm ▸ mem_image_of_mem _ (mem_univ p)) with ⟨i, -, hi⟩
    exact ⟨i, hi.symm⟩
  choose b hb using hb_ex
  have hb_inj : Function.Injective b := fun p₁ p₂ hbp ↦
    congrArg Sigma.fst (hf_inj ((hb p₁).trans ((congrArg g₀ hbp).trans (hb p₂).symm)))
  let bEquiv : Fin r ≃ Fin r :=
    Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨hb_inj, rfl⟩)
  have hf_in_B (p : Fin r) (j : Fin m) : f ⟨p, j⟩ ∈ B (b p) := by
    let g_pj : Fin r → Fin m := fun q ↦ if q = p then j else j₀
    rcases mem_image.mp (hf_edges g_pj) with ⟨g₁, hg₁, hg₁_eq⟩
    have hg₁_pi := Fintype.mem_piFinset.mp (mem_filter.mp hg₁).1
    have hg₁_eq_other (q : Fin r) (hqp : q ≠ p) : g₁ (b q) = f ⟨q, j₀⟩ := by
      have hmem : f ⟨q, j₀⟩ ∈ univ.image g₁ := by
        rw [hg₁_eq]; exact mem_image.mpr ⟨q, mem_univ q, by simp [g_pj, hqp]⟩
      rcases mem_image.mp hmem with ⟨i, -, hi⟩
      have hiq : i = b q := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hg₁_pi i) (hi ▸ hb q ▸ hg₀_pi (b q))
      exact hiq ▸ hi
    rcases mem_image.mp (hg₁_eq ▸ mem_image_of_mem g₁ (mem_univ (b p))) with ⟨q, -, hq⟩
    by_cases hqp : q = p
    · subst hqp; simp only [g_pj, ↓reduceIte] at hq; exact hq ▸ hg₁_pi (b q)
    · have hq' : f ⟨q, j₀⟩ = g₁ (b p) := by simpa [g_pj, hqp] using hq
      exact (Finset.disjoint_left.mp (hdisj (hb_inj.ne hqp)) (hg₁_pi (b q))
        (((hg₁_eq_other q hqp).trans hq') ▸ hg₁_pi (b p))).elim
  let A : Fin r → Finset V := fun i ↦ univ.image (fun j : Fin m ↦ f ⟨bEquiv.symm i, j⟩)
  refine ⟨A, fun i v hv ↦ ?_, fun i ↦ ?_, fun i₁ i₂ hii v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  · rcases mem_image.mp hv with ⟨j, -, rfl⟩
    have hb_eq : B (b (bEquiv.symm i)) = B i := congrArg B (bEquiv.apply_symm_apply i)
    exact hb_eq ▸ hf_in_B (bEquiv.symm i) j
  · rw [card_image_of_injective _ (fun j₁ j₂ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (hf_inj h)).2),
      card_univ, Fintype.card_fin]
  · rcases mem_image.mp (mem_coe.mp hv₁) with ⟨j₁, -, rfl⟩
    rcases mem_image.mp (mem_coe.mp hv₂) with ⟨j₂, -, rfl⟩
    let p₁ := bEquiv.symm i₁; let p₂ := bEquiv.symm i₂
    have hp_ne : p₁ ≠ p₂ := bEquiv.symm.injective.ne hii
    let g : Fin r → Fin m := fun q ↦ if q = p₁ then j₁ else if q = p₂ then j₂ else j₀
    rcases mem_image.mp (hf_edges g) with ⟨g₂, hg₂, hg₂_eq⟩
    have hm₁ : f ⟨p₁, j₁⟩ ∈ univ.image g₂ := by
      rw [hg₂_eq]; exact mem_image.mpr ⟨p₁, mem_univ p₁, by simp [g]⟩
    have hm₂ : f ⟨p₂, j₂⟩ ∈ univ.image g₂ := by
      rw [hg₂_eq]; exact mem_image.mpr ⟨p₂, mem_univ p₂, by simp [g, hp_ne.symm]⟩
    rcases mem_image.mp hm₁ with ⟨k₁, -, hk₁⟩; rcases mem_image.mp hm₂ with ⟨k₂, -, hk₂⟩
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hp_ne (congrArg Sigma.fst (hf_inj (hk₁.symm.trans (h ▸ hk₂))))
    exact hk₁ ▸ hk₂ ▸ (mem_filter.mp hg₂).2 k₁ k₂ hk_ne

private def cutCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} (c : V → Fin ℓ) : ℕ :=
  ∑ u : V, ∑ v : V, if G.Adj u v ∧ c u ≠ c v then 1 else 0

private lemma cutCount_update_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (c : V → Fin ℓ) (u : V) (j : Fin ℓ)
    (huj : c u ≠ j) :
    (cutCount G (Function.update c u j) : ℤ) +
        2 * (((univ.filter (fun v ↦ c v = j)).filter (G.Adj u)).card : ℤ) =
      (cutCount G c : ℤ) +
        2 * (((univ.filter (fun v ↦ c v = c u)).filter (G.Adj u)).card : ℤ) := by
  let c' := Function.update c u j
  let f (k : V → Fin ℓ) (x y : V) : ℤ := if G.Adj x y ∧ k x ≠ k y then 1 else 0
  have hpt (x y : V) : f c' x y - f c x y =
      (if x = u ∧ G.Adj u y ∧ c y = c u then 1 else 0) -
      (if x = u ∧ G.Adj u y ∧ c y = j then 1 else 0) +
      (if y = u ∧ G.Adj u x ∧ c x = c u then 1 else 0) -
      (if y = u ∧ G.Adj u x ∧ c x = j then 1 else 0) := by
    dsimp only [f, c']
    by_cases hx : x = u <;> by_cases hy : y = u
    · subst hx; subst hy; simp
    · subst hx; by_cases hadj : G.Adj x y
      · by_cases hyi : c y = c x <;> by_cases hyj : c y = j <;>
          simp [Function.update_self, hadj, hy, hyi, hyj, huj.symm, Ne.symm]
      · simp [hadj, hy]
    · subst hy; by_cases hadj : G.Adj x y
      · have hadj' : G.Adj y x := hadj.symm
        by_cases hxi : c x = c y <;> by_cases hxj : c x = j <;>
          simp [Function.update_self, hadj, hadj', hx, hxi, hxj, huj, Ne.symm]
      · simp [hadj, show ¬ G.Adj y x from fun h ↦ hadj h.symm, hx]
    · simp [hx, hy]
  have h1 (k : Fin ℓ) : (∑ x : V, ∑ y : V, if x = u ∧ G.Adj u y ∧ c y = k then (1 : ℤ) else 0) =
      (((univ.filter (fun v ↦ c v = k)).filter (G.Adj u)).card : ℤ) := by
    have hx_eq (x : V) : (∑ y : V, if x = u ∧ G.Adj u y ∧ c y = k then (1 : ℤ) else 0) =
        if x = u then (((univ.filter (fun v ↦ c v = k)).filter (G.Adj u)).card : ℤ) else 0 := by
      by_cases hx : x = u <;> simp [hx, sum_boole, filter_filter, and_comm]
    simp [hx_eq]
  have h2 (k : Fin ℓ) : (∑ x : V, ∑ y : V, if y = u ∧ G.Adj u x ∧ c x = k then (1 : ℤ) else 0) =
      (((univ.filter (fun v ↦ c v = k)).filter (G.Adj u)).card : ℤ) := by
    rw [sum_comm]; exact h1 k
  have hsum : ∑ x : V, ∑ y : V, (f c' x y - f c x y) =
      2 * (((univ.filter (fun v ↦ c v = c u)).filter (G.Adj u)).card : ℤ) -
      2 * (((univ.filter (fun v ↦ c v = j)).filter (G.Adj u)).card : ℤ) := by
    simp only [hpt, sum_sub_distrib, sum_add_distrib, h1, h2]; ring
  have hcut' : (cutCount G c' : ℤ) = ∑ x : V, ∑ y : V, f c' x y := by
    simp only [cutCount, f, c', Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hcut : (cutCount G c : ℤ) = ∑ x : V, ∑ y : V, f c x y := by
    simp only [cutCount, f, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [sum_sub_distrib] at hsum; linarith

private lemma maxCut_degreeIn_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (c : V → Fin ℓ)
    (hc : ∀ c' : V → Fin ℓ, cutCount G c' ≤ cutCount G c) (u : V) (j : Fin ℓ) :
    ((univ.filter (fun v ↦ c v = c u)).filter (G.Adj u)).card ≤
      ((univ.filter (fun v ↦ c v = j)).filter (G.Adj u)).card := by
  classical
  by_cases huj : c u = j
  · subst huj; exact le_rfl
  · linarith [Nat.cast_le (α := ℤ).mpr (hc (Function.update c u j)), cutCount_update_eq G c u j huj]

private lemma cutCount_ge_of_subgraph_coloring {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {ℓ : ℕ} (hG'_le : G' ≤ G) (C' : G'.Coloring (Fin ℓ))
    {c : V → Fin ℓ} (hc_max : ∀ c' : V → Fin ℓ, cutCount G c' ≤ cutCount G c) :
    2 * G'.edgeFinset.card ≤ cutCount G c := by
  have h1 (u : V) : (∑ v : V, if G'.Adj u v then 1 else 0) = G'.degree u := by
    rw [← card_filter, ← G'.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [mem_neighborFinset]
  rw [← G'.sum_degrees_eq_twice_card_edges]; simp_rw [← h1]
  refine (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_).trans (hc_max C')
  split_ifs with ha hb <;> [exact le_rfl; exact absurd ⟨hG'_le ha, C'.valid ha⟩ hb;
    exact Nat.zero_le _; exact le_rfl]

private lemma part_bounds_of_diff_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ → ℝ)
    (hsum : ∑ i : Fin ℓ, a i = (n : ℝ)) {ε₁ : ℝ} (hε₁ : ε₁ ≤ 1 / (800 * (ℓ : ℝ) ^ 2))
    (hub : ∑ i : Fin ℓ, a i ^ 2 - (n : ℝ) ^ 2 / (ℓ : ℝ) ≤ 4 * ε₁ * (n : ℝ) ^ 2)
    (i : Fin ℓ) :
    (11 / (12 * (ℓ : ℝ))) * (n : ℝ) ≤ a i ∧ a i ≤ (13 / (12 * (ℓ : ℝ))) * (n : ℝ) := by
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := a)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    show ∑ j ∈ univ.erase i, a j = (n : ℝ) - a i by linarith [add_sum_erase univ a (mem_univ i)],
    Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hcs
  have h_er_ge : ((n : ℝ) - a i) ^ 2 / ((ℓ : ℝ) - 1) ≤ ∑ j ∈ univ.erase i, a j ^ 2 := by
    rw [div_le_iff₀ (by linarith), mul_comm]; exact hcs
  have hsum_sq_split := (add_sum_erase univ (fun j ↦ a j ^ 2) (mem_univ i)).symm
  have hdev_id : a i ^ 2 + ((n : ℝ) - a i) ^ 2 / ((ℓ : ℝ) - 1) - (n : ℝ) ^ 2 / (ℓ : ℝ) =
      ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) * (a i - (n : ℝ) / (ℓ : ℝ)) ^ 2 := by
    have : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'; have : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hℓ_ratio : 1 ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hsq2 : (a i - (n : ℝ) / (ℓ : ℝ)) ^ 2 ≤ 4 * ε₁ * (n : ℝ) ^ 2 := by
    have := le_mul_of_one_le_left (sq_nonneg (a i - (n : ℝ) / (ℓ : ℝ))) hℓ_ratio; linarith
  have h4ε₁ : 4 * ε₁ ≤ 1 / (144 * (ℓ : ℝ) ^ 2) := by
    have : 4 * (1 / (800 * (ℓ : ℝ) ^ 2)) ≤ 1 / (144 * (ℓ : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [sq_pos_of_pos hℓ_pos]
    linarith
  have hdev_sq_le : (a i - (n : ℝ) / (ℓ : ℝ)) ^ 2 ≤ ((n : ℝ) / (12 * (ℓ : ℝ))) ^ 2 :=
    hsq2.trans ((mul_le_mul_of_nonneg_right h4ε₁ (sq_nonneg _)).trans_eq (by ring))
  have hdiff_abs : |a i - (n : ℝ) / (ℓ : ℝ)| ≤ (n : ℝ) / (12 * (ℓ : ℝ)) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact (Real.sqrt_le_sqrt hdev_sq_le).trans_eq (Real.sqrt_sq (by positivity))
  rcases abs_le.mp hdiff_abs with ⟨hlo, hhi⟩
  have s11 : (11 / (12 * (ℓ : ℝ))) * (n : ℝ) = 11 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
  have s12 : (n : ℝ) / (ℓ : ℝ) = 12 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
  have s13 : (13 / (12 * (ℓ : ℝ))) * (n : ℝ) = 13 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
  constructor <;> linarith

private lemma two_mul_missing_add_cut_add_sq_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} (c : V → Fin ℓ) :
    2 * (∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
        (((univ.filter (fun v ↦ c v = i)) ×ˢ (univ.filter (fun v ↦ c v = j))).filter
          (fun p ↦ ¬ G.Adj p.1 p.2)).card) + cutCount G c +
      ∑ i : Fin ℓ, (univ.filter (fun v ↦ c v = i)).card ^ 2 = (Fintype.card V) ^ 2 := by
  classical
  let U : Finset (V × V) := univ ×ˢ univ
  let Mlt := U.filter (fun p ↦ c p.1 < c p.2 ∧ ¬ G.Adj p.1 p.2)
  let Mgt := U.filter (fun p ↦ c p.2 < c p.1 ∧ ¬ G.Adj p.1 p.2)
  let Mne := U.filter (fun p ↦ c p.1 ≠ c p.2 ∧ ¬ G.Adj p.1 p.2)
  have hMlt_sum : (∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
      (((univ.filter (fun v ↦ c v = i)) ×ˢ (univ.filter (fun v ↦ c v = j))).filter
        (fun p ↦ ¬ G.Adj p.1 p.2)).card) = Mlt.card := by
    let F (i j : Fin ℓ) := ((univ.filter (fun v ↦ c v = i)) ×ˢ
      (univ.filter (fun v ↦ c v = j))).filter (fun p ↦ ¬ G.Adj p.1 p.2)
    have hdisj₁ (i : Fin ℓ) : ((univ.filter (fun j ↦ i < j)).biUnion (F i)).card =
        ∑ j ∈ univ.filter (fun j ↦ i < j), (F i j).card :=
      card_biUnion fun j₁ _ j₂ _ hij ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hij (((mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).2).2).symm.trans
          (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).2).2)
    have hdisj₂ : Set.PairwiseDisjoint ↑(univ : Finset (Fin ℓ))
        (fun i ↦ (univ.filter (fun j ↦ i < j)).biUnion (F i)) :=
      fun i₁ _ i₂ _ hii ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases mem_biUnion.mp hp₁ with ⟨j₁, -, hp₁⟩; rcases mem_biUnion.mp hp₂ with ⟨j₂, -, hp₂⟩
        exact hii (((mem_filter.mp (mem_product.mp (mem_filter.mp hp₁).1).1).2).symm.trans
          (mem_filter.mp (mem_product.mp (mem_filter.mp hp₂).1).1).2)
    rw [sum_congr rfl fun i _ ↦ (hdisj₁ i).symm, ← card_biUnion hdisj₂]; congr 1; ext ⟨u, v⟩
    simp only [F, Mlt, U, mem_biUnion, mem_univ, true_and, mem_filter, mem_product]
    exact ⟨fun ⟨i, j, hij, ⟨⟨hu, hv⟩, hn⟩⟩ ↦ ⟨hu ▸ hv ▸ hij, hn⟩,
      fun ⟨hij, hn⟩ ↦ ⟨c u, c v, hij, ⟨⟨rfl, rfl⟩, hn⟩⟩⟩
  have hMlt_eq_Mgt : Mlt.card = Mgt.card :=
    card_bij (fun p _ ↦ p.swap)
      (fun ⟨u, v⟩ hp ↦ by
        simp only [Mlt, Mgt, U, mem_filter, mem_product, mem_univ, true_and, Prod.swap] at hp ⊢
        exact ⟨hp.1, fun h ↦ hp.2 h.symm⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨u, v⟩ hp ↦ ⟨(v, u), by
        simp only [Mlt, Mgt, U, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, fun h ↦ hp.2 h.symm⟩, rfl⟩)
  have h2Mlt : 2 * Mlt.card = Mne.card := by
    have hdisj : Disjoint Mlt Mgt := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      lt_asymm (mem_filter.mp hp₁).2.1 (mem_filter.mp hp₂).2.1
    have hunion : Mlt ∪ Mgt = Mne := by
      ext ⟨u, v⟩; simp only [Mlt, Mgt, Mne, U, mem_union, mem_filter, mem_product, mem_univ,
        true_and]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1.ne, h1.2⟩) (fun h2 ↦ ⟨h2.1.ne', h2.2⟩),
        fun ⟨hne, hn⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h, hn⟩) (fun h ↦ ⟨h, hn⟩)⟩
    rw [← hunion, card_union_of_disjoint hdisj, ← hMlt_eq_Mgt, two_mul]
  have hcut : cutCount G c = (U.filter (fun p ↦ G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2)).card := by
    rw [card_filter, sum_product]; rfl
  have hsame : ∑ i : Fin ℓ, (univ.filter (fun v ↦ c v = i)).card ^ 2 =
      (U.filter (fun p ↦ c p.1 = c p.2)).card := by
    let S (i : Fin ℓ) := (univ.filter (fun v ↦ c v = i)) ×ˢ (univ.filter (fun v ↦ c v = i))
    have hS_card (i : Fin ℓ) : (univ.filter (fun v ↦ c v = i)).card ^ 2 = (S i).card := by
      rw [sq, card_product]
    have hdisj : Set.PairwiseDisjoint ↑(univ : Finset (Fin ℓ)) S := fun i₁ _ i₂ _ hii ↦
      Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hii (((mem_filter.mp (mem_product.mp hp₁).1).2).symm.trans
          (mem_filter.mp (mem_product.mp hp₂).1).2)
    simp_rw [hS_card]; rw [← card_biUnion hdisj]; congr 1; ext ⟨u, v⟩; simp [S, U, eq_comm]
  rw [hMlt_sum, h2Mlt, hcut, hsame]
  have h1 : Mne.card + (U.filter (fun p ↦ G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2)).card =
      (U.filter (fun p ↦ c p.1 ≠ c p.2)).card := by
    have hdisj : Disjoint Mne (U.filter (fun p ↦ G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2)) :=
      Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ (mem_filter.mp hp₁).2.2 (mem_filter.mp hp₂).2.1
    rw [← card_union_of_disjoint hdisj]; congr 1; ext ⟨u, v⟩
    simp only [Mne, U, mem_union, mem_filter, mem_product, mem_univ, true_and]
    by_cases hadj : G.Adj u v <;> simp [hadj]
  have h2 : (U.filter (fun p ↦ c p.1 ≠ c p.2)).card + (U.filter (fun p ↦ c p.1 = c p.2)).card =
      U.card := by
    have h := card_filter_add_card_filter_not (s := U) (p := fun p : V × V ↦ c p.1 = c p.2)
    simpa [ne_eq, add_comm] using h
  rw [h1, h2, card_product, card_univ, sq]

private lemma maxCut_missing_and_part_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (c : V → Fin ℓ) {ε₀ ε₁ : ℝ} (hε₁_le_ε₀ : ε₁ ≤ ε₀ / 2)
    (hε₁_le_800 : ε₁ ≤ 1 / (800 * (ℓ : ℝ) ^ 2))
    (hcut_lb : (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ 2 - 4 * ε₁ * (Fintype.card V : ℝ) ^ 2 ≤
      (cutCount G c : ℝ)) :
    ((∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
        (((univ.filter (fun v ↦ c v = i)) ×ˢ (univ.filter (fun v ↦ c v = j))).filter
          (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
      ε₀ * (Fintype.card V : ℝ) ^ 2) ∧
    (∀ i : Fin ℓ,
      (11 / (12 * (ℓ : ℝ))) * (Fintype.card V : ℝ) ≤
        ((univ.filter (fun v ↦ c v = i)).card : ℝ) ∧
      ((univ.filter (fun v ↦ c v = i)).card : ℝ) ≤
        (13 / (12 * (ℓ : ℝ))) * (Fintype.card V : ℝ)) := by
  classical
  have hpart_disj : Pairwise fun i j ↦
      Disjoint (univ.filter (fun v ↦ c v = i)) (univ.filter (fun v ↦ c v = j)) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hij ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
  have hpart_sum : ∑ i : Fin ℓ, (univ.filter (fun v ↦ c v = i)).card = Fintype.card V := by
    rw [← card_biUnion (fun i _ j _ hij ↦ hpart_disj hij)]; congr 1; ext v; simp
  let missNat : ℕ := ∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
    (((univ.filter (fun v ↦ c v = i)) ×ˢ (univ.filter (fun v ↦ c v = j))).filter
      (fun p ↦ ¬ G.Adj p.1 p.2)).card
  let partSqNat : ℕ := ∑ i : Fin ℓ, (univ.filter (fun v ↦ c v = i)).card ^ 2
  have hcross_real :
      2 * (missNat : ℝ) + (cutCount G c : ℝ) + (partSqNat : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast two_mul_missing_add_cut_add_sq_eq G c
  have hpartSq_cast : (partSqNat : ℝ) =
      ∑ i : Fin ℓ, ((univ.filter (fun v ↦ c v = i)).card : ℝ) ^ 2 := by
    simp only [partSqNat, Nat.cast_sum, Nat.cast_pow]
  have h1_sub_div : (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ 2 =
      (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 2 / (ℓ : ℝ) := by ring
  have hmiss_nonneg : (0 : ℝ) ≤ (missNat : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, part_bounds_of_diff_le hℓ (fun i ↦ ((univ.filter (fun v ↦ c v = i)).card : ℝ))
    (by exact_mod_cast hpart_sum) hε₁_le_800 (by linarith)⟩
  have h2ε₁ : 2 * ε₁ * (Fintype.card V : ℝ) ^ 2 ≤ ε₀ * (Fintype.card V : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin ℓ)))
    (f := fun i ↦ ((univ.filter (fun v ↦ c v = i)).card : ℝ))
  rw [card_univ, Fintype.card_fin, show ∑ i : Fin ℓ,
    ((univ.filter (fun v ↦ c v = i)).card : ℝ) = (Fintype.card V : ℝ) by
      exact_mod_cast hpart_sum] at hcs
  have hsq_ge : (Fintype.card V : ℝ) ^ 2 / (ℓ : ℝ) ≤ (partSqNat : ℝ) := by
    rw [hpartSq_cast, div_le_iff₀ (by exact_mod_cast (by omega : 0 < ℓ)), mul_comm]; exact hcs
  have hmiss_cast : (missNat : ℝ) = ∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
      ((((univ.filter (fun v ↦ c v = i)) ×ˢ (univ.filter (fun v ↦ c v = j))).filter
        (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) := by simp only [missNat, Nat.cast_sum]
  rw [← hmiss_cast]; linarith

private lemma stepB_deg_other_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (part : Fin ℓ → Finset V) (hpart_disj : Pairwise fun i j ↦ Disjoint (part i) (part j))
    (hpart_bounds : ∀ k : Fin ℓ,
      (11 / (12 * (ℓ : ℝ))) * (Fintype.card V : ℝ) ≤ ((part k).card : ℝ))
    (h24ℓ : 24 * ℓ ≤ Fintype.card V)
    (hminDeg : (1 - 1 / (ℓ : ℝ) - 1 / (12 * (ℓ : ℝ))) * ((Fintype.card V : ℝ) - 1) ≤
      (G.minDegree : ℝ))
    {i j : Fin ℓ} (hji : j ≠ i) {w : V}
    (hwi_lt : (((part i).filter (G.Adj w)).card : ℝ) <
      (1 / (12 * (ℓ : ℝ))) * (Fintype.card V : ℝ)) :
    (2 / 3 : ℝ) * ((part j).card : ℝ) < (((part j).filter (G.Adj w)).card : ℝ) := by
  classical
  set n := Fintype.card V
  have hneigh_sub : G.neighborFinset w ⊆ ((part j).filter (G.Adj w)) ∪
      ((part i).filter (G.Adj w)) ∪ (univ \ (part i ∪ part j)) := fun z hz ↦ by
    rw [mem_neighborFinset] at hz
    by_cases hzj : z ∈ part j
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hzj, hz⟩))
    · by_cases hzi : z ∈ part i
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hzi, hz⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ z, fun h ↦
          (mem_union.mp h).elim hzi hzj⟩)
  have hdisj_ij : Disjoint (part i) (part j) := hpart_disj hji.symm
  have hdeg_le : (G.degree w : ℝ) ≤
      (((part j).filter (G.Adj w)).card : ℝ) + (((part i).filter (G.Adj w)).card : ℝ) +
      ((n : ℝ) - ((part i).card : ℝ) - ((part j).card : ℝ)) := by
    have hcard_le : G.degree w ≤ ((part j).filter (G.Adj w)).card +
        ((part i).filter (G.Adj w)).card + (n - (part i).card - (part j).card) := by
      rw [← G.card_neighborFinset_eq_degree]
      have h1 := (card_le_card hneigh_sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rwa [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint hdisj_ij,
        Nat.sub_add_eq] at h1
    have hij_le_n : (part i).card + (part j).card ≤ n := by
      rw [← card_union_of_disjoint hdisj_ij]; exact (card_le_univ _).trans_eq (by simp [n])
    have hcast : ((n - (part i).card - (part j).card : ℕ) : ℝ) =
        (n : ℝ) - ((part i).card : ℝ) - ((part j).card : ℝ) := by
      rw [← Nat.sub_add_eq, Nat.cast_sub hij_le_n, Nat.cast_add]; ring
    rw [← hcast]; exact_mod_cast hcard_le
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hn_24ℓ : 24 * (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24ℓ
  have hmin_w : (1 - 1 / (ℓ : ℝ) - 1 / (12 * (ℓ : ℝ))) * (n : ℝ) - 1 ≤ (G.degree w : ℝ) := by
    have hcoef : (1 - 1 / (ℓ : ℝ) - 1 / (12 * (ℓ : ℝ))) ≤ 1 := by
      linarith [show 0 ≤ 1 / (ℓ : ℝ) by positivity, show 0 ≤ 1 / (12 * (ℓ : ℝ)) by positivity]
    linarith [hminDeg, Nat.cast_le (α := ℝ).mpr (G.minDegree_le_degree w)]
  have hi_lb := hpart_bounds i; have hj_lb := hpart_bounds j
  have hlin1 : (1 - 1 / (ℓ : ℝ) - 1 / (12 * (ℓ : ℝ))) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) / (ℓ : ℝ) - (n : ℝ) / (12 * (ℓ : ℝ)) := by ring
  have hlin2 : (1 / (12 * (ℓ : ℝ))) * (n : ℝ) = (n : ℝ) / (12 * (ℓ : ℝ)) := by ring
  have hlin3 : (11 / (12 * (ℓ : ℝ))) * (n : ℝ) = 11 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
  have hgap : 1 < 2 * ((n : ℝ) / (36 * (ℓ : ℝ))) := by
    have : (24 * (ℓ : ℝ)) / (18 * (ℓ : ℝ)) = 4 / 3 := by field_simp; norm_num
    have h1 : (4 / 3 : ℝ) ≤ (n : ℝ) / (18 * (ℓ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith [show 2 * ((n : ℝ) / (36 * (ℓ : ℝ))) = (n : ℝ) / (18 * (ℓ : ℝ)) by ring]
  have hscale : (n : ℝ) / (ℓ : ℝ) = 12 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
  have hscale3 : (n : ℝ) / (12 * (ℓ : ℝ)) = 3 * ((n : ℝ) / (36 * (ℓ : ℝ))) := by ring
  linarith

private lemma stepB_contradiction {W V : Type*} [Fintype W] [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm_eq : Fintype.card W = m)
    {u₀ v₀ : W} (huv₀ : F.Adj u₀ v₀) (hdel_col : (F.deleteEdges {s(u₀, v₀)}).Colorable ℓ)
    (hfree : F.Free G) {c₀ ε₀ : ℝ} (hc₀_eq : c₀ = 1 / (12 * (ℓ : ℝ)))
    (hdense : ∀ (B : Fin ℓ → Finset V), (Pairwise fun i j ↦ Disjoint (B i) (B j)) →
      (∀ i, c₀ * (Fintype.card V : ℝ) ≤ ((B i).card : ℝ)) →
      ((∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
          ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
        ε₀ * (Fintype.card V : ℝ) ^ 2) →
      ∃ A : Fin ℓ → Finset V, (∀ i, A i ⊆ B i) ∧ (∀ i, (A i).card = m) ∧
        (Pairwise fun i j ↦ G.IsCompleteBetween (A i) (A j)))
    (c : V → Fin ℓ) (part : Fin ℓ → Finset V)
    (hpart_eq : ∀ i, part i = univ.filter (fun v ↦ c v = i))
    (hpart_disj : Pairwise fun i j ↦ Disjoint (part i) (part j))
    (hpart_bounds : ∀ i : Fin ℓ,
      (11 / (12 * (ℓ : ℝ))) * (Fintype.card V : ℝ) ≤ ((part i).card : ℝ))
    (hmiss_sub : ∀ (B : Fin ℓ → Finset V), (∀ i, B i ⊆ part i) →
      ((∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
          ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤
        ε₀ * (Fintype.card V : ℝ) ^ 2))
    (h24ℓ : 24 * ℓ ≤ Fintype.card V)
    (hminDeg : (1 - 1 / (ℓ : ℝ) - 1 / (12 * (ℓ : ℝ))) * ((Fintype.card V : ℝ) - 1) ≤
      (G.minDegree : ℝ))
    (hstepA : ∀ (i : Fin ℓ) (w : V), c w = i →
      (((part i).filter (G.Adj w)).card : ℝ) < c₀ * (Fintype.card V : ℝ))
    {u v : V} (huv : G.Adj u v) (heq : c u = c v) : False := by
  classical
  set n := Fintype.card V; set i := c u; have hcv : c v = i := heq.symm
  have hdeg_other (w : V) (hcw : c w = i) (j : Fin ℓ) (hji : j ≠ i) :
      (2 / 3 : ℝ) * ((part j).card : ℝ) < (((part j).filter (G.Adj w)).card : ℝ) :=
    stepB_deg_other_gt G hℓ part hpart_disj hpart_bounds h24ℓ hminDeg hji (hc₀_eq ▸ hstepA i w hcw)
  let B (k : Fin ℓ) : Finset V :=
    if k = i then (part i) \ {u, v} else ((part k).filter (G.Adj u)).filter (G.Adj v)
  have hB_sub (k : Fin ℓ) : B k ⊆ part k := by
    dsimp only [B]; by_cases hki : k = i
    · subst hki; simp [sdiff_subset]
    · simp only [hki, ↓reduceIte]; exact (filter_subset _ _).trans (filter_subset _ _)
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := fun k₁ k₂ hk ↦
    (hpart_disj hk).mono (hB_sub k₁) (hB_sub k₂)
  have hB_card (k : Fin ℓ) : c₀ * (n : ℝ) ≤ ((B k).card : ℝ) := by
    dsimp only [B]; have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      have hsub : ((part i).card : ℝ) - 2 ≤ (((part i) \ {u, v}).card : ℝ) := by
        have h1 : (part i).card ≤ ((part i) \ {u, v}).card + ({u, v} : Finset V).card :=
          card_le_card_sdiff_add_card
        have h2 : ({u, v} : Finset V).card ≤ 2 := card_le_two
        have h3r : (((part i).card - 2 : ℕ) : ℝ) ≤ (((part i) \ {u, v}).card : ℝ) := by
          exact_mod_cast (by omega : (part i).card - 2 ≤ ((part i) \ {u, v}).card)
        by_cases hi2 : 2 ≤ (part i).card
        · rwa [Nat.cast_sub hi2, Nat.cast_two] at h3r
        · have hlt2 : ((part i).card : ℝ) < 2 := by exact_mod_cast (by omega : (part i).card < 2)
          exact (by linarith : ((part i).card : ℝ) - 2 ≤ (0 : ℝ)).trans (Nat.cast_nonneg _)
      have hi_lb := hpart_bounds i; have hn_24ℓ : 24 * (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24ℓ
      have hgap : 2 ≤ (10 / (12 * (ℓ : ℝ))) * (n : ℝ) := by
        have : (10 / (12 * (ℓ : ℝ))) * (24 * (ℓ : ℝ)) = 20 := by field_simp; norm_num
        nlinarith [show (0 : ℝ) ≤ 10 / (12 * (ℓ : ℝ)) by positivity]
      have s1 : (11 / (12 * (ℓ : ℝ))) * (n : ℝ) = 11 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
      have s2 : (10 / (12 * (ℓ : ℝ))) * (n : ℝ) = 10 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
      have s3 : c₀ * (n : ℝ) = (n : ℝ) / (12 * (ℓ : ℝ)) := by rw [hc₀_eq]; ring
      linarith
    · simp only [hki, ↓reduceIte]
      have hu_k := hdeg_other u rfl k hki; have hv_k := hdeg_other v hcv k hki
      let Su := (part k).filter (G.Adj u); let Sv := (part k).filter (G.Adj v)
      have h_inter : Su ∩ Sv = ((part k).filter (G.Adj u)).filter (G.Adj v) := by
        ext x; simp only [Su, Sv, mem_inter, mem_filter]; tauto
      have h_ie := card_inter_add_card_union Su Sv
      have h_un : (Su ∪ Sv).card ≤ (part k).card :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have h_card_ie : (Su.card : ℝ) + (Sv.card : ℝ) - ((part k).card : ℝ) ≤
          ((Su ∩ Sv).card : ℝ) := by
        have h1 : (((Su.card + Sv.card - (part k).card : ℕ) : ℝ)) ≤ ((Su ∩ Sv).card : ℝ) := by
          exact_mod_cast (by omega : Su.card + Sv.card - (part k).card ≤ (Su ∩ Sv).card)
        by_cases hle : (part k).card ≤ Su.card + Sv.card
        · rwa [Nat.cast_sub hle, Nat.cast_add] at h1
        · have hle_r : (Su.card : ℝ) + (Sv.card : ℝ) ≤ ((part k).card : ℝ) := by
            exact_mod_cast (le_of_not_ge hle)
          exact (by linarith : _ ≤ (0 : ℝ)).trans (Nat.cast_nonneg _)
      rw [← h_inter]; have hk_lb := hpart_bounds k
      have hlin_k : (11 / (12 * (ℓ : ℝ))) * (n : ℝ) = 11 * ((n : ℝ) / (12 * (ℓ : ℝ))) := by ring
      have hlin_c : c₀ * (n : ℝ) = (n : ℝ) / (12 * (ℓ : ℝ)) := by rw [hc₀_eq]; ring
      linarith
  obtain ⟨A, hA_sub, hA_card, hA_comp⟩ := hdense B hB_disj hB_card (hmiss_sub B hB_sub)
  let A' (k : Fin ℓ) : Finset V := if k = i then insert u (insert v (A i)) else A k
  have hA'_sub (k : Fin ℓ) : A' k ⊆ part k := by
    dsimp only [A']; by_cases hki : k = i
    · simp only [hki, ↓reduceIte]; rw [hpart_eq i]
      refine insert_subset (mem_filter.mpr ⟨mem_univ u, rfl⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ v, hcv⟩) ?_)
      rw [← hpart_eq i]; exact (hA_sub i).trans (hB_sub i)
    · simp only [hki, ↓reduceIte]; exact (hA_sub k).trans (hB_sub k)
  have hA'_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A' k₁) (A' k₂) := fun k₁ k₂ hk ↦
    (hpart_disj hk).mono (hA'_sub k₁) (hA'_sub k₂)
  have hBi : B i = (part i) \ {u, v} := by simp [B]
  have hA'_card (k : Fin ℓ) : Fintype.card W ≤ (A' k).card := by
    rw [hm_eq]; dsimp only [A']; by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      have hu_not : u ∉ A i := fun h ↦ (mem_sdiff.mp (hBi ▸ hA_sub i h)).2 (mem_insert_self u {v})
      have hv_not : v ∉ A i := fun h ↦
        (mem_sdiff.mp (hBi ▸ hA_sub i h)).2 (mem_insert_of_mem (mem_singleton_self v))
      rw [card_insert_of_notMem (by simp [huv.ne, hu_not]), card_insert_of_notMem hv_not, hA_card i]
      omega
    · simp only [hki, ↓reduceIte]; exact (hA_card k).ge
  have hins (k : Fin ℓ) (hk : k ≠ i) {w₁ w₂ : V} (hw₁ : w₁ ∈ insert u (insert v (A i)))
      (hw₂ : w₂ ∈ A k) : G.Adj w₁ w₂ := by
    have hw₂B : w₂ ∈ B k := hA_sub k hw₂; simp only [B, hk, ↓reduceIte, mem_filter] at hw₂B
    rcases mem_insert.mp hw₁ with rfl | hw₁'
    · exact hw₂B.1.2
    · rcases mem_insert.mp hw₁' with rfl | hw₁'' <;> [exact hw₂B.2; exact hA_comp hk.symm hw₁'' hw₂]
  have hA'_comp (k₁ k₂ : Fin ℓ) (hk : k₁ ≠ k₂) : G.IsCompleteBetween (A' k₁) (A' k₂) := by
    intro w₁ hw₁ w₂ hw₂; dsimp only [A'] at hw₁ hw₂
    by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
    · exact absurd (h1.trans h2.symm) hk
    · simp only [h1, h2, ↓reduceIte] at hw₁ hw₂; exact hins k₂ h2 hw₁ hw₂
    · simp only [h1, h2, ↓reduceIte] at hw₁ hw₂; exact (hins k₁ h1 hw₂ hw₁).symm
    · simp only [h1, h2, ↓reduceIte] at hw₁ hw₂; exact hA_comp hk hw₁ hw₂
  exact hfree (isContained_of_colorable_deleteEdges (i₀ := i) huv₀ hdel_col A' hA'_disj hA'_card
    hA'_comp (by simp [A']) (by simp [A']) huv)

/-- **Erdős–Simonovits degree-stability theorem (1973).** For every finite edge-critical graph
`F` with `F.chromaticNumber = ℓ + 1` and `2 ≤ ℓ`, there exist `ζ > 0` and `N₀ : ℕ` such that
every `F`-free finite graph `G` on `|V| ≥ N₀` vertices with minimum degree at least
`(1 - 1 / ℓ - ζ) * (|V| - 1)` is `ℓ`-colorable. -/
theorem exists_colorable_of_isEdgeCritical_minDegree_ge.{u, w}
    {W : Type w} [Finite W] (F : SimpleGraph W) (hcrit : F.IsEdgeCritical)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ)) :
    ∃ ζ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → F.Free G →
      (1 - 1 / (ℓ : ℝ) - ζ) * ((Fintype.card V : ℝ) - 1) ≤ (G.minDegree : ℝ) → G.Colorable ℓ := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨u₀, v₀, huv₀, hdel_col⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hcrit
  let m : ℕ := Fintype.card W
  have hm : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨u₀⟩
  let c₀ : ℝ := 1 / (12 * (ℓ : ℝ))
  obtain ⟨ε₀, hε₀, N₂, hdense⟩ :=
    exists_completeBetween_subsets_of_card_ge_of_missing_le.{u} hℓ hm (by positivity : 0 < c₀)
  let ε₁ : ℝ := min (ε₀ / 2) (1 / (800 * (ℓ : ℝ) ^ 2))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁, N₁, hstab⟩ :=
    exists_colorable_sub_of_free_card_edgeFinset_ge.{u, w} F (by omega : 1 ≤ ℓ) hχ hε₁
  let ζ : ℝ := min δ₁ (min ε₁ (1 / (12 * (ℓ : ℝ))))
  let N₀ : ℕ := max N₁ (max N₂ (max (24 * ℓ) (⌈1 / ε₁⌉₊ + 1)))
  refine ⟨ζ, by positivity, N₀, fun {V} _ G _ hn hfree hminDeg ↦ ?_⟩
  set n := Fintype.card V
  have h24ℓ_le_n : 24 * ℓ ≤ n :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN₁_le_n : N₁ ≤ n := (le_max_left _ _).trans hn
  have hN₂_le_n : N₂ ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hceil_le_n : 1 / ε₁ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hn_le_ε₁ : (n : ℝ) ≤ ε₁ * (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hceil_le_n hε₁.le, show ε₁ * (1 / ε₁) = 1 by field_simp]
  have hmul1 : (1 - 1 / (ℓ : ℝ) - ζ) * ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have hsum_deg : n * G.minDegree ≤ 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact (by simp [n] : n * G.minDegree = ∑ _v : V, G.minDegree).trans_le
        (sum_le_sum fun v _ ↦ G.minDegree_le_degree v)
    calc (1 - 1 / (ℓ : ℝ) - ζ) * ((n : ℝ) * ((n : ℝ) - 1))
        = (n : ℝ) * ((1 - 1 / (ℓ : ℝ) - ζ) * ((n : ℝ) - 1)) := by ring
      _ ≤ (n : ℝ) * (G.minDegree : ℝ) := by gcongr
      _ ≤ 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hsum_deg
  have hedges_ge : (1 - 1 / (ℓ : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    have h2choose : 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_choose_two]; ring
    have h1 : (1 - 1 / (ℓ : ℝ) - ζ) * (2 * ((n.choose 2 : ℕ) : ℝ)) ≤
        2 * (G.edgeFinset.card : ℝ) := by rwa [h2choose]
    have h2 : (1 - 1 / (ℓ : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤
        (1 - 1 / (ℓ : ℝ) - ζ) * ((n.choose 2 : ℕ) : ℝ) := by
      have : ζ ≤ δ₁ := min_le_left _ _; gcongr
    linarith
  obtain ⟨G', _, hG'_le, hG'_col, hG'_del⟩ := hstab G hN₁_le_n hfree hedges_ge
  obtain ⟨C'⟩ := hG'_col
  obtain ⟨c, -, hc_max⟩ := exists_max_image (univ : Finset (V → Fin ℓ)) (cutCount G)
    ⟨fun _ ↦ ⟨0, by omega⟩, mem_univ _⟩
  have hcut_ge_C' : 2 * G'.edgeFinset.card ≤ cutCount G c :=
    cutCount_ge_of_subgraph_coloring hG'_le C' fun c' ↦ hc_max c' (mem_univ c')
  have hG'_edges_real : (G'.edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ) - (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'_le
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]; ring
  have hcut_lb : (1 - 1 / (ℓ : ℝ)) * (n : ℝ) ^ 2 - 4 * ε₁ * (n : ℝ) ^ 2 ≤ (cutCount G c : ℝ) := by
    have hcut_r : 2 * (G'.edgeFinset.card : ℝ) ≤ (cutCount G c : ℝ) := by exact_mod_cast hcut_ge_C'
    have hζ_le_ε₁ : ζ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (1 - 1 / (ℓ : ℝ)) * (n : ℝ) ≤ (n : ℝ) :=
      mul_le_of_le_one_left hn_pos.le (by linarith [show 0 ≤ 1 / (ℓ : ℝ) by positivity])
    have h3 : (n : ℝ) + ζ * (n : ℝ) ^ 2 ≤ 2 * ε₁ * (n : ℝ) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hζ_le_ε₁ (sq_nonneg (n : ℝ))]
    nlinarith
  let part (i : Fin ℓ) : Finset V := univ.filter (fun v ↦ c v = i)
  obtain ⟨hmiss_part, hpart_bounds⟩ := maxCut_missing_and_part_bounds G hℓ c
    (min_le_left _ _) (min_le_right _ _) hcut_lb
  have hpart_disj : Pairwise fun i j ↦ Disjoint (part i) (part j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hij ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
  have hmiss_sub (B : Fin ℓ → Finset V) (hB : ∀ i, B i ⊆ part i) :
      ((∑ i : Fin ℓ, ∑ j ∈ univ.filter (fun j ↦ i < j),
          ((B i ×ˢ B j).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card : ℝ) ≤ ε₀ * (n : ℝ) ^ 2) :=
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ (product_subset_product (hB i) (hB j))))).trans
      hmiss_part
  have hstepA (i : Fin ℓ) (u : V) (hcu : c u = i) :
      (((part i).filter (G.Adj u)).card : ℝ) < c₀ * (n : ℝ) := by
    by_contra hge; push Not at hge
    let B (j : Fin ℓ) : Finset V := (part j).filter (G.Adj u)
    have hB_sub : ∀ j, B j ⊆ part j := fun _ ↦ filter_subset _ _
    have hB_disj : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂) := fun j₁ j₂ hj ↦
      (hpart_disj hj).mono (hB_sub j₁) (hB_sub j₂)
    have hB_card (j : Fin ℓ) : c₀ * (n : ℝ) ≤ ((B j).card : ℝ) :=
      hge.trans (Nat.cast_le.mpr
        (hcu ▸ maxCut_degreeIn_le G c (fun c' ↦ hc_max c' (mem_univ c')) u j))
    obtain ⟨A, hA_sub, hA_card, hA_comp⟩ :=
      hdense G hN₂_le_n B hB_disj hB_card (hmiss_sub B hB_sub)
    exact hfree (isContained_of_colorable_deleteEdges_apex hdel_col A
      (fun j₁ j₂ hj ↦ (hB_disj hj).mono (hA_sub j₁) (hA_sub j₂))
      (fun j ↦ by rw [hA_card j]) hA_comp
      (fun j huA ↦ G.loopless.irrefl u (mem_filter.mp (hA_sub j huA)).2)
      (fun j w hwA ↦ (mem_filter.mp (hA_sub j hwA)).2))
  have hminDeg' : (1 - 1 / (ℓ : ℝ) - 1 / (12 * (ℓ : ℝ))) * ((n : ℝ) - 1) ≤ (G.minDegree : ℝ) := by
    have hζ_le : ζ ≤ 1 / (12 * (ℓ : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hle : (1 - 1 / (ℓ : ℝ) - 1 / (12 * (ℓ : ℝ))) * ((n : ℝ) - 1) ≤
        (1 - 1 / (ℓ : ℝ) - ζ) * ((n : ℝ) - 1) := by
      gcongr; exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
    exact hle.trans hminDeg
  exact ⟨Coloring.mk c fun {u v} huv heq ↦
    stepB_contradiction hℓ rfl huv₀ hdel_col hfree rfl (hdense G hN₂_le_n) c part
      (fun _ ↦ rfl) hpart_disj (fun k ↦ (hpart_bounds k).1) hmiss_sub h24ℓ_le_n hminDeg'
      hstepA huv heq⟩

end ErdosSimonovitsDegreeStability

/-! ### 4. Simonovits's Exact Turán Theorem (1968) -/

section SimonovitsExactTuran

/-- For any finite graph `F` with `F.chromaticNumber = ℓ + 1` (`1 ≤ ℓ`), every Turán graph
`turanGraph n ℓ` is `F`-free. -/
theorem free_turanGraph_of_chromaticNumber_eq {W : Type*} {F : SimpleGraph W} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ)) (n : ℕ) :
    F.Free (turanGraph n ℓ) := by
  have : NeZero ℓ := ⟨by omega⟩
  exact free_of_colorable (chromaticNumber_eq_iff_colorable_not_colorable.mp hχ).2
    (Colorable.turanGraph n ℓ)

private lemma card_edgeFinset_turanGraph_succ (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (turanGraph (m + 1) ℓ).edgeFinset.card =
      (turanGraph m ℓ).edgeFinset.card + (m - m / ℓ) := by
  let T := turanGraph (m + 1) ℓ; let x : Fin (m + 1) := Fin.last m
  have hiso : T.induce {x}ᶜ ≃g turanGraph m ℓ :=
    { toFun := fun v ↦ ⟨v.val.val, by
        have hlt := v.val.isLt; have : v.val.val ≠ m := fun h ↦ v.property (Fin.ext h); omega⟩
      invFun := fun v ↦ ⟨v.castSucc, fun h ↦ by have := congrArg Fin.val h; simp [x] at this; omega⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := by simp [T, turanGraph_adj] }
  have hsub_eq : (turanGraph m ℓ).edgeFinset.card = T.edgeFinset.card - T.degree x := by
    rw [← hiso.card_edgeFinset_eq, T.card_edgeFinset_induce_compl_singleton x,
      T.card_edgeFinset_deleteIncidenceSet x]
  have hdeg_eq : T.degree x = m - m / ℓ := by
    rw [← T.card_neighborFinset_eq_degree]
    have hcomp : (T.neighborFinset x).card +
        (univ.filter (fun v : Fin (m + 1) ↦ v.val % ℓ = m % ℓ)).card = m + 1 := by
      have h1 : T.neighborFinset x = univ.filter (fun v : Fin (m + 1) ↦ ¬ v.val % ℓ = m % ℓ) := by
        ext v; simp [T, turanGraph_adj, x, ne_comm]
      have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m + 1))))
        (p := fun v : Fin (m + 1) ↦ v.val % ℓ = m % ℓ)
      simp only [card_univ, Fintype.card_fin] at hadd; rw [h1]; omega
    have hnon : (univ.filter (fun v : Fin (m + 1) ↦ v.val % ℓ = m % ℓ)).card = m / ℓ + 1 := by
      have hx_mem : x ∈ univ.filter (fun v : Fin (m + 1) ↦ v.val % ℓ = m % ℓ) := by simp [x]
      rw [← insert_erase hx_mem, card_insert_of_notMem (notMem_erase _ _)]
      congr 1; rw [← Fintype.card_fin (m / ℓ), ← card_univ]
      refine card_bij (fun (v : Fin (m + 1)) hv ↦ ⟨v.val / ℓ, by
        have hv_ne : v.val ≠ m := fun h ↦ (mem_erase.mp hv).1 (Fin.ext h)
        have hv_mod := (mem_filter.mp (mem_erase.mp hv).2).2
        have hv_lt : v.val < m := by omega
        have := Nat.div_add_mod v.val ℓ; have := Nat.div_add_mod m ℓ; nlinarith⟩)
        (fun _ _ ↦ mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ hEq
        have h1 := (mem_filter.mp (mem_erase.mp hv₁).2).2
        have h2 := (mem_filter.mp (mem_erase.mp hv₂).2).2
        have hdiv : v₁.val / ℓ = v₂.val / ℓ := congrArg Fin.val hEq
        exact Fin.ext (calc v₁.val = ℓ * (v₁.val / ℓ) + v₁.val % ℓ := (Nat.div_add_mod _ _).symm
          _ = ℓ * (v₂.val / ℓ) + v₂.val % ℓ := by rw [hdiv, h1, h2]
          _ = v₂.val := Nat.div_add_mod _ _)
      · intro q _; let val := q.val * ℓ + m % ℓ; have hmod : m % ℓ < ℓ := Nat.mod_lt m (by omega)
        have hval_lt : val < m := by
          have := Nat.mul_le_mul_right ℓ q.isLt; have := Nat.div_add_mod m ℓ
          dsimp only [val]; nlinarith
        refine ⟨⟨val, by omega⟩, mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; simp [x] at this; omega,
          mem_filter.mpr ⟨mem_univ _, by simp [val]⟩⟩, Fin.ext (by
            dsimp only [val]
            rw [mul_comm q.val ℓ, Nat.mul_add_div (by omega : 0 < ℓ), Nat.div_eq_of_lt hmod,
              add_zero])⟩
    omega
  have hdeg_le : T.degree x ≤ T.edgeFinset.card := by
    rw [← T.card_incidenceFinset_eq_degree]; exact card_le_card (T.incidenceFinset_subset x)
  dsimp only [T] at hsub_eq hdeg_eq hdeg_le; omega

/-- **Simonovits's exact Turán theorem (1968).** For every finite edge-critical graph `F` with
`F.chromaticNumber = ℓ + 1` and `2 ≤ ℓ`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`:
1. Every `F`-free graph `G` on `Fin n` satisfies `#G.edgeFinset ≤ #(turanGraph n ℓ).edgeFinset`.
2. `turanGraph n ℓ` is `F`-free.
3. Every `F`-free graph `G` on `Fin n` with `#G.edgeFinset = #(turanGraph n ℓ).edgeFinset` is
   isomorphic to `turanGraph n ℓ`. -/
theorem exists_isIso_turanGraph_of_isEdgeCritical
    {W : Type*} [Finite W] (F : SimpleGraph W) (hcrit : F.IsEdgeCritical)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ)) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        F.Free G → G.edgeFinset.card ≤ (turanGraph n ℓ).edgeFinset.card) ∧
      F.Free (turanGraph n ℓ) ∧
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        F.Free G → G.edgeFinset.card = (turanGraph n ℓ).edgeFinset.card →
        Nonempty (G ≃g turanGraph n ℓ)) := by
  classical
  obtain ⟨ζ, hζ, N₁, hdeg⟩ := exists_colorable_of_isEdgeCritical_minDegree_ge.{0} F hcrit hℓ hχ
  let M : ℕ := max N₁ 2
  obtain ⟨K, hK⟩ := exists_nat_ge ((M.choose 2 : ℝ) * (1 + 1 / ζ) + 1)
  let N₀ : ℕ := max M (K + 2)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hM_le_n : M ≤ n := (le_max_left M (K + 2)).trans hn
  have h2_le_n : 2 ≤ n := (le_max_right N₁ 2).trans hM_le_n
  have h_claim (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : F.Free G)
      (hedges : (turanGraph n ℓ).edgeFinset.card ≤ G.edgeFinset.card) : G.Colorable ℓ := by
    have hiso_u : G.induce ((univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    let P : Finset (Finset (Fin n)) := univ.filter fun S ↦ M ≤ S.card ∧
      ζ * ((n.choose 2 : ℝ) - (S.card.choose 2 : ℝ)) ≤
        ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) -
          ((turanGraph S.card ℓ).edgeFinset.card : ℝ)
    have huniv_mem : univ ∈ P := by
      rw [mem_filter]
      refine ⟨mem_univ _, by rw [card_univ, Fintype.card_fin]; exact hM_le_n, ?_⟩
      rw [card_univ, Fintype.card_fin, sub_self, mul_zero, hiso_u.card_edgeFinset_eq]
      linarith [show ((turanGraph n ℓ).edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) by
        exact_mod_cast hedges]
    obtain ⟨S, hSP, hS_min⟩ := exists_min_image P Finset.card ⟨univ, huniv_mem⟩
    rcases mem_filter.mp hSP with ⟨-, hSM, hS_surp⟩
    have hcard_S : Fintype.card (S : Set (Fin n)) = S.card :=
      Fintype.card_of_subtype S fun _ ↦ Iff.rfl
    have hN₁_le_S : N₁ ≤ S.card := (le_max_left N₁ 2).trans hSM
    have hS_ne : Nonempty (S : Set (Fin n)) :=
      (Finset.card_pos.mp (by omega : 0 < S.card)).to_subtype
    have hS_minDeg : (1 - 1 / (ℓ : ℝ) - ζ) * ((S.card : ℝ) - 1) ≤
        ((G.induce (S : Set (Fin n))).minDegree : ℝ) := by
      by_contra hlt; push Not at hlt
      obtain ⟨x, hx⟩ := exists_minimal_degree_vertex (G.induce (S : Set (Fin n)))
      rw [hx] at hlt; let S' := S.erase x.val
      have hS'_card : S'.card = S.card - 1 := card_erase_of_mem x.property
      have hS_gt_M : M < S.card := by
        by_contra hle; have hS_eq_M : S.card = M := by omega
        have hG_le : ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (M.choose 2 : ℝ) := by
          have h1 := (G.induce (S : Set (Fin n))).card_edgeFinset_le_card_choose_two
          rw [hcard_S, hS_eq_M] at h1; exact_mod_cast h1
        have hT_nonneg : (0 : ℝ) ≤ ((turanGraph S.card ℓ).edgeFinset.card : ℝ) := Nat.cast_nonneg _
        rw [hS_eq_M] at hS_surp
        have h2 : (n.choose 2 : ℝ) ≤ (M.choose 2 : ℝ) * (1 + 1 / ζ) := by
          have hdiv := (le_div_iff₀' hζ).mpr (by linarith :
            ζ * ((n.choose 2 : ℝ) - (M.choose 2 : ℝ)) ≤ (M.choose 2 : ℝ))
          linarith [show (M.choose 2 : ℝ) / ζ = (M.choose 2 : ℝ) * (1 / ζ) by ring]
        have hn_choose : (K : ℝ) < (n.choose 2 : ℝ) := by
          have hchoose_K : K < (K + 2).choose 2 := by
            simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
            have := Nat.zero_le (K.choose 2); omega
          exact_mod_cast lt_of_lt_of_le hchoose_K
            (Nat.choose_le_choose 2 ((le_max_right M (K + 2)).trans hn))
        linarith
      have hS'_ge_M : M ≤ S'.card := by omega
      have hG'_edges : (G.induce (S' : Set (Fin n))).edgeFinset.card =
          (G.induce (S : Set (Fin n))).edgeFinset.card - (G.induce (S : Set (Fin n))).degree x := by
        let H := G.induce (S : Set (Fin n))
        let e : G.induce (S' : Set (Fin n)) ≃g H.induce ({x}ᶜ : Set (S : Set (Fin n))) :=
          { toFun := fun v ↦ ⟨⟨v.val, mem_of_mem_erase v.property⟩,
              fun h ↦ (mem_erase.mp v.property).1 (congrArg Subtype.val h)⟩
            invFun := fun v ↦ ⟨v.val.val, mem_erase.mpr ⟨fun h ↦ v.property
                (Subtype.ext h), v.val.property⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        rw [e.card_edgeFinset_eq, H.card_edgeFinset_induce_compl_singleton x,
          H.card_edgeFinset_deleteIncidenceSet x]
      have hdeg_le : (G.induce (S : Set (Fin n))).degree x ≤
          (G.induce (S : Set (Fin n))).edgeFinset.card := by
        rw [← card_incidenceFinset_eq_degree]
        exact card_le_card ((G.induce (S : Set (Fin n))).incidenceFinset_subset x)
      have hG'_real : ((G.induce (S' : Set (Fin n))).edgeFinset.card : ℝ) =
          ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) -
            ((G.induce (S : Set (Fin n))).degree x : ℝ) := by rw [hG'_edges, Nat.cast_sub hdeg_le]
      have hT_succ : (turanGraph S.card ℓ).edgeFinset.card =
          (turanGraph S'.card ℓ).edgeFinset.card + (S'.card - S'.card / ℓ) := by
        rw [show S.card = S'.card + 1 by omega]
        exact card_edgeFinset_turanGraph_succ S'.card ℓ (by omega)
      have hT_real : ((turanGraph S'.card ℓ).edgeFinset.card : ℝ) ≤
          ((turanGraph S.card ℓ).edgeFinset.card : ℝ) - (1 - 1 / (ℓ : ℝ)) * ((S.card : ℝ) - 1) := by
        have hdiv : ((S'.card / ℓ : ℕ) : ℝ) ≤ (S'.card : ℝ) / (ℓ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < ℓ) : (0 : ℝ) < ℓ)]
          exact_mod_cast Nat.div_mul_le_self S'.card ℓ
        have h1 : (((S'.card - S'.card / ℓ : ℕ) : ℝ)) =
            (S'.card : ℝ) - ((S'.card / ℓ : ℕ) : ℝ) := Nat.cast_sub (Nat.div_le_self _ _)
        have h2 : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
          rw [hS'_card, Nat.cast_sub (by omega), Nat.cast_one]
        have hT_nat : ((turanGraph S.card ℓ).edgeFinset.card : ℝ) =
            ((turanGraph S'.card ℓ).edgeFinset.card : ℝ) +
              (((S'.card - S'.card / ℓ : ℕ) : ℝ)) := by exact_mod_cast hT_succ
        rw [h2] at hdiv; rw [hT_nat, h1, h2]
        linarith [show (1 - 1 / (ℓ : ℝ)) * ((S.card : ℝ) - 1) =
          ((S.card : ℝ) - 1) - ((S.card : ℝ) - 1) / (ℓ : ℝ) by ring]
      have hchoose_diff : (S.card.choose 2 : ℝ) - (S'.card.choose 2 : ℝ) = (S.card : ℝ) - 1 := by
        have hnat : S.card.choose 2 = S'.card.choose 2 + S'.card := by
          rw [show S.card = S'.card + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
            add_comm]
        rw [show (S.card.choose 2 : ℝ) = (S'.card.choose 2 : ℝ) + (S'.card : ℝ) by
          exact_mod_cast hnat, hS'_card, Nat.cast_sub (by omega), Nat.cast_one]; ring
      have hζ_choose : ζ * ((n.choose 2 : ℝ) - (S'.card.choose 2 : ℝ)) =
          ζ * ((n.choose 2 : ℝ) - (S.card.choose 2 : ℝ)) + ζ * ((S.card : ℝ) - 1) := by
        rw [← hchoose_diff]; ring
      have := hS_min S' (mem_filter.mpr ⟨mem_univ _, hS'_ge_M, by linarith⟩); omega
    have hS_free : F.Free (G.induce (S : Set (Fin n))) := fun h ↦
      hfree (h.trans ⟨Copy.induce G (S : Set (Fin n))⟩)
    have hS_col : (G.induce (S : Set (Fin n))).Colorable ℓ :=
      hdeg (G.induce (S : Set (Fin n))) (hcard_S.symm ▸ hN₁_le_S) hS_free (hcard_S.symm ▸ hS_minDeg)
    have hS_turan := (hS_col.cliqueFree (Nat.lt_succ_self ℓ)).card_edgeFinset_le
    rw [hcard_S] at hS_turan
    have hS_turan_real : ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤
        ((turanGraph S.card ℓ).edgeFinset.card : ℝ) := by exact_mod_cast hS_turan
    have hchoose_le : (n.choose 2 : ℝ) ≤ (S.card.choose 2 : ℝ) := by nlinarith
    have hS_eq_n : S.card = n := by
      by_contra hne
      have hlt_n : S.card < n := lt_of_le_of_ne (by simpa using card_le_univ S) hne
      have hchoose_lt : S.card.choose 2 < n.choose 2 := by
        rcases lt_or_ge S.card 2 with h2 | h2
        · rw [Nat.choose_eq_zero_of_lt h2]; exact Nat.choose_pos h2_le_n
        · have hsucc : (S.card + 1).choose 2 = S.card.choose 2 + S.card := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          exact lt_of_lt_of_le (by omega : S.card.choose 2 < (S.card + 1).choose 2)
            (Nat.choose_le_choose 2 hlt_n)
      linarith [show (S.card.choose 2 : ℝ) < (n.choose 2 : ℝ) by exact_mod_cast hchoose_lt]
    exact (eq_univ_of_card S (by simpa using hS_eq_n) ▸ hS_col).of_hom hiso_u.symm.toHom
  refine ⟨fun G _ hfree ↦ ?_, free_turanGraph_of_chromaticNumber_eq (by omega) hχ n,
    fun G _ hfree heq ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hle := (h_claim G hfree hlt.le).cliqueFree (Nat.lt_succ_self ℓ) |>.card_edgeFinset_le
    rw [Fintype.card_fin] at hle; dsimp only [turanNumber] at hle; omega
  · have hcf := (h_claim G hfree heq.ge).cliqueFree (Nat.lt_succ_self ℓ)
    have hism : G.IsTuranMaximal ℓ := ⟨hcf, fun G' _ hG'_cf ↦ by
      have hle := hG'_cf.card_edgeFinset_le; rw [Fintype.card_fin] at hle
      dsimp only [turanNumber] at hle; exact hle.trans heq.symm.le⟩
    have hiso := hism.nonempty_iso_turanGraph; rwa [Fintype.card_fin] at hiso

end SimonovitsExactTuran

end SimpleGraph
