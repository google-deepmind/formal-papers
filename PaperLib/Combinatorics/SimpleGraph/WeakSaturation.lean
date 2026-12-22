module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases

/-!
# Graph Bootstrap Percolation, Weak Saturation, and Linear-Algebra Lower Bounds

This module develops $H$-graph bootstrap percolation, the weak saturation number
$\mathrm{wsat}(G, H)$, isomorphism invariance, and the Balogh--Bollob\'as--Morris--Riordan
linear-algebra lower bound on $\mathrm{wsat}(G, H)$.

## Main declarations

- `SimpleGraph.graphBootstrapStep`, `SimpleGraph.graphBootstrapStep_def`,
  `SimpleGraph.mem_graphBootstrapStep`, `SimpleGraph.mem_graphBootstrapStep_iff_exists_copy`,
  `SimpleGraph.subset_graphBootstrapStep`, `SimpleGraph.graphBootstrapStep_mono`.
- `SimpleGraph.graphBootstrapIter`, `SimpleGraph.graphBootstrapIter_zero`,
  `SimpleGraph.graphBootstrapIter_succ`, `SimpleGraph.graphBootstrapIter_mono`,
  `SimpleGraph.graphBootstrapIter_mono_step`, `SimpleGraph.subset_graphBootstrapIter`,
  `SimpleGraph.graphBootstrapIter_eq_univ_of_le`.
- `SimpleGraph.IsGraphPercolating`, `SimpleGraph.isGraphPercolating_def`,
  `SimpleGraph.isGraphPercolating_iff`, `SimpleGraph.isGraphPercolating_univ`,
  `SimpleGraph.IsGraphPercolating.mono`, `SimpleGraph.Iso.image_graphBootstrapStep`,
  `SimpleGraph.Iso.image_graphBootstrapIter`, `SimpleGraph.Iso.isGraphPercolating_iff`.
- `SimpleGraph.weakSaturationNumber`, `SimpleGraph.weakSaturationNumber_def`,
  `SimpleGraph.exists_isGraphPercolating_ncard_eq`,
  `SimpleGraph.weakSaturationNumber_le_ncard`, `SimpleGraph.le_weakSaturationNumber_iff`,
  `SimpleGraph.weakSaturationNumber_le_iff`, `SimpleGraph.weakSaturationNumber_le_card_edgeSet`,
  `SimpleGraph.Iso.weakSaturationNumber_eq`.
- `SimpleGraph.finrank_span_le_weakSaturationNumber`: Balogh--Bollob\'as--Morris--Riordan
  linear-algebra lower bound on $\mathrm{wsat}(G, H)$.
- `SimpleGraph.weakSaturationNumber_top_fin_three_eq_two`: concrete non-vacuity witness
  $\mathrm{wsat}(K_3, K_3) = 2$.

## References

* Meysam Miralaei, Ali Mohammadian, Behruz Tayfeh-Rezaie, *Bootstrap percolation on the Hamming
  graphs*, arXiv:2403.05927 (2024) (source licensed under CC0 1.0).
-/

public section

open Function

namespace SimpleGraph

section GraphBootstrap

variable {V V' W W' : Type*}

/-- One step of the $H$-bootstrap percolation process on `G`: an edge `e : G.edgeSet` becomes
active if `e ∈ E` or there exists a subgraph `S : G.Subgraph` isomorphic to `H` containing `e`
with all other edges of `S` already in `E`. -/
noncomputable def graphBootstrapStep (G : SimpleGraph V) (H : SimpleGraph W)
    (E : Set G.edgeSet) : Set G.edgeSet :=
  E ∪ {e : G.edgeSet | ∃ S : G.Subgraph, Nonempty (S.coe ≃g H) ∧ e.val ∈ S.edgeSet ∧
    ∀ e' : S.edgeSet, e'.val ≠ e.val → (⟨e'.val, S.edgeSet_subset e'.property⟩ : G.edgeSet) ∈ E}

/-- Definitional expansion of `SimpleGraph.graphBootstrapStep`. -/
theorem graphBootstrapStep_def (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet) :
    G.graphBootstrapStep H E =
      E ∪ {e : G.edgeSet | ∃ S : G.Subgraph, Nonempty (S.coe ≃g H) ∧ e.val ∈ S.edgeSet ∧
        ∀ e' : S.edgeSet, e'.val ≠ e.val →
          (⟨e'.val, S.edgeSet_subset e'.property⟩ : G.edgeSet) ∈ E} := by
  rfl

/-- Membership characterization of `SimpleGraph.graphBootstrapStep`. -/
@[simp, grind =]
theorem mem_graphBootstrapStep {G : SimpleGraph V} {H : SimpleGraph W}
    {E : Set G.edgeSet} {e : G.edgeSet} :
    e ∈ G.graphBootstrapStep H E ↔
      e ∈ E ∨ ∃ S : G.Subgraph, Nonempty (S.coe ≃g H) ∧ e.val ∈ S.edgeSet ∧
        ∀ e' : S.edgeSet, e'.val ≠ e.val →
          (⟨e'.val, S.edgeSet_subset e'.property⟩ : G.edgeSet) ∈ E := by
  exact Iff.rfl

private lemma mem_subgraph_edgeSet_iff_exists_adj {G : SimpleGraph V} {S : G.Subgraph}
    {e : Sym2 V} :
    e ∈ S.edgeSet ↔ ∃ u v, S.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.inductionOn with | _ a b =>
  constructor
  · intro h
    exact ⟨a, b, h, rfl⟩
  · rintro ⟨u, v, huv, heq⟩
    change S.Adj a b
    exact (S.adj_congr_of_sym2 heq).mpr huv

/-- Copy-based characterization of `SimpleGraph.graphBootstrapStep`. -/
theorem mem_graphBootstrapStep_iff_exists_copy {G : SimpleGraph V} {H : SimpleGraph W}
    {E : Set G.edgeSet} {e : G.edgeSet} :
    e ∈ G.graphBootstrapStep H E ↔
      e ∈ E ∨ ∃ (c : H.Copy G) (he : H.edgeSet),
        c.mapEdgeSet he = e ∧ ∀ he' : H.edgeSet, he' ≠ he → c.mapEdgeSet he' ∈ E := by
  rw [mem_graphBootstrapStep]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨S, ⟨iso⟩, heS, hother⟩
    let c : H.Copy G := S.coeCopy.comp iso.symm.toCopy
    obtain ⟨u, v, huv, heuv⟩ := mem_subgraph_edgeSet_iff_exists_adj.mp heS
    have huv' : S.coe.Adj ⟨u, S.edge_vert huv⟩ ⟨v, S.edge_vert huv.symm⟩ := huv
    have heH : H.Adj (iso ⟨u, S.edge_vert huv⟩) (iso ⟨v, S.edge_vert huv.symm⟩) :=
      iso.map_rel_iff.mpr huv'
    refine ⟨c, ⟨s(iso ⟨u, S.edge_vert huv⟩, iso ⟨v, S.edge_vert huv.symm⟩), heH⟩, ?_, ?_⟩
    · apply Subtype.ext
      simpa [c, Copy.mapEdgeSet, Hom.mapEdgeSet, Copy.toHom, Subgraph.coeCopy] using heuv.symm
    · intro he' hne
      obtain ⟨e'_raw, he'_mem⟩ := he'
      induction e'_raw using Sym2.inductionOn with | _ x y =>
      have hadjS : S.Adj (iso.symm x).val (iso.symm y).val := by
        simpa [c] using iso.symm.map_rel_iff.mpr he'_mem
      have he'S : s((iso.symm x).val, (iso.symm y).val) ∈ S.edgeSet := hadjS
      have hmap : c.mapEdgeSet ⟨s(x, y), he'_mem⟩ = ⟨s((iso.symm x).val, (iso.symm y).val),
          S.edgeSet_subset he'S⟩ := by
        apply Subtype.ext
        rfl
      have hne_val : s((iso.symm x).val, (iso.symm y).val) ≠ e.val := by
        intro heq
        apply hne
        apply c.mapEdgeSet.injective
        apply Subtype.ext
        calc (c.mapEdgeSet ⟨s(x, y), he'_mem⟩).val
            = s((iso.symm x).val, (iso.symm y).val) := congrArg Subtype.val hmap
          _ = e.val := heq
          _ = (c.mapEdgeSet ⟨s(iso ⟨u, S.edge_vert huv⟩, iso ⟨v, S.edge_vert huv.symm⟩),
              heH⟩).val := by
            simpa [c, Copy.mapEdgeSet, Hom.mapEdgeSet, Copy.toHom, Subgraph.coeCopy] using heuv
      rw [hmap]
      exact hother ⟨s((iso.symm x).val, (iso.symm y).val), he'S⟩ hne_val
  · rintro ⟨c, he, hmap, hother⟩
    refine ⟨c.toSubgraph, ⟨c.isoToSubgraph.symm⟩, ?_, ?_⟩
    · obtain ⟨e_raw, he_mem⟩ := he
      induction e_raw using Sym2.inductionOn with | _ x y =>
      have h1 : (c.mapEdgeSet ⟨s(x, y), he_mem⟩).val = s(c x, c y) := rfl
      rw [hmap] at h1
      rw [h1]
      exact ⟨x, y, he_mem, rfl, rfl⟩
    · intro ⟨e'_raw, he'_mem⟩ hne
      obtain ⟨x, y, hxy, he'_eq⟩ := mem_subgraph_edgeSet_iff_exists_adj.mp he'_mem
      rcases hxy with ⟨a, b, hab, rfl, rfl⟩
      have hmap' : c.mapEdgeSet ⟨s(a, b), hab⟩ =
          ⟨e'_raw, c.toSubgraph.edgeSet_subset he'_mem⟩ := by
        apply Subtype.ext
        exact he'_eq.symm
      have hne' : (⟨s(a, b), hab⟩ : H.edgeSet) ≠ he := by
        intro heq
        apply hne
        have := congrArg (fun z ↦ (c.mapEdgeSet z).val) heq
        rw [hmap', hmap] at this
        exact this
      rw [← hmap']
      exact hother ⟨s(a, b), hab⟩ hne'

/-- Every edge set is contained in its one-step $H$-bootstrap update. -/
theorem subset_graphBootstrapStep (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet) :
    E ⊆ G.graphBootstrapStep H E := by
  rw [graphBootstrapStep_def]
  exact Set.subset_union_left

/-- Monotonicity of `SimpleGraph.graphBootstrapStep` with respect to edge-set inclusion. -/
theorem graphBootstrapStep_mono {G : SimpleGraph V} {H : SimpleGraph W} {E₁ E₂ : Set G.edgeSet}
    (h : E₁ ⊆ E₂) : G.graphBootstrapStep H E₁ ⊆ G.graphBootstrapStep H E₂ := by
  intro e he
  rw [mem_graphBootstrapStep] at he ⊢
  rcases he with he | ⟨S, iso, heS, hother⟩
  · exact Or.inl (h he)
  · exact Or.inr ⟨S, iso, heS, fun e' hne ↦ h (hother e' hne)⟩

/-- Iterated $H$-bootstrap edge set after `t` steps starting from `E`. -/
noncomputable def graphBootstrapIter (G : SimpleGraph V) (H : SimpleGraph W)
    (E : Set G.edgeSet) : ℕ → Set G.edgeSet
  | 0 => E
  | t + 1 => G.graphBootstrapStep H (graphBootstrapIter G H E t)

/-- Zero-step evaluation of `SimpleGraph.graphBootstrapIter`. -/
@[simp, grind =]
theorem graphBootstrapIter_zero (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet) :
    G.graphBootstrapIter H E 0 = E := by
  rfl

/-- Successor-step evaluation of `SimpleGraph.graphBootstrapIter`. -/
@[simp, grind =]
theorem graphBootstrapIter_succ (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet)
    (t : ℕ) :
    G.graphBootstrapIter H E (t + 1) =
      G.graphBootstrapStep H (G.graphBootstrapIter H E t) := by
  rfl

/-- Monotonicity of `SimpleGraph.graphBootstrapIter` in the initial edge set. -/
theorem graphBootstrapIter_mono {G : SimpleGraph V} {H : SimpleGraph W} {E₁ E₂ : Set G.edgeSet}
    (h : E₁ ⊆ E₂) (t : ℕ) :
    G.graphBootstrapIter H E₁ t ⊆ G.graphBootstrapIter H E₂ t := by
  induction t with
  | zero => exact h
  | succ t ih => exact graphBootstrapStep_mono ih

/-- Monotonicity of `SimpleGraph.graphBootstrapIter` in the step index. -/
theorem graphBootstrapIter_mono_step (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    G.graphBootstrapIter H E t₁ ⊆ G.graphBootstrapIter H E t₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (subset_graphBootstrapStep _ _ _)

/-- The initial edge set is contained in `G.graphBootstrapIter H E t` for every `t`. -/
theorem subset_graphBootstrapIter (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet)
    (t : ℕ) : E ⊆ G.graphBootstrapIter H E t :=
  graphBootstrapIter_mono_step G H E (Nat.zero_le t)

/-- If `G.graphBootstrapIter H E t₀ = Set.univ`, equality persists for all `t ≥ t₀`. -/
theorem graphBootstrapIter_eq_univ_of_le {G : SimpleGraph V} {H : SimpleGraph W}
    {E : Set G.edgeSet} {t₀ t : ℕ} (ht : G.graphBootstrapIter H E t₀ = Set.univ)
    (hle : t₀ ≤ t) :
    G.graphBootstrapIter H E t = Set.univ :=
  Set.eq_univ_of_univ_subset (ht ▸ graphBootstrapIter_mono_step G H E hle)

/-- An edge set `E : Set G.edgeSet` is *$H$-graph percolating* on `G` if
`G.graphBootstrapIter H E t` reaches `Set.univ` at some step `t`. -/
def IsGraphPercolating (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet) : Prop :=
  ∃ t : ℕ, G.graphBootstrapIter H E t = Set.univ

/-- Definitional expansion of `SimpleGraph.IsGraphPercolating`. -/
theorem isGraphPercolating_def (G : SimpleGraph V) (H : SimpleGraph W) (E : Set G.edgeSet) :
    IsGraphPercolating G H E = ∃ t : ℕ, G.graphBootstrapIter H E t = Set.univ := by
  rfl

/-- Characterization of `SimpleGraph.IsGraphPercolating`. -/
@[simp, grind =]
theorem isGraphPercolating_iff {G : SimpleGraph V} {H : SimpleGraph W} {E : Set G.edgeSet} :
    IsGraphPercolating G H E ↔ ∃ t : ℕ, G.graphBootstrapIter H E t = Set.univ := by
  exact Iff.rfl

/-- `Set.univ` is always $H$-graph percolating. -/
theorem isGraphPercolating_univ (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsGraphPercolating H Set.univ := by
  rw [isGraphPercolating_iff]
  exact ⟨0, rfl⟩

/-- Any superset of an $H$-graph percolating edge set is $H$-graph percolating. -/
theorem IsGraphPercolating.mono {G : SimpleGraph V} {H : SimpleGraph W} {E₁ E₂ : Set G.edgeSet}
    (h₁ : G.IsGraphPercolating H E₁) (hsub : E₁ ⊆ E₂) : G.IsGraphPercolating H E₂ := by
  rw [isGraphPercolating_iff] at h₁ ⊢
  obtain ⟨t, ht⟩ := h₁
  exact ⟨t, Set.eq_univ_of_univ_subset (ht ▸ graphBootstrapIter_mono hsub t)⟩

private def isoEdgeEquiv {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G') :
    G.edgeSet ≃ G'.edgeSet where
  toFun := φ.toHom.mapEdgeSet
  invFun := φ.symm.toHom.mapEdgeSet
  left_inv e := by
    obtain ⟨e_raw, he_mem⟩ := e
    induction e_raw using Sym2.inductionOn with | _ x y =>
    apply Subtype.ext
    simp [Hom.mapEdgeSet]
  right_inv e := by
    obtain ⟨e_raw, he_mem⟩ := e
    induction e_raw using Sym2.inductionOn with | _ x y =>
    apply Subtype.ext
    simp [Hom.mapEdgeSet]

/-- Graph isomorphisms commute with one step of $H$-bootstrap percolation. -/
theorem Iso.image_graphBootstrapStep {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (φ : G ≃g G') (ψ : H ≃g H')
    (E : Set G.edgeSet) :
    φ.toHom.mapEdgeSet '' G.graphBootstrapStep H E =
      G'.graphBootstrapStep H' (φ.toHom.mapEdgeSet '' E) := by
  let eφ := isoEdgeEquiv φ
  let eψ := isoEdgeEquiv ψ
  ext e'
  obtain ⟨e, rfl⟩ := eφ.surjective e'
  change eφ e ∈ eφ '' G.graphBootstrapStep H E ↔
    eφ e ∈ G'.graphBootstrapStep H' (eφ '' E)
  rw [eφ.injective.mem_set_image, mem_graphBootstrapStep_iff_exists_copy,
    mem_graphBootstrapStep_iff_exists_copy, eφ.injective.mem_set_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c, he, hmap, hother⟩
    let c' : H'.Copy G' := (φ.toCopy.comp c).comp ψ.symm.toCopy
    refine ⟨c', eψ he, ?_, ?_⟩
    · apply Subtype.ext
      have hsub := congrArg (fun z ↦ φ.toHom.mapEdgeSet z) hmap
      obtain ⟨he_raw, he_mem⟩ := he
      induction he_raw using Sym2.inductionOn with | _ a b =>
      simpa [c', eφ, eψ, isoEdgeEquiv, Copy.mapEdgeSet, Hom.mapEdgeSet] using
        congrArg Subtype.val hsub
    · intro he' hne
      obtain ⟨he_orig, rfl⟩ := eψ.surjective he'
      have hne_orig : he_orig ≠ he := fun h ↦ hne (h ▸ rfl)
      refine ⟨c.mapEdgeSet he_orig, hother he_orig hne_orig, ?_⟩
      obtain ⟨heo_raw, heo_mem⟩ := he_orig
      induction heo_raw using Sym2.inductionOn with | _ a b =>
      apply Subtype.ext
      simp [c', eφ, eψ, isoEdgeEquiv, Copy.mapEdgeSet, Hom.mapEdgeSet]
  · rintro ⟨c', he', hmap', hother'⟩
    let c : H.Copy G := (φ.symm.toCopy.comp c').comp ψ.toCopy
    refine ⟨c, eψ.symm he', ?_, ?_⟩
    · apply Subtype.ext
      have hsub := congrArg (fun z ↦ (φ.symm.toHom.mapEdgeSet z).val) hmap'
      obtain ⟨he'_raw, he'_mem⟩ := he'
      induction he'_raw using Sym2.inductionOn with | _ a b =>
      have hval : (c.mapEdgeSet (eψ.symm ⟨s(a, b), he'_mem⟩)).val =
          (φ.symm.toHom.mapEdgeSet (c'.mapEdgeSet ⟨s(a, b), he'_mem⟩)).val := by
        simp [c, eψ, isoEdgeEquiv, Copy.mapEdgeSet, Hom.mapEdgeSet]
      rw [hval, hsub]
      obtain ⟨e_raw, he_mem⟩ := e
      induction e_raw using Sym2.inductionOn with | _ u v =>
      simp [eφ, isoEdgeEquiv, Hom.mapEdgeSet]
    · intro he hne
      have hne' : eψ he ≠ he' := fun h ↦ hne (eψ.symm_apply_apply he ▸ h ▸ rfl)
      obtain ⟨x, hx, hx_eq⟩ := hother' (eψ he) hne'
      have hx' : x = c.mapEdgeSet he := by
        apply eφ.injective
        rw [hx_eq]
        obtain ⟨he_raw, he_mem⟩ := he
        induction he_raw using Sym2.inductionOn with | _ a b =>
        apply Subtype.ext
        simp [c, eφ, eψ, isoEdgeEquiv, Copy.mapEdgeSet, Hom.mapEdgeSet]
      exact hx' ▸ hx

/-- Graph isomorphisms commute with iterated $H$-bootstrap percolation. -/
theorem Iso.image_graphBootstrapIter {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (φ : G ≃g G') (ψ : H ≃g H')
    (E : Set G.edgeSet) (t : ℕ) :
    φ.toHom.mapEdgeSet '' G.graphBootstrapIter H E t =
      G'.graphBootstrapIter H' (φ.toHom.mapEdgeSet '' E) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [graphBootstrapIter_succ, ← ih, Iso.image_graphBootstrapStep φ ψ]

/-- Graph isomorphisms preserve $H$-graph percolation. -/
theorem Iso.isGraphPercolating_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (φ : G ≃g G') (ψ : H ≃g H')
    (E : Set G.edgeSet) :
    G'.IsGraphPercolating H' (φ.toHom.mapEdgeSet '' E) ↔ G.IsGraphPercolating H E := by
  let eφ := isoEdgeEquiv φ
  simp only [SimpleGraph.isGraphPercolating_iff, ← Iso.image_graphBootstrapIter φ ψ]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, Set.eq_univ_iff_forall.mpr fun e ↦ ?_⟩
    have he : eφ e ∈ eφ '' G.graphBootstrapIter H E t := ht ▸ Set.mem_univ _
    rwa [eφ.injective.mem_set_image] at he
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change eφ '' G.graphBootstrapIter H E t = Set.univ
    rw [ht, Set.image_univ, eφ.surjective.range_eq]

/-- The weak saturation number $\mathrm{wsat}(G, H)$ of a simple graph `G` with respect to `H`,
defined as the minimum cardinality of a finite $H$-graph percolating edge set. -/
noncomputable def weakSaturationNumber (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | ∃ E : Set G.edgeSet, E.Finite ∧ G.IsGraphPercolating H E ∧ E.ncard = k}

/-- Definitional expansion of `SimpleGraph.weakSaturationNumber`. -/
theorem weakSaturationNumber_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.weakSaturationNumber H =
      sInf {k : ℕ | ∃ E : Set G.edgeSet, E.Finite ∧ G.IsGraphPercolating H E ∧ E.ncard = k} := by
  rfl

private lemma weakSaturationSet_nonempty [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    {k : ℕ | ∃ E : Set G.edgeSet, E.Finite ∧ G.IsGraphPercolating H E ∧ E.ncard = k}.Nonempty :=
  ⟨(Set.univ : Set G.edgeSet).ncard, Set.univ, Set.finite_univ, G.isGraphPercolating_univ H, rfl⟩

/-- Every finite graph admits an $H$-graph percolating edge set of cardinality
`G.weakSaturationNumber H`. -/
theorem exists_isGraphPercolating_ncard_eq [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ E : Set G.edgeSet, G.IsGraphPercolating H E ∧ E.ncard = G.weakSaturationNumber H := by
  rw [weakSaturationNumber_def]
  obtain ⟨E, _, hE, hcard⟩ := Nat.sInf_mem (weakSaturationSet_nonempty G H)
  exact ⟨E, hE, hcard⟩

/-- Any $H$-graph percolating edge set has cardinality at least `G.weakSaturationNumber H`. -/
theorem weakSaturationNumber_le_ncard [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {E : Set G.edgeSet} (h : G.IsGraphPercolating H E) :
    G.weakSaturationNumber H ≤ E.ncard := by
  rw [weakSaturationNumber_def]
  exact Nat.sInf_le ⟨E, Set.toFinite E, h, rfl⟩

/-- Lower bound characterization of `SimpleGraph.weakSaturationNumber`. -/
theorem le_weakSaturationNumber_iff [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    k ≤ G.weakSaturationNumber H ↔
      ∀ E : Set G.edgeSet, G.IsGraphPercolating H E → k ≤ E.ncard := by
  rw [weakSaturationNumber_def, le_csInf_iff' (weakSaturationSet_nonempty G H)]
  exact ⟨fun h E hE ↦ h _ ⟨E, Set.toFinite E, hE, rfl⟩,
    fun h _ ⟨E, _, hE, hEq⟩ ↦ hEq ▸ h E hE⟩

/-- Upper bound characterization of `SimpleGraph.weakSaturationNumber`. -/
theorem weakSaturationNumber_le_iff [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    G.weakSaturationNumber H ≤ k ↔
      ∃ E : Set G.edgeSet, G.IsGraphPercolating H E ∧ E.ncard ≤ k := by
  constructor
  · intro h
    obtain ⟨E, hE, hcard⟩ := G.exists_isGraphPercolating_ncard_eq H
    exact ⟨E, hE, hcard ▸ h⟩
  · rintro ⟨E, hE, hcard⟩
    exact (G.weakSaturationNumber_le_ncard hE).trans hcard

/-- The weak saturation number is at most the total number of edges of `G`. -/
theorem weakSaturationNumber_le_card_edgeSet [Finite V] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    G.weakSaturationNumber H ≤ Nat.card G.edgeSet := by
  simpa [Set.ncard_univ] using G.weakSaturationNumber_le_ncard (G.isGraphPercolating_univ H)

/-- Weak saturation numbers are invariant under graph isomorphisms in both arguments. -/
theorem Iso.weakSaturationNumber_eq [Finite V] [Finite V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (φ : G ≃g G') (ψ : H ≃g H') :
    G.weakSaturationNumber H = G'.weakSaturationNumber H' := by
  let eφ := isoEdgeEquiv φ
  apply le_antisymm
  · rw [le_weakSaturationNumber_iff]
    intro E' hE'
    have hpre : G.IsGraphPercolating H (eφ.symm '' E') :=
      (Iso.isGraphPercolating_iff φ.symm ψ.symm E').mpr hE'
    simpa [Set.ncard_image_of_injective _ eφ.symm.injective] using
      G.weakSaturationNumber_le_ncard hpre
  · rw [le_weakSaturationNumber_iff]
    intro E hE
    have him : G'.IsGraphPercolating H' (eφ '' E) :=
      (Iso.isGraphPercolating_iff φ ψ E).mpr hE
    simpa [Set.ncard_image_of_injective _ eφ.injective] using
      G'.weakSaturationNumber_le_ncard him

end GraphBootstrap

section BBMR

variable {V W K U : Type*}

/-- **Balogh--Bollob\'as--Morris--Riordan linear-algebra lower bound**: if vectors
`{w e | e ∈ E(G)}` in a `K`-vector space `U` admit, for every subgraph `S` of `G` isomorphic
to `H`, a linear dependence with all coefficients nonzero, then
`dim(span {w e | e ∈ E(G)}) ≤ wsat(G, H)`. -/
theorem finrank_span_le_weakSaturationNumber [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [Field K] [AddCommGroup U] [Module K U]
    (w : G.edgeSet → U)
    (hw : ∀ (S : G.Subgraph), Nonempty (S.coe ≃g H) →
      ∃ lam : S.edgeSet → K, (∀ e, lam e ≠ 0) ∧
        ∑ᶠ e : S.edgeSet, lam e • w ⟨e.val, S.edgeSet_subset e.property⟩ = 0) :
    Module.finrank K (Submodule.span K (Set.range w)) ≤ G.weakSaturationNumber H := by
  obtain ⟨E₀, hE₀_perc, hE₀_card⟩ := G.exists_isGraphPercolating_ncard_eq H
  have hspan_step : ∀ t : ℕ,
      Submodule.span K (w '' G.graphBootstrapIter H E₀ t) ≤ Submodule.span K (w '' E₀) := by
    intro t
    induction t with
    | zero => rw [graphBootstrapIter_zero]
    | succ t ih =>
      rw [graphBootstrapIter_succ, Submodule.span_le]
      rintro u ⟨e, he, rfl⟩
      rw [mem_graphBootstrapStep] at he
      rcases he with he | ⟨S, hS_iso, heS, hother⟩
      · exact ih (Submodule.subset_span ⟨e, he, rfl⟩)
      · obtain ⟨lam, hlam_ne, hlam_sum⟩ := hw S hS_iso
        let _ : Fintype S.edgeSet := Fintype.ofFinite S.edgeSet
        classical
        have hsum_fin : ∑ e' : S.edgeSet, lam e' • w ⟨e'.val, S.edgeSet_subset e'.property⟩ =
          0 := by
          simpa [finsum_eq_sum_of_fintype] using hlam_sum
        let eS : S.edgeSet := ⟨e.val, heS⟩
        have hadd := Finset.add_sum_erase Finset.univ
          (fun e' : S.edgeSet ↦ lam e' • w ⟨e'.val,
            S.edgeSet_subset e'.property⟩) (Finset.mem_univ eS)
        rw [hsum_fin] at hadd
        have hlam_e : lam eS • w e =
            -(∑ e' ∈ Finset.univ.erase eS, lam e' • w ⟨e'.val, S.edgeSet_subset e'.property⟩) :=
          eq_neg_of_add_eq_zero_left hadd
        have hmem_sum :
            -(∑ e' ∈ Finset.univ.erase eS, lam e' • w ⟨e'.val, S.edgeSet_subset e'.property⟩) ∈
              Submodule.span K (w '' E₀) := by
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun e' he' ↦ ?_)
          have hne_val : e'.val ≠ e.val := fun heq ↦
            (Finset.mem_erase.mp he').1 (Subtype.ext heq)
          exact Submodule.smul_mem _ (lam e')
            (ih (Submodule.subset_span ⟨⟨e'.val, S.edgeSet_subset e'.property⟩, hother e' hne_val,
              rfl⟩))
        have hmem_smul : lam eS • w e ∈ Submodule.span K (w '' E₀) := hlam_e ▸ hmem_sum
        have hinv : (lam eS)⁻¹ • (lam eS • w e) = w e := by
          rw [smul_smul, inv_mul_cancel₀ (hlam_ne eS), one_smul]
        exact hinv ▸ Submodule.smul_mem _ (lam eS)⁻¹ hmem_smul
  obtain ⟨T, hT⟩ := (isGraphPercolating_iff.mp hE₀_perc)
  have hrange_le : Submodule.span K (Set.range w) ≤ Submodule.span K (w '' E₀) := by
    have h1 := hspan_step T
    rwa [hT, Set.image_univ] at h1
  let _ : Module.Finite K (Submodule.span K (w '' E₀)) :=
    Module.Finite.span_of_finite K (Set.toFinite _)
  calc Module.finrank K (Submodule.span K (Set.range w))
      ≤ Module.finrank K (Submodule.span K (w '' E₀)) := Submodule.finrank_mono hrange_le
    _ ≤ (w '' E₀).ncard := finrank_span_le_ncard (w '' E₀) (Set.toFinite _)
    _ ≤ E₀.ncard := Set.ncard_image_le
    _ = G.weakSaturationNumber H := hE₀_card

end BBMR

section Witness

/-- Concrete non-vacuity witness: $\mathrm{wsat}(K_3, K_3) = 2$, proved using a $2$-edge
spanning path and `finrank_span_le_weakSaturationNumber` over `ℚ`. -/
theorem weakSaturationNumber_top_fin_three_eq_two :
    (⊤ : SimpleGraph (Fin 3)).weakSaturationNumber (⊤ : SimpleGraph (Fin 3)) = 2 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let e01 : G.edgeSet := ⟨s(0, 1), by decide⟩
  let e02 : G.edgeSet := ⟨s(0, 2), by decide⟩
  let e12 : G.edgeSet := ⟨s(1, 2), by decide⟩
  have hne01_02 : e01 ≠ e02 := by decide
  have hle : G.weakSaturationNumber G ≤ 2 := by
    let E₀ : Set G.edgeSet := {e01, e02}
    have hperc : G.IsGraphPercolating G E₀ := by
      refine (isGraphPercolating_iff).mpr ⟨1, Set.eq_univ_iff_forall.mpr fun e ↦ ?_⟩
      rw [graphBootstrapIter_succ, graphBootstrapIter_zero, mem_graphBootstrapStep_iff_exists_copy]
      by_cases he : e ∈ E₀
      · exact Or.inl he
      · right
        have he_eq : e = e12 := by
          obtain ⟨er, hr⟩ := e
          induction er using Sym2.inductionOn with | _ a b =>
          have hab : a ≠ b := hr
          fin_cases a <;> fin_cases b <;> simp_all [G, E₀, e01, e02, e12, Sym2.eq_swap]
        have hmap_id : ∀ x : G.edgeSet, (Iso.refl (G := G)).toCopy.mapEdgeSet x = x := by
          rintro ⟨xr, hxr⟩
          induction xr using Sym2.inductionOn with | _ a b =>
          apply Subtype.ext
          simp [Copy.mapEdgeSet, Hom.mapEdgeSet]
        refine ⟨Iso.refl.toCopy, e12, by rw [hmap_id, he_eq], fun he'' hne'' ↦ ?_⟩
        obtain ⟨er', hr'⟩ := he''
        induction er' using Sym2.inductionOn with | _ a b =>
        have hab' : a ≠ b := hr'
        have hne_val : s(a, b) ≠ s(1, 2) := fun h ↦ hne'' (Subtype.ext h)
        have hmem : (⟨s(a, b), hr'⟩ : G.edgeSet) ∈ E₀ := by
          fin_cases a <;> fin_cases b <;> simp_all [G, E₀, e01, e02, e12, Sym2.eq_swap]
        rwa [hmap_id]
    calc G.weakSaturationNumber G ≤ E₀.ncard := G.weakSaturationNumber_le_ncard hperc
      _ = 2 := Set.ncard_pair hne01_02
  have hge : 2 ≤ G.weakSaturationNumber G := by
    let w : G.edgeSet → (Fin 2 → ℚ) := fun e ↦
      if e = e01 then ![1, 0] else if e = e02 then ![0, 1] else ![-1, -1]
    have hw : ∀ (S : G.Subgraph), Nonempty (S.coe ≃g G) →
        ∃ lam : S.edgeSet → ℚ, (∀ e, lam e ≠ 0) ∧
          ∑ᶠ e : S.edgeSet, lam e • w ⟨e.val, S.edgeSet_subset e.property⟩ = 0 := by
      rintro S ⟨iso⟩
      have heq_univ : S.edgeSet = G.edgeSet := by
        refine Set.Subset.antisymm S.edgeSet_subset ?_
        classical
        have hcardS : Fintype.card S.verts = 3 := by
          have := Fintype.card_congr iso.toEquiv
          simpa using this
        have hverts : S.verts = Set.univ := by
          have hfin : S.verts.Finite := Set.toFinite _
          let _ := hfin.fintype
          have hsub : hfin.toFinset = Finset.univ := by
            apply Finset.eq_univ_of_card
            simpa using hcardS
          rw [← hfin.coe_toFinset, hsub, Finset.coe_univ]
        intro e he
        induction e using Sym2.inductionOn with | _ a b =>
        change G.Adj a b at he
        have ha : a ∈ S.verts := hverts ▸ Set.mem_univ a
        have hb : b ∈ S.verts := hverts ▸ Set.mem_univ b
        have hadj_coe : S.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
          iso.map_rel_iff.mp (by
            change iso ⟨a, ha⟩ ≠ iso ⟨b, hb⟩
            exact fun heq ↦ he.ne (congrArg Subtype.val (iso.injective heq)))
        exact hadj_coe
      let _ : Fintype S.edgeSet := Fintype.ofFinite S.edgeSet
      refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, ?_⟩
      rw [finsum_eq_sum_of_fintype]
      have h01S : e01.val ∈ S.edgeSet := by rw [heq_univ]; exact e01.property
      have h02S : e02.val ∈ S.edgeSet := by rw [heq_univ]; exact e02.property
      have h12S : e12.val ∈ S.edgeSet := by rw [heq_univ]; exact e12.property
      let s01 : S.edgeSet := ⟨e01.val, h01S⟩
      let s02 : S.edgeSet := ⟨e02.val, h02S⟩
      let s12 : S.edgeSet := ⟨e12.val, h12S⟩
      have huniv : (Finset.univ : Finset S.edgeSet) = {s01, s02, s12} := by
        ext ⟨er, hr⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Subtype.ext_iff, s01, s02, s12, e01, e02, e12]
        induction er using Sym2.inductionOn with | _ a b =>
        have hadj : G.Adj a b := S.edgeSet_subset hr
        have hab : a ≠ b := hadj
        fin_cases a <;> fin_cases b <;> simp_all [G, Sym2.eq_swap]
      have h12 : s01 ≠ s02 := fun h ↦ by
        have hv : (s01 : Sym2 (Fin 3)) = (s02 : Sym2 (Fin 3)) := congrArg Subtype.val h
        change s(0, 1) = s(0, 2) at hv
        exact absurd hv (by decide)
      have h13 : s01 ≠ s12 := fun h ↦ by
        have hv : (s01 : Sym2 (Fin 3)) = (s12 : Sym2 (Fin 3)) := congrArg Subtype.val h
        change s(0, 1) = s(1, 2) at hv
        exact absurd hv (by decide)
      have h23 : s02 ≠ s12 := fun h ↦ by
        have hv : (s02 : Sym2 (Fin 3)) = (s12 : Sym2 (Fin 3)) := congrArg Subtype.val h
        change s(0, 2) = s(1, 2) at hv
        exact absurd hv (by decide)
      rw [huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      have hs01 : (⟨s01.val, S.edgeSet_subset s01.property⟩ : G.edgeSet) = e01 := Subtype.ext rfl
      have hs02 : (⟨s02.val, S.edgeSet_subset s02.property⟩ : G.edgeSet) = e02 := Subtype.ext rfl
      have hs12 : (⟨s12.val, S.edgeSet_subset s12.property⟩ : G.edgeSet) = e12 := Subtype.ext rfl
      rw [hs01, hs02, hs12]
      ext k
      have hw01 : w e01 = ![1, 0] := by simp [w]
      have hw02 : w e02 = ![0, 1] := by simp [w, hne01_02.symm]
      have hw12 : w e12 = ![-1, -1] := by
        have h1 : e12 ≠ e01 := by decide
        have h2 : e12 ≠ e02 := by decide
        simp [w, h1, h2]
      simp only [Pi.zero_apply, Pi.add_apply, one_smul]
      rw [hw01, hw02, hw12]
      fin_cases k <;> simp
    have hbbmr := finrank_span_le_weakSaturationNumber w hw
    have hdim : Module.finrank ℚ (Submodule.span ℚ (Set.range w)) = 2 := by
      apply le_antisymm
      · exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ)
      · have htop : Submodule.span ℚ (Set.range w) = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hv1 : w e01 ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨_, rfl⟩
          have hv2 : w e02 ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨_, rfl⟩
          have hw01 : w e01 = ![1, 0] := by simp [w]
          have hw02 : w e02 = ![0, 1] := by simp [w, hne01_02.symm]
          have hx : x = x 0 • w e01 + x 1 • w e02 := by
            ext k; rw [hw01, hw02]; fin_cases k <;> simp
          rw [hx]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)
        rw [htop, finrank_top, Module.finrank_fin_fun]
    exact hdim ▸ hbbmr
  exact le_antisymm hle hge

end Witness

end SimpleGraph
