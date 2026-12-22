module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Graph and Bipartite Gallai–Ramsey Theory

This module develops rainbow and monochromatic graph copies under edge labelings, the host-graph
Gallai–Ramsey arrow predicate `SimpleGraph.IsGallaiRamsey`, multicolor Gallai–Ramsey numbers
`SimpleGraph.gallaiRamseyNumber` on complete graphs, explicit finite-subset constructors and
two-orientation characterizations for rainbow and monochromatic complete bipartite subgraphs inside
`completeBipartiteGraph U V`, the Eroh–Oellermann star Gallai–Ramsey theorem for arbitrary color
palettes, its exact finite-palette threshold, and sharpness constructions for stars and balanced
complete bipartite graphs.

## Main declarations

- `SimpleGraph.EdgeLabeling.IsRainbow`, `SimpleGraph.Copy.IsRainbow`,
  `SimpleGraph.EdgeLabeling.HasRainbowCopy`: rainbow edge labelings, rainbow graph copies, and
  existence of rainbow copies, with pair-level edge characterizations, functoriality, and finite and
  cardinal edge-count obstructions (`SimpleGraph.EdgeLabeling.HasRainbowCopy.card_edgeFinset_le`).
- `SimpleGraph.Copy.IsMonochromatic`,
  `SimpleGraph.exists_copy_isMonochromatic_iff_isContained_labelGraph`,
  `SimpleGraph.EdgeLabeling.HasMonoCopy`: monochromatic graph copies and their equivalence with
  containment in `SimpleGraph.EdgeLabeling.labelGraph`.
- `SimpleGraph.Copy.completeBipartiteGraph_part_dichotomy`,
  `SimpleGraph.EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_of_finset`,
  `SimpleGraph.EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_iff`,
  `SimpleGraph.EdgeLabeling.isContained_labelGraph_completeBipartiteGraph_fin_iff`,
  `SimpleGraph.EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff`: orientation dichotomy and
  explicit `Finset` constructors and two-branch characterizations for rainbow and monochromatic
  complete bipartite copies inside `completeBipartiteGraph U V`.
- `SimpleGraph.IsGallaiRamsey`, `SimpleGraph.gallaiRamseyNumber`,
  `SimpleGraph.exists_top_isGallaiRamsey`, `SimpleGraph.isGallaiRamsey_gallaiRamseyNumber`,
  `SimpleGraph.gallaiRamseyNumber_le_iff`,
  `SimpleGraph.gallaiRamseyNumber_le_max_one_edgeRamseyNumber`,
  `SimpleGraph.gallaiRamseyNumber_le_edgeRamseyNumber`: Gallai–Ramsey arrow predicate, multicolor
  Gallai–Ramsey numbers, finiteness, attainment, threshold equivalence, and classical Ramsey upper
  bounds.
- `SimpleGraph.completeBipartiteGraphFinOneIsoStarGraph`,
  `SimpleGraph.isGallaiRamsey_completeBipartiteGraph_fin_one`,
  `SimpleGraph.isGallaiRamsey_starGraph`,
  `SimpleGraph.isGallaiRamsey_completeBipartiteGraph_fin_one_fin_iff`,
  `SimpleGraph.not_isGallaiRamsey_completeBipartiteGraph_fin_one`,
  `SimpleGraph.not_isGallaiRamsey_completeBipartiteGraph_mul`: the Eroh–Oellermann star
  Gallai–Ramsey theorem, its `starGraph` transport, exact `Fin r` threshold, and star and balanced
  bipartite sharpness lower-bound constructions.

## References

* Isabel McGuigan, Katherine Pan, *Bipartite and Euclidean Gallai-Ramsey Theory*,
  arXiv:2410.07634 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Rainbow and Monochromatic Graph Copies -/

section RainbowAndMonoCopies

namespace EdgeLabeling

/-- An edge labeling `C : G.EdgeLabeling κ` is rainbow if it is injective on `G.edgeSet`, i.e.,
every pair of distinct edges of `G` receives distinct colors. -/
def IsRainbow {V κ : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling κ) : Prop :=
  Function.Injective C

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.IsRainbow`. -/
lemma isRainbow_def {V κ : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling κ) :
    C.IsRainbow = Function.Injective C := rfl

@[simp, grind =]
theorem isRainbow_iff {V κ : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling κ} :
    C.IsRainbow ↔ Function.Injective C := Iff.rfl

/-- Pairwise distinctness characterization of `SimpleGraph.EdgeLabeling.IsRainbow`. -/
theorem isRainbow_iff_forall_ne {V κ : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling κ} :
    C.IsRainbow ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → C e₁ ≠ C e₂ :=
  ⟨fun h _ _ hne heq ↦ hne (h heq), fun h _ _ heq ↦ by_contra fun hne ↦ h hne heq⟩

/-- Postcomposing an edge labeling with an injective palette map preserves rainbow-ness. -/
theorem isRainbow_compRight_iff {V κ κ' : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling κ}
    {f : κ → κ'} (hf : Function.Injective f) :
    (C.compRight f).IsRainbow ↔ C.IsRainbow :=
  hf.of_comp_iff C

/-- Pulling an edge labeling back along a composite copy agrees with sequential pullback. -/
theorem pullback_comp_copy {W V V' κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (C : G'.EdgeLabeling κ) (g : Copy G G') (f : Copy H G) :
    C.pullback (g.comp f).toHom = (C.pullback g.toHom).pullback f.toHom := by
  ext x y hxy; rfl

/-- Pulling back along `e.toHom` and then `e.symm.toHom` for `e : G ≃g G'` recovers `C`. -/
theorem pullback_symm_pullback_iso {V V' κ : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (C : G'.EdgeLabeling κ) (e : G ≃g G') :
    (C.pullback e.toHom).pullback e.symm.toHom = C := by
  ext x y hxy
  change C ⟨s(e (e.symm x), e (e.symm y)), _⟩ = C ⟨s(x, y), hxy⟩
  congr 1; ext1; simp

end EdgeLabeling

namespace Copy

/-- A copy `f : Copy H G` is rainbow under an edge labeling `C : G.EdgeLabeling κ` if the pulled
back labeling `C.pullback f.toHom` on `H` is rainbow. -/
def IsRainbow {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) (C : G.EdgeLabeling κ) : Prop :=
  (C.pullback f.toHom).IsRainbow

/-- Definitional unfolding of `SimpleGraph.Copy.IsRainbow`. -/
lemma isRainbow_def {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) (C : G.EdgeLabeling κ) :
    f.IsRainbow C = (C.pullback f.toHom).IsRainbow := rfl

@[simp, grind =]
theorem isRainbow_iff {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : Copy H G} {C : G.EdgeLabeling κ} :
    f.IsRainbow C ↔ (C.pullback f.toHom).IsRainbow := Iff.rfl

/-- Pair-level edge characterization of `SimpleGraph.Copy.IsRainbow`: distinct edges of `H.edgeSet`
receive distinct colors in `G` under `f`. -/
theorem isRainbow_iff_forall_ne {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : Copy H G} {C : G.EdgeLabeling κ} :
    f.IsRainbow C ↔
      ∀ ⦃e₁ e₂ : Sym2 W⦄ (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet),
        e₁ ≠ e₂ →
          C ⟨e₁.map f, f.toHom.map_mem_edgeSet he₁⟩ ≠
            C ⟨e₂.map f, f.toHom.map_mem_edgeSet he₂⟩ := by
  rw [isRainbow_iff, EdgeLabeling.isRainbow_iff_forall_ne]
  exact ⟨fun h e₁ e₂ he₁ he₂ hne ↦
      @h ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ (fun hEq ↦ hne (congrArg Subtype.val hEq)),
    fun h ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne ↦ h he₁ he₂ (Subtype.coe_ne_coe.mpr hne)⟩

/-- Subtype-edge characterization of `SimpleGraph.Copy.IsRainbow` via `Copy.mapEdgeSet`. -/
theorem isRainbow_iff_forall_ne_mapEdgeSet {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : Copy H G} {C : G.EdgeLabeling κ} :
    f.IsRainbow C ↔ ∀ ⦃e₁ e₂ : H.edgeSet⦄, e₁ ≠ e₂ → C (f.mapEdgeSet e₁) ≠ C (f.mapEdgeSet e₂) :=
  EdgeLabeling.isRainbow_iff_forall_ne

/-- A composite copy `g.comp f` is rainbow under `C` if and only if `f` is rainbow under
`C.pullback g.toHom`. -/
theorem isRainbow_comp_iff {W V V' κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {g : Copy G G'} {f : Copy H G} {C : G'.EdgeLabeling κ} :
    (g.comp f).IsRainbow C ↔ f.IsRainbow (C.pullback g.toHom) := by
  rw [isRainbow_def, isRainbow_def, EdgeLabeling.pullback_comp_copy]

/-- Postcomposing an edge labeling with an injective palette map preserves rainbow copies. -/
theorem isRainbow_compRight_iff {W V κ κ' : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : Copy H G} {C : G.EdgeLabeling κ} {h : κ → κ'} (hh : Function.Injective h) :
    f.IsRainbow (C.compRight h) ↔ f.IsRainbow C := by
  have heq : (C.compRight h).pullback f.toHom = (C.pullback f.toHom).compRight h := rfl
  rw [isRainbow_def, isRainbow_def, heq, EdgeLabeling.isRainbow_compRight_iff hh]

/-- A copy `f : Copy H G` is monochromatic of color `c : κ` under `C : G.EdgeLabeling κ` if every
edge of `H` maps to an edge of `G` colored `c`. -/
def IsMonochromatic {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) (C : G.EdgeLabeling κ) (c : κ) : Prop :=
  ∀ ⦃u v : W⦄ (h : H.Adj u v), C.get (f u) (f v) (f.toHom.map_adj h) = c

/-- Definitional unfolding of `SimpleGraph.Copy.IsMonochromatic`. -/
lemma isMonochromatic_def {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) (C : G.EdgeLabeling κ) (c : κ) :
    f.IsMonochromatic C c =
      ∀ ⦃u v : W⦄ (h : H.Adj u v), C.get (f u) (f v) (f.toHom.map_adj h) = c := rfl

@[simp, grind =]
theorem isMonochromatic_iff {W V κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : Copy H G} {C : G.EdgeLabeling κ} {c : κ} :
    f.IsMonochromatic C c ↔
      ∀ ⦃u v : W⦄ (h : H.Adj u v), C.get (f u) (f v) (f.toHom.map_adj h) = c := Iff.rfl

/-- A composite copy `g.comp f` is monochromatic of color `c` under `C` if and only if `f` is
monochromatic of color `c` under `C.pullback g.toHom`. -/
theorem isMonochromatic_comp_iff {W V V' κ : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {g : Copy G G'} {f : Copy H G} {C : G'.EdgeLabeling κ} {c : κ} :
    (g.comp f).IsMonochromatic C c ↔ f.IsMonochromatic (C.pullback g.toHom) c := Iff.rfl

/-- Postcomposing an edge labeling with any map `h : κ → κ'` maps monochromatic copies of color `c`
to monochromatic copies of color `h c`. -/
theorem IsMonochromatic.compRight {W V κ κ' : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : Copy H G} {C : G.EdgeLabeling κ} {c : κ} (hf : f.IsMonochromatic C c) (h : κ → κ') :
    f.IsMonochromatic (C.compRight h) (h c) :=
  fun _ _ hadj ↦ congrArg h (hf hadj)

/-- Postcomposing an edge labeling with an injective map `h : κ → κ'` preserves monochromaticity at
color `h c`. -/
theorem isMonochromatic_compRight_iff {W V κ κ' : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : Copy H G} {C : G.EdgeLabeling κ} {c : κ} {h : κ → κ'} (hh : Function.Injective h) :
    f.IsMonochromatic (C.compRight h) (h c) ↔ f.IsMonochromatic C c :=
  ⟨fun hf _ _ hadj ↦ hh (hf hadj), fun hf ↦ hf.compRight h⟩

end Copy

/-- Existence of a `c`-monochromatic copy of `H` in `G` under `C : G.EdgeLabeling κ` is equivalent
to containment `H ⊑ C.labelGraph c`. -/
theorem exists_copy_isMonochromatic_iff_isContained_labelGraph {W V κ : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} {C : G.EdgeLabeling κ} {c : κ} :
    (∃ f : Copy H G, f.IsMonochromatic C c) ↔ H ⊑ C.labelGraph c := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨⟨⟨f, fun hadj ↦
      (EdgeLabeling.labelGraph_adj _ _).mpr ⟨f.toHom.map_adj hadj, hf hadj⟩⟩, f.injective⟩⟩, ?_⟩
  rintro ⟨g⟩
  refine ⟨(Copy.ofLE _ _ C.labelGraph_le).comp g, fun u v hadj ↦ ?_⟩
  exact ((EdgeLabeling.labelGraph_adj (g u) (g v)).mp (g.toHom.map_adj hadj)).2

namespace EdgeLabeling

/-- An edge labeling `C : G.EdgeLabeling κ` contains a rainbow copy of `H` if there exists a copy
`f : Copy H G` that is rainbow under `C`. -/
def HasRainbowCopy {V W κ : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling κ)
    (H : SimpleGraph W) : Prop :=
  ∃ f : Copy H G, f.IsRainbow C

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.HasRainbowCopy`. -/
lemma hasRainbowCopy_def {V W κ : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling κ)
    (H : SimpleGraph W) :
    C.HasRainbowCopy H = ∃ f : Copy H G, f.IsRainbow C := rfl

@[simp, grind =]
theorem hasRainbowCopy_iff {V W κ : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling κ}
    {H : SimpleGraph W} :
    C.HasRainbowCopy H ↔ ∃ f : Copy H G, f.IsRainbow C := Iff.rfl

/-- Upward host transfer for `HasRainbowCopy`: a rainbow copy of `H` in `C.pullback g.toHom` along
`g : Copy G G'` pushes forward to a rainbow copy of `H` in `C`. -/
theorem HasRainbowCopy.of_pullback {V V' W κ : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {C : G'.EdgeLabeling κ} (g : Copy G G')
    (h : (C.pullback g.toHom).HasRainbowCopy H) : C.HasRainbowCopy H := by
  obtain ⟨f, hf⟩ := h
  exact ⟨g.comp f, Copy.isRainbow_comp_iff.mpr hf⟩

/-- Downward target monotonicity for `HasRainbowCopy` under `H' ⊑ H`. -/
theorem HasRainbowCopy.mono_target {V W W' κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph W'} {C : G.EdgeLabeling κ} (h : C.HasRainbowCopy H) (hsub : H' ⊑ H) :
    C.HasRainbowCopy H' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g⟩ := hsub
  exact ⟨f.comp g, Copy.isRainbow_comp_iff.mpr (hf.comp g.mapEdgeSet.injective)⟩

/-- Host isomorphism invariance of `HasRainbowCopy` under pullback along `e : G ≃g G'`. -/
theorem hasRainbowCopy_pullback_iso_iff {V V' W κ : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} (C : G'.EdgeLabeling κ) (e : G ≃g G') :
    (C.pullback e.toHom).HasRainbowCopy H ↔ C.HasRainbowCopy H := by
  refine ⟨fun h ↦ h.of_pullback e.toCopy, fun h ↦ ?_⟩
  rw [← pullback_symm_pullback_iso C e] at h
  exact h.of_pullback e.symm.toCopy

/-- Target isomorphism invariance of `HasRainbowCopy` along `e : H ≃g H'`. -/
theorem hasRainbowCopy_iff_of_target_iso {V W W' κ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {H' : SimpleGraph W'} {C : G.EdgeLabeling κ} (e : H ≃g H') :
    C.HasRainbowCopy H ↔ C.HasRainbowCopy H' :=
  ⟨fun h ↦ h.mono_target e.isContained', fun h ↦ h.mono_target e.isContained⟩

/-- Invariance of `HasRainbowCopy` under injective palette maps `f : κ → κ'`. -/
theorem hasRainbowCopy_compRight_iff {V W κ κ' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : G.EdgeLabeling κ} {f : κ → κ'} (hf : Function.Injective f) :
    (C.compRight f).HasRainbowCopy H ↔ C.HasRainbowCopy H :=
  exists_congr fun g ↦ g.isRainbow_compRight_iff hf

/-- Invariance of `HasRainbowCopy` under palette equivalences `e : κ ≃ κ'`. -/
theorem hasRainbowCopy_compRight_equiv_iff {V W κ κ' : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (C : G.EdgeLabeling κ) (e : κ ≃ κ') :
    (C.compRight e).HasRainbowCopy H ↔ C.HasRainbowCopy H :=
  hasRainbowCopy_compRight_iff e.injective

/-- Extended-cardinality edge obstruction for rainbow copies: if `C : G.EdgeLabeling κ` admits a
rainbow copy of `H`, then `H.edgeSet.encard ≤ ENat.card κ`. -/
theorem HasRainbowCopy.encard_edgeSet_le {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : G.EdgeLabeling κ} (h : C.HasRainbowCopy H) :
    H.edgeSet.encard ≤ ENat.card κ := by
  obtain ⟨f, hf⟩ := h
  rw [← ENat.card_coe_set_eq, ← Set.encard_univ, ← Set.encard_univ, ← hf.encard_image Set.univ]
  exact Set.encard_le_encard (Set.subset_univ _)

/-- Finite edge-cardinality obstruction for rainbow copies: if `C : G.EdgeLabeling κ` admits a
rainbow copy of `H`, then `#H.edgeFinset ≤ Fintype.card κ`. -/
theorem HasRainbowCopy.card_edgeFinset_le {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype H.edgeSet] [Fintype κ] {C : G.EdgeLabeling κ} (h : C.HasRainbowCopy H) :
    #H.edgeFinset ≤ Fintype.card κ := by
  obtain ⟨f, hf⟩ := h
  rw [edgeFinset_card]
  exact Fintype.card_le_of_injective _ hf

/-- If a finite color palette `κ` has strictly fewer colors than `#H.edgeFinset`, then no
`κ`-edge-labeling of `G` admits a rainbow copy of `H`. -/
theorem not_hasRainbowCopy_of_card_lt_edgeFinset {V W κ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} [Fintype H.edgeSet] [Fintype κ] (C : G.EdgeLabeling κ)
    (hlt : Fintype.card κ < #H.edgeFinset) : ¬ C.HasRainbowCopy H :=
  fun h ↦ not_le_of_gt hlt h.card_edgeFinset_le

/-- An edge labeling `C : G.EdgeLabeling κ` contains a monochromatic copy of `H` if there exists a
color `c : κ` whose monochromatic subgraph `C.labelGraph c` contains `H`. -/
def HasMonoCopy {V W κ : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling κ)
    (H : SimpleGraph W) : Prop :=
  ∃ c : κ, H ⊑ C.labelGraph c

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.HasMonoCopy`. -/
lemma hasMonoCopy_def {V W κ : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling κ)
    (H : SimpleGraph W) :
    C.HasMonoCopy H = ∃ c : κ, H ⊑ C.labelGraph c := rfl

@[simp, grind =]
theorem hasMonoCopy_iff {V W κ : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling κ}
    {H : SimpleGraph W} :
    C.HasMonoCopy H ↔ ∃ c : κ, H ⊑ C.labelGraph c := Iff.rfl

/-- Characterization of `SimpleGraph.EdgeLabeling.HasMonoCopy` via `Copy.IsMonochromatic`. -/
theorem hasMonoCopy_iff_exists_copy {V W κ : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling κ}
    {H : SimpleGraph W} :
    C.HasMonoCopy H ↔ ∃ (c : κ) (f : Copy H G), f.IsMonochromatic C c :=
  exists_congr fun _ ↦ exists_copy_isMonochromatic_iff_isContained_labelGraph.symm

/-- Upward host transfer for `HasMonoCopy` along a copy `g : Copy G G'`. -/
theorem HasMonoCopy.of_pullback {V V' W κ : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {C : G'.EdgeLabeling κ} (g : Copy G G')
    (h : (C.pullback g.toHom).HasMonoCopy H) : C.HasMonoCopy H := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.trans (g.isContained_labelGraph_pullback C c)⟩

/-- Downward target monotonicity for `HasMonoCopy` under `H' ⊑ H`. -/
theorem HasMonoCopy.mono_target {V W W' κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph W'} {C : G.EdgeLabeling κ} (h : C.HasMonoCopy H) (hsub : H' ⊑ H) :
    C.HasMonoCopy H' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hsub.trans hc⟩

/-- Host isomorphism invariance of `HasMonoCopy` under pullback along `e : G ≃g G'`. -/
theorem hasMonoCopy_pullback_iso_iff {V V' W κ : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} (C : G'.EdgeLabeling κ) (e : G ≃g G') :
    (C.pullback e.toHom).HasMonoCopy H ↔ C.HasMonoCopy H := by
  refine ⟨fun h ↦ h.of_pullback e.toCopy, fun h ↦ ?_⟩
  rw [← pullback_symm_pullback_iso C e] at h
  exact h.of_pullback e.symm.toCopy

/-- Target isomorphism invariance of `HasMonoCopy` along `e : H ≃g H'`. -/
theorem hasMonoCopy_iff_of_target_iso {V W W' κ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {H' : SimpleGraph W'} {C : G.EdgeLabeling κ} (e : H ≃g H') :
    C.HasMonoCopy H ↔ C.HasMonoCopy H' :=
  ⟨fun h ↦ h.mono_target e.isContained', fun h ↦ h.mono_target e.isContained⟩

/-- Postcomposing an edge labeling with any map `f : κ → κ'` preserves `HasMonoCopy`. -/
theorem HasMonoCopy.compRight {V W κ κ' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : G.EdgeLabeling κ} (h : C.HasMonoCopy H) (f : κ → κ') :
    (C.compRight f).HasMonoCopy H := by
  rw [hasMonoCopy_iff_exists_copy] at h ⊢
  obtain ⟨c, g, hg⟩ := h
  exact ⟨f c, g, hg.compRight f⟩

/-- Invariance of `HasMonoCopy` under palette equivalences `e : κ ≃ κ'`. -/
theorem hasMonoCopy_compRight_equiv_iff {V W κ κ' : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (C : G.EdgeLabeling κ) (e : κ ≃ κ') :
    (C.compRight e).HasMonoCopy H ↔ C.HasMonoCopy H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.compRight e⟩
  have hcomp : (C.compRight e).compRight e.symm = C := by ext x y hxy; simp
  simpa [hcomp] using h.compRight e.symm

end EdgeLabeling

end RainbowAndMonoCopies

/-! ### 2. Complete Bipartite Rainbow and Monochromatic Copy Characterizations -/

section BipartiteCopies

/-- Every left vertex `.inl u` and right vertex `.inr v` are adjacent in
`completeBipartiteGraph U V`. -/
theorem completeBipartiteGraph_adj_inl_inr {U V : Type*} (u : U) (v : V) :
    (completeBipartiteGraph U V).Adj (.inl u) (.inr v) :=
  Or.inl ⟨Sum.isLeft_inl, Sum.isRight_inr⟩

/-- Every right vertex `.inr v` and left vertex `.inl u` are adjacent in
`completeBipartiteGraph U V`. -/
theorem completeBipartiteGraph_adj_inr_inl {U V : Type*} (v : V) (u : U) :
    (completeBipartiteGraph U V).Adj (.inr v) (.inl u) :=
  Or.inr ⟨Sum.isRight_inr, Sum.isLeft_inl⟩

/-- Orientation dichotomy for copies of a complete bipartite graph with nonempty parts inside any
subgraph `G ≤ completeBipartiteGraph U V`: either `.inl` maps into `U` and `.inr` maps into `V`,
or `.inl` maps into `V` and `.inr` maps into `U`. -/
theorem Copy.completeBipartiteGraph_part_dichotomy {α β U V : Type*} [Nonempty α] [Nonempty β]
    {G : SimpleGraph (U ⊕ V)} (hG : G ≤ _root_.completeBipartiteGraph U V)
    (f : Copy (_root_.completeBipartiteGraph α β) G) :
    (∃ (gα : α ↪ U) (gβ : β ↪ V),
        (∀ a : α, f (Sum.inl a) = Sum.inl (gα a)) ∧
          (∀ b : β, f (Sum.inr b) = Sum.inr (gβ b))) ∨
      (∃ (gα : α ↪ V) (gβ : β ↪ U),
        (∀ a : α, f (Sum.inl a) = Sum.inr (gα a)) ∧
          (∀ b : β, f (Sum.inr b) = Sum.inl (gβ b))) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  have hadj (a : α) (b : β) :
      (_root_.completeBipartiteGraph U V).Adj (f (Sum.inl a)) (f (Sum.inr b)) :=
    hG (f.toHom.map_adj (completeBipartiteGraph_adj_inl_inr a b))
  cases ha₀ : f (Sum.inl a₀) with
  | inl u₀ =>
    have hβ_right (b : β) : (f (Sum.inr b)).isRight := by
      have h := hadj a₀ b
      cases hfb : f (Sum.inr b) <;> simp_all
    have hα_left (a : α) : (f (Sum.inl a)).isLeft := by
      have h := hadj a b₀
      have hb₀ := hβ_right b₀
      cases hfa : f (Sum.inl a) <;> cases hfb : f (Sum.inr b₀) <;> simp_all
    refine Or.inl ⟨⟨fun a ↦ (f (Sum.inl a)).getLeft (hα_left a), fun a₁ a₂ h ↦ ?_⟩,
      ⟨fun b ↦ (f (Sum.inr b)).getRight (hβ_right b), fun b₁ b₂ h ↦ ?_⟩,
      fun a ↦ (Sum.inl_getLeft (f (Sum.inl a)) (hα_left a)).symm,
      fun b ↦ (Sum.inr_getRight (f (Sum.inr b)) (hβ_right b)).symm⟩
    · apply Sum.inl.inj; apply f.injective; simp only [Copy.toHom_apply]
      rw [← Sum.inl_getLeft (f (Sum.inl a₁)) (hα_left a₁),
        ← Sum.inl_getLeft (f (Sum.inl a₂)) (hα_left a₂)]
      exact congrArg Sum.inl h
    · apply Sum.inr.inj; apply f.injective; simp only [Copy.toHom_apply]
      rw [← Sum.inr_getRight (f (Sum.inr b₁)) (hβ_right b₁),
        ← Sum.inr_getRight (f (Sum.inr b₂)) (hβ_right b₂)]
      exact congrArg Sum.inr h
  | inr v₀ =>
    have hβ_left (b : β) : (f (Sum.inr b)).isLeft := by
      have h := hadj a₀ b
      cases hfb : f (Sum.inr b) <;> simp_all
    have hα_right (a : α) : (f (Sum.inl a)).isRight := by
      have h := hadj a b₀
      have hb₀ := hβ_left b₀
      cases hfa : f (Sum.inl a) <;> cases hfb : f (Sum.inr b₀) <;> simp_all
    refine Or.inr ⟨⟨fun a ↦ (f (Sum.inl a)).getRight (hα_right a), fun a₁ a₂ h ↦ ?_⟩,
      ⟨fun b ↦ (f (Sum.inr b)).getLeft (hβ_left b), fun b₁ b₂ h ↦ ?_⟩,
      fun a ↦ (Sum.inr_getRight (f (Sum.inl a)) (hα_right a)).symm,
      fun b ↦ (Sum.inl_getLeft (f (Sum.inr b)) (hβ_left b)).symm⟩
    · apply Sum.inl.inj; apply f.injective; simp only [Copy.toHom_apply]
      rw [← Sum.inr_getRight (f (Sum.inl a₁)) (hα_right a₁),
        ← Sum.inr_getRight (f (Sum.inl a₂)) (hα_right a₂)]
      exact congrArg Sum.inr h
    · apply Sum.inr.inj; apply f.injective; simp only [Copy.toHom_apply]
      rw [← Sum.inl_getLeft (f (Sum.inr b₁)) (hβ_left b₁),
        ← Sum.inl_getLeft (f (Sum.inr b₂)) (hβ_left b₂)]
      exact congrArg Sum.inl h

private def copyCompleteBipartiteOfEmbeddings {α β U V : Type*} (gα : α ↪ U) (gβ : β ↪ V) :
    Copy (completeBipartiteGraph α β) (completeBipartiteGraph U V) where
  toHom :=
    { toFun := Sum.map gα gβ
      map_rel' := by
        rintro (a | b) (a' | b') hadj
        · simp at hadj
        · exact completeBipartiteGraph_adj_inl_inr (gα a) (gβ b')
        · exact completeBipartiteGraph_adj_inr_inl (gβ b) (gα a')
        · simp at hadj }
  injective' := gα.injective.sumMap gβ.injective

@[simp]
private lemma copyCompleteBipartiteOfEmbeddings_inl {α β U V : Type*} (gα : α ↪ U) (gβ : β ↪ V)
    (a : α) : copyCompleteBipartiteOfEmbeddings gα gβ (.inl a) = .inl (gα a) := rfl

@[simp]
private lemma copyCompleteBipartiteOfEmbeddings_inr {α β U V : Type*} (gα : α ↪ U) (gβ : β ↪ V)
    (b : β) : copyCompleteBipartiteOfEmbeddings gα gβ (.inr b) = .inr (gβ b) := rfl

private lemma exists_inl_inr_of_mem_edgeSet_completeBipartiteGraph {α β : Type*}
    {e : Sym2 (α ⊕ β)} (he : e ∈ (completeBipartiteGraph α β).edgeSet) :
    ∃ (a : α) (b : β), e = s(.inl a, .inr b) := by
  induction e using Sym2.ind with | _ x y =>
  rcases x with a | b <;> rcases y with a' | b'
  · simp [mem_edgeSet] at he
  · exact ⟨a, b', rfl⟩
  · exact ⟨a', b, Sym2.eq_swap⟩
  · simp [mem_edgeSet] at he

namespace EdgeLabeling

/-- Finite-subset constructor for rainbow complete bipartite copies: if `s : Finset U` and
`t : Finset V` have sizes `Fintype.card α` and `Fintype.card β` and all edges across `s ×ˢ t`
receive pairwise distinct colors under `C`, then `C.HasRainbowCopy (completeBipartiteGraph α β)`. -/
theorem hasRainbowCopy_completeBipartiteGraph_of_finset {α β U V κ : Type*}
    [Fintype α] [Fintype β] {C : (completeBipartiteGraph U V).EdgeLabeling κ}
    (s : Finset U) (t : Finset V) (hs : #s = Fintype.card α) (ht : #t = Fintype.card β)
    (hrain : ∀ ⦃u₁ : U⦄ ⦃v₁ : V⦄ ⦃u₂ : U⦄ ⦃v₂ : V⦄,
      u₁ ∈ s → v₁ ∈ t → u₂ ∈ s → v₂ ∈ t → (u₁, v₁) ≠ (u₂, v₂) →
        C.get (.inl u₁) (.inr v₁) (completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
          C.get (.inl u₂) (.inr v₂) (completeBipartiteGraph_adj_inl_inr u₂ v₂)) :
    C.HasRainbowCopy (completeBipartiteGraph α β) := by
  have eα : α ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hs])
  have eβ : β ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_coe, ht])
  let gα : α ↪ U := ⟨fun a ↦ (eα a).val, fun a₁ a₂ h ↦ eα.injective (Subtype.ext h)⟩
  let gβ : β ↪ V := ⟨fun b ↦ (eβ b).val, fun b₁ b₂ h ↦ eβ.injective (Subtype.ext h)⟩
  refine ⟨copyCompleteBipartiteOfEmbeddings gα gβ, Copy.isRainbow_iff_forall_ne.mpr ?_⟩
  intro e₁ e₂ he₁ he₂ hne
  obtain ⟨a₁, b₁, rfl⟩ := exists_inl_inr_of_mem_edgeSet_completeBipartiteGraph he₁
  obtain ⟨a₂, b₂, rfl⟩ := exists_inl_inr_of_mem_edgeSet_completeBipartiteGraph he₂
  have hab : (gα a₁, gβ b₁) ≠ (gα a₂, gβ b₂) := fun hEq ↦
    hne (by rw [gα.injective (Prod.mk.inj hEq).1, gβ.injective (Prod.mk.inj hEq).2])
  exact hrain (eα a₁).property (eβ b₁).property (eα a₂).property (eβ b₂).property hab

/-- Finite-subset constructor for rainbow copies of `completeBipartiteGraph (Fin s₀) (Fin t₀)`
inside `completeBipartiteGraph U V`. -/
theorem hasRainbowCopy_completeBipartiteGraph_fin_of_finset {U V κ : Type*} {s₀ t₀ : ℕ}
    {C : (completeBipartiteGraph U V).EdgeLabeling κ}
    (s : Finset U) (t : Finset V) (hs : #s = s₀) (ht : #t = t₀)
    (hrain : ∀ ⦃u₁ : U⦄ ⦃v₁ : V⦄ ⦃u₂ : U⦄ ⦃v₂ : V⦄,
      u₁ ∈ s → v₁ ∈ t → u₂ ∈ s → v₂ ∈ t → (u₁, v₁) ≠ (u₂, v₂) →
        C.get (.inl u₁) (.inr v₁) (completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
          C.get (.inl u₂) (.inr v₂) (completeBipartiteGraph_adj_inl_inr u₂ v₂)) :
    C.HasRainbowCopy (completeBipartiteGraph (Fin s₀) (Fin t₀)) :=
  hasRainbowCopy_completeBipartiteGraph_of_finset s t
    (by simpa using hs) (by simpa using ht) hrain

/-- Finite-subset constructor for monochromatic complete bipartite containment: if `s : Finset U`
and `t : Finset V` have sizes `Fintype.card α` and `Fintype.card β` and every edge across `s ×ˢ t`
has color `c`, then `completeBipartiteGraph α β ⊑ C.labelGraph c`. -/
theorem isContained_labelGraph_completeBipartiteGraph_of_finset {α β U V κ : Type*}
    [Fintype α] [Fintype β] {C : (completeBipartiteGraph U V).EdgeLabeling κ} {c : κ}
    (s : Finset U) (t : Finset V) (hs : #s = Fintype.card α) (ht : #t = Fintype.card β)
    (hmono : ∀ u ∈ s, ∀ v ∈ t,
      C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) :
    completeBipartiteGraph α β ⊑ C.labelGraph c := by
  rw [← exists_copy_isMonochromatic_iff_isContained_labelGraph]
  have eα : α ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hs])
  have eβ : β ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_coe, ht])
  let gα : α ↪ U := ⟨fun a ↦ (eα a).val, fun a₁ a₂ h ↦ eα.injective (Subtype.ext h)⟩
  let gβ : β ↪ V := ⟨fun b ↦ (eβ b).val, fun b₁ b₂ h ↦ eβ.injective (Subtype.ext h)⟩
  refine ⟨copyCompleteBipartiteOfEmbeddings gα gβ, ?_⟩
  rintro (a | b) (a' | b') hadj
  · simp at hadj
  · exact hmono (eα a).val (eα a).property (eβ b').val (eβ b').property
  · rw [EdgeLabeling.get_comm]; exact hmono (eα a').val (eα a').property (eβ b).val (eβ b).property
  · simp at hadj

/-- Finite-subset constructor for `completeBipartiteGraph (Fin s₀) (Fin t₀) ⊑ C.labelGraph c`. -/
theorem isContained_labelGraph_completeBipartiteGraph_fin_of_finset {U V κ : Type*} {s₀ t₀ : ℕ}
    {C : (completeBipartiteGraph U V).EdgeLabeling κ} {c : κ}
    (s : Finset U) (t : Finset V) (hs : #s = s₀) (ht : #t = t₀)
    (hmono : ∀ u ∈ s, ∀ v ∈ t,
      C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) :
    completeBipartiteGraph (Fin s₀) (Fin t₀) ⊑ C.labelGraph c :=
  isContained_labelGraph_completeBipartiteGraph_of_finset s t
    (by simpa using hs) (by simpa using ht) hmono

/-- Finite-subset constructor for `C.HasMonoCopy (completeBipartiteGraph (Fin s₀) (Fin t₀))`. -/
theorem hasMonoCopy_completeBipartiteGraph_fin_of_finset {U V κ : Type*} {s₀ t₀ : ℕ}
    {C : (completeBipartiteGraph U V).EdgeLabeling κ} (c : κ)
    (s : Finset U) (t : Finset V) (hs : #s = s₀) (ht : #t = t₀)
    (hmono : ∀ u ∈ s, ∀ v ∈ t,
      C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) :
    C.HasMonoCopy (completeBipartiteGraph (Fin s₀) (Fin t₀)) :=
  ⟨c, isContained_labelGraph_completeBipartiteGraph_fin_of_finset s t hs ht hmono⟩

/-- Two-branch characterization of `C.HasRainbowCopy (completeBipartiteGraph α β)` inside
`completeBipartiteGraph U V` when both `α` and `β` are finite and nonempty. -/
theorem hasRainbowCopy_completeBipartiteGraph_iff {α β U V κ : Type*}
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {C : (completeBipartiteGraph U V).EdgeLabeling κ} :
    C.HasRainbowCopy (completeBipartiteGraph α β) ↔
      (∃ (s : Finset U) (t : Finset V), #s = Fintype.card α ∧ #t = Fintype.card β ∧
        ∀ ⦃u₁ : U⦄ ⦃v₁ : V⦄ ⦃u₂ : U⦄ ⦃v₂ : V⦄,
          u₁ ∈ s → v₁ ∈ t → u₂ ∈ s → v₂ ∈ t → (u₁, v₁) ≠ (u₂, v₂) →
            C.get (.inl u₁) (.inr v₁) (completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
              C.get (.inl u₂) (.inr v₂) (completeBipartiteGraph_adj_inl_inr u₂ v₂)) ∨
      (∃ (s : Finset U) (t : Finset V), #s = Fintype.card β ∧ #t = Fintype.card α ∧
        ∀ ⦃u₁ : U⦄ ⦃v₁ : V⦄ ⦃u₂ : U⦄ ⦃v₂ : V⦄,
          u₁ ∈ s → v₁ ∈ t → u₂ ∈ s → v₂ ∈ t → (u₁, v₁) ≠ (u₂, v₂) →
            C.get (.inl u₁) (.inr v₁) (completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
              C.get (.inl u₂) (.inr v₂) (completeBipartiteGraph_adj_inl_inr u₂ v₂)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    rw [Copy.isRainbow_iff_forall_ne] at hf
    rcases f.completeBipartiteGraph_part_dichotomy le_rfl with
      ⟨gα, gβ, hα, hβ⟩ | ⟨gα, gβ, hα, hβ⟩
    · refine Or.inl ⟨univ.map gα, univ.map gβ, by simp, by simp, ?_⟩
      intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne
      obtain ⟨a₁, -, rfl⟩ := mem_map.mp hu₁
      obtain ⟨b₁, -, rfl⟩ := mem_map.mp hv₁
      obtain ⟨a₂, -, rfl⟩ := mem_map.mp hu₂
      obtain ⟨b₂, -, rfl⟩ := mem_map.mp hv₂
      have he_ne : (s(Sum.inl a₁, Sum.inr b₁) : Sym2 (α ⊕ β)) ≠ s(Sum.inl a₂, Sum.inr b₂) := by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact hne (by rw [Sum.inl.inj h1, Sum.inr.inj h2])
        · cases h1
      simpa [EdgeLabeling.get_eq, hα, hβ] using
        hf (completeBipartiteGraph_adj_inl_inr a₁ b₁)
          (completeBipartiteGraph_adj_inl_inr a₂ b₂) he_ne
    · refine Or.inr ⟨univ.map gβ, univ.map gα, by simp, by simp, ?_⟩
      intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne
      obtain ⟨b₁, -, rfl⟩ := mem_map.mp hu₁
      obtain ⟨a₁, -, rfl⟩ := mem_map.mp hv₁
      obtain ⟨b₂, -, rfl⟩ := mem_map.mp hu₂
      obtain ⟨a₂, -, rfl⟩ := mem_map.mp hv₂
      have he_ne : (s(Sum.inr b₁, Sum.inl a₁) : Sym2 (α ⊕ β)) ≠ s(Sum.inr b₂, Sum.inl a₂) := by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact hne (by rw [Sum.inr.inj h1, Sum.inl.inj h2])
        · cases h1
      simpa [EdgeLabeling.get_eq, hα, hβ] using
        hf (completeBipartiteGraph_adj_inr_inl b₁ a₁)
          (completeBipartiteGraph_adj_inr_inl b₂ a₂) he_ne
  · rintro (⟨s, t, hs, ht, hrain⟩ | ⟨s, t, hs, ht, hrain⟩)
    · exact hasRainbowCopy_completeBipartiteGraph_of_finset s t hs ht hrain
    · let eSwap : completeBipartiteGraph α β ≃g completeBipartiteGraph β α :=
        { toEquiv := Equiv.sumComm α β
          map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp }
      exact (hasRainbowCopy_iff_of_target_iso eSwap).mpr
        (hasRainbowCopy_completeBipartiteGraph_of_finset s t hs ht hrain)

/-- Two-branch characterization of
`C.HasRainbowCopy (completeBipartiteGraph (Fin s₀) (Fin t₀))` inside `completeBipartiteGraph U V`
for `1 ≤ s₀` and `1 ≤ t₀`. -/
theorem hasRainbowCopy_completeBipartiteGraph_fin_iff {U V κ : Type*} {s₀ t₀ : ℕ}
    (hs₀ : 1 ≤ s₀) (ht₀ : 1 ≤ t₀) {C : (completeBipartiteGraph U V).EdgeLabeling κ} :
    C.HasRainbowCopy (completeBipartiteGraph (Fin s₀) (Fin t₀)) ↔
      (∃ (s : Finset U) (t : Finset V), #s = s₀ ∧ #t = t₀ ∧
        ∀ ⦃u₁ : U⦄ ⦃v₁ : V⦄ ⦃u₂ : U⦄ ⦃v₂ : V⦄,
          u₁ ∈ s → v₁ ∈ t → u₂ ∈ s → v₂ ∈ t → (u₁, v₁) ≠ (u₂, v₂) →
            C.get (.inl u₁) (.inr v₁) (completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
              C.get (.inl u₂) (.inr v₂) (completeBipartiteGraph_adj_inl_inr u₂ v₂)) ∨
      (∃ (s : Finset U) (t : Finset V), #s = t₀ ∧ #t = s₀ ∧
        ∀ ⦃u₁ : U⦄ ⦃v₁ : V⦄ ⦃u₂ : U⦄ ⦃v₂ : V⦄,
          u₁ ∈ s → v₁ ∈ t → u₂ ∈ s → v₂ ∈ t → (u₁, v₁) ≠ (u₂, v₂) →
            C.get (.inl u₁) (.inr v₁) (completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
              C.get (.inl u₂) (.inr v₂) (completeBipartiteGraph_adj_inl_inr u₂ v₂)) := by
  have : Nonempty (Fin s₀) := ⟨⟨0, hs₀⟩⟩
  have : Nonempty (Fin t₀) := ⟨⟨0, ht₀⟩⟩
  simpa only [Fintype.card_fin] using
    (hasRainbowCopy_completeBipartiteGraph_iff (α := Fin s₀) (β := Fin t₀) (C := C))

/-- Two-branch characterization of `completeBipartiteGraph α β ⊑ C.labelGraph c` inside
`completeBipartiteGraph U V` when both `α` and `β` are finite and nonempty. -/
theorem isContained_labelGraph_completeBipartiteGraph_iff {α β U V κ : Type*}
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {C : (completeBipartiteGraph U V).EdgeLabeling κ} {c : κ} :
    completeBipartiteGraph α β ⊑ C.labelGraph c ↔
      (∃ (s : Finset U) (t : Finset V), #s = Fintype.card α ∧ #t = Fintype.card β ∧
        ∀ u ∈ s, ∀ v ∈ t,
          C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) ∨
      (∃ (s : Finset U) (t : Finset V), #s = Fintype.card β ∧ #t = Fintype.card α ∧
        ∀ u ∈ s, ∀ v ∈ t,
          C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f⟩
    rcases f.completeBipartiteGraph_part_dichotomy C.labelGraph_le with
      ⟨gα, gβ, hα, hβ⟩ | ⟨gα, gβ, hα, hβ⟩
    · refine Or.inl ⟨univ.map gα, univ.map gβ, by simp, by simp, fun u hu v hv ↦ ?_⟩
      obtain ⟨a, -, rfl⟩ := mem_map.mp hu
      obtain ⟨b, -, rfl⟩ := mem_map.mp hv
      have hadj := f.toHom.map_adj (completeBipartiteGraph_adj_inl_inr a b)
      simp only [Copy.toHom_apply, hα, hβ, EdgeLabeling.labelGraph_adj] at hadj
      exact hadj.2
    · refine Or.inr ⟨univ.map gβ, univ.map gα, by simp, by simp, fun u hu v hv ↦ ?_⟩
      obtain ⟨b, -, rfl⟩ := mem_map.mp hu
      obtain ⟨a, -, rfl⟩ := mem_map.mp hv
      have hadj := f.toHom.map_adj (completeBipartiteGraph_adj_inr_inl b a)
      simp only [Copy.toHom_apply, hα, hβ, EdgeLabeling.labelGraph_adj] at hadj
      exact hadj.2
  · rintro (⟨s, t, hs, ht, hmono⟩ | ⟨s, t, hs, ht, hmono⟩)
    · exact isContained_labelGraph_completeBipartiteGraph_of_finset s t hs ht hmono
    · let eSwap : completeBipartiteGraph α β ≃g completeBipartiteGraph β α :=
        { toEquiv := Equiv.sumComm α β
          map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp }
      exact eSwap.isContained.trans
        (isContained_labelGraph_completeBipartiteGraph_of_finset s t hs ht hmono)

/-- Two-branch characterization of `completeBipartiteGraph (Fin s₀) (Fin t₀) ⊑ C.labelGraph c`
inside `completeBipartiteGraph U V` for `1 ≤ s₀` and `1 ≤ t₀`. -/
theorem isContained_labelGraph_completeBipartiteGraph_fin_iff {U V κ : Type*} {s₀ t₀ : ℕ}
    (hs₀ : 1 ≤ s₀) (ht₀ : 1 ≤ t₀) {C : (completeBipartiteGraph U V).EdgeLabeling κ} {c : κ} :
    completeBipartiteGraph (Fin s₀) (Fin t₀) ⊑ C.labelGraph c ↔
      (∃ (s : Finset U) (t : Finset V), #s = s₀ ∧ #t = t₀ ∧
        ∀ u ∈ s, ∀ v ∈ t,
          C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) ∨
      (∃ (s : Finset U) (t : Finset V), #s = t₀ ∧ #t = s₀ ∧
        ∀ u ∈ s, ∀ v ∈ t,
          C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) := by
  have : Nonempty (Fin s₀) := ⟨⟨0, hs₀⟩⟩
  have : Nonempty (Fin t₀) := ⟨⟨0, ht₀⟩⟩
  simpa only [Fintype.card_fin] using
    (isContained_labelGraph_completeBipartiteGraph_iff
      (α := Fin s₀) (β := Fin t₀) (C := C) (c := c))

/-- Two-branch characterization of `C.HasMonoCopy (completeBipartiteGraph (Fin s₀) (Fin t₀))`
inside `completeBipartiteGraph U V` for `1 ≤ s₀` and `1 ≤ t₀`. -/
theorem hasMonoCopy_completeBipartiteGraph_fin_iff {U V κ : Type*} {s₀ t₀ : ℕ}
    (hs₀ : 1 ≤ s₀) (ht₀ : 1 ≤ t₀) {C : (completeBipartiteGraph U V).EdgeLabeling κ} :
    C.HasMonoCopy (completeBipartiteGraph (Fin s₀) (Fin t₀)) ↔
      ∃ c : κ,
        (∃ (s : Finset U) (t : Finset V), #s = s₀ ∧ #t = t₀ ∧
          ∀ u ∈ s, ∀ v ∈ t,
            C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) ∨
        (∃ (s : Finset U) (t : Finset V), #s = t₀ ∧ #t = s₀ ∧
          ∀ u ∈ s, ∀ v ∈ t,
            C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) :=
  exists_congr fun _ ↦ isContained_labelGraph_completeBipartiteGraph_fin_iff hs₀ ht₀

end EdgeLabeling

end BipartiteCopies

/-! ### 3. Gallai–Ramsey Predicates and Numbers -/

section GallaiRamseyNumbers

/-- A host graph `G` is `κ`-Gallai–Ramsey for rainbow target `H_rain` and monochromatic target
`H_mono` if every `κ`-edge-labeling `C` of `G` contains either a rainbow copy of `H_rain` or a
monochromatic copy of `H_mono`. -/
def IsGallaiRamsey {V W₁ W₂ : Type*} (G : SimpleGraph V) (κ : Type*)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) : Prop :=
  ∀ C : G.EdgeLabeling κ, C.HasRainbowCopy H_rain ∨ C.HasMonoCopy H_mono

/-- Definitional unfolding of `SimpleGraph.IsGallaiRamsey`. -/
lemma isGallaiRamsey_def {V W₁ W₂ : Type*} (G : SimpleGraph V) (κ : Type*)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    G.IsGallaiRamsey κ H_rain H_mono =
      (∀ C : G.EdgeLabeling κ, C.HasRainbowCopy H_rain ∨ C.HasMonoCopy H_mono) := rfl

@[simp, grind =]
theorem isGallaiRamsey_iff {V W₁ W₂ : Type*} {G : SimpleGraph V} {κ : Type*}
    {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂} :
    G.IsGallaiRamsey κ H_rain H_mono ↔
      ∀ C : G.EdgeLabeling κ, C.HasRainbowCopy H_rain ∨ C.HasMonoCopy H_mono := Iff.rfl

/-- Upward host monotonicity of `SimpleGraph.IsGallaiRamsey` under `G ⊑ G'`. -/
theorem IsContained.isGallaiRamsey {V V' W₁ W₂ κ : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂}
    (h : G ⊑ G') (hGR : G.IsGallaiRamsey κ H_rain H_mono) :
    G'.IsGallaiRamsey κ H_rain H_mono := by
  obtain ⟨g⟩ := h
  intro C
  rcases hGR (C.pullback g.toHom) with hrain | hmono
  exacts [Or.inl (hrain.of_pullback g), Or.inr (hmono.of_pullback g)]

/-- Downward target monotonicity of `SimpleGraph.IsGallaiRamsey` in both target graphs. -/
theorem IsGallaiRamsey.mono_target {V W₁ W₁' W₂ W₂' κ : Type*} {G : SimpleGraph V}
    {H_rain : SimpleGraph W₁} {H_rain' : SimpleGraph W₁'}
    {H_mono : SimpleGraph W₂} {H_mono' : SimpleGraph W₂'}
    (hGR : G.IsGallaiRamsey κ H_rain H_mono)
    (h₁ : H_rain' ⊑ H_rain) (h₂ : H_mono' ⊑ H_mono) :
    G.IsGallaiRamsey κ H_rain' H_mono' := by
  intro C
  rcases hGR C with hrain | hmono
  exacts [Or.inl (hrain.mono_target h₁), Or.inr (hmono.mono_target h₂)]

/-- Host graph isomorphism invariance of `SimpleGraph.IsGallaiRamsey`. -/
theorem Iso.isGallaiRamsey_iff {V V' W₁ W₂ κ : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂} (e : G ≃g G') :
    G.IsGallaiRamsey κ H_rain H_mono ↔ G'.IsGallaiRamsey κ H_rain H_mono :=
  ⟨e.isContained.isGallaiRamsey, e.isContained'.isGallaiRamsey⟩

/-- Target graph isomorphism invariance of `SimpleGraph.IsGallaiRamsey`. -/
theorem isGallaiRamsey_iff_of_target_iso {V W₁ W₁' W₂ W₂' κ : Type*} {G : SimpleGraph V}
    {H_rain : SimpleGraph W₁} {H_rain' : SimpleGraph W₁'}
    {H_mono : SimpleGraph W₂} {H_mono' : SimpleGraph W₂'}
    (e₁ : H_rain ≃g H_rain') (e₂ : H_mono ≃g H_mono') :
    G.IsGallaiRamsey κ H_rain H_mono ↔ G.IsGallaiRamsey κ H_rain' H_mono' :=
  ⟨fun h ↦ h.mono_target e₁.isContained' e₂.isContained',
    fun h ↦ h.mono_target e₁.isContained e₂.isContained⟩

/-- Palette equivalence invariance of `SimpleGraph.IsGallaiRamsey`. -/
theorem isGallaiRamsey_iff_of_palette_equiv {V W₁ W₂ κ κ' : Type*} {G : SimpleGraph V}
    {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂} (e : κ ≃ κ') :
    G.IsGallaiRamsey κ H_rain H_mono ↔ G.IsGallaiRamsey κ' H_rain H_mono := by
  refine ⟨fun h C' ↦ ?_, fun h C ↦ ?_⟩
  · rcases h (C'.compRight e.symm) with hrain | hmono
    · exact Or.inl ((C'.hasRainbowCopy_compRight_equiv_iff e.symm).mp hrain)
    · exact Or.inr ((C'.hasMonoCopy_compRight_equiv_iff e.symm).mp hmono)
  · rcases h (C.compRight e) with hrain | hmono
    · exact Or.inl ((C.hasRainbowCopy_compRight_equiv_iff e).mp hrain)
    · exact Or.inr ((C.hasMonoCopy_compRight_equiv_iff e).mp hmono)

/-- Downward palette monotonicity of `SimpleGraph.IsGallaiRamsey` along an injective map
`f : κ → κ'` from a nonempty palette `κ`. -/
theorem IsGallaiRamsey.of_injective_palette {V W₁ W₂ κ κ' : Type*} [Nonempty κ]
    {G : SimpleGraph V} {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂}
    {f : κ → κ'} (hf : Function.Injective f) (hGR : G.IsGallaiRamsey κ' H_rain H_mono) :
    G.IsGallaiRamsey κ H_rain H_mono := by
  intro C
  rcases hGR (C.compRight f) with hrain | hmono
  · exact Or.inl ((EdgeLabeling.hasRainbowCopy_compRight_iff hf).mp hrain)
  · classical
    let g : κ' → κ := Function.invFun f
    have hg : ∀ k : κ, g (f k) = k := Function.leftInverse_invFun hf
    have hcomp : (C.compRight f).compRight g = C := by ext x y hxy; exact hg _
    exact Or.inr (hcomp ▸ hmono.compRight g)

/-- Every host graph that is edge-Ramsey for the constant family `fun _ : κ ↦ H_mono` is
`κ`-Gallai–Ramsey for `(H_rain, H_mono)` for every rainbow target `H_rain`. -/
theorem IsEdgeRamsey.isGallaiRamsey {V W₁ W₂ κ : Type*} {G : SimpleGraph V}
    {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂}
    (hR : G.IsEdgeRamsey (fun _ : κ ↦ H_mono)) :
    G.IsGallaiRamsey κ H_rain H_mono :=
  fun C ↦ Or.inr (isEdgeRamsey_iff.mp hR C)

/-- Finiteness of complete-graph Gallai–Ramsey thresholds: for any finite color palette `κ`, any
graph `H_rain`, and any finite graph `H_mono`, there exists `N : ℕ` such that
`⊤ : SimpleGraph (Fin N)` is `κ`-Gallai–Ramsey for `(H_rain, H_mono)`. -/
theorem exists_top_isGallaiRamsey {W₁ W₂ κ : Type*} [Finite W₂] [Finite κ]
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsGallaiRamsey κ H_rain H_mono := by
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey (fun _ : κ ↦ H_mono)
  exact ⟨N, hN.isGallaiRamsey⟩

/-- The `r`-color Gallai–Ramsey number $\mathrm{GR}_r(H_{\mathrm{rain}}, H_{\mathrm{mono}})$,
defined as the least positive integer `N` (`1 ≤ N`) such that every `Fin r`-edge-labeling of
`⊤ : SimpleGraph (Fin N)` contains either a rainbow copy of `H_rain` or a monochromatic copy of
`H_mono`. -/
noncomputable def gallaiRamseyNumber {W₁ W₂ : Type*} (r : ℕ)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ (⊤ : SimpleGraph (Fin N)).IsGallaiRamsey (Fin r) H_rain H_mono}

/-- Definitional unfolding of `SimpleGraph.gallaiRamseyNumber`. -/
lemma gallaiRamseyNumber_def {W₁ W₂ : Type*} (r : ℕ)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    gallaiRamseyNumber r H_rain H_mono =
      sInf {N : ℕ | 1 ≤ N ∧ (⊤ : SimpleGraph (Fin N)).IsGallaiRamsey (Fin r) H_rain H_mono} := rfl

private lemma nonempty_gallaiRamseySet {W₁ W₂ : Type*} [Finite W₂] (r : ℕ)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    {N : ℕ | 1 ≤ N ∧ (⊤ : SimpleGraph (Fin N)).IsGallaiRamsey (Fin r) H_rain H_mono}.Nonempty := by
  let M := max 1 (edgeRamseyNumber (fun _ : Fin r ↦ H_mono))
  refine ⟨M, le_max_left _ _, ?_⟩
  exact (edgeRamseyNumber_le_iff.mp (le_max_right 1 _)).isGallaiRamsey

/-- Positivity of `SimpleGraph.gallaiRamseyNumber` for finite monochromatic targets. -/
theorem one_le_gallaiRamseyNumber {W₁ W₂ : Type*} [Finite W₂] (r : ℕ)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    1 ≤ gallaiRamseyNumber r H_rain H_mono :=
  (Nat.sInf_mem (nonempty_gallaiRamseySet r H_rain H_mono)).1

/-- Attainment of `SimpleGraph.gallaiRamseyNumber`: for finite `W₂`, the complete graph on
`gallaiRamseyNumber r H_rain H_mono` vertices is `Fin r`-Gallai–Ramsey for `(H_rain, H_mono)`. -/
theorem isGallaiRamsey_gallaiRamseyNumber {W₁ W₂ : Type*} [Finite W₂] (r : ℕ)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    (⊤ : SimpleGraph (Fin (gallaiRamseyNumber r H_rain H_mono))).IsGallaiRamsey
      (Fin r) H_rain H_mono :=
  (Nat.sInf_mem (nonempty_gallaiRamseySet r H_rain H_mono)).2

/-- Threshold characterization of `SimpleGraph.gallaiRamseyNumber` for positive integers `1 ≤ N`. -/
theorem gallaiRamseyNumber_le_iff {W₁ W₂ : Type*} [Finite W₂] {r N : ℕ}
    {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂} (hN : 1 ≤ N) :
    gallaiRamseyNumber r H_rain H_mono ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsGallaiRamsey (Fin r) H_rain H_mono := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le ⟨hN, h⟩⟩
  exact (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isGallaiRamsey
    (isGallaiRamsey_gallaiRamseyNumber r H_rain H_mono)

/-- Strict lower-bound characterization of `SimpleGraph.gallaiRamseyNumber` for `1 ≤ N`. -/
theorem lt_gallaiRamseyNumber_iff {W₁ W₂ : Type*} [Finite W₂] {r N : ℕ}
    {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂} (hN : 1 ≤ N) :
    N < gallaiRamseyNumber r H_rain H_mono ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsGallaiRamsey (Fin r) H_rain H_mono := by
  rw [← not_le, gallaiRamseyNumber_le_iff hN]

/-- Classical Ramsey upper bound on `SimpleGraph.gallaiRamseyNumber`:
`gallaiRamseyNumber r H_rain H_mono ≤ max 1 (edgeRamseyNumber (fun _ : Fin r ↦ H_mono))`. -/
theorem gallaiRamseyNumber_le_max_one_edgeRamseyNumber {W₁ W₂ : Type*} [Finite W₂] (r : ℕ)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    gallaiRamseyNumber r H_rain H_mono ≤
      max 1 (edgeRamseyNumber (fun _ : Fin r ↦ H_mono)) :=
  (gallaiRamseyNumber_le_iff (le_max_left 1 _)).mpr
    (edgeRamseyNumber_le_iff.mp (le_max_right 1 _)).isGallaiRamsey

/-- When `W₂` is nonempty and finite, `gallaiRamseyNumber r H_rain H_mono` is bounded directly by
`edgeRamseyNumber (fun _ : Fin r ↦ H_mono)`. -/
theorem gallaiRamseyNumber_le_edgeRamseyNumber {W₁ W₂ : Type*} [Finite W₂] [Nonempty W₂] (r : ℕ)
    (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    gallaiRamseyNumber r H_rain H_mono ≤ edgeRamseyNumber (fun _ : Fin r ↦ H_mono) := by
  have h1 : 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ H_mono) := by
    by_contra! h0
    have hER : (⊤ : SimpleGraph (Fin 0)).IsEdgeRamsey (fun _ : Fin r ↦ H_mono) :=
      edgeRamseyNumber_le_iff.mp (Nat.lt_one_iff.mp h0).le
    obtain ⟨i, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hER (fun e ↦ False.elim (Fin.elim0 e.val.out.1))
    obtain ⟨w₀⟩ := ‹Nonempty W₂›
    exact Fin.elim0 (f w₀)
  exact (gallaiRamseyNumber_le_max_one_edgeRamseyNumber r H_rain H_mono).trans
    (max_eq_right h1).le

/-- Monotonicity of `SimpleGraph.gallaiRamseyNumber` under containment in both target graphs. -/
theorem gallaiRamseyNumber_mono {W₁ W₁' W₂ W₂' : Type*} [Finite W₂] [Finite W₂'] {r : ℕ}
    {H_rain : SimpleGraph W₁} {H_rain' : SimpleGraph W₁'}
    {H_mono : SimpleGraph W₂} {H_mono' : SimpleGraph W₂'}
    (h₁ : H_rain' ⊑ H_rain) (h₂ : H_mono' ⊑ H_mono) :
    gallaiRamseyNumber r H_rain' H_mono' ≤ gallaiRamseyNumber r H_rain H_mono :=
  (gallaiRamseyNumber_le_iff (one_le_gallaiRamseyNumber r H_rain H_mono)).mpr
    ((isGallaiRamsey_gallaiRamseyNumber r H_rain H_mono).mono_target h₁ h₂)

/-- Graph-isomorphism invariance of `SimpleGraph.gallaiRamseyNumber` in both target graphs. -/
theorem gallaiRamseyNumber_congr {W₁ W₁' W₂ W₂' : Type*} [Finite W₂] [Finite W₂'] {r : ℕ}
    {H_rain : SimpleGraph W₁} {H_rain' : SimpleGraph W₁'}
    {H_mono : SimpleGraph W₂} {H_mono' : SimpleGraph W₂'}
    (e₁ : H_rain ≃g H_rain') (e₂ : H_mono ≃g H_mono') :
    gallaiRamseyNumber r H_rain H_mono = gallaiRamseyNumber r H_rain' H_mono' :=
  le_antisymm (gallaiRamseyNumber_mono e₁.isContained e₂.isContained)
    (gallaiRamseyNumber_mono e₁.isContained' e₂.isContained')

/-- Color-count monotonicity of `SimpleGraph.gallaiRamseyNumber` for `1 ≤ r ≤ r'`. -/
theorem gallaiRamseyNumber_mono_colors {W₁ W₂ : Type*} [Finite W₂] {r r' : ℕ}
    (hr : 1 ≤ r) (hle : r ≤ r') (H_rain : SimpleGraph W₁) (H_mono : SimpleGraph W₂) :
    gallaiRamseyNumber r H_rain H_mono ≤ gallaiRamseyNumber r' H_rain H_mono := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact (gallaiRamseyNumber_le_iff (one_le_gallaiRamseyNumber r' H_rain H_mono)).mpr
    ((isGallaiRamsey_gallaiRamseyNumber r' H_rain H_mono).of_injective_palette
      (Fin.castLEEmb hle).injective)

/-- Any finite nonempty host graph `G : SimpleGraph V` satisfying `G.IsGallaiRamsey (Fin r) H₁ H₂`
bounds `gallaiRamseyNumber r H₁ H₂ ≤ Nat.card V`. -/
theorem IsGallaiRamsey.gallaiRamseyNumber_le {V W₁ W₂ : Type*} [Finite V] [Nonempty V]
    [Finite W₂] {G : SimpleGraph V} {r : ℕ} {H_rain : SimpleGraph W₁} {H_mono : SimpleGraph W₂}
    (hG : G.IsGallaiRamsey (Fin r) H_rain H_mono) :
    gallaiRamseyNumber r H_rain H_mono ≤ Nat.card V := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, gallaiRamseyNumber_le_iff Fintype.card_pos]
  exact (isContained_top_iff.mpr ⟨(Fintype.equivFin V).toEmbedding⟩).isGallaiRamsey hG

end GallaiRamseyNumbers

/-! ### 4. Star Gallai–Ramsey Theorem and Sharpness Constructions -/

section StarGallaiRamsey

/-- Canonical graph isomorphism identifying `completeBipartiteGraph (Fin 1) (Fin n)` with the
`n`-leaf star `starGraph (0 : Fin (n + 1))`. -/
def completeBipartiteGraphFinOneIsoStarGraph (n : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin n) ≃g starGraph (0 : Fin (n + 1)) where
  toEquiv :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (.inl 0) Sum.inr
      left_inv := fun x ↦ by
        rcases x with a | j
        · exact congrArg Sum.inl (Subsingleton.elim 0 a)
        · simp
      right_inv := fun y ↦ Fin.cases rfl (fun _ ↦ by simp) y }
  map_rel_iff' := by
    rintro (a | i) (b | j)
    · simp
    · simp [(Fin.succ_ne_zero j).symm]
    · simp [Fin.succ_ne_zero i]
    · simp [Fin.succ_ne_zero i, Fin.succ_ne_zero j, Fin.succ_inj]

@[simp, grind =]
theorem completeBipartiteGraphFinOneIsoStarGraph_inl (n : ℕ) (i : Fin 1) :
    completeBipartiteGraphFinOneIsoStarGraph n (.inl i) = 0 := rfl

@[simp, grind =]
theorem completeBipartiteGraphFinOneIsoStarGraph_inr (n : ℕ) (j : Fin n) :
    completeBipartiteGraphFinOneIsoStarGraph n (.inr j) = j.succ := rfl

/-- Eroh–Oellermann star Gallai–Ramsey theorem (general host-size and arbitrary-palette form): for
any color type `κ` and any `p, q, n : ℕ` with `(p - 1) * (q - 1) + 1 ≤ n`, every `κ`-edge-labeling
of `completeBipartiteGraph (Fin 1) (Fin n)` contains either a rainbow copy of
`completeBipartiteGraph (Fin 1) (Fin p)` or a monochromatic copy of
`completeBipartiteGraph (Fin 1) (Fin q)`. -/
theorem isGallaiRamsey_completeBipartiteGraph_fin_one_of_le {κ : Type*} {p q n : ℕ}
    (hn : (p - 1) * (q - 1) + 1 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsGallaiRamsey κ
      (completeBipartiteGraph (Fin 1) (Fin p)) (completeBipartiteGraph (Fin 1) (Fin q)) := by
  intro C
  by_cases hp : p = 0
  · subst hp
    let f : Copy (completeBipartiteGraph (Fin 1) (Fin 0))
        (completeBipartiteGraph (Fin 1) (Fin n)) :=
      copyCompleteBipartiteOfEmbeddings (Function.Embedding.refl _)
        ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
    refine Or.inl ⟨f, Copy.isRainbow_iff_forall_ne.mpr fun e₁ _ he₁ ↦ ?_⟩
    obtain ⟨_, b, _⟩ := exists_inl_inr_of_mem_edgeSet_completeBipartiteGraph he₁
    exact Fin.elim0 b
  have hn1 : 1 ≤ n := by omega
  by_cases hq : q = 0
  · subst hq
    let c₀ : κ := C.get (.inl 0) (.inr ⟨0, hn1⟩) (completeBipartiteGraph_adj_inl_inr 0 ⟨0, hn1⟩)
    refine Or.inr ⟨c₀, exists_copy_isMonochromatic_iff_isContained_labelGraph.mp ?_⟩
    refine ⟨copyCompleteBipartiteOfEmbeddings (Function.Embedding.refl _)
      ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, ?_⟩
    rintro (a | b) (a' | b') hadj
    · simp at hadj
    · exact Fin.elim0 b'
    · exact Fin.elim0 b
    · simp at hadj
  classical
  let φ : Fin n → κ := fun j ↦
    C.get (.inl 0) (.inr j) (completeBipartiteGraph_adj_inl_inr 0 j)
  let S : Finset κ := univ.image φ
  by_cases hS : p ≤ #S
  · obtain ⟨S', hS'_sub, hS'_card⟩ := exists_subset_card_eq hS
    have hmem (c : S') : ∃ j : Fin n, φ j = c.val :=
      (mem_image.mp (hS'_sub c.property)).imp fun _ h ↦ h.2
    let g : S' ↪ Fin n :=
      ⟨fun c ↦ (hmem c).choose, fun c₁ c₂ (hEq : (hmem c₁).choose = (hmem c₂).choose) ↦
        Subtype.ext <| by
          rw [← (hmem c₁).choose_spec, ← (hmem c₂).choose_spec, hEq]⟩
    refine Or.inl (EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_of_finset
      {0} (univ.map g) (by simp) (by simp [hS'_card]) ?_)
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne
    obtain rfl : u₁ = 0 := mem_singleton.mp hu₁
    obtain rfl : u₂ = 0 := mem_singleton.mp hu₂
    obtain ⟨c₁, -, rfl⟩ := mem_map.mp hv₁
    obtain ⟨c₂, -, rfl⟩ := mem_map.mp hv₂
    change φ ((hmem c₁).choose) ≠ φ ((hmem c₂).choose)
    rw [(hmem c₁).choose_spec, (hmem c₂).choose_spec]
    exact fun hcEq ↦ hne (by rw [Subtype.ext hcEq])
  · have hS_le : #S ≤ p - 1 := by omega
    have hpart : ∑ c ∈ S, #(univ.filter (fun j : Fin n ↦ φ j = c)) = n := by
      simpa [S] using (card_eq_sum_card_image φ univ).symm
    have hsum_lt : ∑ _c ∈ S, (q - 1) < ∑ c ∈ S, #(univ.filter (fun j : Fin n ↦ φ j = c)) := by
      rw [hpart, sum_const, smul_eq_mul]
      calc #S * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) hS_le
        _ < n := by omega
    obtain ⟨c, -, hc_lt⟩ := exists_lt_of_sum_lt hsum_lt
    obtain ⟨t, ht_sub, ht_card⟩ :=
      exists_subset_card_eq (show q ≤ #(univ.filter (fun j : Fin n ↦ φ j = c)) by omega)
    refine Or.inr (EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_of_finset
      c {0} t (by simp) ht_card ?_)
    intro u hu v hv
    obtain rfl : u = 0 := mem_singleton.mp hu
    exact (mem_filter.mp (ht_sub hv)).2

/-- Eroh–Oellermann star Gallai–Ramsey theorem: for any color palette `κ` and any `p, q : ℕ`,
`completeBipartiteGraph (Fin 1) (Fin ((p - 1) * (q - 1) + 1))` is `κ`-Gallai–Ramsey for
`(completeBipartiteGraph (Fin 1) (Fin p), completeBipartiteGraph (Fin 1) (Fin q))`. -/
theorem isGallaiRamsey_completeBipartiteGraph_fin_one (κ : Type*) (p q : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin ((p - 1) * (q - 1) + 1))).IsGallaiRamsey κ
      (completeBipartiteGraph (Fin 1) (Fin p)) (completeBipartiteGraph (Fin 1) (Fin q)) :=
  isGallaiRamsey_completeBipartiteGraph_fin_one_of_le le_rfl

/-- Star Gallai–Ramsey theorem formulated on `SimpleGraph.starGraph`: whenever
`(p - 1) * (q - 1) + 1 ≤ n`, `starGraph (0 : Fin (n + 1))` is `κ`-Gallai–Ramsey for
`(starGraph (0 : Fin (p + 1)), starGraph (0 : Fin (q + 1)))`. -/
theorem isGallaiRamsey_starGraph_of_le {κ : Type*} {p q n : ℕ}
    (hn : (p - 1) * (q - 1) + 1 ≤ n) :
    (starGraph (0 : Fin (n + 1))).IsGallaiRamsey κ
      (starGraph (0 : Fin (p + 1))) (starGraph (0 : Fin (q + 1))) := by
  rw [← (completeBipartiteGraphFinOneIsoStarGraph n).isGallaiRamsey_iff,
    ← isGallaiRamsey_iff_of_target_iso
      (completeBipartiteGraphFinOneIsoStarGraph p)
      (completeBipartiteGraphFinOneIsoStarGraph q)]
  exact isGallaiRamsey_completeBipartiteGraph_fin_one_of_le hn

/-- Star Gallai–Ramsey theorem at `n = (p - 1) * (q - 1) + 1` on `SimpleGraph.starGraph`. -/
theorem isGallaiRamsey_starGraph (κ : Type*) (p q : ℕ) :
    (starGraph (0 : Fin ((p - 1) * (q - 1) + 2))).IsGallaiRamsey κ
      (starGraph (0 : Fin (p + 1))) (starGraph (0 : Fin (q + 1))) :=
  isGallaiRamsey_starGraph_of_le le_rfl

/-- Complete-graph Gallai–Ramsey upper bound for stars: for any `r, p, q : ℕ`,
`gallaiRamseyNumber r (K_{1, p}) (K_{1, q}) ≤ (p - 1) * (q - 1) + 2`. -/
theorem gallaiRamseyNumber_completeBipartiteGraph_fin_one_le (r p q : ℕ) :
    gallaiRamseyNumber r
      (completeBipartiteGraph (Fin 1) (Fin p))
      (completeBipartiteGraph (Fin 1) (Fin q)) ≤ (p - 1) * (q - 1) + 2 := by
  have hGR := isGallaiRamsey_completeBipartiteGraph_fin_one (Fin r) p q
  have hcard : Nat.card (Fin 1 ⊕ Fin ((p - 1) * (q - 1) + 1)) = (p - 1) * (q - 1) + 2 := by
    simp; omega
  exact hcard ▸ hGR.gallaiRamseyNumber_le

private lemma not_isGallaiRamsey_completeBipartiteGraph_fin_one_zero {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 0)).IsGallaiRamsey (Fin r)
      (completeBipartiteGraph (Fin 1) (Fin p)) (completeBipartiteGraph (Fin 1) (Fin q)) := by
  intro hGR
  let C : (completeBipartiteGraph (Fin 1) (Fin 0)).EdgeLabeling (Fin r) := fun e ↦
    False.elim <| by
      obtain ⟨_, b, _⟩ := exists_inl_inr_of_mem_edgeSet_completeBipartiteGraph e.property
      exact Fin.elim0 b
  rcases hGR C with ⟨f, -⟩ | ⟨_, ⟨f⟩⟩ <;>
    { have hle := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_sum, Fintype.card_fin] at hle
      omega }

private lemma card_le_of_forall_div_eq {m b c : ℕ} (hb : 0 < b) {S : Finset (Fin m)}
    (hdiv : ∀ x ∈ S, x.val / b = c) : #S ≤ b := by
  let φ : S → Fin b := fun x ↦
    ⟨x.val.val - c * b, by
      have hd := hdiv x.val x.property
      have hlt_mod := Nat.mod_lt x.val.val hb
      have hdecomp := (Nat.div_add_mod x.val.val b).symm
      rw [hd, mul_comm] at hdecomp
      omega⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    apply Subtype.ext; apply Fin.ext
    have hd₁ := hdiv x₁.val x₁.property
    have hd₂ := hdiv x₂.val x₂.property
    have hdec₁ := (Nat.div_add_mod x₁.val.val b).symm
    have hdec₂ := (Nat.div_add_mod x₂.val.val b).symm
    rw [hd₁, mul_comm] at hdec₁
    rw [hd₂, mul_comm] at hdec₂
    have hval : x₁.val.val - c * b = x₂.val.val - c * b := congrArg Fin.val hEq
    omega
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj

/-- Exact finite-palette star Gallai–Ramsey threshold: for all `1 ≤ p`, `1 ≤ q`, and `r, n : ℕ`,
`completeBipartiteGraph (Fin 1) (Fin n)` is `Fin r`-Gallai–Ramsey for `(K_{1, p}, K_{1, q})` if and
only if `min r (p - 1) * (q - 1) + 1 ≤ n`. -/
theorem isGallaiRamsey_completeBipartiteGraph_fin_one_fin_iff {p q r n : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsGallaiRamsey (Fin r)
      (completeBipartiteGraph (Fin 1) (Fin p)) (completeBipartiteGraph (Fin 1) (Fin q)) ↔
      min r (p - 1) * (q - 1) + 1 ≤ n := by
  refine ⟨?_, ?_⟩
  · contrapose!
    intro hlt hGR
    by_cases hk0 : min r (p - 1) = 0
    · rw [hk0, zero_mul] at hlt
      obtain rfl : n = 0 := by omega
      exact not_isGallaiRamsey_completeBipartiteGraph_fin_one_zero hp hq hGR
    by_cases hq1 : q = 1
    · rw [hq1, Nat.sub_self, mul_zero] at hlt
      obtain rfl : n = 0 := by omega
      exact not_isGallaiRamsey_completeBipartiteGraph_fin_one_zero hp hq hGR
    let k : ℕ := min r (p - 1)
    let m : ℕ := k * (q - 1)
    have hnm : n ≤ m := Nat.le_of_lt_succ hlt
    have hsub : completeBipartiteGraph (Fin 1) (Fin n) ⊑
        completeBipartiteGraph (Fin 1) (Fin m) :=
      ⟨copyCompleteBipartiteOfEmbeddings (Function.Embedding.refl _) (Fin.castLEEmb hnm)⟩
    have hGR_m := hsub.isGallaiRamsey hGR
    let C₀ : (completeBipartiteGraph (Fin 1) (Fin m)).EdgeLabeling (Fin k) :=
      EdgeLabeling.mk
        (fun x y hxy ↦
          match x, y with
          | .inl _, .inr j => ⟨j.val / (q -
              1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.isLt)⟩
          | .inr j, .inl _ => ⟨j.val / (q -
              1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.isLt)⟩
          | .inl _, .inl _ => False.elim (by simp at hxy)
          | .inr _, .inr _ => False.elim (by simp at hxy))
        (by rintro (a | i) (b | j) hxy <;> simp at hxy <;> rfl)
    have hkr : k ≤ r := min_le_left r (p - 1)
    let C : (completeBipartiteGraph (Fin 1) (Fin m)).EdgeLabeling (Fin r) :=
      C₀.compRight (Fin.castLEEmb hkr)
    rcases hGR_m C with hrain | hmono
    · obtain ⟨f, hf⟩ :=
        (EdgeLabeling.hasRainbowCopy_compRight_iff (Fin.castLEEmb hkr).injective).mp hrain
      let ψ : Fin p → Fin k := fun j ↦
        C₀.pullback f.toHom ⟨s(Sum.inl 0, Sum.inr j), completeBipartiteGraph_adj_inl_inr 0 j⟩
      have hψ : Function.Injective ψ := fun j₁ j₂ hEq ↦ by
        have he := congrArg Subtype.val (hf hEq)
        rw [Sym2.eq_iff] at he
        rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Sum.inr.inj h2
        · cases h1
      have hcard := Fintype.card_le_of_injective ψ hψ
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      have hkp : k ≤ p - 1 := min_le_right r (p - 1)
      omega
    · rw [EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff le_rfl hq] at hmono
      rcases hmono with ⟨c, ⟨s, t, hs, ht, hcol⟩ | ⟨s, _, hs, _, _⟩⟩
      · have hs0 : (0 : Fin 1) ∈ s := by
          obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #s)
          rwa [Subsingleton.elim u 0] at hu
        have hdiv (j : Fin m) (hj : j ∈ t) : j.val / (q - 1) = c.val := by
          simpa [C, C₀, EdgeLabeling.get_mk] using congrArg Fin.val (hcol 0 hs0 j hj)
        have hcard_t := card_le_of_forall_div_eq (by omega : 0 < q - 1) hdiv
        omega
      · have hs_le : #s ≤ 1 := by simpa using s.card_le_univ
        omega
  · intro hn C
    by_cases hr0 : r = 0
    · subst hr0
      have hn1 : 1 ≤ n := by omega
      exact Fin.elim0
        (C.get (.inl 0) (.inr ⟨0, hn1⟩) (completeBipartiteGraph_adj_inl_inr 0 ⟨0, hn1⟩))
    by_cases hq1 : q = 1
    · subst hq1
      have hn1 : 1 ≤ n := by omega
      let c₀ : Fin r :=
        C.get (.inl 0) (.inr ⟨0, hn1⟩) (completeBipartiteGraph_adj_inl_inr 0 ⟨0, hn1⟩)
      refine Or.inr (EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_of_finset
        c₀ {0} {⟨0, hn1⟩} (by simp) (by simp) ?_)
      intro u hu v hv
      obtain rfl : u = 0 := mem_singleton.mp hu
      obtain rfl : v = ⟨0, hn1⟩ := mem_singleton.mp hv
      rfl
    by_cases hrp : p - 1 ≤ r
    · rw [min_eq_right hrp] at hn
      exact isGallaiRamsey_completeBipartiteGraph_fin_one_of_le hn C
    · rw [min_eq_left (le_of_not_ge hrp)] at hn
      let φ : Fin n → Fin r := fun j ↦
        C.get (.inl 0) (.inr j) (completeBipartiteGraph_adj_inl_inr 0 j)
      have hpart : ∑ c : Fin r, #(univ.filter (fun j : Fin n ↦ φ j = c)) = n := by
        rw [← card_biUnion (fun c₁ _ c₂ _ hne ↦ disjoint_filter.mpr
          fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))]
        have huniv : univ.biUnion (fun c : Fin r ↦ univ.filter (fun j : Fin n ↦ φ j = c)) = univ :=
          by ext j; simp
        rw [huniv, card_univ, Fintype.card_fin]
      have hsum_lt : ∑ _c : Fin r, (q - 1) <
          ∑ c : Fin r, #(univ.filter (fun j : Fin n ↦ φ j = c)) := by
        rw [hpart, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega
      obtain ⟨c, -, hc_lt⟩ := exists_lt_of_sum_lt hsum_lt
      obtain ⟨t, ht_sub, ht_card⟩ :=
        exists_subset_card_eq (show q ≤ #(univ.filter (fun j : Fin n ↦ φ j = c)) by omega)
      refine Or.inr (EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_of_finset
        c {0} t (by simp) ht_card ?_)
      intro u hu v hv
      obtain rfl : u = 0 := mem_singleton.mp hu
      exact (mem_filter.mp (ht_sub hv)).2

/-- Sharpness of the Eroh–Oellermann star Gallai–Ramsey theorem: for all `1 ≤ p`, `1 ≤ q`, and
`p - 1 ≤ r`, `completeBipartiteGraph (Fin 1) (Fin ((p - 1) * (q - 1)))` is not `Fin r`-Gallai–Ramsey
for `(completeBipartiteGraph (Fin 1) (Fin p), completeBipartiteGraph (Fin 1) (Fin q))`. -/
theorem not_isGallaiRamsey_completeBipartiteGraph_fin_one {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : p - 1 ≤ r) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin ((p - 1) * (q - 1)))).IsGallaiRamsey (Fin r)
      (completeBipartiteGraph (Fin 1) (Fin p)) (completeBipartiteGraph (Fin 1) (Fin q)) := by
  rw [isGallaiRamsey_completeBipartiteGraph_fin_one_fin_iff hp hq, min_eq_right hr]
  omega

/-- Sharpness of the star Gallai–Ramsey theorem formulated on `SimpleGraph.starGraph`: for all
`1 ≤ p`, `1 ≤ q`, and `p - 1 ≤ r`, `starGraph (0 : Fin ((p - 1) * (q - 1) + 1))` is not
`Fin r`-Gallai–Ramsey for `(starGraph (0 : Fin (p + 1)), starGraph (0 : Fin (q + 1)))`. -/
theorem not_isGallaiRamsey_starGraph {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : p - 1 ≤ r) :
    ¬ (starGraph (0 : Fin ((p - 1) * (q - 1) + 1))).IsGallaiRamsey (Fin r)
      (starGraph (0 : Fin (p + 1))) (starGraph (0 : Fin (q + 1))) := by
  rw [← (completeBipartiteGraphFinOneIsoStarGraph ((p - 1) * (q - 1))).isGallaiRamsey_iff,
    ← isGallaiRamsey_iff_of_target_iso
      (completeBipartiteGraphFinOneIsoStarGraph p)
      (completeBipartiteGraphFinOneIsoStarGraph q)]
  exact not_isGallaiRamsey_completeBipartiteGraph_fin_one hp hq hr

/-- Balanced complete bipartite linear-in-`r` lower-bound obstruction: for all `2 ≤ s`, `s ≤ t`,
and `r : ℕ`, coloring edges of `completeBipartiteGraph (Fin ((s - 1) * r)) (Fin ((s - 1) * r))`
by dividing the left part into `r` blocks of size `s - 1` avoids both rainbow and monochromatic
copies of `completeBipartiteGraph (Fin s) (Fin t)`. -/
theorem not_isGallaiRamsey_completeBipartiteGraph_mul {s t r : ℕ}
    (hs : 2 ≤ s) (hst : s ≤ t) :
    ¬ (completeBipartiteGraph (Fin ((s - 1) * r)) (Fin ((s - 1) * r))).IsGallaiRamsey (Fin r)
      (completeBipartiteGraph (Fin s) (Fin t)) (completeBipartiteGraph (Fin s) (Fin t)) := by
  intro hGR
  by_cases hr0 : r = 0
  · subst hr0
    let C : (completeBipartiteGraph (Fin ((s - 1) * 0))
        (Fin ((s - 1) * 0))).EdgeLabeling (Fin 0) := fun e ↦
      False.elim <| by
        obtain ⟨a, _, _⟩ := exists_inl_inr_of_mem_edgeSet_completeBipartiteGraph e.property
        exact Fin.elim0 (Fin.cast (Nat.mul_zero _) a)
    rcases hGR C with ⟨f, -⟩ | ⟨c, -⟩
    · exact Fin.elim0 ((f (.inl ⟨0, by omega⟩)).elim (Fin.cast (Nat.mul_zero _))
        (Fin.cast (Nat.mul_zero _)))
    · exact Fin.elim0 c
  let m : ℕ := (s - 1) * r
  let C : (completeBipartiteGraph (Fin m) (Fin m)).EdgeLabeling (Fin r) :=
    EdgeLabeling.mk
      (fun x y hxy ↦
        match x, y with
        | .inl i, .inr _ => ⟨i.val / (s - 1), Nat.div_lt_of_lt_mul i.isLt⟩
        | .inr _, .inl i => ⟨i.val / (s - 1), Nat.div_lt_of_lt_mul i.isLt⟩
        | .inl _, .inl _ => False.elim (by simp at hxy)
        | .inr _, .inr _ => False.elim (by simp at hxy))
      (by rintro (a | i) (b | j) hxy <;> simp at hxy <;> rfl)
  have hs1 : 1 ≤ s := by omega
  have ht1 : 1 ≤ t := by omega
  rcases hGR C with hrain | hmono
  · rw [EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_iff hs1 ht1] at hrain
    have hkill {A B : Finset (Fin m)} (hA : 1 ≤ #A) (hB : 2 ≤ #B)
        (hdist : ∀ ⦃u₁ v₁ u₂ v₂ : Fin m⦄,
          u₁ ∈ A → v₁ ∈ B → u₂ ∈ A → v₂ ∈ B → (u₁, v₁) ≠ (u₂, v₂) →
            C.get (.inl u₁) (.inr v₁) (completeBipartiteGraph_adj_inl_inr u₁ v₁) ≠
              C.get (.inl u₂) (.inr v₂) (completeBipartiteGraph_adj_inl_inr u₂ v₂)) : False := by
      obtain ⟨u, hu⟩ := card_pos.mp hA
      obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := one_lt_card.mp hB
      exact hdist hu hv₁ hu hv₂ (fun hEq ↦ hvne (Prod.mk.inj hEq).2) rfl
    rcases hrain with ⟨A, B, hA, hB, hdist⟩ | ⟨A, B, hA, hB, hdist⟩
    · exact hkill (by omega) (by omega) hdist
    · exact hkill (by omega) (by omega) hdist
  · rw [EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff hs1 ht1] at hmono
    have hkill (c : Fin r) {A B : Finset (Fin m)} (hA : s ≤ #A) (hB : 1 ≤ #B)
        (hcol : ∀ u ∈ A, ∀ v ∈ B,
          C.get (.inl u) (.inr v) (completeBipartiteGraph_adj_inl_inr u v) = c) : False := by
      obtain ⟨v₀, hv₀⟩ := card_pos.mp hB
      have hdiv (u : Fin m) (hu : u ∈ A) : u.val / (s - 1) = c.val := by
        simpa [C, EdgeLabeling.get_mk] using congrArg Fin.val (hcol u hu v₀ hv₀)
      have hcard_A := card_le_of_forall_div_eq (by omega : 0 < s - 1) hdiv
      omega
    rcases hmono with ⟨c, ⟨A, B, hA, hB, hcol⟩ | ⟨A, B, hA, hB, hcol⟩⟩
    · exact hkill c (by omega) (by omega) hcol
    · exact hkill c (by omega) (by omega) hcol

/-- Positive benchmark witness: `completeBipartiteGraph (Fin 1) (Fin 5)` is `Fin 2`-Gallai–Ramsey
for `(completeBipartiteGraph (Fin 1) (Fin 3), completeBipartiteGraph (Fin 1) (Fin 3))`. -/
theorem isGallaiRamsey_completeBipartiteGraph_one_five_three_three :
    (completeBipartiteGraph (Fin 1) (Fin 5)).IsGallaiRamsey (Fin 2)
      (completeBipartiteGraph (Fin 1) (Fin 3)) (completeBipartiteGraph (Fin 1) (Fin 3)) :=
  isGallaiRamsey_completeBipartiteGraph_fin_one (Fin 2) 3 3

/-- Negative benchmark witness: `completeBipartiteGraph (Fin 1) (Fin 4)` is not
`Fin 2`-Gallai–Ramsey for
`(completeBipartiteGraph (Fin 1) (Fin 3), completeBipartiteGraph (Fin 1) (Fin 3))`. -/
theorem not_isGallaiRamsey_completeBipartiteGraph_one_four_three_three :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsGallaiRamsey (Fin 2)
      (completeBipartiteGraph (Fin 1) (Fin 3)) (completeBipartiteGraph (Fin 1) (Fin 3)) :=
  not_isGallaiRamsey_completeBipartiteGraph_fin_one
    (p := 3) (q := 3) (r := 2) (by decide) (by decide) (by decide)

/-- Negative benchmark witness: `completeBipartiteGraph (Fin 2) (Fin 2)` ($C_4$) is not
`Fin 2`-Gallai–Ramsey for `(K_{2, 2}, K_{2, 2})`. -/
theorem not_isGallaiRamsey_completeBipartiteGraph_two_two_fin_two :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsGallaiRamsey (Fin 2)
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  not_isGallaiRamsey_completeBipartiteGraph_mul (s := 2) (t := 2) (r := 2) (by decide) (by decide)

end StarGallaiRamsey

end SimpleGraph
