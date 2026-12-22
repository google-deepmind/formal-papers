module

public import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
public import PaperLib.Combinatorics.HereditaryGraph.GyarfasSumner
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import Mathlib.Combinatorics.Pigeonhole

/-!
# Bicoloured Subgraphs, Monochromatic Clique Covers, and the Multicolour $p$-Split Theorem

This module develops reusable theory of bicoloured induced subgraphs in edge-labeled
complete graphs, monochromatic cliques and clique covers, complete-multipartite reductions to
disjoint unions of cliques $n K_l$, multicolour Ramsey and bipartite Ramsey extraction, and the
multicolour Chudnovsky–Scott–Seymour $p$-split theorem (arising from Chudnovsky–Scott–Seymour,
*Excluding pairs of graphs*, JCTB 2014).

## Main declarations

- **Bicoloured induced copies in edge-labeled complete graphs**:
  `SimpleGraph.EdgeLabeling.induceTop`, `SimpleGraph.EdgeLabeling.IsBicolouredEmbedding`,
  `SimpleGraph.EdgeLabeling.HasBicolouredIndCopy`, `SimpleGraph.EdgeLabeling.IsBicolouredIndFree`,
  `SimpleGraph.EdgeLabeling.toComplLabelGraph`,
  `SimpleGraph.EdgeLabeling.hasBicolouredIndCopy_iff_hasMonochromaticIndCopy_toComplLabelGraph`,
  `SimpleGraph.EdgeLabeling.isBicolouredIndFree_iff_not_hasMonochromaticIndCopy_toComplLabelGraph`.
- **Monochromatic cliques and covers**:
  `SimpleGraph.EdgeLabeling.IsMonochromaticClique`,
  `SimpleGraph.EdgeLabeling.HasMonochromaticCliqueCoverLE`,
  `SimpleGraph.EdgeLabeling.maxMonochromaticCliqueNum`,
  `SimpleGraph.EdgeLabeling.HasMonochromaticCliqueCoverLE.of_colorable_compl_labelGraph`,
  `SimpleGraph.EdgeLabeling.HasMonochromaticCliqueCoverLE.natCard_le_mul_maxMonochromaticCliqueNum`,
  `SimpleGraph.EdgeLabeling.hasMonochromaticCliqueCoverLE_fin_two_iff_hasCochromaticNumberLE`.
- **Complete multipartite graphs and `disjCliques`**:
  `SimpleGraph.IsCompleteMultipartite.compl_isIndContained_disjCliques`,
  `SimpleGraph.EdgeLabeling.IsBicolouredIndFree.disjCliques_of_isCompleteMultipartite`.
- **Multicolour Ramsey, bipartite Ramsey, and `disjCliques` reduction**:
  `SimpleGraph.exists_multicolour_ramsey_clique`,
  `SimpleGraph.exists_bipartite_ramsey_rect`,
  `SimpleGraph.exists_disjCliques_free_labelGraph_of_bicoloured_free`.
- **Multicolour Chudnovsky–Scott–Seymour $p$-split theorem**:
  `SimpleGraph.exists_multicolour_split_of_bicoloured_disjCliques_free`,
  `SimpleGraph.hasMonochromaticCliqueCoverLE_of_multicolour_split`.
- **Nontrivial positive and negative witnesses**:
  `SimpleGraph.isBicolouredIndFree_cycleGraph_four_disjCliques_two_two`,
  `SimpleGraph.not_isBicolouredIndFree_cycleGraph_four_disjCliques_two_two_swap`,
  `SimpleGraph.hasMonochromaticCliqueCoverLE_two_pathGraph_three`,
  `SimpleGraph.not_hasMonochromaticCliqueCoverLE_one_pathGraph_three`,
  `SimpleGraph.maxMonochromaticCliqueNum_toTopEdgeLabeling_pathGraph_three`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Trees and near-linear stable sets*, arXiv:2409.09397
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Bicoloured Induced Copies in Edge-Labeled Complete Graphs -/

namespace EdgeLabeling

section BicolouredIndCopy

variable {V V₁ V₂ W W₁ W₂ κ κ₁ κ₂ : Type*}

/-- Restriction of a complete-graph edge labeling `c : (⊤ : SimpleGraph V).EdgeLabeling κ` to a
vertex subset `s : Set V` as a complete-graph edge labeling on `s`. -/
def induceTop (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (s : Set V) :
    (⊤ : SimpleGraph s).EdgeLabeling κ :=
  TopEdgeLabeling.pullback c (Function.Embedding.subtype (· ∈ s))

lemma induceTop_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (s : Set V) :
    c.induceTop s = TopEdgeLabeling.pullback c (Function.Embedding.subtype (· ∈ s)) := rfl

@[simp, grind =]
lemma get_induceTop (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (s : Set V) (u v : s) (h : u ≠ v) :
    (c.induceTop s).get u v h = c.get u.val v.val (Subtype.coe_ne_coe.mpr h) := rfl

@[simp, grind =]
lemma labelGraph_induceTop (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (s : Set V) (a : κ) :
    (c.induceTop s).labelGraph a = (c.labelGraph a).induce s := by
  ext u v
  simp only [TopEdgeLabeling.labelGraph_adj, induce_adj, get_induceTop]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨Subtype.coe_ne_coe.mpr h, hc⟩,
    fun ⟨h, hc⟩ ↦ ⟨Subtype.coe_ne_coe.mp h, hc⟩⟩

/-- An injection `f : W ↪ V` is an **`(a, b)`-bicoloured embedding** of `H` into a
complete-graph edge labeling `c : (⊤ : SimpleGraph V).EdgeLabeling κ` if every edge of `H` maps
to an edge of color `a` and every non-edge of `H` between distinct vertices maps to an edge of
color `b`. -/
def IsBicolouredEmbedding (c : (⊤ : SimpleGraph V).EdgeLabeling κ) {H : SimpleGraph W}
    (a b : κ) (f : W ↪ V) : Prop :=
  ∀ ⦃u v : W⦄ (huv : u ≠ v),
    (H.Adj u v → c.get (f u) (f v) (f.injective.ne huv) = a) ∧
    (¬ H.Adj u v → c.get (f u) (f v) (f.injective.ne huv) = b)

lemma isBicolouredEmbedding_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) {H : SimpleGraph W}
    (a b : κ) (f : W ↪ V) :
    c.IsBicolouredEmbedding (H := H) a b f ↔
      ∀ ⦃u v : W⦄ (huv : u ≠ v),
        (H.Adj u v → c.get (f u) (f v) (f.injective.ne huv) = a) ∧
        (¬ H.Adj u v → c.get (f u) (f v) (f.injective.ne huv) = b) := Iff.rfl

@[simp, grind =]
lemma isBicolouredEmbedding_compl_iff (c : (⊤ : SimpleGraph V).EdgeLabeling κ) {H : SimpleGraph W}
    (a b : κ) (f : W ↪ V) :
    c.IsBicolouredEmbedding (H := Hᶜ) a b f ↔ c.IsBicolouredEmbedding (H := H) b a f := by
  refine forall₃_congr fun u v huv ↦ ?_
  simp only [compl_adj, huv, ne_eq, not_false_eq_true, true_and, not_not, and_comm]

lemma IsBicolouredEmbedding.comp_right {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {a b : κ} {f : W₂ ↪ V}
    (hf : c.IsBicolouredEmbedding (H := H₂) a b f) (g : H₁ ↪g H₂) :
    c.IsBicolouredEmbedding (H := H₁) a b (g.toEmbedding.trans f) := by
  intro u v huv
  have hguv : g u ≠ g v := g.injective.ne huv
  have hspec := hf hguv
  exact ⟨fun hadj ↦ hspec.1 (g.map_adj_iff.mpr hadj),
    fun hnadj ↦ hspec.2 (fun h ↦ hnadj (g.map_adj_iff.mp h))⟩

lemma isBicolouredEmbedding_pullback_iff {c : (⊤ : SimpleGraph V₂).EdgeLabeling κ}
    {H : SimpleGraph W} (g : V₁ ↪ V₂) (a b : κ) (f : W ↪ V₁) :
    (TopEdgeLabeling.pullback c g).IsBicolouredEmbedding (H := H) a b f ↔
      c.IsBicolouredEmbedding (H := H) a b (f.trans g) := Iff.rfl

lemma isBicolouredEmbedding_induceTop_iff {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H : SimpleGraph W} (s : Set V) (a b : κ) (f : W ↪ s) :
    (c.induceTop s).IsBicolouredEmbedding (H := H) a b f ↔
      c.IsBicolouredEmbedding (H := H) a b (f.trans (Function.Embedding.subtype (· ∈ s))) :=
  Iff.rfl

lemma IsBicolouredEmbedding.compRight {c : (⊤ : SimpleGraph V).EdgeLabeling κ₁}
    {H : SimpleGraph W} {a b : κ₁} {f : W ↪ V}
    (hf : c.IsBicolouredEmbedding (H := H) a b f) (σ : κ₁ → κ₂) :
    (c.compRight σ).IsBicolouredEmbedding (H := H) (σ a) (σ b) f :=
  fun _ _ huv ↦ ⟨fun h ↦ congrArg σ ((hf huv).1 h), fun h ↦ congrArg σ ((hf huv).2 h)⟩

lemma isBicolouredEmbedding_compRight_iff_of_injective
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ₁} {H : SimpleGraph W} {σ : κ₁ → κ₂}
    (hσ : Function.Injective σ) (a b : κ₁) (f : W ↪ V) :
    (c.compRight σ).IsBicolouredEmbedding (H := H) (σ a) (σ b) f ↔
      c.IsBicolouredEmbedding (H := H) a b f :=
  ⟨fun hf _ _ huv ↦ ⟨fun h ↦ hσ ((hf huv).1 h), fun h ↦ hσ ((hf huv).2 h)⟩,
    fun hf ↦ hf.compRight σ⟩

/-- A complete-graph edge labeling `c : (⊤ : SimpleGraph V).EdgeLabeling κ` contains an
**`(a, b)`-bicoloured induced copy** of `H` if there exists an `(a, b)`-bicoloured embedding
`f : W ↪ V` of `H` into `c`. -/
def HasBicolouredIndCopy (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W)
    (a b : κ) : Prop :=
  ∃ f : W ↪ V, c.IsBicolouredEmbedding (H := H) a b f

lemma hasBicolouredIndCopy_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W)
    (a b : κ) :
    c.HasBicolouredIndCopy H a b ↔ ∃ f : W ↪ V, c.IsBicolouredEmbedding (H := H) a b f := Iff.rfl

@[simp, grind =]
lemma hasBicolouredIndCopy_compl_iff (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W)
    (a b : κ) :
    c.HasBicolouredIndCopy Hᶜ a b ↔ c.HasBicolouredIndCopy H b a :=
  exists_congr fun f ↦ isBicolouredEmbedding_compl_iff c a b f

lemma HasBicolouredIndCopy.mono_left {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {a b : κ}
    (h : c.HasBicolouredIndCopy H₂ a b) (hsub : H₁ ⊴ H₂) :
    c.HasBicolouredIndCopy H₁ a b := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g⟩ := hsub
  exact ⟨g.toEmbedding.trans f, hf.comp_right g⟩

lemma HasBicolouredIndCopy.of_pullback {c : (⊤ : SimpleGraph V₂).EdgeLabeling κ}
    {H : SimpleGraph W} {a b : κ} {g : V₁ ↪ V₂}
    (h : (TopEdgeLabeling.pullback c g).HasBicolouredIndCopy H a b) :
    c.HasBicolouredIndCopy H a b := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans g, (isBicolouredEmbedding_pullback_iff g a b f).mp hf⟩

lemma HasBicolouredIndCopy.of_induceTop {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H : SimpleGraph W} {a b : κ} {s : Set V}
    (h : (c.induceTop s).HasBicolouredIndCopy H a b) :
    c.HasBicolouredIndCopy H a b :=
  h.of_pullback

lemma HasBicolouredIndCopy.compRight {c : (⊤ : SimpleGraph V).EdgeLabeling κ₁}
    {H : SimpleGraph W} {a b : κ₁} (h : c.HasBicolouredIndCopy H a b) (σ : κ₁ → κ₂) :
    (c.compRight σ).HasBicolouredIndCopy H (σ a) (σ b) :=
  let ⟨f, hf⟩ := h; ⟨f, hf.compRight σ⟩

lemma HasBicolouredIndCopy.isIndContained_labelGraph {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H : SimpleGraph W} {a b : κ} (hab : a ≠ b) (h : c.HasBicolouredIndCopy H a b) :
    H ⊴ c.labelGraph a := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨f, fun {u v} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩⟩⟩
  · obtain ⟨huv', hcol⟩ := (TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp hadj
    have huv : u ≠ v := fun h' ↦ huv' (congrArg f h')
    by_contra hna
    exact hab (hcol.symm.trans ((hf huv).2 hna))
  · exact (TopEdgeLabeling.labelGraph_adj (f u) (f v)).mpr
      ⟨f.injective.ne (H.ne_of_adj hadj), (hf (H.ne_of_adj hadj)).1 hadj⟩

lemma hasBicolouredIndCopy_congr_right (c : (⊤ : SimpleGraph V).EdgeLabeling κ)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (a b : κ) :
    c.HasBicolouredIndCopy H₁ a b ↔ c.HasBicolouredIndCopy H₂ a b :=
  ⟨fun h ↦ h.mono_left e.symm.isIndContained, fun h ↦ h.mono_left e.isIndContained⟩

lemma hasBicolouredIndCopy_pullback_equiv_iff (c : (⊤ : SimpleGraph V₂).EdgeLabeling κ)
    (e : V₁ ≃ V₂) (H : SimpleGraph W) (a b : κ) :
    (TopEdgeLabeling.pullback c e.toEmbedding).HasBicolouredIndCopy H a b ↔
      c.HasBicolouredIndCopy H a b := by
  refine ⟨fun h ↦ h.of_pullback, fun ⟨f, hf⟩ ↦ ⟨f.trans e.symm.toEmbedding, fun u v huv ↦ ?_⟩⟩
  have h1 : e (e.symm (f u)) = f u := e.apply_symm_apply (f u)
  have h2 : e (e.symm (f v)) = f v := e.apply_symm_apply (f v)
  have heq : (TopEdgeLabeling.pullback c e.toEmbedding).get
      ((f.trans e.symm.toEmbedding) u) ((f.trans e.symm.toEmbedding) v)
      ((f.trans e.symm.toEmbedding).injective.ne huv) =
      c.get (f u) (f v) (f.injective.ne huv) := by
    change c ⟨s(e (e.symm (f u)), e (e.symm (f v))), _⟩ = c ⟨s(f u, f v), _⟩
    congr 1; exact Subtype.ext (by simp [h1, h2])
  exact ⟨fun hadj ↦ heq.trans ((hf huv).1 hadj), fun hnadj ↦ heq.trans ((hf huv).2 hnadj)⟩

lemma hasBicolouredIndCopy_compRight_equiv_iff (c : (⊤ : SimpleGraph V).EdgeLabeling κ₁)
    (e : κ₁ ≃ κ₂) (H : SimpleGraph W) (a b : κ₁) :
    (c.compRight e).HasBicolouredIndCopy H (e a) (e b) ↔ c.HasBicolouredIndCopy H a b :=
  exists_congr fun f ↦ isBicolouredEmbedding_compRight_iff_of_injective e.injective a b f

/-- Combined vertex-bijection, pattern-isomorphism, and palette-equivalence invariance of
`EdgeLabeling.HasBicolouredIndCopy`. -/
lemma hasBicolouredIndCopy_congr {c₁ : (⊤ : SimpleGraph V₁).EdgeLabeling κ₁}
    {c₂ : (⊤ : SimpleGraph V₂).EdgeLabeling κ₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eV : V₁ ≃ V₂) (eH : H₁ ≃g H₂) (eκ : κ₁ ≃ κ₂)
    (hc : ∀ (u v : V₁) (h : u ≠ v),
      eκ (c₁.get u v h) = c₂.get (eV u) (eV v) (eV.injective.ne h)) (a b : κ₁) :
    c₁.HasBicolouredIndCopy H₁ a b ↔ c₂.HasBicolouredIndCopy H₂ (eκ a) (eκ b) := by
  have heq : c₁.compRight eκ = TopEdgeLabeling.pullback c₂ eV.toEmbedding :=
    EdgeLabeling.ext_get hc
  rw [← hasBicolouredIndCopy_congr_right c₂ eH (eκ a) (eκ b),
    ← hasBicolouredIndCopy_pullback_equiv_iff c₂ eV H₁ (eκ a) (eκ b), ← heq,
    hasBicolouredIndCopy_compRight_equiv_iff c₁ eκ H₁ a b]

/-- A complete-graph edge labeling `c : (⊤ : SimpleGraph V).EdgeLabeling κ` is
**`(a, b)`-bicoloured induced-`H`-free** if it contains no `(a, b)`-bicoloured induced copy of
`H`. -/
def IsBicolouredIndFree (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W)
    (a b : κ) : Prop :=
  ¬ c.HasBicolouredIndCopy H a b

lemma isBicolouredIndFree_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W)
    (a b : κ) :
    c.IsBicolouredIndFree H a b ↔ ¬ c.HasBicolouredIndCopy H a b := Iff.rfl

@[simp, grind =]
lemma isBicolouredIndFree_iff (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W)
    (a b : κ) :
    c.IsBicolouredIndFree H a b ↔ ∀ f : W ↪ V, ¬ c.IsBicolouredEmbedding (H := H) a b f := by
  simp only [isBicolouredIndFree_def, hasBicolouredIndCopy_def, not_exists]

@[grind =]
lemma isBicolouredIndFree_compl_iff (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W)
    (a b : κ) :
    c.IsBicolouredIndFree Hᶜ a b ↔ c.IsBicolouredIndFree H b a :=
  not_congr (hasBicolouredIndCopy_compl_iff c H a b)

lemma IsBicolouredIndFree.mono_right {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {a b : κ}
    (hc : c.IsBicolouredIndFree H₁ a b) (hsub : H₁ ⊴ H₂) :
    c.IsBicolouredIndFree H₂ a b :=
  fun h ↦ hc (h.mono_left hsub)

lemma IsBicolouredIndFree.pullback {c : (⊤ : SimpleGraph V₂).EdgeLabeling κ}
    {H : SimpleGraph W} {a b : κ} (hc : c.IsBicolouredIndFree H a b) (g : V₁ ↪ V₂) :
    (TopEdgeLabeling.pullback c g).IsBicolouredIndFree H a b :=
  fun h ↦ hc h.of_pullback

lemma IsBicolouredIndFree.induce {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H : SimpleGraph W} {a b : κ} (hc : c.IsBicolouredIndFree H a b) (s : Set V) :
    (c.induceTop s).IsBicolouredIndFree H a b :=
  hc.pullback (Function.Embedding.subtype (· ∈ s))

lemma isBicolouredIndFree_congr_right (c : (⊤ : SimpleGraph V).EdgeLabeling κ)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (a b : κ) :
    c.IsBicolouredIndFree H₁ a b ↔ c.IsBicolouredIndFree H₂ a b :=
  not_congr (hasBicolouredIndCopy_congr_right c e a b)

/-- Combined vertex-bijection, pattern-isomorphism, and palette-equivalence invariance of
`EdgeLabeling.IsBicolouredIndFree`. -/
lemma isBicolouredIndFree_congr {c₁ : (⊤ : SimpleGraph V₁).EdgeLabeling κ₁}
    {c₂ : (⊤ : SimpleGraph V₂).EdgeLabeling κ₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eV : V₁ ≃ V₂) (eH : H₁ ≃g H₂) (eκ : κ₁ ≃ κ₂)
    (hc : ∀ (u v : V₁) (h : u ≠ v),
      eκ (c₁.get u v h) = c₂.get (eV u) (eV v) (eV.injective.ne h)) (a b : κ₁) :
    c₁.IsBicolouredIndFree H₁ a b ↔ c₂.IsBicolouredIndFree H₂ (eκ a) (eκ b) :=
  not_congr (hasBicolouredIndCopy_congr eV eH eκ hc a b)

/-- Restriction of a complete-graph edge labeling `c : (⊤ : SimpleGraph V).EdgeLabeling κ` to the
non-`b`-edge graph `(c.labelGraph b)ᶜ`. -/
def toComplLabelGraph (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (b : κ) :
    (c.labelGraph b)ᶜ.EdgeLabeling κ :=
  c.pullback (⟨id, fun {_ _} h ↦ h.1⟩ : (c.labelGraph b)ᶜ →g (⊤ : SimpleGraph V))

lemma toComplLabelGraph_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (b : κ) :
    c.toComplLabelGraph b =
      c.pullback (⟨id, fun {_ _} h ↦ h.1⟩ : (c.labelGraph b)ᶜ →g (⊤ : SimpleGraph V)) := rfl

@[simp, grind =]
lemma get_toComplLabelGraph (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (b : κ)
    (u v : V) (h : (c.labelGraph b)ᶜ.Adj u v) :
    (c.toComplLabelGraph b).get u v h = c.get u v h.1 := rfl

/-- Key bridge between bicoloured and monochromatic induced copies: for distinct colors `a ≠ b`,
a complete-graph edge labeling `c` contains an `(a, b)`-bicoloured induced copy of `H` if and only
if the restricted edge labeling `c.toComplLabelGraph b` on `(c.labelGraph b)ᶜ` contains a
color-`a` monochromatic induced copy of `H`. -/
theorem hasBicolouredIndCopy_iff_hasMonochromaticIndCopy_toComplLabelGraph
    (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W) {a b : κ} (hab : a ≠ b) :
    c.HasBicolouredIndCopy H a b ↔ (c.toComplLabelGraph b).HasMonochromaticIndCopy H a := by
  constructor
  · rintro ⟨f, hf⟩
    let f' : H ↪g (c.labelGraph b)ᶜ :=
      ⟨f, fun {u v} ↦ by
        simp only [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
        refine ⟨fun ⟨hne, hnb⟩ ↦ ?_, fun hadj ↦ ?_⟩
        · have huv : u ≠ v := fun h ↦ hne (congrArg f h)
          by_contra hna
          exact hnb hne ((hf huv).2 hna)
        · have huv : u ≠ v := H.ne_of_adj hadj
          exact ⟨f.injective.ne huv, fun _ hc ↦ hab ((hf huv).1 hadj |>.symm.trans hc)⟩⟩
    exact ⟨f', fun u v hadj ↦ (hf (H.ne_of_adj hadj)).1 hadj⟩
  · rintro ⟨f, hf⟩
    refine ⟨f.toEmbedding, fun u v huv ↦ ⟨fun hadj ↦ hf hadj, fun hnadj ↦ ?_⟩⟩
    have hna : ¬ (c.labelGraph b)ᶜ.Adj (f u) (f v) := fun h ↦ hnadj (f.map_adj_iff.mp h)
    rw [compl_adj] at hna
    push Not at hna
    obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp (hna (f.injective.ne huv))
    exact hcol

/-- Freeness dual of `hasBicolouredIndCopy_iff_hasMonochromaticIndCopy_toComplLabelGraph`. -/
theorem isBicolouredIndFree_iff_not_hasMonochromaticIndCopy_toComplLabelGraph
    (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (H : SimpleGraph W) {a b : κ} (hab : a ≠ b) :
    c.IsBicolouredIndFree H a b ↔ ¬ (c.toComplLabelGraph b).HasMonochromaticIndCopy H a :=
  not_congr (hasBicolouredIndCopy_iff_hasMonochromaticIndCopy_toComplLabelGraph c H hab)

end BicolouredIndCopy

/-! ### 2. Monochromatic Cliques, Clique Covers, and Maximum Monochromatic Clique Number -/

section MonochromaticCliqueCover

open Function

variable {V V₁ V₂ κ : Type*}

/-- A vertex subset `S` is a **monochromatic clique** of color `a` in `c` if it is a clique in
the monochromatic spanning subgraph `c.labelGraph a`. -/
def IsMonochromaticClique (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (a : κ) (S : Set V) : Prop :=
  (c.labelGraph a).IsClique S

lemma isMonochromaticClique_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (a : κ) (S : Set V) :
    c.IsMonochromaticClique a S ↔ (c.labelGraph a).IsClique S := Iff.rfl

@[simp, grind =]
lemma isMonochromaticClique_iff (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (a : κ) (S : Set V) :
    c.IsMonochromaticClique a S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ (h : u ≠ v), c.get u v h = a := by
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · exact ((TopEdgeLabeling.labelGraph_adj u v).mp (h hu hv huv)).2
  · exact (TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, h hu hv huv⟩

lemma IsMonochromaticClique.subset {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {a : κ}
    {S T : Set V} (h : c.IsMonochromaticClique a S) (hTS : T ⊆ S) :
    c.IsMonochromaticClique a T :=
  IsClique.subset hTS h

lemma isMonochromaticClique_empty (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (a : κ) :
    c.IsMonochromaticClique a ∅ :=
  (c.labelGraph a).isClique_empty

lemma isMonochromaticClique_singleton (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (a : κ) (v : V) :
    c.IsMonochromaticClique a {v} :=
  (c.labelGraph a).isClique_singleton v

lemma IsMonochromaticClique.of_induceTop {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {a : κ}
    {s : Set V} {U : Set s} (h : (c.induceTop s).IsMonochromaticClique a U) :
    c.IsMonochromaticClique a (Subtype.val '' U) := by
  rw [isMonochromaticClique_def, labelGraph_induceTop] at h
  exact isClique_induce_iff.mp h

lemma IsMonochromaticClique.preimage_pullback {c : (⊤ : SimpleGraph V₂).EdgeLabeling κ} {a : κ}
    {S : Set V₂} (h : c.IsMonochromaticClique a S) (g : V₁ ↪ V₂) :
    (TopEdgeLabeling.pullback c g).IsMonochromaticClique a (g ⁻¹' S) := by
  rw [isMonochromaticClique_iff] at h ⊢
  intro u hu v hv huv
  exact h hu hv (g.injective.ne huv)

/-- A complete-graph edge labeling `c` admits a **monochromatic clique cover** of size at most `n`
if `V` can be covered by `n` monochromatic cliques (possibly of distinct colors). -/
def HasMonochromaticCliqueCoverLE (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (n : ℕ) : Prop :=
  ∃ (P : Fin n → Set V) (col : Fin n → κ),
    (⋃ i, P i) = Set.univ ∧ ∀ i, c.IsMonochromaticClique (col i) (P i)

lemma hasMonochromaticCliqueCoverLE_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (n : ℕ) :
    c.HasMonochromaticCliqueCoverLE n ↔
      ∃ (P : Fin n → Set V) (col : Fin n → κ),
        (⋃ i, P i) = Set.univ ∧ ∀ i, c.IsMonochromaticClique (col i) (P i) := Iff.rfl

/-- `c.HasMonochromaticCliqueCoverLE n` is equivalent to the existence of a pairwise-disjoint
`n`-part monochromatic clique partition of `V`. -/
theorem hasMonochromaticCliqueCoverLE_iff_exists_disjoint
    (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (n : ℕ) :
    c.HasMonochromaticCliqueCoverLE n ↔
      ∃ (P : Fin n → Set V) (col : Fin n → κ),
        (⋃ i, P i) = Set.univ ∧ Pairwise (Disjoint on P) ∧
          ∀ i, c.IsMonochromaticClique (col i) (P i) := by
  refine ⟨fun ⟨P, col, hU, hP⟩ ↦ ?_, fun ⟨P, col, hU, _, hP⟩ ↦ ⟨P, col, hU, hP⟩⟩
  classical
  let Q : Fin n → Set V := fun i ↦ {v | v ∈ P i ∧ ∀ j : Fin n, j < i → v ∉ P j}
  refine ⟨Q, col, ?_, ?_, fun i ↦ (hP i).subset (fun _ hv ↦ hv.1)⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ v)
    let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ v ∈ P j)
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj hvj ↦
      absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)) (not_le.mpr hj)⟩
  · intro i j hij; change Disjoint (Q i) (Q j); rw [Set.disjoint_left]
    exact fun _ hvi hvj ↦
      (lt_or_gt_of_ne hij).elim (fun hlt ↦ hvj.2 i hlt hvi.1) (fun hgt ↦ hvi.2 j hgt hvj.1)

lemma HasMonochromaticCliqueCoverLE.mono_of_pos {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (h : c.HasMonochromaticCliqueCoverLE n₁) (hle : n₁ ≤ n₂) :
    c.HasMonochromaticCliqueCoverLE n₂ := by
  obtain ⟨P, col, hU, hP⟩ := h
  refine ⟨fun j ↦ if hj : j.val < n₁ then P ⟨j.val, hj⟩ else ∅,
    fun j ↦ if hj : j.val < n₁ then col ⟨j.val, hj⟩ else col ⟨0, hn₁⟩, ?_, fun j ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ v)
    exact ⟨Fin.castLE hle i, by simpa [i.isLt] using hi⟩
  · dsimp only; split_ifs with hj
    · exact hP ⟨j.val, hj⟩
    · exact c.isMonochromaticClique_empty _

lemma HasMonochromaticCliqueCoverLE.mono [Nonempty κ] {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {n₁ n₂ : ℕ} (h : c.HasMonochromaticCliqueCoverLE n₁) (hle : n₁ ≤ n₂) :
    c.HasMonochromaticCliqueCoverLE n₂ := by
  obtain ⟨P, col, hU, hP⟩ := h
  refine ⟨fun j ↦ if hj : j.val < n₁ then P ⟨j.val, hj⟩ else ∅,
    fun j ↦ if hj : j.val < n₁ then col ⟨j.val, hj⟩ else Classical.arbitrary κ, ?_, fun j ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ v)
    exact ⟨Fin.castLE hle i, by simpa [i.isLt] using hi⟩
  · dsimp only; split_ifs with hj
    · exact hP ⟨j.val, hj⟩
    · exact c.isMonochromaticClique_empty _

lemma HasMonochromaticCliqueCoverLE.pullback {c : (⊤ : SimpleGraph V₂).EdgeLabeling κ} {n : ℕ}
    (h : c.HasMonochromaticCliqueCoverLE n) (g : V₁ ↪ V₂) :
    (TopEdgeLabeling.pullback c g).HasMonochromaticCliqueCoverLE n :=
  let ⟨P, col, hU, hP⟩ := h
  ⟨fun i ↦ g ⁻¹' (P i), col, by rw [← Set.preimage_iUnion, hU, Set.preimage_univ],
    fun i ↦ (hP i).preimage_pullback g⟩

lemma HasMonochromaticCliqueCoverLE.induceTop {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {n : ℕ}
    (h : c.HasMonochromaticCliqueCoverLE n) (s : Set V) :
    (c.induceTop s).HasMonochromaticCliqueCoverLE n :=
  h.pullback (Function.Embedding.subtype (· ∈ s))

lemma HasMonochromaticCliqueCoverLE.add_of_union_eq_univ {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {S T : Set V} {n₁ n₂ : ℕ} (hST : S ∪ T = Set.univ)
    (hS : (c.induceTop S).HasMonochromaticCliqueCoverLE n₁)
    (hT : (c.induceTop T).HasMonochromaticCliqueCoverLE n₂) :
    c.HasMonochromaticCliqueCoverLE (n₁ + n₂) := by
  obtain ⟨P₁, col₁, hU₁, hP₁⟩ := hS
  obtain ⟨P₂, col₂, hU₂, hP₂⟩ := hT
  refine ⟨Fin.addCases (fun i ↦ Subtype.val '' (P₁ i)) (fun j ↦ Subtype.val '' (P₂ j)),
    Fin.addCases col₁ col₂, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases (hST.symm ▸ Set.mem_univ v : v ∈ S ∪ T) with hvS | hvT
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU₁.symm ▸ Set.mem_univ (⟨v, hvS⟩ : S))
      exact ⟨Fin.castAdd n₂ i, by
        simpa [Fin.addCases_left] using Set.mem_image_of_mem Subtype.val hi⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU₂.symm ▸ Set.mem_univ (⟨v, hvT⟩ : T))
      exact ⟨Fin.natAdd n₁ j, by
        simpa [Fin.addCases_right] using Set.mem_image_of_mem Subtype.val hj⟩
  · refine Fin.addCases
      (fun i ↦ by simpa [Fin.addCases_left] using (hP₁ i).of_induceTop)
      (fun j ↦ by simpa [Fin.addCases_right] using (hP₂ j).of_induceTop)

private lemma hasMonochromaticCliqueCoverLE_induceTop_union
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {S T : Set V} {n₁ n₂ : ℕ}
    (hS : (c.induceTop S).HasMonochromaticCliqueCoverLE n₁)
    (hT : (c.induceTop T).HasMonochromaticCliqueCoverLE n₂) :
    (c.induceTop (S ∪ T)).HasMonochromaticCliqueCoverLE (n₁ + n₂) := by
  let lift : ∀ U : Set V, {x : (S ∪ T : Set V) | x.val ∈ U} ↪ U := fun _ ↦
    ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
  have hpull : ∀ U : Set V,
      TopEdgeLabeling.pullback (c.induceTop U) (lift U) =
        (c.induceTop (S ∪ T)).induceTop {x | x.val ∈ U} := fun _ ↦
    EdgeLabeling.ext_get fun _ _ _ ↦ rfl
  exact HasMonochromaticCliqueCoverLE.add_of_union_eq_univ
    (S := {x | x.val ∈ S}) (T := {x | x.val ∈ T})
    (by ext ⟨x, hx⟩; simpa using hx)
    (hpull S ▸ hS.pullback (lift S)) (hpull T ▸ hT.pullback (lift T))

/-- Finite-union subadditivity of `HasMonochromaticCliqueCoverLE` on induced subsets. -/
lemma HasMonochromaticCliqueCoverLE.induceTop_biUnion {ι : Type*} (t : Finset ι)
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {S : ι → Set V} {n : ι → ℕ}
    (hS : ∀ i ∈ t, (c.induceTop (S i)).HasMonochromaticCliqueCoverLE (n i)) :
    (c.induceTop (⋃ i ∈ t, S i)).HasMonochromaticCliqueCoverLE (∑ i ∈ t, n i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨Fin.elim0, Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
    ext ⟨v, hv⟩; simp at hv
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat,
      show (⋃ i ∈ insert a t, S i) = S a ∪ (⋃ i ∈ t, S i) by ext v; simp]
    exact hasMonochromaticCliqueCoverLE_induceTop_union
      (hS a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

/-- Finite-union subadditivity of `HasMonochromaticCliqueCoverLE` for a finite cover of `V`. -/
lemma HasMonochromaticCliqueCoverLE.of_iUnion {ι : Type*} [Fintype ι]
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {S : ι → Set V} {n : ι → ℕ}
    (hU : (⋃ i, S i) = Set.univ)
    (hS : ∀ i, (c.induceTop (S i)).HasMonochromaticCliqueCoverLE (n i)) :
    c.HasMonochromaticCliqueCoverLE (∑ i, n i) := by
  have hbi := HasMonochromaticCliqueCoverLE.induceTop_biUnion Finset.univ
    (c := c) (S := S) (n := n) (fun i _ ↦ hS i)
  have hEq : (⋃ i ∈ (Finset.univ : Finset ι), S i) = Set.univ := by simpa using hU
  let e : V ↪ (⋃ i ∈ (Finset.univ : Finset ι), S i : Set V) :=
    ⟨fun v ↦ ⟨v, hEq.symm ▸ Set.mem_univ v⟩, fun _ _ h ↦ Subtype.mk.inj h⟩
  exact hbi.pullback e

/-- Any `n`-coloring of the complement `(c.labelGraph a)ᶜ` yields a monochromatic clique cover of
size `n` using color `a`. -/
lemma HasMonochromaticCliqueCoverLE.of_colorable_compl_labelGraph
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {a : κ} {n : ℕ}
    (h : (c.labelGraph a)ᶜ.Colorable n) : c.HasMonochromaticCliqueCoverLE n :=
  let ⟨C⟩ := h
  ⟨fun i ↦ C.colorClass i, fun _ ↦ a,
    by ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨C v, C.mem_colorClass v⟩,
    fun i ↦ (c.labelGraph a).isIndepSet_compl.mp (C.isIndepSet_colorClass i)⟩

/-- Every finite complete-graph edge labeling on at most `n` vertices into a nonempty palette
admits a monochromatic clique cover of size `n`. -/
lemma hasMonochromaticCliqueCoverLE_of_natCard_le [Finite V] [Nonempty κ]
    {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {n : ℕ} (hn : Nat.card V ≤ n) :
    c.HasMonochromaticCliqueCoverLE n := by
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨fun i ↦ if hi : i.val < Nat.card V then {eV.symm ⟨i.val, hi⟩} else ∅,
    fun _ ↦ Classical.arbitrary κ, ?_, fun i ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Fin.castLE hn (eV v), ?_⟩
    simp [(eV v).isLt]
  · dsimp only; split_ifs
    · exact c.isMonochromaticClique_singleton _ _
    · exact c.isMonochromaticClique_empty _

/-- The maximum clique number across all monochromatic spanning subgraphs `c.labelGraph a` of a
complete-graph edge labeling `c`. -/
noncomputable def maxMonochromaticCliqueNum (c : (⊤ : SimpleGraph V).EdgeLabeling κ) : ℕ :=
  sSup (Set.range fun a : κ ↦ (c.labelGraph a).cliqueNum)

lemma maxMonochromaticCliqueNum_def (c : (⊤ : SimpleGraph V).EdgeLabeling κ) :
    c.maxMonochromaticCliqueNum = sSup (Set.range fun a : κ ↦ (c.labelGraph a).cliqueNum) := rfl

lemma cliqueNum_labelGraph_le_maxMonochromaticCliqueNum [Finite κ]
    (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (a : κ) :
    (c.labelGraph a).cliqueNum ≤ c.maxMonochromaticCliqueNum :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self a)

lemma exists_cliqueNum_labelGraph_eq_maxMonochromaticCliqueNum [Finite κ] [Nonempty κ]
    (c : (⊤ : SimpleGraph V).EdgeLabeling κ) :
    ∃ a : κ, (c.labelGraph a).cliqueNum = c.maxMonochromaticCliqueNum :=
  Nat.sSup_mem (Set.range_nonempty _) (Set.finite_range _).bddAbove

@[grind =]
lemma maxMonochromaticCliqueNum_le_iff [Finite κ]
    (c : (⊤ : SimpleGraph V).EdgeLabeling κ) (m : ℕ) :
    c.maxMonochromaticCliqueNum ≤ m ↔ ∀ a : κ, (c.labelGraph a).cliqueNum ≤ m := by
  refine ⟨fun h a ↦ (c.cliqueNum_labelGraph_le_maxMonochromaticCliqueNum a).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty κ with _ | _
  · rw [maxMonochromaticCliqueNum_def, Set.range_eq_empty, sSup_empty]
    exact Nat.zero_le m
  · obtain ⟨a, ha⟩ := c.exists_cliqueNum_labelGraph_eq_maxMonochromaticCliqueNum
    exact ha ▸ h a

/-- Vertex-count bound from a monochromatic clique cover: if `V` is covered by `n` monochromatic
cliques, then `|V| ≤ n * c.maxMonochromaticCliqueNum`. -/
theorem HasMonochromaticCliqueCoverLE.natCard_le_mul_maxMonochromaticCliqueNum
    [Finite V] [Finite κ] {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {n : ℕ}
    (h : c.HasMonochromaticCliqueCoverLE n) :
    Nat.card V ≤ n * c.maxMonochromaticCliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  obtain ⟨P, col, hU, hP⟩ := h
  have hsub : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion (fun i : Fin n ↦ (P i).toFinset) := by
    intro v _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ v)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Set.mem_toFinset.mpr hi⟩
  calc Fintype.card V
      = (Finset.univ : Finset V).card := rfl
    _ ≤ (Finset.univ.biUnion (fun i : Fin n ↦ (P i).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin n, (P i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin n, c.maxMonochromaticCliqueNum := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcl : (c.labelGraph (col i)).IsClique ((P i).toFinset : Set V) := by
          rw [Set.coe_toFinset]; exact hP i
        exact hcl.card_le_cliqueNum.trans (c.cliqueNum_labelGraph_le_maxMonochromaticCliqueNum _)
    _ = n * c.maxMonochromaticCliqueNum := by simp

private lemma labelGraph_zero_eq_compl_one (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin 2)) :
    c.labelGraph 0 = (c.labelGraph 1)ᶜ := by
  ext u v
  simp only [TopEdgeLabeling.labelGraph_adj, compl_adj, not_exists]
  constructor
  · rintro ⟨huv, hc⟩
    exact ⟨huv, fun _ h1 ↦ absurd (hc.symm.trans h1) (by decide)⟩
  · rintro ⟨huv, hne⟩
    refine ⟨huv, ?_⟩
    have h := hne huv
    generalize hc : c.get u v huv = x at h ⊢
    fin_cases x
    · rfl
    · exact absurd rfl h

/-- `Fin 2` bridge between monochromatic clique covers and cochromatic number: a `2`-edge-labeled
complete graph admits a monochromatic clique cover of size `n` if and only if its color-`1`
subgraph has cochromatic number at most `n`. -/
@[simp, grind =]
theorem hasMonochromaticCliqueCoverLE_fin_two_iff_hasCochromaticNumberLE
    (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin 2)) (n : ℕ) :
    c.HasMonochromaticCliqueCoverLE n ↔ (c.labelGraph 1).HasCochromaticNumberLE n := by
  rw [hasMonochromaticCliqueCoverLE_def, hasCochromaticNumberLE_def]
  constructor
  · rintro ⟨P, col, hU, hP⟩
    refine ⟨P, hU, fun i ↦ ?_⟩
    rw [isCliqueOrIndepSet_def]
    rcases (by omega : (col i).val = 0 ∨ (col i).val = 1) with h0 | h1
    · right
      have hc : col i = 0 := Fin.ext h0
      have hPi : (c.labelGraph 0).IsClique (P i) := hc ▸ hP i
      rwa [labelGraph_zero_eq_compl_one, isClique_compl] at hPi
    · left
      have hc : col i = 1 := Fin.ext h1
      exact hc ▸ hP i
  · rintro ⟨P, hU, hP⟩
    classical
    refine ⟨P, fun i ↦ if (c.labelGraph 1).IsClique (P i) then 1 else 0, hU, fun i ↦ ?_⟩
    dsimp only
    split_ifs with hcl
    · exact hcl
    · rw [isMonochromaticClique_def, labelGraph_zero_eq_compl_one, isClique_compl]
      exact (hP i).resolve_left hcl

/-- Graph-to-labeling specialization of
`hasMonochromaticCliqueCoverLE_fin_two_iff_hasCochromaticNumberLE`. -/
theorem hasMonochromaticCliqueCoverLE_toTopEdgeLabeling_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    G.toTopEdgeLabeling.HasMonochromaticCliqueCoverLE n ↔ G.HasCochromaticNumberLE n := by
  rw [hasMonochromaticCliqueCoverLE_fin_two_iff_hasCochromaticNumberLE,
    toTopEdgeLabeling_labelGraph]

/-- `Fin 2` bridge for `maxMonochromaticCliqueNum`: on a `2`-edge-labeled complete graph, the
maximum monochromatic clique number equals the homogeneous number of `c.labelGraph 1`. -/
@[simp, grind =]
theorem maxMonochromaticCliqueNum_fin_two
    (c : (⊤ : SimpleGraph V).EdgeLabeling (Fin 2)) :
    c.maxMonochromaticCliqueNum = (c.labelGraph 1).homogNum := by
  rw [homogNum_def, ← cliqueNum_compl, ← labelGraph_zero_eq_compl_one]
  apply le_antisymm
  · rw [maxMonochromaticCliqueNum_le_iff]
    intro a; fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (c.cliqueNum_labelGraph_le_maxMonochromaticCliqueNum 0)
      (c.cliqueNum_labelGraph_le_maxMonochromaticCliqueNum 1)

end MonochromaticCliqueCover

end EdgeLabeling

/-! ### 3. Complete Multipartite Graphs and `disjCliques` -/

section CompleteMultipartiteDisjCliques

/-- The complement of any finite complete multipartite graph `H` on `W` embeds as an induced
subgraph of `disjCliques (Nat.card W) (Nat.card W)`. -/
theorem IsCompleteMultipartite.compl_isIndContained_disjCliques {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsCompleteMultipartite) :
    Hᶜ ⊴ disjCliques (Nat.card W) (Nat.card W) := by
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let q : W → Quotient hH.setoid := Quotient.mk hH.setoid
  let f : W → Fin (Nat.card W) × Fin (Nat.card W) := fun w ↦ (eW (q w).out, eW w)
  have hfinj : Function.Injective f := fun u v huv ↦ eW.injective (Prod.mk.inj huv).2
  refine ⟨⟨⟨f, hfinj⟩, fun {u v} ↦ ?_⟩⟩
  change eW (q u).out = eW (q v).out ∧ eW u ≠ eW v ↔ u ≠ v ∧ ¬ H.Adj u v
  rw [eW.injective.eq_iff, ne_eq, eW.injective.eq_iff, and_comm]
  refine and_congr_right fun _ ↦ ?_
  have hout : (q u).out = (q v).out ↔ q u = q v :=
    ⟨fun h ↦ by rw [← Quotient.out_eq (q u), h, Quotient.out_eq], fun h ↦ congrArg Quotient.out h⟩
  exact hout.trans Quotient.eq

/-- If `H` is a finite complete multipartite graph on `W` and `c` is `(i, j)`-bicoloured
induced-`H`-free, then `c` is `(j, i)`-bicoloured
induced-`disjCliques (Nat.card W) (Nat.card W)`-free. -/
theorem EdgeLabeling.IsBicolouredIndFree.disjCliques_of_isCompleteMultipartite
    {V W κ : Type*} [Finite W] {c : (⊤ : SimpleGraph V).EdgeLabeling κ}
    {H : SimpleGraph W} (hH : H.IsCompleteMultipartite) {i j : κ}
    (hc : c.IsBicolouredIndFree H i j) :
    c.IsBicolouredIndFree (disjCliques (Nat.card W) (Nat.card W)) j i :=
  ((EdgeLabeling.isBicolouredIndFree_compl_iff c H j i).mpr hc).mono_right
    hH.compl_isIndContained_disjCliques

end CompleteMultipartiteDisjCliques

/-! ### 4. Multicolour Ramsey, Bipartite Ramsey, and `disjCliques` Reduction -/

section MulticolourRamseyReduction

/-- Multicolour clique Ramsey theorem: for every finite color type `κ` and `p : ℕ`, there exists
`R : ℕ` such that every `κ`-edge-labeled complete graph on at least `R` vertices contains a
monochromatic `p`-clique. -/
theorem exists_multicolour_ramsey_clique {κ : Type*} [Finite κ] (p : ℕ) :
    ∃ R : ℕ, ∀ {V : Type*} [Finite V] (c : (⊤ : SimpleGraph V).EdgeLabeling κ),
      R ≤ Nat.card V → ∃ (a : κ) (S : Finset V), (c.labelGraph a).IsNClique p S := by
  obtain ⟨R, hR⟩ := exists_top_isEdgeRamsey (fun _ : κ ↦ (⊤ : SimpleGraph (Fin p)))
  refine ⟨R, fun {V} _ c hcard ↦ ?_⟩
  classical
  let eV : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  let emb : Fin R ↪ V := (Fin.castLEEmb hcard).trans eV.toEmbedding
  let c' : (⊤ : SimpleGraph (Fin R)).EdgeLabeling κ := TopEdgeLabeling.pullback c emb
  obtain ⟨a, ⟨g⟩⟩ := isEdgeRamsey_iff.mp hR c'
  let S : Finset V := Finset.univ.image (fun i : Fin p ↦ emb (g i))
  have hinj : Function.Injective (fun i : Fin p ↦ emb (g i)) := emb.injective.comp g.injective
  refine ⟨a, S, fun u hu v hv huv ↦ ?_, by rw [Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]⟩
  simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  have hij : i ≠ j := fun h ↦ huv (congrArg (fun x ↦ emb (g x)) h)
  have hadj : (c'.labelGraph a).Adj (g i) (g j) := g.toHom.map_adj hij
  obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj (g i) (g j)).mp hadj
  exact (TopEdgeLabeling.labelGraph_adj (emb (g i)) (emb (g j))).mpr ⟨emb.injective.ne hne, hcol⟩

/-- Finite multicolour bipartite Ramsey theorem: for every finite color type `κ` and `m ≥ 1`,
there exists `M ≥ 1` such that every `κ`-coloring of `Fin M × Fin M` contains a monochromatic
`m × m` combinatorial rectangle. -/
theorem exists_bipartite_ramsey_rect {κ : Type*} [Finite κ] {m : ℕ} (hm : 1 ≤ m) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (col : Fin M → Fin M → κ),
      ∃ (c : κ) (A B : Finset (Fin M)),
        A.card = m ∧ B.card = m ∧ ∀ x ∈ A, ∀ y ∈ B, col x y = c := by
  classical
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, le_rfl, fun col ↦ isEmptyElim (col 0 0)⟩
  · have : Fintype κ := Fintype.ofFinite κ
    let k : ℕ := Fintype.card κ
    have hk : 1 ≤ k := Fintype.card_pos
    let M₁ : ℕ := k * m
    have hM₁_pos : 1 ≤ M₁ := Nat.mul_pos hk hm
    let M : ℕ := k ^ M₁ * m + M₁
    have hM₁_le : M₁ ≤ M := Nat.le_add_left M₁ _
    refine ⟨M, hM₁_pos.trans hM₁_le, fun col ↦ ?_⟩
    let sig : Fin M → (Fin M₁ → κ) := fun x j ↦ col x (Fin.castLE hM₁_le j)
    have hlt₁ : Fintype.card (Fin M₁ → κ) * (m - 1) < Fintype.card (Fin M) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hpow : 1 ≤ k ^ M₁ := Nat.one_le_pow M₁ k hk
      have hsub : k ^ M₁ * (m - 1) < k ^ M₁ * m :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm Nat.zero_lt_one) hpow
      change k ^ M₁ * (m - 1) < k ^ M₁ * m + M₁
      omega
    obtain ⟨f, hf_card⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card sig hlt₁
    obtain ⟨A, hAsub, hAcard⟩ :=
      Finset.exists_subset_card_eq (by omega : m ≤ (Finset.univ.filter (fun x ↦ sig x = f)).card)
    have hlt₂ : Fintype.card κ * (m - 1) < Fintype.card (Fin M₁) := by
      rw [Fintype.card_fin]
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm Nat.zero_lt_one) hk
    obtain ⟨c, hc_card⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hlt₂
    obtain ⟨B₀, hB₀sub, hB₀card⟩ :=
      Finset.exists_subset_card_eq (by omega : m ≤ (Finset.univ.filter (fun j ↦ f j = c)).card)
    let B : Finset (Fin M) := B₀.map (Fin.castLEEmb hM₁_le)
    refine ⟨c, A, B, hAcard, by rw [Finset.card_map, hB₀card], fun x hx y hy ↦ ?_⟩
    obtain ⟨j, hjB₀, rfl⟩ := Finset.mem_map.mp hy
    have hx_eq : sig x = f := (Finset.mem_filter.mp (hAsub hx)).2
    have hj_eq : f j = c := (Finset.mem_filter.mp (hB₀sub hjB₀)).2
    exact (congrFun hx_eq j).trans hj_eq

private lemma exists_bipartite_shrink_list {κ : Type*} [Finite κ] {n a : ℕ} (ha : 1 ≤ a) :
    ∀ (ps : List (Fin n × Fin n)), (∀ p ∈ ps, p.1 ≠ p.2) →
      ∃ M : ℕ, a ≤ M ∧ ∀ {V : Type*} (c : (⊤ : SimpleGraph V).EdgeLabeling κ)
        (X : Fin n → Finset V), (∀ i, M ≤ (X i).card) → Pairwise (Function.onFun Disjoint X) →
        ∃ Y : Fin n → Finset V, (∀ i, Y i ⊆ X i) ∧ (∀ i, (Y i).card = a) ∧
          ∀ p ∈ ps, ∃ col : κ, ∀ u ∈ Y p.1, ∀ v ∈ Y p.2,
            ∀ (h : u ≠ v), c.get u v h = col := by
  intro ps
  induction ps with
  | nil =>
    intro _
    refine ⟨a, le_rfl, fun {V} c X hX _ ↦ ?_⟩
    classical
    choose Y hYsub hYcard using fun i ↦ Finset.exists_subset_card_eq (hX i)
    exact ⟨Y, hYsub, hYcard, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  | cons p₀ rest ih =>
    intro hne_all
    have hp₀_ne : p₀.1 ≠ p₀.2 := hne_all p₀ List.mem_cons_self
    obtain ⟨M_rest, ha_le_rest, hrest⟩ := ih fun p hp ↦ hne_all p (List.mem_cons_of_mem p₀ hp)
    obtain ⟨M₀, hM₀_pos, hbip⟩ := exists_bipartite_ramsey_rect (κ := κ) (ha.trans ha_le_rest)
    refine ⟨max M₀ M_rest, ha_le_rest.trans (le_max_right M₀ M_rest),
      fun {V} c X hX hdisj ↦ ?_⟩
    classical
    have hX1 : M₀ ≤ (X p₀.1).card := (le_max_left M₀ M_rest).trans (hX p₀.1)
    have hX2 : M₀ ≤ (X p₀.2).card := (le_max_left M₀ M_rest).trans (hX p₀.2)
    obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq hX1
    obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq hX2
    obtain ⟨e₁⟩ := Fintype.truncEquivFinOfCardEq (by simp [hS₁card] : Fintype.card S₁ = M₀)
    obtain ⟨e₂⟩ := Fintype.truncEquivFinOfCardEq (by simp [hS₂card] : Fintype.card S₂ = M₀)
    have hdisj12 : ∀ x y : Fin M₀, (e₁.symm x).val ≠ (e₂.symm y).val := fun x y heq ↦
      Finset.disjoint_left.mp (hdisj hp₀_ne) (hS₁sub (e₁.symm x).property)
        (heq ▸ hS₂sub (e₂.symm y).property)
    let colMat : Fin M₀ → Fin M₀ → κ :=
        fun x y ↦ c.get (e₁.symm x).val (e₂.symm y).val (hdisj12 x y)
    obtain ⟨col₀, A, B, hAcard, hBcard, hAB⟩ := hbip colMat
    let f₁ : Fin M₀ ↪ V :=
      ⟨fun x ↦ (e₁.symm x).val, fun _ _ h ↦ e₁.symm.injective (Subtype.ext h)⟩
    let f₂ : Fin M₀ ↪ V :=
      ⟨fun y ↦ (e₂.symm y).val, fun _ _ h ↦ e₂.symm.injective (Subtype.ext h)⟩
    let X' : Fin n → Finset V := fun i ↦
      if i = p₀.1 then A.map f₁ else if i = p₀.2 then B.map f₂ else X i
    have hX'_sub : ∀ i, X' i ⊆ X i := fun i ↦ by
      dsimp only [X']; split_ifs with h1 h2
      · subst h1; intro v hv; obtain ⟨x, _, rfl⟩ :=
          Finset.mem_map.mp hv; exact hS₁sub (e₁.symm x).property
      · subst h2; intro v hv; obtain ⟨y, _, rfl⟩ :=
          Finset.mem_map.mp hv; exact hS₂sub (e₂.symm y).property
      · exact Finset.Subset.refl _
    have hX'_card : ∀ i, M_rest ≤ (X' i).card := fun i ↦ by
      dsimp only [X']; split_ifs
      · rw [Finset.card_map, hAcard]
      · rw [Finset.card_map, hBcard]
      · exact (le_max_right M₀ M_rest).trans (hX i)
    have hX'_disj : Pairwise (Function.onFun Disjoint X') := fun i j hij ↦
      (hdisj hij).mono (hX'_sub i) (hX'_sub j)
    obtain ⟨Y, hYsub, hYcard, hYrest⟩ := hrest c X' hX'_card hX'_disj
    refine ⟨Y, fun i ↦ (hYsub i).trans (hX'_sub i), hYcard, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hprest
    · refine ⟨col₀, fun u hu v hv huv ↦ ?_⟩
      have hu' : u ∈ A.map f₁ := by simpa [X'] using hYsub p.1 hu
      have hv' : v ∈ B.map f₂ := by simpa [X', hp₀_ne.symm] using hYsub p.2 hv
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hu'
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_map.mp hv'
      exact hAB x hxA y hyB
    · exact hYrest p hprest

private lemma isInducedSubgraphFree_disjCliques_of_bicoloured_free
    {κ : Type*} [Finite κ] {a : ℕ} (ha : 2 ≤ a) :
    ∃ N M : ℕ, 2 ≤ N ∧ 2 ≤ M ∧ ∀ {V : Type*} [Finite V] (c : (⊤ : SimpleGraph V).EdgeLabeling κ),
      (∀ i j : κ, i ≠ j → c.IsBicolouredIndFree (disjCliques a a) i j) →
      ∀ r : κ, (c.labelGraph r).IsInducedSubgraphFree (disjCliques N M) := by
  classical
  obtain ⟨R, hR⟩ := exists_multicolour_ramsey_clique (κ := κ) a
  let N : ℕ := max R 2
  let ps : List (Fin N × Fin N) :=
    ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).toList.filter
      (fun p ↦ p.1 < p.2)
  have hps_ne : ∀ p ∈ ps, p.1 ≠ p.2 := fun p hp ↦
    ne_of_lt (of_decide_eq_true (List.mem_filter.mp hp).2)
  obtain ⟨M₀, haM₀, hshrink⟩ := exists_bipartite_shrink_list (κ := κ) (n := N)
    (by omega : 1 ≤ a) ps hps_ne
  refine ⟨N, M₀, le_max_right R 2, ha.trans haM₀, fun {V} _ c hfree r hcont ↦ ?_⟩
  obtain ⟨f⟩ := hcont
  let X : Fin N → Finset V := fun i ↦ Finset.univ.image (fun j : Fin M₀ ↦ f (i, j))
  have hXcard : ∀ i, M₀ ≤ (X i).card := fun i ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (f.injective h)).2),
      Finset.card_univ, Fintype.card_fin]
  have hXdisj : Pairwise (Function.onFun Disjoint X) := fun i₁ i₂ hne ↦ by
    change Disjoint (X i₁) (X i₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp hv₂
    exact hne (Prod.mk.inj (f.injective hEq)).1.symm
  obtain ⟨Y, hYsub, hYcard, hYmono⟩ := hshrink c X hXcard hXdisj
  have hYdisj : Pairwise (Function.onFun Disjoint Y) := fun i₁ i₂ hne ↦
    (hXdisj hne).mono (hYsub i₁) (hYsub i₂)
  have hYne : ∀ i, (Y i).Nonempty := fun i ↦ Finset.card_pos.mp (by rw [hYcard i]; omega)
  let rep : Fin N ↪ V :=
    ⟨fun i ↦ (hYne i).choose, fun i₁ i₂ heq ↦ by
      by_contra hne
      have hmem₂ : (hYne i₁).choose ∈ Y i₂ := by
        dsimp only at heq
        rw [heq]
        exact (hYne i₂).choose_spec
      exact Finset.disjoint_left.mp (hYdisj hne) (hYne i₁).choose_spec hmem₂⟩
  let c_meta : (⊤ : SimpleGraph (Fin N)).EdgeLabeling κ := TopEdgeLabeling.pullback c rep
  have hcardN : R ≤ Nat.card (Fin N) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact le_max_left R 2
  obtain ⟨j, S, hS⟩ := hR c_meta hcardN
  have hcross_eq : ∀ {i₁ i₂ : Fin N} (hi : i₁ ≠ i₂) {u v : V} (hu : u ∈ Y i₁) (hv : v ∈ Y i₂)
      (huv : u ≠ v), c.get u v huv = c_meta.get i₁ i₂ hi := by
    intro i₁ i₂ hi u v hu hv huv
    have hlt_case : ∀ {x y : Fin N} (hxy : x < y) {u' v' : V} (hu' : u' ∈ Y x) (hv' : v' ∈ Y y)
        (huv' : u' ≠ v'), c.get u' v' huv' = c_meta.get x y (ne_of_lt hxy) := by
      intro x y hxy u' v' hu' hv' huv'
      have hmem : (x, y) ∈ ps := List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
          decide_eq_true hxy⟩
      obtain ⟨col, hcol⟩ := hYmono (x, y) hmem
      have h1 := hcol u' hu' v' hv' huv'
      have h2 := hcol (rep x) (hYne x).choose_spec (rep y) (hYne y).choose_spec
        (rep.injective.ne (ne_of_lt hxy))
      exact h1.trans h2.symm
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact hlt_case hlt hu hv huv
    · rw [EdgeLabeling.get_comm v u huv, hlt_case hgt hv hu huv.symm,
        EdgeLabeling.get_comm i₂ i₁ hi]
  have hjne : j ≠ r := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ :=
        Finset.one_lt_card.mp (by rw [hS.card_eq]; omega : 1 < S.card)
    have hcol : c_meta.get i₁ i₂ hi₁₂ = j :=
      ((TopEdgeLabeling.labelGraph_adj i₁ i₂).mp (hS.isClique hi₁ hi₂ hi₁₂)).2
    have hrep₁ : rep i₁ ∈ X i₁ := hYsub i₁ (hYne i₁).choose_spec
    have hrep₂ : rep i₂ ∈ X i₂ := hYsub i₂ (hYne i₂).choose_spec
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hrep₁
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hrep₂
    intro hEq
    have hadj : (c.labelGraph r).Adj (f (i₁, k₁)) (f (i₂, k₂)) := by
      rw [hk₁, hk₂]
      exact (TopEdgeLabeling.labelGraph_adj (rep i₁) (rep i₂)).mpr
        ⟨rep.injective.ne hi₁₂, hcol.trans hEq⟩
    exact hi₁₂ (f.map_adj_iff.mp hadj).1
  let eS : S ≃ Fin a := Finset.equivFinOfCardEq hS.card_eq
  let eY (i : Fin N) : Y i ≃ Fin a := Finset.equivFinOfCardEq (hYcard i)
  let embFun : Fin a × Fin a → V := fun p ↦ ((eY (eS.symm p.1).val).symm p.2).val
  have hemb_inj : Function.Injective embFun := fun p₁ p₂ heq ↦ by
    have h1 : p₁.1 = p₂.1 := by
      by_contra hne
      have hi : (eS.symm p₁.1).val ≠ (eS.symm p₂.1).val :=
        fun h ↦ hne (eS.symm.injective (Subtype.ext h))
      have hmem : embFun p₁ ∈ Y (eS.symm p₂.1).val := by
        dsimp only [embFun] at heq ⊢
        rw [heq]
        exact ((eY _).symm p₂.2).property
      exact Finset.disjoint_left.mp (hYdisj hi) ((eY _).symm p₁.2).property hmem
    have h2 : p₁.2 = p₂.2 := by
      rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
      dsimp only at h1; subst h1
      exact (eY _).symm.injective (Subtype.ext heq)
    exact Prod.ext h1 h2
  refine hfree r j hjne.symm ⟨⟨embFun, hemb_inj⟩, fun p₁ p₂ hpne ↦ ?_⟩
  constructor
  · intro hadj
    rcases hadj with ⟨hp1, hp2⟩
    have hu : embFun p₁ ∈ X (eS.symm p₁.1).val := hYsub _ ((eY _).symm p₁.2).property
    have hv : embFun p₂ ∈ X (eS.symm p₁.1).val := hp1 ▸ hYsub _ ((eY _).symm p₂.2).property
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hu
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hv
    have hk_ne : k₁ ≠ k₂ := fun h ↦
      hemb_inj.ne hpne (hk₁.symm.trans (h ▸ hk₂))
    have hcl : (c.labelGraph r).Adj (embFun p₁) (embFun p₂) := by
      rw [← hk₁, ← hk₂]
      exact f.map_adj_iff.mpr ⟨rfl, hk_ne⟩
    exact ((TopEdgeLabeling.labelGraph_adj _ _).mp hcl).2
  · intro hnadj
    have hp1 : p₁.1 ≠ p₂.1 := fun h ↦ hnadj ⟨h, fun h2 ↦ hpne (Prod.ext h h2)⟩
    have hi : (eS.symm p₁.1).val ≠ (eS.symm p₂.1).val :=
      fun h ↦ hp1 (eS.symm.injective (Subtype.ext h))
    exact (hcross_eq hi ((eY _).symm p₁.2).property ((eY _).symm p₂.2).property _).trans
      ((TopEdgeLabeling.labelGraph_adj _ _).mp (hS.isClique (eS.symm p₁.1).property
          (eS.symm p₂.1).property hi)).2

private lemma isInducedSubgraphFree_compl_disjCliques_of_bicoloured_free
    {κ : Type*} [Finite κ] {a : ℕ} (ha : 2 ≤ a) :
    ∃ N M : ℕ, 2 ≤ N ∧ 2 ≤ M ∧ ∀ {V : Type*} [Finite V] (c : (⊤ : SimpleGraph V).EdgeLabeling κ),
      (∀ i j : κ, i ≠ j → c.IsBicolouredIndFree (disjCliques a a) i j) →
      ∀ r : κ, (c.labelGraph r).IsInducedSubgraphFree (disjCliques N M)ᶜ := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨R, hR⟩ := exists_multicolour_ramsey_clique (κ := κ) a
  let N : ℕ := max (Fintype.card κ * a) 2
  let M : ℕ := max R 2
  refine ⟨N, M, le_max_right _ 2, le_max_right _ 2, fun {V} _ c hfree r hcont ↦ ?_⟩
  obtain ⟨f⟩ := hcont
  have hpart : ∀ i : Fin N, ∃ (col : κ) (Y : Finset (Fin M)),
      Y.card = a ∧ ∀ x ∈ Y, ∀ y ∈ Y, ∀ (hxy : x ≠ y),
        c.get (f (i, x)) (f (i, y)) (f.injective.ne (fun h ↦ hxy (Prod.mk.inj h).2)) = col := by
    intro i
    let emb : Fin M ↪ V := ⟨fun j ↦ f (i, j), fun _ _ h ↦ (Prod.mk.inj (f.injective h)).2⟩
    have hcardM : R ≤ Nat.card (Fin M) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact le_max_left R 2
    obtain ⟨col, Y, hY⟩ := hR (TopEdgeLabeling.pullback c emb) hcardM
    exact ⟨col, Y, hY.card_eq, fun x hx y hy hxy ↦
      ((TopEdgeLabeling.labelGraph_adj x y).mp (hY.isClique hx hy hxy)).2⟩
  choose col Y hYcard hYcol using hpart
  have hlt : Fintype.card κ * (a - 1) < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    have hk : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨r⟩
    have h1 : Fintype.card κ * (a - 1) < Fintype.card κ * a :=
      Nat.mul_lt_mul_of_pos_left (by omega) hk
    exact lt_of_lt_of_le h1 (le_max_left _ 2)
  obtain ⟨col₀, hfib⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card col hlt
  obtain ⟨S, hSsub, hScard⟩ :=
    Finset.exists_subset_card_eq (by omega : a ≤ (Finset.univ.filter (fun i ↦ col i = col₀)).card)
  have hcol₀_ne : col₀ ≠ r := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hci₀ : col i₀ = col₀ := (Finset.mem_filter.mp (hSsub hi₀)).2
    obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ :=
      Finset.one_lt_card.mp (by rw [hYcard i₀]; omega : 1 < (Y i₀).card)
    have hget := hYcol i₀ x₁ hx₁ x₂ hx₂ hx₁₂
    intro hEq
    have hadj : (c.labelGraph r).Adj (f (i₀, x₁)) (f (i₀, x₂)) :=
      (TopEdgeLabeling.labelGraph_adj _ _).mpr
        ⟨f.injective.ne (fun h ↦ hx₁₂ (Prod.mk.inj h).2), hget.trans (hci₀.trans hEq)⟩
    have hcompl := f.map_adj_iff.mp hadj
    rw [compl_adj, disjCliques_adj] at hcompl
    exact hcompl.2 ⟨rfl, hx₁₂⟩
  let eS : S ≃ Fin a := Finset.equivFinOfCardEq hScard
  let eY (i : Fin N) : Y i ≃ Fin a := Finset.equivFinOfCardEq (hYcard i)
  let embFun : Fin a × Fin a → V :=
      fun p ↦ f ((eS.symm p.1).val, ((eY (eS.symm p.1).val).symm p.2).val)
  have hemb_inj : Function.Injective embFun := fun p₁ p₂ heq ↦ by
    rcases Prod.mk.inj (f.injective heq) with ⟨h1, h2⟩
    have hp1 : p₁.1 = p₂.1 := eS.symm.injective (Subtype.ext h1)
    rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
    dsimp only at hp1; subst hp1
    exact Prod.ext rfl ((eY _).symm.injective (Subtype.ext h2))
  refine hfree col₀ r hcol₀_ne ⟨⟨embFun, hemb_inj⟩, fun p₁ p₂ hpne ↦ ?_⟩
  constructor
  · rintro ⟨hp1, hp2⟩
    rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
    dsimp only at hp1 hp2; subst hp1
    have hyne : ((eY (eS.symm x₁).val).symm y₁).val ≠ ((eY (eS.symm x₁).val).symm y₂).val :=
      fun h ↦ hp2 ((eY _).symm.injective (Subtype.ext h))
    have hget := hYcol (eS.symm x₁).val _ ((eY _).symm y₁).property _ ((eY _).symm y₂).property hyne
    exact hget.trans (Finset.mem_filter.mp (hSsub (eS.symm x₁).property)).2
  · intro hnadj
    have hp1 : p₁.1 ≠ p₂.1 := fun h ↦ hnadj ⟨h, fun h2 ↦ hpne (Prod.ext h h2)⟩
    have hi : (eS.symm p₁.1).val ≠ (eS.symm p₂.1).val :=
      fun h ↦ hp1 (eS.symm.injective (Subtype.ext h))
    have hcompl : (disjCliques N M)ᶜ.Adj
        ((eS.symm p₁.1).val, ((eY (eS.symm p₁.1).val).symm p₁.2).val)
        ((eS.symm p₂.1).val, ((eY (eS.symm p₂.1).val).symm p₂.2).val) :=
      ⟨fun h ↦ hi (Prod.mk.inj h).1, fun h ↦ hi h.1⟩
    exact ((TopEdgeLabeling.labelGraph_adj _ _).mp (f.map_adj_iff.mpr hcompl)).2

private lemma isInducedSubgraphFree_top_disjCliques_two {V : Type*} {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) :
    (⊤ : SimpleGraph V).IsInducedSubgraphFree (disjCliques N M) ∧
      (⊤ : SimpleGraph V).IsInducedSubgraphFree (disjCliques N M)ᶜ := by
  constructor
  · rintro ⟨f⟩
    have h01 : ((⟨0, by omega⟩ : Fin N), (⟨0, by omega⟩ : Fin M)) ≠
        (⟨1, by omega⟩, ⟨0, by omega⟩) := by simp [Fin.ext_iff]
    have hadj : (⊤ : SimpleGraph V).Adj (f (⟨0, by omega⟩, ⟨0, by omega⟩))
        (f (⟨1, by omega⟩, ⟨0, by omega⟩)) := f.injective.ne h01
    have := (f.map_adj_iff.mp hadj).1
    simp [Fin.ext_iff] at this
  · rintro ⟨f⟩
    have h01 : ((⟨0, by omega⟩ : Fin N), (⟨0, by omega⟩ : Fin M)) ≠
        (⟨0, by omega⟩, ⟨1, by omega⟩) := by simp [Fin.ext_iff]
    have hadj : (⊤ : SimpleGraph V).Adj (f (⟨0, by omega⟩, ⟨0, by omega⟩))
        (f (⟨0, by omega⟩, ⟨1, by omega⟩)) := f.injective.ne h01
    have hcompl := f.map_adj_iff.mp hadj
    rw [compl_adj, disjCliques_adj] at hcompl
    exact hcompl.2 ⟨rfl, by simp [Fin.ext_iff]⟩

/-- **Bicoloured-to-monochromatic `disjCliques` reduction**: for every finite color type `κ` and
`a ≥ 1`, there exist `N, M ≥ 1` such that whenever a finite `κ`-edge-labeled complete graph `c`
avoids `(i, j)`-bicoloured induced copies of `disjCliques a a` for all `i ≠ j`, every
monochromatic spanning subgraph `c.labelGraph r` avoids both `disjCliques N M` and
`(disjCliques N M)ᶜ` as induced subgraphs. -/
theorem exists_disjCliques_free_labelGraph_of_bicoloured_free
    {κ : Type*} [Finite κ] {a : ℕ} (ha : 1 ≤ a) :
    ∃ N M : ℕ, 1 ≤ N ∧ 1 ≤ M ∧ ∀ {V : Type*} [Finite V] (c : (⊤ : SimpleGraph V).EdgeLabeling κ),
      (∀ i j : κ, i ≠ j → c.IsBicolouredIndFree (disjCliques a a) i j) →
      ∀ r : κ, (c.labelGraph r).IsInducedSubgraphFree (disjCliques N M) ∧
        (c.labelGraph r).IsInducedSubgraphFree (disjCliques N M)ᶜ := by
  by_cases ha2 : 2 ≤ a
  · obtain ⟨N₁, M₁, hN₁, hM₁, hfree₁⟩ :=
      isInducedSubgraphFree_disjCliques_of_bicoloured_free (κ := κ) ha2
    obtain ⟨N₂, M₂, hN₂, hM₂, hfree₂⟩ :=
      isInducedSubgraphFree_compl_disjCliques_of_bicoloured_free (κ := κ) ha2
    let N : ℕ := max N₁ N₂
    let M : ℕ := max M₁ M₂
    refine ⟨N, M, by omega, by omega, fun c hfree r ↦ ⟨?_, ?_⟩⟩
    · exact (hfree₁ c hfree r).mono_right
        (disjCliquesEmbeddingOfLe (le_max_left N₁ N₂) (le_max_left M₁ M₂)).isIndContained
    · exact (hfree₂ c hfree r).mono_right (compl_isIndContained_compl.mpr
        (disjCliquesEmbeddingOfLe (le_max_right N₁ N₂) (le_max_right M₁ M₂)).isIndContained)
  · have ha1 : a = 1 := by omega
    subst ha1
    refine ⟨2, 2, by omega, by omega, fun {V} _ c hfree r ↦ ?_⟩
    rcases subsingleton_or_nontrivial κ with hsub | ⟨i, j, hij⟩
    · have htop : c.labelGraph r = ⊤ := by
        ext u v; simp only [TopEdgeLabeling.labelGraph_adj, top_adj]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Subsingleton.elim _ _⟩⟩
      rw [htop]
      exact isInducedSubgraphFree_top_disjCliques_two le_rfl le_rfl
    · have hempty : IsEmpty V := ⟨fun v ↦ hfree i j hij
        ⟨⟨fun _ ↦ v, fun x y _ ↦ Subsingleton.elim x y⟩,
          fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩⟩
      refine ⟨fun ⟨f⟩ ↦ isEmptyElim (f (0, 0)), fun ⟨f⟩ ↦ isEmptyElim (f (0, 0))⟩

end MulticolourRamseyReduction

/-! ### 5. The Multicolour Chudnovsky–Scott–Seymour $p$-Split Theorem -/

section MulticolourSplitTheorem

/-- **Multicolour Chudnovsky–Scott–Seymour $p$-split theorem**: for every finite color type `κ`
and `a ≥ 1`, there exist constants `p ≥ 1` and `B` such that every finite `κ`-edge-labeled
complete graph `c` avoiding `(i, j)`-bicoloured induced copies of `disjCliques a a` for all
`i ≠ j` admits a vertex cover `V₀ ∪ ⋃ r, P r = Set.univ` with `Nat.card V₀ ≤ B` and every
`((c.labelGraph r)ᶜ.induce (P r))` being `p`-clique-free. -/
theorem exists_multicolour_split_of_bicoloured_disjCliques_free
    {κ : Type*} [Finite κ] {a : ℕ} (ha : 1 ≤ a) :
    ∃ p B : ℕ, 1 ≤ p ∧ ∀ {V : Type*} [Finite V] (c : (⊤ : SimpleGraph V).EdgeLabeling κ),
      (∀ i j : κ, i ≠ j → c.IsBicolouredIndFree (disjCliques a a) i j) →
      ∃ (V₀ : Set V) (P : κ → Set V),
        V₀ ∪ (⋃ r : κ, P r) = Set.univ ∧ Nat.card V₀ ≤ B ∧
        ∀ r : κ, ((c.labelGraph r)ᶜ.induce (P r)).CliqueFree p := by
  obtain ⟨N, M, _, _, hfree_NM⟩ := exists_disjCliques_free_labelGraph_of_bicoloured_free (κ := κ) ha
  obtain ⟨p₀, hp₀⟩ := exists_isPSplit_of_disjCliques_free N N M M
  let p : ℕ := max p₀ 1
  obtain ⟨R, hR⟩ := exists_multicolour_ramsey_clique (κ := κ) p
  refine ⟨p, R, le_max_right p₀ 1, fun {V} _ c hfree ↦ ?_⟩
  have hsplit : ∀ r : κ, (c.labelGraph r).IsPSplit p := fun r ↦ by
    have ⟨h₁, h₂⟩ := hfree_NM c hfree r
    exact (hp₀ (c.labelGraph r) h₁ h₂).mono (le_max_left p₀ 1)
  choose A B hAB _ hA hB using hsplit
  let V₀ : Set V := ⋂ r : κ, A r
  refine ⟨V₀, B, ?_, ?_, fun r ↦ by rw [induce_compl]; exact hB r⟩
  · ext v; simp only [Set.mem_union, Set.mem_iInter, Set.mem_iUnion, Set.mem_univ, iff_true, V₀]
    by_cases h : ∀ r : κ, v ∈ A r
    · exact Or.inl h
    · push Not at h
      obtain ⟨r, hr⟩ := h
      exact Or.inr ⟨r, (hAB r ▸ Set.mem_univ v : v ∈ A r ∪ B r).resolve_left hr⟩
  · by_contra hgt
    push Not at hgt
    obtain ⟨r, S, hS⟩ := hR (c.induceTop V₀) (Nat.le_of_lt hgt)
    rw [EdgeLabeling.labelGraph_induceTop] at hS
    have hV₀A : V₀ ⊆ A r := Set.iInter_subset A r
    let f : (c.labelGraph r).induce V₀ ↪g (c.labelGraph r).induce (A r) :=
      ⟨⟨fun x ↦ ⟨x.val, hV₀A x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
    exact (hA r).comap f.toCopy.isContained S hS

/-- Bridge from a multicolour $p$-split decomposition and uniform colorability on each
`(c.labelGraph r)ᶜ.induce (P r)` to a uniform monochromatic clique cover bound. -/
theorem hasMonochromaticCliqueCoverLE_of_multicolour_split {V κ : Type*} [Finite V] [Finite κ]
    [Nonempty κ] {c : (⊤ : SimpleGraph V).EdgeLabeling κ} {B k : ℕ}
    {V₀ : Set V} {P : κ → Set V}
    (hU : V₀ ∪ (⋃ r : κ, P r) = Set.univ) (hV₀ : Nat.card V₀ ≤ B)
    (hcol : ∀ r : κ, ((c.labelGraph r)ᶜ.induce (P r)).Colorable k) :
    c.HasMonochromaticCliqueCoverLE (B + Nat.card κ * k) := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card]
  have hcov₀ : (c.induceTop V₀).HasMonochromaticCliqueCoverLE B :=
    EdgeLabeling.hasMonochromaticCliqueCoverLE_of_natCard_le hV₀
  have hcov_r : ∀ r : κ, (c.induceTop (P r)).HasMonochromaticCliqueCoverLE k := fun r ↦ by
    refine EdgeLabeling.HasMonochromaticCliqueCoverLE.of_colorable_compl_labelGraph (a := r) ?_
    rw [EdgeLabeling.labelGraph_induceTop, ← induce_compl]
    exact hcol r
  have hcov_U :
      (c.induceTop (⋃ r : κ, P r)).HasMonochromaticCliqueCoverLE (Fintype.card κ * k) := by
    have hbi := EdgeLabeling.HasMonochromaticCliqueCoverLE.induceTop_biUnion Finset.univ
      (c := c) (S := P) (n := fun _ ↦ k) (fun r _ ↦ hcov_r r)
    rw [show (⋃ i ∈ (Finset.univ : Finset κ), P i) = ⋃ r : κ, P r by ext v; simp] at hbi
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hbi
  exact EdgeLabeling.HasMonochromaticCliqueCoverLE.add_of_union_eq_univ hU hcov₀ hcov_U

end MulticolourSplitTheorem

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `EdgeLabeling.IsBicolouredIndFree`: on `Fin 4`,
`(cycleGraph 4).toTopEdgeLabeling` avoids `(1, 0)`-bicoloured induced copies of
`disjCliques 2 2`. -/
theorem isBicolouredIndFree_cycleGraph_four_disjCliques_two_two :
    (cycleGraph 4).toTopEdgeLabeling.IsBicolouredIndFree (disjCliques 2 2) 1 0 := by
  intro hcopy
  obtain ⟨f⟩ := hcopy.isIndContained_labelGraph (by decide : (1 : Fin 2) ≠ 0)
  rw [toTopEdgeLabeling_labelGraph] at f
  have h00_01 : (cycleGraph 4).Adj (f (0, 0)) (f (0, 1)) := f.map_adj_iff.mpr (by decide)
  have h00_10 : ¬ (cycleGraph 4).Adj (f (0, 0)) (f (1, 0)) := fun h ↦ by
    have := f.map_adj_iff.mp h; exact absurd this (by decide)
  have h00_11 : ¬ (cycleGraph 4).Adj (f (0, 0)) (f (1, 1)) := fun h ↦ by
    have := f.map_adj_iff.mp h; exact absurd this (by decide)
  have hne₁ : f (0, 0) ≠ f (1, 0) := f.injective.ne (by decide)
  have hne₂ : f (0, 0) ≠ f (1, 1) := f.injective.ne (by decide)
  have hne₃ : f (1, 0) ≠ f (1, 1) := f.injective.ne (by decide)
  have hkey : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ¬ (cycleGraph 4).Adj a b → ¬ (cycleGraph 4).Adj a c → False := by decide
  exact hkey (f (0, 0)) (f (1, 0)) (f (1, 1)) hne₁ hne₂ hne₃ h00_10 h00_11

/-- Negative `[Nontrivial]` witness for `EdgeLabeling.IsBicolouredIndFree`: swapping the color
pair on `(cycleGraph 4).toTopEdgeLabeling` produces a `(0, 1)`-bicoloured induced copy of
`disjCliques 2 2`. -/
theorem not_isBicolouredIndFree_cycleGraph_four_disjCliques_two_two_swap :
    ¬ (cycleGraph 4).toTopEdgeLabeling.IsBicolouredIndFree (disjCliques 2 2) 0 1 := by
  intro hfree
  let g : Fin 2 × Fin 2 ↪ Fin 4 :=
    ⟨fun p ↦ ⟨p.1.val + 2 * p.2.val, by omega⟩, fun p₁ p₂ h ↦ by
      fin_cases p₁ <;> fin_cases p₂ <;> simp_all⟩
  refine hfree ⟨g, fun u v huv ↦ ?_⟩
  rw [toTopEdgeLabeling_get]
  fin_cases u <;> fin_cases v
  all_goals first | exact (huv rfl).elim | decide

/-- Positive `[Nontrivial]` witness for `EdgeLabeling.IsBicolouredIndFree` on `Fin 3`:
`(pathGraph 3).toTopEdgeLabeling` avoids `(1, 0)`-bicoloured induced copies of
`⊤ : SimpleGraph (Fin 3)`. -/
theorem isBicolouredIndFree_pathGraph_three_top :
    (pathGraph 3).toTopEdgeLabeling.IsBicolouredIndFree (⊤ : SimpleGraph (Fin 3)) 1 0 := by
  intro hcopy
  obtain ⟨f⟩ := hcopy.isIndContained_labelGraph (by decide : (1 : Fin 2) ≠ 0)
  rw [toTopEdgeLabeling_labelGraph] at f
  have h01 : (pathGraph 3).Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
  have h02 : (pathGraph 3).Adj (f 0) (f 2) := f.map_adj_iff.mpr (by decide)
  have h12 : (pathGraph 3).Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
  have hkey : ∀ a b c : Fin 3,
      (pathGraph 3).Adj a b → (pathGraph 3).Adj a c → (pathGraph 3).Adj b c → False := by decide
  exact hkey (f 0) (f 1) (f 2) h01 h02 h12

/-- Negative `[Nontrivial]` witness for `EdgeLabeling.IsBicolouredIndFree` on `Fin 3`:
`(pathGraph 3).toTopEdgeLabeling` contains a `(1, 0)`-bicoloured induced copy of `pathGraph 3`. -/
theorem not_isBicolouredIndFree_pathGraph_three_self :
    ¬ (pathGraph 3).toTopEdgeLabeling.IsBicolouredIndFree (pathGraph 3) 1 0 := by
  intro hfree
  refine hfree ⟨Function.Embedding.refl (Fin 3), fun u v huv ↦ ?_⟩
  simp [toTopEdgeLabeling_get]

/-- Positive `[Nontrivial]` witness for `EdgeLabeling.HasMonochromaticCliqueCoverLE`:
`(pathGraph 3).toTopEdgeLabeling` admits a monochromatic clique cover of size `2`. -/
theorem hasMonochromaticCliqueCoverLE_two_pathGraph_three :
    (pathGraph 3).toTopEdgeLabeling.HasMonochromaticCliqueCoverLE 2 :=
  (EdgeLabeling.hasMonochromaticCliqueCoverLE_toTopEdgeLabeling_iff (pathGraph 3) 2).mpr
    hasCochromaticNumberLE_pathGraph_three

/-- Negative `[Nontrivial]` witness for `EdgeLabeling.HasMonochromaticCliqueCoverLE`:
`(pathGraph 3).toTopEdgeLabeling` does not admit a monochromatic clique cover of size `1`. -/
theorem not_hasMonochromaticCliqueCoverLE_one_pathGraph_three :
    ¬ (pathGraph 3).toTopEdgeLabeling.HasMonochromaticCliqueCoverLE 1 :=
  (EdgeLabeling.hasMonochromaticCliqueCoverLE_toTopEdgeLabeling_iff (pathGraph 3) 1).not.mpr
    not_hasCochromaticNumberLE_one_pathGraph_three

/-- Exact `maxMonochromaticCliqueNum` computation on `[Nontrivial]` `Fin 3`:
`(pathGraph 3).toTopEdgeLabeling.maxMonochromaticCliqueNum = 2`. -/
theorem maxMonochromaticCliqueNum_toTopEdgeLabeling_pathGraph_three :
    (pathGraph 3).toTopEdgeLabeling.maxMonochromaticCliqueNum = 2 := by
  rw [EdgeLabeling.maxMonochromaticCliqueNum_fin_two, toTopEdgeLabeling_labelGraph]
  apply le_antisymm
  · rw [homogNum_def, max_le_iff]
    constructor
    · by_contra hgt; push Not at hgt
      obtain ⟨S, hS⟩ := (pathGraph 3).exists_isNIndepSet_indepNum
      have hcard : S.card = 3 := le_antisymm
        ((Finset.card_le_univ S).trans (by simp)) (by rw [hS.card_eq]; omega)
      have hU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      exact hS.isIndepSet (hU ▸ Finset.mem_univ (0 : Fin 3)) (hU ▸ Finset.mem_univ (1 : Fin 3))
        (by decide) (by decide)
    · by_contra hgt; push Not at hgt
      obtain ⟨S, hS⟩ := (pathGraph 3).exists_isNClique_cliqueNum
      have hcard : S.card = 3 := le_antisymm
        ((Finset.card_le_univ S).trans (by simp)) (by rw [hS.card_eq]; omega)
      have hU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      have hadj : (pathGraph 3).Adj (0 : Fin 3) 2 :=
        hS.isClique (hU ▸ Finset.mem_univ 0) (hU ▸ Finset.mem_univ 2) (by decide)
      exact absurd hadj (by decide)
  · exact two_le_homogNum_of_nontrivial (pathGraph 3)

end Witnesses

end SimpleGraph
