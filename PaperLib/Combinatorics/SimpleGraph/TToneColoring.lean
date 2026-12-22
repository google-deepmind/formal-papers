module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# $t$-Tone Colorings, the $t$-Tone Chromatic Number, and Open $t$-Tone Conjectures

Reusable theory of **$t$-tone graph colorings**, partial $t$-tone colorings, the $t$-tone
chromatic number $\tau_t(G)$, structural monotonicity and exact small-graph benchmarks, and
canonical open conjecture predicates on `SimpleGraph`:

1. **Definitions and core API**: `SimpleGraph.IsTToneColoring`,
   `SimpleGraph.IsPartialTToneColoring`, `SimpleGraph.IsTToneColorable`, and
   `SimpleGraph.tToneChromaticNumber` on finite simple graphs `[Finite V]`, with definitional and
   unfolding characterizations, `t`-monotonicity, `k`-monotonicity, subgraph/embedding/isomorphism
   invariance, `Fin`-card upper bounds, and `[Nonempty V]` lower bounds.
2. **Equivalence with proper colorings at `t = 1`**:
   `SimpleGraph.isTToneColorable_one_iff_colorable` and `SimpleGraph.tToneChromaticNumber_one_eq`,
   identifying $\tau_1(G)$ with the standard chromatic number $\chi(G)$.
3. **Exact benchmarks**: exact values for edgeless graphs `⊥`, complete graphs `⊤`, `cycleGraph 3`
   ($\tau_2(C_3) = 6$), and `pathGraph 3` ($\tau_2(P_3) = 5$).
4. **Canonical open conjectures**: `SimpleGraph.TTonePlanarSqrtBoundConjecture`,
   `SimpleGraph.TTonePlanarSharpConjecture`, `SimpleGraph.TTonePlanarGirthFiveConjecture`, and
   `SimpleGraph.TToneCyclePathEventuallyEqConjecture`, together with finite-type equivalences.

## Main declarations

- `SimpleGraph.IsTToneColoring`, `SimpleGraph.IsPartialTToneColoring`,
  `SimpleGraph.IsTToneColorable`, `SimpleGraph.tToneChromaticNumber`
- `SimpleGraph.tToneChromaticNumber_spec`, `SimpleGraph.tToneChromaticNumber_le_iff`,
  `SimpleGraph.le_tToneChromaticNumber_iff`, `SimpleGraph.tToneChromaticNumber_eq_iff`
- `SimpleGraph.tToneChromaticNumber_mono`, `SimpleGraph.tToneChromaticNumber_mono_t`,
  `SimpleGraph.tToneChromaticNumber_le_of_hom_injective`,
  `SimpleGraph.tToneChromaticNumber_le_of_embedding`, `SimpleGraph.Iso.tToneChromaticNumber_eq`
- `SimpleGraph.isTToneColorable_one_iff_colorable`, `SimpleGraph.tToneChromaticNumber_one_eq`,
  `SimpleGraph.tToneChromaticNumber_one_eq_chromaticNumber`
- `SimpleGraph.tToneChromaticNumber_bot`, `SimpleGraph.tToneChromaticNumber_top`,
  `SimpleGraph.tToneChromaticNumber_cycleGraph_three_two`,
  `SimpleGraph.tToneChromaticNumber_pathGraph_three_two`
- `SimpleGraph.TTonePlanarSqrtBoundConjecture`, `SimpleGraph.TTonePlanarSharpConjecture`,
  `SimpleGraph.TTonePlanarGirthFiveConjecture`, `SimpleGraph.TToneCyclePathEventuallyEqConjecture`

## References

* Daniel W. Cranston, Hudson LaFayette, *The $t$-Tone Chromatic Number of Classes of Sparse
  Graphs*, arXiv:2212.00610 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. $t$-Tone Colorings, Partial Colorings, and $t$-Tone Chromatic Number -/

section CoreDefs

variable {V W C D : Type*}

/-- A *$t$-tone coloring* of a simple graph `G` with colors in `C` assigns to each vertex `v` a
`t`-element subset `f v : Finset C` such that `(f u ∩ f v).card < G.edist u v` for all
distinct `u, v : V`. -/
@[expose] def IsTToneColoring (G : SimpleGraph V) (t : ℕ) [DecidableEq C] (f : V → Finset C) :
    Prop :=
  (∀ v : V, (f v).card = t) ∧
    ∀ ⦃u v : V⦄, u ≠ v → ((f u ∩ f v).card : ℕ∞) < G.edist u v

/-- Definitional expansion of `SimpleGraph.IsTToneColoring`. -/
lemma isTToneColoring_def (G : SimpleGraph V) (t : ℕ) [DecidableEq C] (f : V → Finset C) :
    G.IsTToneColoring t f =
      ((∀ v : V, (f v).card = t) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ((f u ∩ f v).card : ℕ∞) < G.edist u v) := rfl

/-- Unfolding characterization of `SimpleGraph.IsTToneColoring`. -/
lemma isTToneColoring_iff {G : SimpleGraph V} {t : ℕ} [DecidableEq C] {f : V → Finset C} :
    G.IsTToneColoring t f ↔
      (∀ v : V, (f v).card = t) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ((f u ∩ f v).card : ℕ∞) < G.edist u v := Iff.rfl

/-- A *partial $t$-tone coloring* of `G` assigns to each vertex `v` either a `t`-element color set
or `∅`, while preserving `(f u ∩ f v).card < G.edist u v` for all distinct `u, v : V`. -/
@[expose] def IsPartialTToneColoring (G : SimpleGraph V) (t : ℕ) [DecidableEq C]
    (f : V → Finset C) : Prop :=
  (∀ v : V, (f v).card = t ∨ f v = ∅) ∧
    ∀ ⦃u v : V⦄, u ≠ v → ((f u ∩ f v).card : ℕ∞) < G.edist u v

/-- Definitional expansion of `SimpleGraph.IsPartialTToneColoring`. -/
lemma isPartialTToneColoring_def (G : SimpleGraph V) (t : ℕ) [DecidableEq C]
    (f : V → Finset C) :
    G.IsPartialTToneColoring t f =
      ((∀ v : V, (f v).card = t ∨ f v = ∅) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ((f u ∩ f v).card : ℕ∞) < G.edist u v) := rfl

/-- Unfolding characterization of `SimpleGraph.IsPartialTToneColoring`. -/
lemma isPartialTToneColoring_iff {G : SimpleGraph V} {t : ℕ} [DecidableEq C]
    {f : V → Finset C} :
    G.IsPartialTToneColoring t f ↔
      (∀ v : V, (f v).card = t ∨ f v = ∅) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ((f u ∩ f v).card : ℕ∞) < G.edist u v := Iff.rfl

/-- Every $t$-tone coloring is a partial $t$-tone coloring. -/
theorem IsTToneColoring.isPartialTToneColoring {G : SimpleGraph V} {t : ℕ} [DecidableEq C]
    {f : V → Finset C} (hf : G.IsTToneColoring t f) : G.IsPartialTToneColoring t f :=
  ⟨fun v ↦ Or.inl (hf.1 v), hf.2⟩

/-- Assigning `∅` to every vertex gives a partial $t$-tone coloring of `G`. -/
theorem isPartialTToneColoring_empty (G : SimpleGraph V) (t : ℕ) [DecidableEq C] :
    G.IsPartialTToneColoring t (fun _ : V ↦ (∅ : Finset C)) :=
  ⟨fun _ ↦ Or.inr rfl, fun _ _ huv ↦ by simpa using G.edist_pos_of_ne huv⟩

/-- A simple graph `G` is *$t$-tone $k$-colorable* if it admits a $t$-tone coloring using colors
from `Fin k`. -/
@[expose] def IsTToneColorable (G : SimpleGraph V) (t k : ℕ) : Prop :=
  ∃ f : V → Finset (Fin k), G.IsTToneColoring t f

/-- Definitional expansion of `SimpleGraph.IsTToneColorable`. -/
lemma isTToneColorable_def (G : SimpleGraph V) (t k : ℕ) :
    G.IsTToneColorable t k = ∃ f : V → Finset (Fin k), G.IsTToneColoring t f := rfl

/-- Unfolding characterization of `SimpleGraph.IsTToneColorable`. -/
lemma isTToneColorable_iff {G : SimpleGraph V} {t k : ℕ} :
    G.IsTToneColorable t k ↔ ∃ f : V → Finset (Fin k), G.IsTToneColoring t f := Iff.rfl

/-- Extracting a concrete $t$-tone coloring from `G.IsTToneColorable t k`. -/
theorem IsTToneColorable.exists_isTToneColoring {G : SimpleGraph V} {t k : ℕ}
    (h : G.IsTToneColorable t k) : ∃ f : V → Finset (Fin k), G.IsTToneColoring t f := h

/-- Mapping a $t$-tone coloring along an embedding of color types preserves $t$-tone validity. -/
theorem IsTToneColoring.map_colors {G : SimpleGraph V} {t : ℕ} [DecidableEq C] [DecidableEq D]
    {f : V → Finset C} (hf : G.IsTToneColoring t f) (e : C ↪ D) :
    G.IsTToneColoring t (fun v ↦ (f v).map e) := by
  refine ⟨fun v ↦ by simp [hf.1 v], fun u v huv ↦ ?_⟩
  rw [← Finset.map_inter, Finset.card_map]
  exact hf.2 huv

/-- A $t$-tone coloring into a finite color type `C` witnesses `G.IsTToneColorable t |C|`. -/
theorem IsTToneColoring.isTToneColorable {G : SimpleGraph V} {t : ℕ} [Fintype C] [DecidableEq C]
    {f : V → Finset C} (hf : G.IsTToneColoring t f) :
    G.IsTToneColorable t (Fintype.card C) :=
  ⟨fun v ↦ (f v).map (Fintype.equivFin C).toEmbedding,
    hf.map_colors (Fintype.equivFin C).toEmbedding⟩

/-- Monotonicity of `SimpleGraph.IsTToneColorable` in the palette size `k`. -/
theorem IsTToneColorable.mono {G : SimpleGraph V} {t k l : ℕ} (hk : G.IsTToneColorable t k)
    (hkl : k ≤ l) : G.IsTToneColorable t l := by
  obtain ⟨f, hf⟩ := hk
  exact ⟨fun v ↦ (f v).map (Fin.castLEEmb hkl), hf.map_colors (Fin.castLEEmb hkl)⟩

/-- Monotonicity of `SimpleGraph.IsTToneColorable` in `t`: reducing the tone parameter preserves
$k$-colorability. -/
theorem IsTToneColorable.mono_t {G : SimpleGraph V} {t₁ t₂ k : ℕ} (ht : t₁ ≤ t₂)
    (h : G.IsTToneColorable t₂ k) : G.IsTToneColorable t₁ k := by
  classical
  obtain ⟨f, hf⟩ := h
  choose g hg_sub hg_card using fun v : V ↦
    Finset.exists_subset_card_eq ((hf.1 v).symm ▸ ht : t₁ ≤ (f v).card)
  refine ⟨g, hg_card, fun u v huv ↦ ?_⟩
  have hle : ((g u ∩ g v).card : ℕ∞) ≤ ((f u ∩ f v).card : ℕ∞) := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter (hg_sub u) (hg_sub v))
  exact lt_of_le_of_lt hle (hf.2 huv)

/-- Every finite simple graph `G` is $t$-tone `(t * Nat.card V)`-colorable via pairwise disjoint
$t$-element blocks. -/
theorem isTToneColorable_mul_card (G : SimpleGraph V) [Finite V] (t : ℕ) :
    G.IsTToneColorable t (t * Nat.card V) := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr (Nat.card_eq_fintype_card).symm)
  let block : V → Finset (Fin (t * Nat.card V)) := fun v ↦
    (Finset.univ : Finset (Fin t)).map
      ⟨fun i ↦ ⟨t * (e v).val + i.val, by
        have hv : (e v).val < Nat.card V := (e v).isLt
        have hi : i.val < t := i.isLt
        calc
          t * (e v).val + i.val < t * (e v).val + t := by omega
          _ = t * ((e v).val + 1) := by ring
          _ ≤ t * Nat.card V := Nat.mul_le_mul_left t hv⟩,
        fun i j hij ↦ by
          simp only [Fin.mk.injEq] at hij
          exact Fin.ext (by omega)⟩
  refine ⟨block, fun v ↦ by simp [block], fun u v huv ↦ ?_⟩
  have hdisj : Disjoint (block u) (block v) := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [block, Finset.mem_map, Finset.mem_univ, true_and] at hxu hxv
    obtain ⟨i, hi⟩ := hxu
    obtain ⟨j, hj⟩ := hxv
    have heq : t * (e u).val + i.val = t * (e v).val + j.val := by
      have hi' : t * (e u).val + i.val = x.val := congrArg Fin.val hi
      have hj' : t * (e v).val + j.val = x.val := congrArg Fin.val hj
      exact hi'.trans hj'.symm
    have hlt : (e u).val = (e v).val := by
      have hi' := i.isLt
      have hj' := j.isLt
      have hdiv : (t * (e u).val + i.val) / t = (t * (e v).val + j.val) / t := congrArg (· / t) heq
      have htpos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) hi'
      simpa [Nat.mul_add_div htpos, Nat.div_eq_of_lt hi', Nat.div_eq_of_lt hj'] using hdiv
    exact huv (e.injective (Fin.ext hlt))
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, Nat.cast_zero]
  exact G.edist_pos_of_ne huv

/-- The *$t$-tone chromatic number* $\tau_t(G)$ of a simple graph `G`: the minimum `k : ℕ`
such that `G` admits a $t$-tone coloring into `Fin k` (`0` if `G` is not $t$-tone colorable for
any finite `k`). -/
@[expose] noncomputable def tToneChromaticNumber (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k : ℕ | G.IsTToneColorable t k}

/-- Definitional expansion of `SimpleGraph.tToneChromaticNumber`. -/
lemma tToneChromaticNumber_def (G : SimpleGraph V) (t : ℕ) :
    G.tToneChromaticNumber t = sInf {k : ℕ | G.IsTToneColorable t k} := rfl

/-- Every finite simple graph `G` is $t$-tone `(G.tToneChromaticNumber t)`-colorable. -/
theorem tToneChromaticNumber_spec (G : SimpleGraph V) [Finite V] (t : ℕ) :
    G.IsTToneColorable t (G.tToneChromaticNumber t) :=
  Nat.sInf_mem (s := {k : ℕ | G.IsTToneColorable t k})
    ⟨t * Nat.card V, G.isTToneColorable_mul_card t⟩

/-- If `G` is $t$-tone `k`-colorable, then `G.tToneChromaticNumber t ≤ k`. -/
theorem tToneChromaticNumber_le {G : SimpleGraph V} {t k : ℕ}
    (hk : G.IsTToneColorable t k) : G.tToneChromaticNumber t ≤ k :=
  Nat.sInf_le hk

/-- `G.tToneChromaticNumber t ≤ k` if and only if `G` is $t$-tone `k`-colorable. -/
theorem tToneChromaticNumber_le_iff {G : SimpleGraph V} [Finite V] {t k : ℕ} :
    G.tToneChromaticNumber t ≤ k ↔ G.IsTToneColorable t k :=
  ⟨fun h ↦ (G.tToneChromaticNumber_spec t).mono h, tToneChromaticNumber_le⟩

/-- `k ≤ G.tToneChromaticNumber t` if and only if `G` is not $t$-tone `l`-colorable for any
`l < k`. -/
theorem le_tToneChromaticNumber_iff {G : SimpleGraph V} [Finite V] {t k : ℕ} :
    k ≤ G.tToneChromaticNumber t ↔ ∀ l < k, ¬ G.IsTToneColorable t l :=
  ⟨fun hk _ hlt hl ↦ absurd (tToneChromaticNumber_le hl) (not_le_of_gt (hlt.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt (G.tToneChromaticNumber_spec t)⟩

/-- Exact characterization of `G.tToneChromaticNumber t = k`. -/
theorem tToneChromaticNumber_eq_iff {G : SimpleGraph V} [Finite V] {t k : ℕ} :
    G.tToneChromaticNumber t = k ↔
      G.IsTToneColorable t k ∧ ∀ l < k, ¬ G.IsTToneColorable t l := by
  rw [le_antisymm_iff, tToneChromaticNumber_le_iff, le_tToneChromaticNumber_iff]

/-- Upper bound `G.tToneChromaticNumber t ≤ t * Nat.card V` for any finite graph `G`. -/
theorem tToneChromaticNumber_le_mul_card (G : SimpleGraph V) [Finite V] (t : ℕ) :
    G.tToneChromaticNumber t ≤ t * Nat.card V :=
  tToneChromaticNumber_le (G.isTToneColorable_mul_card t)

/-- Lower bound `t ≤ G.tToneChromaticNumber t` whenever `V` is nonempty. -/
theorem le_tToneChromaticNumber_of_nonempty (G : SimpleGraph V) [Finite V] [Nonempty V] (t : ℕ) :
    t ≤ G.tToneChromaticNumber t := by
  obtain ⟨f, hf⟩ := G.tToneChromaticNumber_spec t
  obtain ⟨v₀⟩ := ‹Nonempty V›
  simpa [hf.1 v₀] using Finset.card_le_univ (f v₀)

/-- Monotonicity of `SimpleGraph.tToneChromaticNumber` in `t`. -/
theorem tToneChromaticNumber_mono_t (G : SimpleGraph V) [Finite V] {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    G.tToneChromaticNumber t₁ ≤ G.tToneChromaticNumber t₂ :=
  tToneChromaticNumber_le ((G.tToneChromaticNumber_spec t₂).mono_t ht)

end CoreDefs

/-! ### 2. Subgraphs, Embeddings, and Graph Isomorphisms -/

section SubgraphsAndIsos

variable {V W C : Type*}

/-- Spanning-subgraph restriction of a $t$-tone coloring: if `H ≤ G`, every $t$-tone coloring of `G`
is a $t$-tone coloring of `H`. -/
theorem IsTToneColoring.mono_graph {H G : SimpleGraph V} {t : ℕ} [DecidableEq C]
    {f : V → Finset C} (hle : H ≤ G) (hf : G.IsTToneColoring t f) : H.IsTToneColoring t f :=
  ⟨hf.1, fun _ _ huv ↦ lt_of_lt_of_le (hf.2 huv) (edist_anti hle)⟩

/-- Pullback of a $t$-tone coloring along an injective graph homomorphism `φ : H →g G`. -/
theorem IsTToneColoring.comp_hom_injective {H : SimpleGraph W} {G : SimpleGraph V} {t : ℕ}
    [DecidableEq C] {f : V → Finset C} (φ : H →g G) (hφ : Function.Injective φ)
    (hf : G.IsTToneColoring t f) : H.IsTToneColoring t (fun w ↦ f (φ w)) :=
  ⟨fun w ↦ hf.1 (φ w), fun _ _ huv ↦
    lt_of_lt_of_le (hf.2 (hφ.ne huv)) (φ.edist_le _ _)⟩

/-- Pullback of a $t$-tone coloring along a graph embedding `φ : H ↪g G`. -/
theorem IsTToneColoring.comp_embedding {H : SimpleGraph W} {G : SimpleGraph V} {t : ℕ}
    [DecidableEq C] {f : V → Finset C} (φ : H ↪g G) (hf : G.IsTToneColoring t f) :
    H.IsTToneColoring t (fun w ↦ f (φ w)) :=
  hf.comp_hom_injective φ.toHom φ.injective

/-- Pullback of a $t$-tone coloring along a graph isomorphism `e : H ≃g G`. -/
theorem IsTToneColoring.comp_iso {H : SimpleGraph W} {G : SimpleGraph V} {t : ℕ}
    [DecidableEq C] {f : V → Finset C} (e : H ≃g G) (hf : G.IsTToneColoring t f) :
    H.IsTToneColoring t (fun w ↦ f (e w)) :=
  hf.comp_hom_injective e.toHom e.injective

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsTToneColorable`. -/
theorem IsTToneColorable.mono_graph {H G : SimpleGraph V} {t k : ℕ} (hle : H ≤ G)
    (hG : G.IsTToneColorable t k) : H.IsTToneColorable t k :=
  let ⟨f, hf⟩ := hG; ⟨f, hf.mono_graph hle⟩

/-- Subgraph monotonicity of `SimpleGraph.IsTToneColorable` along an injective homomorphism. -/
theorem IsTToneColorable.of_hom_injective {H : SimpleGraph W} {G : SimpleGraph V} {t k : ℕ}
    (φ : H →g G) (hφ : Function.Injective φ) (hG : G.IsTToneColorable t k) :
    H.IsTToneColorable t k :=
  let ⟨f, hf⟩ := hG; ⟨fun w ↦ f (φ w), hf.comp_hom_injective φ hφ⟩

/-- Subgraph monotonicity of `SimpleGraph.IsTToneColorable` along a graph embedding. -/
theorem IsTToneColorable.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} {t k : ℕ}
    (φ : H ↪g G) (hG : G.IsTToneColorable t k) : H.IsTToneColorable t k :=
  hG.of_hom_injective φ.toHom φ.injective

/-- Isomorphism invariance of `SimpleGraph.IsTToneColorable`. -/
theorem Iso.isTToneColorable_iff {H : SimpleGraph W} {G : SimpleGraph V} {t k : ℕ}
    (e : H ≃g G) : H.IsTToneColorable t k ↔ G.IsTToneColorable t k :=
  ⟨fun hH ↦ hH.of_hom_injective e.symm.toHom e.symm.injective,
    fun hG ↦ hG.of_hom_injective e.toHom e.injective⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.tToneChromaticNumber`. -/
theorem tToneChromaticNumber_mono {H G : SimpleGraph V} [Finite V] (hle : H ≤ G) (t : ℕ) :
    H.tToneChromaticNumber t ≤ G.tToneChromaticNumber t :=
  tToneChromaticNumber_le ((G.tToneChromaticNumber_spec t).mono_graph hle)

/-- Subgraph monotonicity of `SimpleGraph.tToneChromaticNumber` along an injective homomorphism. -/
theorem tToneChromaticNumber_le_of_hom_injective {H : SimpleGraph W} {G : SimpleGraph V}
    [Finite V] (φ : H →g G) (hφ : Function.Injective φ) (t : ℕ) :
    H.tToneChromaticNumber t ≤ G.tToneChromaticNumber t :=
  tToneChromaticNumber_le ((G.tToneChromaticNumber_spec t).of_hom_injective φ hφ)

/-- Induced-subgraph monotonicity of `SimpleGraph.tToneChromaticNumber` along a graph
embedding. -/
theorem tToneChromaticNumber_le_of_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    [Finite V] (φ : H ↪g G) (t : ℕ) :
    H.tToneChromaticNumber t ≤ G.tToneChromaticNumber t :=
  tToneChromaticNumber_le ((G.tToneChromaticNumber_spec t).of_embedding φ)

/-- Graph isomorphisms preserve `SimpleGraph.tToneChromaticNumber`. -/
theorem Iso.tToneChromaticNumber_eq {H : SimpleGraph W} {G : SimpleGraph V}
    [Finite W] [Finite V] (e : H ≃g G) (t : ℕ) :
    H.tToneChromaticNumber t = G.tToneChromaticNumber t :=
  le_antisymm (tToneChromaticNumber_le_of_hom_injective e.toHom e.injective t)
    (tToneChromaticNumber_le_of_hom_injective e.symm.toHom e.symm.injective t)

end SubgraphsAndIsos

/-! ### 3. Equivalence with Standard Chromatic Number at `t = 1` -/

section ToneOne

variable {V : Type*}

/-- A simple graph is $1$-tone $k$-colorable if and only if it is $k$-colorable. -/
theorem isTToneColorable_one_iff_colorable (G : SimpleGraph V) (k : ℕ) :
    G.IsTToneColorable 1 k ↔ G.Colorable k := by
  constructor
  · rintro ⟨f, hcard, hdist⟩
    choose c hc using fun v : V ↦ Finset.card_eq_one.mp (hcard v)
    refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
    have hlt := hdist huv.ne
    rw [edist_eq_one_iff_adj.mpr huv, hc u, hc v] at hlt
    intro hcu
    rw [hcu, Finset.inter_self, Finset.card_singleton, Nat.cast_one] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨C⟩
    refine ⟨fun v ↦ {C v}, fun _ ↦ Finset.card_singleton _, fun u v huv ↦ ?_⟩
    by_cases hadj : G.Adj u v
    · have hne : C u ≠ C v := C.valid hadj
      have hinter : ({C u} ∩ {C v} : Finset (Fin k)) = ∅ := by
        ext x; simp [hne]
      rw [hinter, Finset.card_empty, Nat.cast_zero]
      exact G.edist_pos_of_ne huv
    · have h1 : ¬ G.edist u v ≤ 1 := fun hle ↦ by
        rcases edist_le_one_iff_adj_or_eq.mp hle with h | rfl
        · exact hadj h
        · exact huv rfl
      have hcard_le : ({C u} ∩ {C v} : Finset (Fin k)).card ≤ 1 :=
        Finset.card_le_card (Finset.inter_subset_left (s₁ := {C u}) (s₂ := {C v})) |>.trans_eq
          (Finset.card_singleton (C u))
      have hlt : (({C u} ∩ {C v} : Finset (Fin k)).card : ℕ∞) ≤ 1 := by
        exact_mod_cast hcard_le
      exact lt_of_le_of_lt hlt (not_le.mp h1)

/-- For every finite simple graph `G`, `G.tToneChromaticNumber 1` equals `G.chromaticNumber` in
`ℕ∞`. -/
theorem tToneChromaticNumber_one_eq (G : SimpleGraph V) [Finite V] :
    (G.tToneChromaticNumber 1 : ℕ∞) = G.chromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [tToneChromaticNumber_def, G.colorable_of_fintype.chromaticNumber_eq_sInf]
  simp_rw [isTToneColorable_one_iff_colorable]

/-- For every finite simple graph `G`, `G.tToneChromaticNumber 1` equals `G.chromaticNumber.toNat`.
-/
theorem tToneChromaticNumber_one_eq_chromaticNumber (G : SimpleGraph V) [Finite V] :
    G.tToneChromaticNumber 1 = ENat.toNat G.chromaticNumber := by
  have h := congrArg ENat.toNat (G.tToneChromaticNumber_one_eq)
  simpa using h

end ToneOne

/-! ### 4. Basic Exact Values and Concrete Witnesses -/

section Benchmarks

/-- The $t$-tone chromatic number of a finite nonempty edgeless graph is `t`. -/
theorem tToneChromaticNumber_bot {V : Type*} [Finite V] [Nonempty V] (t : ℕ) :
    (⊥ : SimpleGraph V).tToneChromaticNumber t = t := by
  refine le_antisymm ?_ ((⊥ : SimpleGraph V).le_tToneChromaticNumber_of_nonempty t)
  refine tToneChromaticNumber_le ⟨fun _ ↦ Finset.univ, fun _ ↦ by simp, fun u v huv ↦ ?_⟩
  rw [edist_bot_of_ne huv]
  exact ENat.natCast_lt_top _

/-- The $t$-tone chromatic number of the complete graph on a finite type `V` is `t * |V|`. -/
theorem tToneChromaticNumber_top {V : Type*} [Fintype V] (t : ℕ) :
    (⊤ : SimpleGraph V).tToneChromaticNumber t = t * Fintype.card V := by
  refine le_antisymm ?_ ?_
  · simpa [Nat.card_eq_fintype_card] using
      (⊤ : SimpleGraph V).tToneChromaticNumber_le_mul_card t
  · rw [le_tToneChromaticNumber_iff]
    rintro l hl ⟨f, hcard, hdist⟩
    have hdisj : (Set.univ : Set V).PairwiseDisjoint f := fun u _ v _ huv ↦ by
      have hlt := hdist huv
      rw [edist_top_of_ne huv, Nat.cast_lt_one] at hlt
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hlt)
    have hsum : (∑ v : V, (f v).card) = (Finset.univ.biUnion f).card :=
      (Finset.card_biUnion (fun u _ v _ huv ↦ hdisj (Set.mem_univ u) (Set.mem_univ v) huv)).symm
    have hle : ∑ v : V, (f v).card ≤ l := by
      rw [hsum]
      simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion f)
    simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [mul_comm] at hle
    omega

/-- Witness: `τ₂(C₃) = 6`. -/
theorem tToneChromaticNumber_cycleGraph_three_two :
    (cycleGraph 3).tToneChromaticNumber 2 = 6 := by
  have hiso : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by decide }
  rw [hiso.tToneChromaticNumber_eq 2, tToneChromaticNumber_top]
  simp

/-- Witness: `τ₂(P₃) = 5`. -/
theorem tToneChromaticNumber_pathGraph_three_two :
    (pathGraph 3).tToneChromaticNumber 2 = 5 := by
  rw [tToneChromaticNumber_eq_iff]
  have h01_adj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12_adj : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have h01 : (pathGraph 3).edist 0 1 = 1 := edist_eq_one_iff_adj.mpr h01_adj
  have h12 : (pathGraph 3).edist 1 2 = 1 := edist_eq_one_iff_adj.mpr h12_adj
  have h02 : (pathGraph 3).edist 0 2 = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
  refine ⟨⟨![{0, 1}, {2, 3}, {0, 4}], by decide, ?_⟩, ?_⟩
  · intro u v huv
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · change (({0, 1} ∩ {2, 3} : Finset (Fin 5)).card : ℕ∞) < (pathGraph 3).edist 0 1
      rw [h01]; decide
    · change (({0, 1} ∩ {0, 4} : Finset (Fin 5)).card : ℕ∞) < (pathGraph 3).edist 0 2
      rw [h02]; decide
    · change (({2, 3} ∩ {0, 1} : Finset (Fin 5)).card : ℕ∞) < (pathGraph 3).edist 1 0
      rw [edist_comm, h01]; decide
    · exact (huv rfl).elim
    · change (({2, 3} ∩ {0, 4} : Finset (Fin 5)).card : ℕ∞) < (pathGraph 3).edist 1 2
      rw [h12]; decide
    · change (({0, 4} ∩ {0, 1} : Finset (Fin 5)).card : ℕ∞) < (pathGraph 3).edist 2 0
      rw [edist_comm, h02]; decide
    · change (({0, 4} ∩ {2, 3} : Finset (Fin 5)).card : ℕ∞) < (pathGraph 3).edist 2 1
      rw [edist_comm, h12]; decide
    · exact (huv rfl).elim
  · rintro l hl ⟨f, hcard, hdist⟩
    have hdisj01 : Disjoint (f 0) (f 1) := by
      have hlt := hdist (show (0 : Fin 3) ≠ 1 by decide)
      rw [h01, Nat.cast_lt_one] at hlt
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hlt)
    have hdisj12 : Disjoint (f 1) (f 2) := by
      have hlt := hdist (show (1 : Fin 3) ≠ 2 by decide)
      rw [h12, Nat.cast_lt_one] at hlt
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hlt)
    have h02_le : (f 0 ∩ f 2).card ≤ 1 := by
      have hle : (pathGraph 3).edist 0 2 ≤ 2 := by
        simpa using (Walk.cons h01_adj (.cons h12_adj .nil)).edist_le
      have hlt := lt_of_lt_of_le (hdist (show (0 : Fin 3) ≠ 2 by decide)) hle
      have hnat : (f 0 ∩ f 2).card < 2 := by exact_mod_cast hlt
      omega
    have h02u : 3 ≤ (f 0 ∪ f 2).card := by
      have hu := Finset.card_union_add_card_inter (f 0) (f 2)
      rw [hcard 0, hcard 2] at hu
      omega
    have hdisj1 : Disjoint (f 1) (f 0 ∪ f 2) :=
      Finset.disjoint_union_right.mpr ⟨hdisj01.symm, hdisj12⟩
    have hunion : 5 ≤ (f 1 ∪ (f 0 ∪ f 2)).card := by
      rw [Finset.card_union_of_disjoint hdisj1, hcard 1]
      omega
    have hle_l : (f 1 ∪ (f 0 ∪ f 2)).card ≤ l := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (f 1 ∪ (f 0 ∪ f 2))
    omega

end Benchmarks

/-! ### 5. Canonical Open Conjectures in $t$-Tone Coloring -/

section OpenConjectures

universe u

private noncomputable def isoFin {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ≃g G.map (Fintype.equivFin V).toEmbedding where
  toEquiv := Fintype.equivFin V
  map_rel_iff' := by
    intro a b
    simp only [Equiv.toEmbedding_apply, map_adj]
    constructor
    · rintro ⟨x, y, hadj, hx, hy⟩
      have hax : a = x := (Fintype.equivFin V).injective hx.symm
      have hby : b = y := (Fintype.equivFin V).injective hy.symm
      rwa [hax, hby]
    · intro hab
      exact ⟨a, b, hab, rfl, rfl⟩

private def isoUlift {n : ℕ} (G : SimpleGraph (Fin n)) :
    G ≃g G.map (Equiv.ulift.{u}.symm).toEmbedding where
  toEquiv := Equiv.ulift.{u}.symm
  map_rel_iff' := by
    intro a b
    simp only [Equiv.toEmbedding_apply, map_adj]
    constructor
    · rintro ⟨x, y, hadj, hx, hy⟩
      have hax : a = x := Equiv.ulift.{u}.symm.injective hx.symm
      have hby : b = y := Equiv.ulift.{u}.symm.injective hy.symm
      rwa [hax, hby]
    · intro hab
      exact ⟨a, b, hab, rfl, rfl⟩

/-- **Planar $2$-Tone Square-Root Bound Conjecture** (open): there exists an absolute constant
`C : ℝ` such that every finite planar graph `G` satisfies
`τ₂(G) ≤ √(3 * Δ(G)) + C`. -/
@[expose] def TTonePlanarSqrtBoundConjecture : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsTopologicallyPlanar →
      (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C

/-- Definitional expansion of `SimpleGraph.TTonePlanarSqrtBoundConjecture`. -/
lemma tTonePlanarSqrtBoundConjecture_def :
    TTonePlanarSqrtBoundConjecture =
      (∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar →
          (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C) := rfl

/-- Arbitrary-finitype characterization of `SimpleGraph.TTonePlanarSqrtBoundConjecture`. -/
theorem tTonePlanarSqrtBoundConjecture_iff_forall_fintype :
    TTonePlanarSqrtBoundConjecture ↔
      ∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar →
          (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun {V} _ G _ hpl ↦ ?_⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun n G _ hpl ↦ ?_⟩⟩
  · classical
    let e := isoFin G
    rw [e.tToneChromaticNumber_eq 2, e.maxDegree_eq]
    exact hC (Fintype.card V) _ ((e.isTopologicallyPlanar_iff).mp hpl)
  · classical
    let e := isoUlift.{u} G
    rw [e.tToneChromaticNumber_eq 2, e.maxDegree_eq]
    exact hC _ ((e.isTopologicallyPlanar_iff).mp hpl)

/-- **Planar $2$-Tone Sharp Conjecture** (open): every finite planar graph `G` satisfies
`τ₂(G) ≤ ⌈√(3 * Δ(G) + 121 / 4) + 1 / 4⌉₊`. -/
@[expose] def TTonePlanarSharpConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsTopologicallyPlanar →
      G.tToneChromaticNumber 2 ≤ ⌈Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4⌉₊

/-- Definitional expansion of `SimpleGraph.TTonePlanarSharpConjecture`. -/
lemma tTonePlanarSharpConjecture_def :
    TTonePlanarSharpConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar →
          G.tToneChromaticNumber 2 ≤ ⌈Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4⌉₊) :=
  rfl

/-- Arbitrary-finitype characterization of `SimpleGraph.TTonePlanarSharpConjecture`. -/
theorem tTonePlanarSharpConjecture_iff_forall_fintype :
    TTonePlanarSharpConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar →
          G.tToneChromaticNumber 2 ≤ ⌈Real.sqrt (3 * (G.maxDegree : ℝ) + 121 / 4) + 1 / 4⌉₊ := by
  refine ⟨fun h {V} _ G _ hpl ↦ ?_, fun h n G _ hpl ↦ ?_⟩
  · classical
    let e := isoFin G
    rw [e.tToneChromaticNumber_eq 2, e.maxDegree_eq]
    exact h (Fintype.card V) _ ((e.isTopologicallyPlanar_iff).mp hpl)
  · classical
    let e := isoUlift.{u} G
    rw [e.tToneChromaticNumber_eq 2, e.maxDegree_eq]
    exact h _ ((e.isTopologicallyPlanar_iff).mp hpl)

/-- **Planar Girth-$5$ $2$-Tone Conjecture** (open): there exists an absolute constant `C : ℝ`
such that every finite planar graph `G` of girth at least `5` satisfies
`τ₂(G) ≤ √(3 * Δ(G)) + C`. -/
@[expose] def TTonePlanarGirthFiveConjecture : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsTopologicallyPlanar → (5 : ℕ∞) ≤ G.egirth →
      (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C

/-- Definitional expansion of `SimpleGraph.TTonePlanarGirthFiveConjecture`. -/
lemma tTonePlanarGirthFiveConjecture_def :
    TTonePlanarGirthFiveConjecture =
      (∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar → (5 : ℕ∞) ≤ G.egirth →
          (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C) := rfl

/-- Arbitrary-finitype characterization of `SimpleGraph.TTonePlanarGirthFiveConjecture`. -/
theorem tTonePlanarGirthFiveConjecture_iff_forall_fintype :
    TTonePlanarGirthFiveConjecture ↔
      ∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTopologicallyPlanar → (5 : ℕ∞) ≤ G.egirth →
          (G.tToneChromaticNumber 2 : ℝ) ≤ Real.sqrt (3 * (G.maxDegree : ℝ)) + C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun {V} _ G _ hpl hg ↦ ?_⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun n G _ hpl hg ↦ ?_⟩⟩
  · classical
    let e := isoFin G
    rw [e.tToneChromaticNumber_eq 2, e.maxDegree_eq]
    exact hC (Fintype.card V) _ ((e.isTopologicallyPlanar_iff).mp hpl) (e.egirth_eq ▸ hg)
  · classical
    let e := isoUlift.{u} G
    rw [e.tToneChromaticNumber_eq 2, e.maxDegree_eq]
    exact hC _ ((e.isTopologicallyPlanar_iff).mp hpl) (e.egirth_eq ▸ hg)

/-- **Cycle vs. Path $t$-Tone Eventual Equality Conjecture** (open): for every `t ≥ 2`, there
exists `N : ℕ` such that `τ_t(C_n) = τ_t(P_n)` for all `n ≥ N`. -/
@[expose] def TToneCyclePathEventuallyEqConjecture : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (cycleGraph n).tToneChromaticNumber t = (pathGraph n).tToneChromaticNumber t

/-- Definitional expansion of `SimpleGraph.TToneCyclePathEventuallyEqConjecture`. -/
lemma tToneCyclePathEventuallyEqConjecture_def :
    TToneCyclePathEventuallyEqConjecture =
      (∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (cycleGraph n).tToneChromaticNumber t = (pathGraph n).tToneChromaticNumber t) := rfl

/-- Cycle-length `3 ≤ n` threshold equivalence for
`SimpleGraph.TToneCyclePathEventuallyEqConjecture`. -/
theorem tToneCyclePathEventuallyEqConjecture_iff_three_le :
    TToneCyclePathEventuallyEqConjecture ↔
      ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n →
        (cycleGraph n).tToneChromaticNumber t = (pathGraph n).tToneChromaticNumber t := by
  refine ⟨fun h t ht ↦ let ⟨N, hN⟩ := h t ht; ⟨N, fun n hn _ ↦ hN n hn⟩,
    fun h t ht ↦ let ⟨N, hN⟩ := h t ht; ⟨max N 3, fun n hn ↦ hN n (by omega) (by omega)⟩⟩

end OpenConjectures

end SimpleGraph
