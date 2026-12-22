module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.Exponent

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Zero-Sum Embeddings, Zero-Sum Ramsey Numbers, and Iterated Cauchy–Davenport Sumsets

This module develops the core infrastructure of zero-sum graph Ramsey theory over additive
commutative monoids and prime cyclic groups: zero-sum embeddings of a finite-edge graph into an
edge-labeled complete graph, zero-sum Ramsey arrows and zero-sum Ramsey numbers, functoriality,
monochromatic copy embedding, the additive-exponent divisibility criterion, comparison with
classical multicolor and two-color graph Ramsey numbers, concrete witnesses on `pathGraph 3` and
`⊤ : SimpleGraph (Fin 2)` over `ZMod 2`, and the iterated `s`-fold Cauchy–Davenport sumset bound
in `ZMod p`.

## Main declarations

- `SimpleGraph.IsZeroSumEmbedding`, `SimpleGraph.isZeroSumEmbedding_def`,
  `SimpleGraph.isZeroSumEmbedding_iff`, `SimpleGraph.topEdgeLabeling_apply_mapEdgeSet`,
  `SimpleGraph.sum_mapEdgeSet_eq_sum_equiv`, `SimpleGraph.sum_mapEdgeSet_sup_of_disjoint`,
  `SimpleGraph.sum_mapEdgeSet_disjiUnion`, `SimpleGraph.isZeroSumEmbedding_pullback_iff`,
  `SimpleGraph.IsZeroSumEmbedding.comp_embedding`, `SimpleGraph.Iso.isZeroSumEmbedding_iff`,
  `SimpleGraph.Copy.isZeroSumEmbedding_of_labelGraph`, `SimpleGraph.isZeroSumEmbedding_bot`,
  `SimpleGraph.isZeroSumEmbedding_of_eq_bot`.
- `SimpleGraph.IsZeroSumRamsey`, `SimpleGraph.isZeroSumRamsey_def`,
  `SimpleGraph.isZeroSumRamsey_iff`, `SimpleGraph.IsZeroSumRamsey.mono_host`,
  `SimpleGraph.IsZeroSumRamsey.mono_fin`, `SimpleGraph.Iso.isZeroSumRamsey_iff`,
  `SimpleGraph.not_isZeroSumRamsey_of_card_lt`, `SimpleGraph.isZeroSumRamsey_bot_of_card_le`.
- `SimpleGraph.zeroSumRamseyNumber`, `SimpleGraph.zeroSumRamseyNumber_def`,
  `SimpleGraph.isZeroSumRamsey_fin_zeroSumRamseyNumber`,
  `SimpleGraph.zeroSumRamseyNumber_le_iff`, `SimpleGraph.le_zeroSumRamseyNumber`,
  `SimpleGraph.not_isZeroSumRamsey_of_not_exponent_dvd`,
  `SimpleGraph.isZeroSumRamsey_fin_edgeRamseyNumber_of_exponent_dvd`,
  `SimpleGraph.exists_isZeroSumRamsey_of_exponent_dvd`,
  `SimpleGraph.zeroSumRamseyNumber_le_edgeRamseyNumber`,
  `SimpleGraph.Iso.zeroSumRamseyNumber_eq`,
  `SimpleGraph.edgeRamseyNumber₂_le_zeroSumRamseyNumber_zmod`.
- `SimpleGraph.zeroSumRamseyNumber_pathGraph_three_zmod_two`,
  `SimpleGraph.not_isZeroSumRamsey_top_fin_two_zmod_two`.
- `ZMod.mem_finset_sum_iff`, `ZMod.cauchy_davenport_sum_finset`,
  `ZMod.forall_mem_sum_of_cauchy_davenport`, `ZMod.sum_eq_univ_of_cauchy_davenport`.

## References

* Andrey Shapiro, *A linear upper bound on zero-sum Ramsey numbers of $d$-degenerate graphs in
  $\mathbb{Z}_p$*, arXiv:2604.10864 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Zero-Sum Embeddings and Edge-Sum Evaluation -/

section Embeddings

/-- A vertex embedding `f : V ↪ W` is a zero-sum embedding of a finite-edge graph `G` into a
`Γ`-edge-labeled complete graph `c : TopEdgeLabeling W Γ` if the sum of `c` over the image edges of
`G` vanishes in `Γ`. -/
def IsZeroSumEmbedding {V W Γ : Type*} [AddCommMonoid Γ] (G : SimpleGraph V)
    [Fintype G.edgeSet] (c : TopEdgeLabeling W Γ) (f : V ↪ W) : Prop :=
  ∑ e : G.edgeSet,
    c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
      G →g (⊤ : SimpleGraph W)) e) = 0

/-- Definitional unfolding of `SimpleGraph.IsZeroSumEmbedding`. -/
lemma isZeroSumEmbedding_def {V W Γ : Type*} [AddCommMonoid Γ] (G : SimpleGraph V)
    [Fintype G.edgeSet] (c : TopEdgeLabeling W Γ) (f : V ↪ W) :
    G.IsZeroSumEmbedding c f =
      (∑ e : G.edgeSet,
        c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
          G →g (⊤ : SimpleGraph W)) e) = 0) := by rfl

/-- Characterization of `SimpleGraph.IsZeroSumEmbedding` via the edge-set sum over `G.edgeSet`. -/
@[simp, grind =] lemma isZeroSumEmbedding_iff {V W Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet] {c : TopEdgeLabeling W Γ} {f : V ↪ W} :
    G.IsZeroSumEmbedding c f ↔
      ∑ e : G.edgeSet,
        c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
          G →g (⊤ : SimpleGraph W)) e) = 0 := Iff.rfl

/-- Pointwise evaluation of a `TopEdgeLabeling` on the mapped edge `s(x, y)` of a vertex embedding
`f : V ↪ W` in terms of `EdgeLabeling.get`. -/
theorem topEdgeLabeling_apply_mapEdgeSet {V W Γ : Type*} {G : SimpleGraph V}
    (c : TopEdgeLabeling W Γ) (f : V ↪ W) (x y : V) (hxy : G.Adj x y) :
    c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
      G →g (⊤ : SimpleGraph W)) ⟨s(x, y), hxy⟩) =
      c.get (f x) (f y) (f.injective.ne (G.ne_of_adj hxy)) :=
  rfl

/-- Reindexing the edge sum of `G` under a `TopEdgeLabeling` along `ι ≃ G.edgeSet`. -/
theorem sum_mapEdgeSet_eq_sum_equiv {V W Γ ι : Type*} [AddCommMonoid Γ] [Fintype ι]
    {G : SimpleGraph V} [Fintype G.edgeSet] (c : TopEdgeLabeling W Γ) (f : V ↪ W)
    (e : ι ≃ G.edgeSet) :
    ∑ a : G.edgeSet,
      c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
        G →g (⊤ : SimpleGraph W)) a) =
      ∑ i : ι,
        c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
          G →g (⊤ : SimpleGraph W)) (e i)) :=
  (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Additivity of the mapped edge sum under an edge-disjoint supremum `G₁ ⊔ G₂`. -/
theorem sum_mapEdgeSet_sup_of_disjoint {V W Γ : Type*} [AddCommMonoid Γ]
    {G₁ G₂ : SimpleGraph V} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    [Fintype (G₁ ⊔ G₂).edgeSet] (hdisj : Disjoint G₁ G₂) (c : TopEdgeLabeling W Γ)
    (f : V ↪ W) :
    ∑ e : (G₁ ⊔ G₂).edgeSet,
      c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne ((G₁ ⊔ G₂).ne_of_adj h)⟩ :
        G₁ ⊔ G₂ →g (⊤ : SimpleGraph W)) e) =
      (∑ e : G₁.edgeSet,
        c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G₁.ne_of_adj h)⟩ :
          G₁ →g (⊤ : SimpleGraph W)) e)) +
      (∑ e : G₂.edgeSet,
        c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G₂.ne_of_adj h)⟩ :
          G₂ →g (⊤ : SimpleGraph W)) e)) := by
  classical
  let φ : G₁.edgeSet ⊕ G₂.edgeSet → (G₁ ⊔ G₂).edgeSet :=
    Sum.elim (Set.inclusion (edgeSet_mono le_sup_left))
      (Set.inclusion (edgeSet_mono le_sup_right))
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) hab
      · congr 1; exact Set.inclusion_injective (edgeSet_mono le_sup_left) hab
      · have hd := disjoint_edgeSet.mpr hdisj
        exact False.elim (Set.disjoint_left.mp hd a.property (Subtype.ext_iff.mp hab ▸ b.property))
      · have hd := disjoint_edgeSet.mpr hdisj
        exact False.elim (Set.disjoint_left.mp hd b.property
            (Subtype.ext_iff.mp hab.symm ▸ a.property))
      · congr 1; exact Set.inclusion_injective (edgeSet_mono le_sup_right) hab
    · rintro ⟨e, he⟩
      rw [edgeSet_sup] at he
      rcases he with he₁ | he₂
      · exact ⟨Sum.inl ⟨e, he₁⟩, rfl⟩
      · exact ⟨Sum.inr ⟨e, he₂⟩, rfl⟩
  let eqv := Equiv.ofBijective φ hbij
  rw [sum_mapEdgeSet_eq_sum_equiv c f eqv, Fintype.sum_sum_type]
  rfl

/-- Splitting the mapped edge sum of `G` across a finite disjoint partition of `G.edgeSet`. -/
theorem sum_mapEdgeSet_disjiUnion {V W Γ ι : Type*} [AddCommMonoid Γ] {G : SimpleGraph V}
    [Fintype G.edgeSet] (c : TopEdgeLabeling W Γ) (f : V ↪ W) (I : Finset ι)
    (S : ι → Finset G.edgeSet) (hdisj : (I : Set ι).PairwiseDisjoint S)
    (hcov : I.disjiUnion S hdisj = Finset.univ) :
    ∑ e : G.edgeSet,
      c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
        G →g (⊤ : SimpleGraph W)) e) =
      ∑ i ∈ I, ∑ e ∈ S i,
        c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩ :
          G →g (⊤ : SimpleGraph W)) e) := by
  rw [← hcov, Finset.sum_disjiUnion]

/-- Pullback characterization of `SimpleGraph.IsZeroSumEmbedding` along a host vertex embedding
`φ : W ↪ W'`. -/
theorem isZeroSumEmbedding_pullback_iff {V W W' Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet] (c : TopEdgeLabeling W' Γ) (φ : W ↪ W')
    (f : V ↪ W) :
    G.IsZeroSumEmbedding (c.pullback φ) f ↔ G.IsZeroSumEmbedding c (f.trans φ) := by
  simp only [isZeroSumEmbedding_iff]
  refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun e _ ↦ ?_))
  rw [TopEdgeLabeling.pullback, EdgeLabeling.pullback_apply]
  congr 1
  ext
  simp [Hom.mapEdgeSet_coe, Sym2.map_map]

/-- Transporting a zero-sum embedding `f : V ↪ W` for the pulled-back labeling `c.pullback φ`
along a host vertex embedding `φ : W ↪ W'`. -/
theorem IsZeroSumEmbedding.comp_embedding {V W W' Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet] {c : TopEdgeLabeling W' Γ} {φ : W ↪ W'}
    {f : V ↪ W} (h : G.IsZeroSumEmbedding (c.pullback φ) f) :
    G.IsZeroSumEmbedding c (f.trans φ) :=
  (isZeroSumEmbedding_pullback_iff c φ f).mp h

/-- Graph-isomorphism invariance of `SimpleGraph.IsZeroSumEmbedding`. -/
theorem Iso.isZeroSumEmbedding_iff {V V' W Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} {G' : SimpleGraph V'} [Fintype G.edgeSet] [Fintype G'.edgeSet]
    (e : G ≃g G') (c : TopEdgeLabeling W Γ) (f : V' ↪ W) :
    G.IsZeroSumEmbedding c (e.toEquiv.toEmbedding.trans f) ↔ G'.IsZeroSumEmbedding c f := by
  simp only [SimpleGraph.isZeroSumEmbedding_iff]
  have hsum :
      (∑ x : G.edgeSet,
        c (Hom.mapEdgeSet (⟨e.toEquiv.toEmbedding.trans f,
            fun h ↦ (e.toEquiv.toEmbedding.trans f).injective.ne (G.ne_of_adj h)⟩ :
          G →g (⊤ : SimpleGraph W)) x)) =
        ∑ y : G'.edgeSet,
          c (Hom.mapEdgeSet (⟨f, fun h ↦ f.injective.ne (G'.ne_of_adj h)⟩ :
            G' →g (⊤ : SimpleGraph W)) y) := by
    refine Fintype.sum_equiv e.mapEdgeSet _ _ fun ⟨x, hx⟩ ↦ ?_
    congr 1
    ext
    simp [Hom.mapEdgeSet_coe, Sym2.map_map]
  rw [hsum]

/-- A monochromatic copy `φ : Copy G (c.labelGraph a)` yields a zero-sum embedding whenever
`Fintype.card G.edgeSet • a = 0` in `Γ`. -/
theorem Copy.isZeroSumEmbedding_of_labelGraph {V W Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet] {c : TopEdgeLabeling W Γ} {a : Γ}
    (φ : Copy G (c.labelGraph a)) (ha : Fintype.card G.edgeSet • a = 0) :
    G.IsZeroSumEmbedding c φ.toEmbedding := by
  rw [isZeroSumEmbedding_iff]
  have hconst :
      (∑ e : G.edgeSet,
        c (Hom.mapEdgeSet (⟨φ.toEmbedding,
            fun h ↦ φ.toEmbedding.injective.ne (G.ne_of_adj h)⟩ :
          G →g (⊤ : SimpleGraph W)) e)) =
        ∑ _ : G.edgeSet, a := by
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    induction e using Sym2.inductionOn with | mk x y =>
    obtain ⟨H, hca⟩ := (TopEdgeLabeling.labelGraph_adj (φ x) (φ y)).mp (φ.toHom.map_adj he)
    have hget : c.get (φ x) (φ y) H =
        c (Hom.mapEdgeSet (⟨φ.toEmbedding,
            fun h ↦ φ.toEmbedding.injective.ne (G.ne_of_adj h)⟩ :
          G →g (⊤ : SimpleGraph W)) ⟨s(x, y), he⟩) :=
      rfl
    exact hget.symm.trans hca
  rw [hconst, Finset.sum_const, Finset.card_univ, ha]

/-- Every embedding of any graph equal to `⊥` is automatically zero-sum. -/
theorem isZeroSumEmbedding_of_eq_bot {V W Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G = ⊥) (c : TopEdgeLabeling W Γ)
    (f : V ↪ W) :
    G.IsZeroSumEmbedding c f := by
  rw [isZeroSumEmbedding_iff]
  have hempty : IsEmpty G.edgeSet := Set.isEmpty_coe_sort.mpr (hG ▸ edgeSet_bot)
  exact Fintype.sum_empty _

/-- Every embedding of the edgeless graph `⊥` is automatically zero-sum. -/
theorem isZeroSumEmbedding_bot {V W Γ : Type*} [AddCommMonoid Γ]
    (c : TopEdgeLabeling W Γ) (f : V ↪ W) :
    (⊥ : SimpleGraph V).IsZeroSumEmbedding c f :=
  isZeroSumEmbedding_of_eq_bot rfl c f

end Embeddings

/-! ### 2. Zero-Sum Ramsey Arrows and Zero-Sum Ramsey Numbers -/

section RamseyAndNumbers

/-- A host type `W` is zero-sum Ramsey for a finite-edge graph `G` over an additive commutative
monoid `Γ` if every `Γ`-edge-labeling of `⊤ : SimpleGraph W` admits a zero-sum embedding of `G`. -/
def IsZeroSumRamsey {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (W Γ : Type*) [AddCommMonoid Γ] : Prop :=
  ∀ c : TopEdgeLabeling W Γ, ∃ f : V ↪ W, G.IsZeroSumEmbedding c f

/-- Definitional unfolding of `SimpleGraph.IsZeroSumRamsey`. -/
lemma isZeroSumRamsey_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (W Γ : Type*) [AddCommMonoid Γ] :
    G.IsZeroSumRamsey W Γ =
      (∀ c : TopEdgeLabeling W Γ, ∃ f : V ↪ W, G.IsZeroSumEmbedding c f) := by rfl

/-- Characterization of `SimpleGraph.IsZeroSumRamsey` via zero-sum embeddings. -/
@[simp, grind =] lemma isZeroSumRamsey_iff {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {W Γ : Type*} [AddCommMonoid Γ] :
    G.IsZeroSumRamsey W Γ ↔
      ∀ c : TopEdgeLabeling W Γ, ∃ f : V ↪ W, G.IsZeroSumEmbedding c f := Iff.rfl

/-- Upward monotonicity of `SimpleGraph.IsZeroSumRamsey` along a host vertex embedding `W ↪ W'`. -/
theorem IsZeroSumRamsey.mono_host {V W W' Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet] (h : G.IsZeroSumRamsey W Γ) (φ : W ↪ W') :
    G.IsZeroSumRamsey W' Γ := by
  rw [isZeroSumRamsey_iff] at h ⊢
  intro c
  obtain ⟨f, hf⟩ := h (c.pullback φ)
  exact ⟨f.trans φ, hf.comp_embedding⟩

/-- Upward monotonicity of `SimpleGraph.IsZeroSumRamsey` in finite host sizes `l₁ ≤ l₂`. -/
theorem IsZeroSumRamsey.mono_fin {V Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet] {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂)
    (h : G.IsZeroSumRamsey (Fin l₁) Γ) : G.IsZeroSumRamsey (Fin l₂) Γ :=
  h.mono_host (Fin.castLEEmb hle)

/-- Graph-isomorphism invariance of `SimpleGraph.IsZeroSumRamsey`. -/
theorem Iso.isZeroSumRamsey_iff {V V' W Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} {G' : SimpleGraph V'} [Fintype G.edgeSet] [Fintype G'.edgeSet]
    (e : G ≃g G') :
    G.IsZeroSumRamsey W Γ ↔ G'.IsZeroSumRamsey W Γ := by
  rw [SimpleGraph.isZeroSumRamsey_iff, SimpleGraph.isZeroSumRamsey_iff]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h c
    let f' : V' ↪ W := e.symm.toEquiv.toEmbedding.trans f
    refine ⟨f', (e.isZeroSumEmbedding_iff c f').mp ?_⟩
    convert hf using 1
    ext v
    simp [f']
  · obtain ⟨f, hf⟩ := h c
    exact ⟨e.toEquiv.toEmbedding.trans f, (e.isZeroSumEmbedding_iff c f).mpr hf⟩

/-- Host-size obstruction: if `Fintype.card W < Fintype.card V`, then `G` cannot be zero-sum
Ramsey in `W` over any additive commutative monoid `Γ`. -/
theorem not_isZeroSumRamsey_of_card_lt {V W Γ : Type*} [Fintype V] [Fintype W]
    [AddCommMonoid Γ] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hlt : Fintype.card W < Fintype.card V) : ¬ G.IsZeroSumRamsey W Γ := by
  intro h
  obtain ⟨f, _⟩ := isZeroSumRamsey_iff.mp h (fun _ ↦ 0)
  exact hlt.not_ge (Fintype.card_le_of_embedding f)

/-- Positive threshold for the edgeless graph `⊥`: if `Fintype.card V ≤ Fintype.card W`, then
`(⊥ : SimpleGraph V).IsZeroSumRamsey W Γ` for every additive commutative monoid `Γ`. -/
theorem isZeroSumRamsey_bot_of_card_le {V W Γ : Type*} [Fintype V] [Fintype W]
    [AddCommMonoid Γ] (hle : Fintype.card V ≤ Fintype.card W) :
    (⊥ : SimpleGraph V).IsZeroSumRamsey W Γ := by
  rw [isZeroSumRamsey_iff]
  intro c
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨f, isZeroSumEmbedding_bot c f⟩

/-- The zero-sum Ramsey number `R(G, Γ)` of a finite-edge simple graph `G` over an additive
commutative monoid `Γ`, defined as the least `l : ℕ` with `G.IsZeroSumRamsey (Fin l) Γ` (and
defaulting to `0` in `ℕ` when no such `l` exists). -/
noncomputable def zeroSumRamseyNumber {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (Γ : Type*) [AddCommMonoid Γ] : ℕ :=
  sInf {l : ℕ | G.IsZeroSumRamsey (Fin l) Γ}

/-- Definitional unfolding of `SimpleGraph.zeroSumRamseyNumber`. -/
lemma zeroSumRamseyNumber_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (Γ : Type*) [AddCommMonoid Γ] :
    G.zeroSumRamseyNumber Γ = sInf {l : ℕ | G.IsZeroSumRamsey (Fin l) Γ} := by rfl

/-- Attainment of `SimpleGraph.zeroSumRamseyNumber` whenever the defining set is nonempty. -/
theorem isZeroSumRamsey_fin_zeroSumRamseyNumber {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {Γ : Type*} [AddCommMonoid Γ]
    (hne : {l : ℕ | G.IsZeroSumRamsey (Fin l) Γ}.Nonempty) :
    G.IsZeroSumRamsey (Fin (G.zeroSumRamseyNumber Γ)) Γ := by
  rw [zeroSumRamseyNumber_def]
  exact Nat.sInf_mem hne

/-- Threshold characterization of `SimpleGraph.zeroSumRamseyNumber` when the defining set is
nonempty. -/
theorem zeroSumRamseyNumber_le_iff {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {Γ : Type*} [AddCommMonoid Γ] (hne : {l : ℕ | G.IsZeroSumRamsey (Fin l) Γ}.Nonempty)
    {l : ℕ} :
    G.zeroSumRamseyNumber Γ ≤ l ↔ G.IsZeroSumRamsey (Fin l) Γ :=
  ⟨fun hle ↦ (isZeroSumRamsey_fin_zeroSumRamseyNumber hne).mono_fin hle, fun h ↦ Nat.sInf_le h⟩

/-- Vertex-cardinality lower bound on `SimpleGraph.zeroSumRamseyNumber` when the defining set is
nonempty. -/
theorem le_zeroSumRamseyNumber {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {Γ : Type*} [AddCommMonoid Γ] (hne : {l : ℕ | G.IsZeroSumRamsey (Fin l) Γ}.Nonempty) :
    Fintype.card V ≤ G.zeroSumRamseyNumber Γ := by
  by_contra! hlt
  have hlt' : Fintype.card (Fin (G.zeroSumRamseyNumber Γ)) < Fintype.card V := by
    simpa using hlt
  exact not_isZeroSumRamsey_of_card_lt hlt' (isZeroSumRamsey_fin_zeroSumRamseyNumber hne)

/-- Exponent divisibility obstruction: if `AddMonoid.exponent Γ` does not divide
`Fintype.card G.edgeSet`, then `G` is not zero-sum Ramsey in any host `W` over `Γ`. -/
theorem not_isZeroSumRamsey_of_not_exponent_dvd {V Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    (hndvd : ¬ AddMonoid.exponent Γ ∣ Fintype.card G.edgeSet) (W : Type*) :
    ¬ G.IsZeroSumRamsey W Γ := by
  rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero, not_forall] at hndvd
  obtain ⟨a, ha⟩ := hndvd
  intro h
  let c : TopEdgeLabeling W Γ := fun _ ↦ a
  obtain ⟨f, hf⟩ := isZeroSumRamsey_iff.mp h c
  rw [isZeroSumEmbedding_iff, Finset.sum_const, Finset.card_univ] at hf
  exact ha hf

/-- Sufficient exponent divisibility criterion realizing zero-sum Ramsey arrows at the
multicolor graph Ramsey number `edgeRamseyNumber (fun _ : Γ ↦ G)`. -/
theorem isZeroSumRamsey_fin_edgeRamseyNumber_of_exponent_dvd {V Γ : Type*} [Finite V]
    [Finite Γ] [AddCommMonoid Γ] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hdvd : AddMonoid.exponent Γ ∣ Fintype.card G.edgeSet) :
    G.IsZeroSumRamsey (Fin (edgeRamseyNumber (fun _ : Γ ↦ G))) Γ := by
  rw [isZeroSumRamsey_iff]
  intro c
  obtain ⟨a, ⟨φ⟩⟩ := isEdgeRamsey_iff.mp
    (isEdgeRamsey_top_edgeRamseyNumber (fun _ : Γ ↦ G)) c
  have ha : Fintype.card G.edgeSet • a = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp hdvd a
  exact ⟨φ.toEmbedding, φ.isZeroSumEmbedding_of_labelGraph ha⟩

/-- Existence of a zero-sum Ramsey host `Fin l` whenever `V` and `Γ` are finite and
`AddMonoid.exponent Γ ∣ Fintype.card G.edgeSet`. -/
theorem exists_isZeroSumRamsey_of_exponent_dvd {V Γ : Type*} [Finite V] [Finite Γ]
    [AddCommMonoid Γ] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hdvd : AddMonoid.exponent Γ ∣ Fintype.card G.edgeSet) :
    ∃ l : ℕ, G.IsZeroSumRamsey (Fin l) Γ :=
  ⟨edgeRamseyNumber (fun _ : Γ ↦ G), isZeroSumRamsey_fin_edgeRamseyNumber_of_exponent_dvd hdvd⟩

/-- Upper bound `G.zeroSumRamseyNumber Γ ≤ edgeRamseyNumber (fun _ : Γ ↦ G)` whenever `V` and `Γ`
are finite and `AddMonoid.exponent Γ ∣ Fintype.card G.edgeSet`. -/
theorem zeroSumRamseyNumber_le_edgeRamseyNumber {V Γ : Type*} [Finite V] [Finite Γ]
    [AddCommMonoid Γ] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hdvd : AddMonoid.exponent Γ ∣ Fintype.card G.edgeSet) :
    G.zeroSumRamseyNumber Γ ≤ edgeRamseyNumber (fun _ : Γ ↦ G) :=
  Nat.sInf_le (isZeroSumRamsey_fin_edgeRamseyNumber_of_exponent_dvd hdvd)

/-- Graph-isomorphism invariance of `SimpleGraph.zeroSumRamseyNumber`. -/
theorem Iso.zeroSumRamseyNumber_eq {V V' Γ : Type*} [AddCommMonoid Γ]
    {G : SimpleGraph V} {G' : SimpleGraph V'} [Fintype G.edgeSet] [Fintype G'.edgeSet]
    (e : G ≃g G') :
    G.zeroSumRamseyNumber Γ = G'.zeroSumRamseyNumber Γ := by
  simp only [zeroSumRamseyNumber_def, e.isZeroSumRamsey_iff]

/-- Comparison with the two-color graph Ramsey number: if `G ≠ ⊥` is a finite simple graph with
`Fintype.card G.edgeSet = p`, then `edgeRamseyNumber₂ G G ≤ G.zeroSumRamseyNumber (ZMod p)`. -/
theorem edgeRamseyNumber₂_le_zeroSumRamseyNumber_zmod {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {p : ℕ} (hG : G ≠ ⊥)
    (hcard : Fintype.card G.edgeSet = p) :
    edgeRamseyNumber₂ G G ≤ G.zeroSumRamseyNumber (ZMod p) := by
  have hpos_card : 0 < Fintype.card G.edgeSet :=
    Fintype.card_pos_iff.mpr (Set.Nonempty.to_subtype (edgeSet_nonempty.mpr hG))
  have hpos_p : 0 < p := hcard ▸ hpos_card
  have hnz : NeZero p := ⟨hpos_p.ne'⟩
  have hdvd : AddMonoid.exponent (ZMod p) ∣ Fintype.card G.edgeSet := by
    rw [ZMod.exponent p, hcard]
  have hne : {l : ℕ | G.IsZeroSumRamsey (Fin l) (ZMod p)}.Nonempty :=
    exists_isZeroSumRamsey_of_exponent_dvd hdvd
  have hzr := isZeroSumRamsey_fin_zeroSumRamseyNumber hne
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
  intro C
  let c : TopEdgeLabeling (Fin (G.zeroSumRamseyNumber (ZMod p))) (ZMod p) :=
    C.compRight (fun i : Fin 2 ↦ if i = 0 then (0 : ZMod p) else 1)
  obtain ⟨f, hf⟩ := isZeroSumRamsey_iff.mp hzr c
  rw [isZeroSumEmbedding_iff] at hf
  classical
  let g : G →g (⊤ : SimpleGraph (Fin (G.zeroSumRamseyNumber (ZMod p)))) :=
    ⟨f, fun h ↦ f.injective.ne (G.ne_of_adj h)⟩
  let S₁ : Finset G.edgeSet := Finset.univ.filter (fun e ↦ C (g.mapEdgeSet e) = 1)
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hsum_eq : (∑ e : G.edgeSet, c (g.mapEdgeSet e)) = (#S₁ : ZMod p) := by
    have hpt : ∀ e : G.edgeSet, c (g.mapEdgeSet e) = if e ∈ S₁ then (1 : ZMod p) else 0 := by
      intro e
      simp only [c, EdgeLabeling.compRight_apply, S₁, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hfin2 (C (g.mapEdgeSet e)) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Finset.sum_congr rfl fun e _ ↦ hpt e, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdvdS₁ : p ∣ #S₁ := (ZMod.natCast_eq_zero_iff (#S₁) p).mp (hsum_eq.symm.trans hf)
  have hleS₁ : #S₁ ≤ p := hcard ▸ Finset.card_le_univ S₁
  rcases Nat.eq_zero_or_pos #S₁ with hzero | hposS₁
  · left
    have hS₁_empty : S₁ = ∅ := Finset.card_eq_zero.mp hzero
    refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, f.injective⟩⟩
    have hmem : (⟨s(x, y), hxy⟩ : G.edgeSet) ∉ S₁ := hS₁_empty ▸ Finset.notMem_empty _
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hC0 : C (g.mapEdgeSet ⟨s(x, y), hxy⟩) = 0 :=
      (hfin2 (C (g.mapEdgeSet ⟨s(x, y), hxy⟩))).resolve_right hmem
    exact (TopEdgeLabeling.labelGraph_adj (f x) (f y)).mpr
      ⟨f.injective.ne (G.ne_of_adj hxy), hC0⟩
  · right
    have hcardS₁ : #S₁ = p := Nat.le_antisymm hleS₁ (Nat.le_of_dvd hposS₁ hdvdS₁)
    have hS₁_univ : S₁ = Finset.univ := Finset.eq_univ_of_card S₁ (hcardS₁.trans hcard.symm)
    refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, f.injective⟩⟩
    have hmem : (⟨s(x, y), hxy⟩ : G.edgeSet) ∈ S₁ := hS₁_univ ▸ Finset.mem_univ _
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact (TopEdgeLabeling.labelGraph_adj (f x) (f y)).mpr
      ⟨f.injective.ne (G.ne_of_adj hxy), hmem⟩

end RamseyAndNumbers

/-! ### 3. Concrete Zero-Sum Ramsey Witnesses -/

section Witnesses

private lemma card_edgeSet_pathGraph_three : Fintype.card (pathGraph 3).edgeSet = 2 := by
  rw [card_edgeSet]
  have h : (pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} := by decide
  rw [h]
  decide

/-- The zero-sum Ramsey number of the `3`-vertex path `pathGraph 3` over `ZMod 2` equals `3`. -/
theorem zeroSumRamseyNumber_pathGraph_three_zmod_two :
    (pathGraph 3).zeroSumRamseyNumber (ZMod 2) = 3 := by
  have hthree : (pathGraph 3).IsZeroSumRamsey (Fin 3) (ZMod 2) := by
    rw [isZeroSumRamsey_iff]
    intro c
    let e : ZMod 2 ≃ Fin 2 := (ZMod.finEquiv 2).symm.toEquiv
    obtain ⟨i, ⟨φ⟩⟩ := isEdgeRamsey_iff.mp isEdgeRamsey_top_fin_three_pathGraph_three
      (c.compRight e)
    have hlg : (c.compRight e).labelGraph i = c.labelGraph (e.symm i) := by
      simpa using EdgeLabeling.labelGraph_compRight_of_injective c e.injective (e.symm i)
    let φ' : Copy (pathGraph 3) (c.labelGraph (e.symm i)) :=
      (Copy.ofLE _ _ (le_of_eq hlg)).comp φ
    have ha : Fintype.card (pathGraph 3).edgeSet • (e.symm i) = 0 := by
      rw [card_edgeSet_pathGraph_three]
      fin_cases i <;> decide
    exact ⟨φ'.toEmbedding, φ'.isZeroSumEmbedding_of_labelGraph ha⟩
  have hne : {l : ℕ | (pathGraph 3).IsZeroSumRamsey (Fin l) (ZMod 2)}.Nonempty := ⟨3, hthree⟩
  apply le_antisymm
  · exact Nat.sInf_le hthree
  · simpa using le_zeroSumRamseyNumber hne

/-- The complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`) is not zero-sum Ramsey in `Fin l` over
`ZMod 2` for any `l : ℕ`. -/
theorem not_isZeroSumRamsey_top_fin_two_zmod_two :
    ∀ l : ℕ, ¬ (⊤ : SimpleGraph (Fin 2)).IsZeroSumRamsey (Fin l) (ZMod 2) := by
  intro l
  refine not_isZeroSumRamsey_of_not_exponent_dvd ?_ (Fin l)
  rw [ZMod.exponent 2, card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

end Witnesses

end SimpleGraph

/-! ### 4. Iterated Cauchy–Davenport Theorem in `ZMod p` -/

namespace ZMod

section CauchyDavenport

open scoped Pointwise

private lemma finset_sum_nonempty {ι M : Type*} [AddCommMonoid M] [DecidableEq M]
    {I : Finset ι} (A : ι → Finset M) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, A i).Nonempty := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hA i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- Characterization of membership in a pointwise finite sum `∑ i ∈ I, A i` in `ZMod p`. -/
theorem mem_finset_sum_iff {ι : Type*} {p : ℕ} {I : Finset ι}
    (A : ι → Finset (ZMod p)) (x : ZMod p) :
    x ∈ ∑ i ∈ I, A i ↔ ∃ a : ι → ZMod p, (∀ i ∈ I, a i ∈ A i) ∧ ∑ i ∈ I, a i = x := by
  classical
  induction I using Finset.induction_on generalizing x with
  | empty =>
    simp [Finset.mem_zero, eq_comm]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨b, hbmem, rfl⟩ := (ih z).mp hz
      refine ⟨fun j ↦ if j = i then y else b j, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa using hy
        · have hne : j ≠ i := fun h ↦ his (h ▸ hjs)
          simpa [hne] using hbmem j hjs
      · rw [Finset.sum_insert his]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl fun j hjs ↦ ?_
        have hne : j ≠ i := fun h ↦ his (h ▸ hjs)
        simp [hne]
    · rintro ⟨a, hamem, rfl⟩
      refine ⟨a i, hamem i (Finset.mem_insert_self i s), ∑ j ∈ s, a j, ?_, ?_⟩
      · exact (ih _).mpr ⟨a, fun j hj ↦ hamem j (Finset.mem_insert_of_mem hj), rfl⟩
      · rw [Finset.sum_insert his]

/-- Iterated `s`-fold **Cauchy–Davenport theorem** in `ZMod p`: for a prime `p`, a nonempty
finite index set `I`, and nonempty subsets `A i ⊆ ZMod p` (`i ∈ I`),
`min p (1 + ∑ i ∈ I, (#(A i) - 1)) ≤ #(∑ i ∈ I, A i)`. -/
theorem cauchy_davenport_sum_finset {ι : Type*} {p : ℕ} (hp : p.Prime) {I : Finset ι}
    (hI : I.Nonempty) (A : ι → Finset (ZMod p)) (hA : ∀ i ∈ I, (A i).Nonempty) :
    min p (1 + ∑ i ∈ I, (#(A i) - 1)) ≤ #(∑ i ∈ I, A i) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    have ha : 1 ≤ #(A a) := (hA a (Finset.mem_singleton_self a)).card_pos
    rw [Finset.sum_singleton, Finset.sum_singleton, Nat.add_sub_cancel' ha]
    exact min_le_right p #(A a)
  | cons a s hs has ih =>
    have hAa : (A a).Nonempty := hA a (Finset.mem_cons_self a s)
    have hAs : ∀ i ∈ s, (A i).Nonempty := fun i hi ↦ hA i (Finset.mem_cons_of_mem hi)
    have hS_ne : (∑ i ∈ s, A i).Nonempty := finset_sum_nonempty A hAs
    have ihs := ih hAs
    have hcd := ZMod.cauchy_davenport hp hAa hS_ne
    rw [Finset.sum_cons, Finset.sum_cons]
    have hAa_pos : 1 ≤ #(A a) := hAa.card_pos
    have hS_pos : 1 ≤ #(∑ i ∈ s, A i) := hS_ne.card_pos
    rcases le_or_gt p (1 + ∑ i ∈ s, (#(A i) - 1)) with hp_le | hp_gt
    · rw [min_eq_left hp_le] at ihs
      have hmin : min p (#(A a) + #(∑ i ∈ s, A i) - 1) = p := min_eq_left (by omega)
      rw [hmin] at hcd
      exact (min_le_left p _).trans hcd
    · rw [min_eq_right hp_gt.le] at ihs
      refine le_trans ?_ hcd
      exact min_le_min_left p (by omega)

/-- Elementwise full-coverage criterion from the iterated Cauchy–Davenport bound over `ZMod p`. -/
theorem forall_mem_sum_of_cauchy_davenport {ι : Type*} {p : ℕ} (hp : p.Prime) {I : Finset ι}
    (hI : I.Nonempty) (A : ι → Finset (ZMod p)) (hA : ∀ i ∈ I, (A i).Nonempty)
    (hle : p ≤ 1 + ∑ i ∈ I, (#(A i) - 1)) (x : ZMod p) :
    x ∈ ∑ i ∈ I, A i := by
  have hnz : NeZero p := ⟨hp.ne_zero⟩
  have hcd := cauchy_davenport_sum_finset hp hI A hA
  rw [min_eq_left hle] at hcd
  have hle_univ : #(∑ i ∈ I, A i) ≤ p := by
    simpa [ZMod.card] using Finset.card_le_univ (∑ i ∈ I, A i)
  have huniv : ∑ i ∈ I, A i = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [ZMod.card]; exact le_antisymm hle_univ hcd)
  exact huniv ▸ Finset.mem_univ x

/-- Full-coverage criterion from the iterated Cauchy–Davenport theorem: if
`p ≤ 1 + ∑ i ∈ I, (#(A i) - 1)`, then `∑ i ∈ I, A i = Finset.univ`. -/
theorem sum_eq_univ_of_cauchy_davenport {ι : Type*} {p : ℕ} [NeZero p] (hp : p.Prime)
    {I : Finset ι} (hI : I.Nonempty) (A : ι → Finset (ZMod p))
    (hA : ∀ i ∈ I, (A i).Nonempty) (hle : p ≤ 1 + ∑ i ∈ I, (#(A i) - 1)) :
    ∑ i ∈ I, A i = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr (forall_mem_sum_of_cauchy_davenport hp hI A hA hle)

end CauchyDavenport

end ZMod
