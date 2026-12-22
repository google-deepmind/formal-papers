module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Multiset.Count

/-!
# 1-Weisfeiler--Lehman Color Refinement on Simple Graphs

This module develops 1-dimensional Weisfeiler--Lehman (1-WL) iterative color refinement on
finite simple graphs with initial vertex labels, together with graph-level color multisets,
dictionary-indexed color-count feature vectors, general injective-hash refinement predicates,
isomorphism invariance, and non-vacuity separation witnesses.

## Main declarations

- `SimpleGraph.WLColorAt`: canonical level-`p` 1-WL unfolding-tree color type.
- `SimpleGraph.wlColor`: `p`-round 1-WL color refinement map on a finite simple graph.
- `SimpleGraph.wlColorMultiset`: multiset of `p`-round 1-WL colors across vertices of a graph.
- `SimpleGraph.colorCount`, `SimpleGraph.colorFeatureVec`: per-color multiplicity counts and
  dictionary-indexed graph feature vectors.
- `SimpleGraph.IsWLColoring`, `SimpleGraph.wlColor_isWLColoring`,
  `SimpleGraph.IsWLColoring.eq_iff_wlColor_eq`: abstract injective-recoloring equivalence predicate
  and its uniqueness up to canonical `wlColor` equivalence.
- `SimpleGraph.wlColor_iso`, `SimpleGraph.wlColorMultiset_iso`: graph isomorphism invariance.
- `SimpleGraph.multiset_map_eq_of_colorFeatureVec_eq`: equal covering color-count histograms
  determine equal vertex-color multisets.
- Separation and indistinguishability witnesses: `SimpleGraph.exists_wlColor_path3_separation`,
  `SimpleGraph.exists_wlColorMultiset_eq_not_iso`.

## References

* Yong-Min Shin, Sun-Woo Kim, Won-Yong Shin, *PAGE: Prototype-Based Model-Level Explanations for
  Graph Neural Networks*, arXiv:2210.17159 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Canonical 1-WL Color Refinement -/

section WLColor

universe u v w

/-- Canonical `p`-round 1-WL unfolding-tree color type over initial label type `α`.
At round `0` a color is an initial label in `α`; at round `p + 1` it pairs the round-`p`
color with the multiset of neighbor colors at round `p`. -/
@[expose] def WLColorAt (α : Type u) : ℕ → Type u
  | 0 => α
  | p + 1 => WLColorAt α p × Multiset (WLColorAt α p)

instance instDecidableEqWLColorAt {α : Type u} [DecidableEq α] :
    ∀ p : ℕ, DecidableEq (WLColorAt α p)
  | 0 => inferInstanceAs (DecidableEq α)
  | p + 1 =>
      have : DecidableEq (WLColorAt α p) := instDecidableEqWLColorAt p
      inferInstanceAs (DecidableEq (WLColorAt α p × Multiset (WLColorAt α p)))

/-- Canonical `p`-round 1-WL vertex coloring of a finite simple graph `G` starting from
initial vertex labels `c₀ : V → α`. -/
def wlColor {V : Type u} {α : Type v} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c₀ : V → α) : (p : ℕ) → V → WLColorAt α p
  | 0 => c₀
  | p + 1 => fun v ↦ (wlColor G c₀ p v, (G.neighborFinset v).val.map (wlColor G c₀ p))

lemma wlColor_def {V : Type u} {α : Type v} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (c₀ : V → α) :
    wlColor G c₀ = fun p ↦ match p with
      | 0 => c₀
      | p + 1 => fun v ↦ (wlColor G c₀ p v, (G.neighborFinset v).val.map (wlColor G c₀ p)) := by
  funext p; cases p <;> rfl

@[simp, grind =]
lemma wlColor_zero {V : Type u} {α : Type v} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (c₀ : V → α) (v : V) :
    wlColor G c₀ 0 v = c₀ v := by
  rw [wlColor.eq_1]

@[simp, grind =]
lemma wlColor_succ {V : Type u} {α : Type v} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (c₀ : V → α) (p : ℕ) (v : V) :
    wlColor G c₀ (p + 1) v =
      (wlColor G c₀ p v, (G.neighborFinset v).val.map (wlColor G c₀ p)) := by
  rw [wlColor.eq_2]

lemma wlColor_zero_eq_iff {V₁ : Type u} {V₂ : Type w} {α : Type v}
    (G₁ : SimpleGraph V₁) [Fintype V₁] [DecidableRel G₁.Adj] (c₀₁ : V₁ → α)
    (G₂ : SimpleGraph V₂) [Fintype V₂] [DecidableRel G₂.Adj] (c₀₂ : V₂ → α)
    (u : V₁) (v : V₂) :
    wlColor G₁ c₀₁ 0 u = wlColor G₂ c₀₂ 0 v ↔ c₀₁ u = c₀₂ v := by
  rw [wlColor_zero, wlColor_zero]
  exact Iff.rfl

lemma wlColor_succ_eq_iff {V₁ : Type u} {V₂ : Type w} {α : Type v}
    (G₁ : SimpleGraph V₁) [Fintype V₁] [DecidableRel G₁.Adj] (c₀₁ : V₁ → α)
    (G₂ : SimpleGraph V₂) [Fintype V₂] [DecidableRel G₂.Adj] (c₀₂ : V₂ → α)
    (p : ℕ) (u : V₁) (v : V₂) :
    wlColor G₁ c₀₁ (p + 1) u = wlColor G₂ c₀₂ (p + 1) v ↔
      wlColor G₁ c₀₁ p u = wlColor G₂ c₀₂ p v ∧
        (G₁.neighborFinset u).val.map (wlColor G₁ c₀₁ p) =
          (G₂.neighborFinset v).val.map (wlColor G₂ c₀₂ p) := by
  rw [wlColor_succ, wlColor_succ]
  exact Prod.ext_iff

/-- Equality of 1-WL colors at round `p + 1` refines equality at round `p`. -/
theorem wlColor_refines {V₁ : Type u} {V₂ : Type w} {α : Type v}
    {G₁ : SimpleGraph V₁} [Fintype V₁] [DecidableRel G₁.Adj] {c₀₁ : V₁ → α}
    {G₂ : SimpleGraph V₂} [Fintype V₂] [DecidableRel G₂.Adj] {c₀₂ : V₂ → α}
    {p : ℕ} {u : V₁} {v : V₂}
    (h : wlColor G₁ c₀₁ (p + 1) u = wlColor G₂ c₀₂ (p + 1) v) :
    wlColor G₁ c₀₁ p u = wlColor G₂ c₀₂ p v :=
  ((wlColor_succ_eq_iff G₁ c₀₁ G₂ c₀₂ p u v).mp h).1

/-- Equality of 1-WL colors at round `p` implies equality at every earlier round `q ≤ p`. -/
theorem wlColor_eq_of_le {V₁ : Type u} {V₂ : Type w} {α : Type v}
    {G₁ : SimpleGraph V₁} [Fintype V₁] [DecidableRel G₁.Adj] {c₀₁ : V₁ → α}
    {G₂ : SimpleGraph V₂} [Fintype V₂] [DecidableRel G₂.Adj] {c₀₂ : V₂ → α}
    {q p : ℕ} (hqp : q ≤ p) {u : V₁} {v : V₂}
    (h : wlColor G₁ c₀₁ p u = wlColor G₂ c₀₂ p v) :
    wlColor G₁ c₀₁ q u = wlColor G₂ c₀₂ q v := by
  induction p generalizing q with
  | zero =>
      obtain rfl : q = 0 := Nat.le_zero.mp hqp
      exact h
  | succ p ih =>
      rcases Nat.eq_or_lt_of_le hqp with rfl | hlt
      · exact h
      · exact ih (Nat.lt_succ_iff.mp hlt) (wlColor_refines h)

/-- A label-preserving graph isomorphism preserves `wlColor` at every round `p`. -/
theorem wlColor_iso {V₁ : Type u} {V₂ : Type w} {α : Type v}
    {G₁ : SimpleGraph V₁} [Fintype V₁] [DecidableRel G₁.Adj] {c₀₁ : V₁ → α}
    {G₂ : SimpleGraph V₂} [Fintype V₂] [DecidableRel G₂.Adj] {c₀₂ : V₂ → α}
    (e : G₁ ≃g G₂) (hc : ∀ v : V₁, c₀₂ (e v) = c₀₁ v) :
    ∀ (p : ℕ) (v : V₁), wlColor G₂ c₀₂ p (e v) = wlColor G₁ c₀₁ p v
  | 0, v => by rw [wlColor_zero, wlColor_zero, hc v]
  | p + 1, v => by
      simp only [wlColor_succ]
      refine Prod.ext (wlColor_iso e hc p v) ?_
      have hmap :
          (G₂.neighborFinset (e v)).val = (G₁.neighborFinset v).val.map e := by
        have hfin :
            G₂.neighborFinset (e v) = (G₁.neighborFinset v).map e.toEquiv.toEmbedding := by
          ext w
          simp only [mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro hadj
            refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
            rw [← e.map_rel_iff]
            simpa only [RelIso.apply_symm_apply] using hadj
          · rintro ⟨u, hu, rfl⟩
            exact e.map_rel_iff.mpr hu
        rw [hfin]
        rfl
      rw [hmap, Multiset.map_map]
      refine Multiset.map_congr rfl fun u _ ↦ wlColor_iso e hc p u

end WLColor

/-! ### Graph-Level Color Multisets and Feature Vectors -/

section Histogram

universe u v w

/-- Multiset of `p`-round 1-WL node colors across all vertices of a finite simple graph `G`. -/
def wlColorMultiset {V : Type u} {α : Type v} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (c₀ : V → α) (p : ℕ) : Multiset (WLColorAt α p) :=
  Finset.univ.val.map (wlColor G c₀ p)

lemma wlColorMultiset_def {V : Type u} {α : Type v} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (c₀ : V → α) (p : ℕ) :
    wlColorMultiset G c₀ p = Finset.univ.val.map (wlColor G c₀ p) := by
  unfold wlColorMultiset; rfl

@[simp, grind =]
lemma card_wlColorMultiset {V : Type u} {α : Type v} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (c₀ : V → α) (p : ℕ) :
    (wlColorMultiset G c₀ p).card = Fintype.card V := by
  simp [wlColorMultiset_def]

/-- Label-preserving isomorphic graphs have identical `p`-round 1-WL color multisets. -/
theorem wlColorMultiset_iso {V₁ : Type u} {V₂ : Type w} {α : Type v}
    {G₁ : SimpleGraph V₁} [Fintype V₁] [DecidableRel G₁.Adj] {c₀₁ : V₁ → α}
    {G₂ : SimpleGraph V₂} [Fintype V₂] [DecidableRel G₂.Adj] {c₀₂ : V₂ → α}
    (e : G₁ ≃g G₂) (hc : ∀ v : V₁, c₀₂ (e v) = c₀₁ v) (p : ℕ) :
    wlColorMultiset G₂ c₀₂ p = wlColorMultiset G₁ c₀₁ p := by
  rw [wlColorMultiset_def, wlColorMultiset_def]
  have huniv : (Finset.univ : Finset V₂).val = (Finset.univ : Finset V₁).val.map e := by
    have hfin :
        (Finset.univ : Finset V₂) = (Finset.univ : Finset V₁).map e.toEquiv.toEmbedding := by
      ext w
      simp
    rw [hfin]
    rfl
  rw [huniv, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ wlColor_iso e hc p v

/-- Number of vertices in `V` assigned `color` by coloring `c : V → C`. -/
def colorCount {V : Type u} {C : Type v} [Fintype V] [DecidableEq C]
    (c : V → C) (color : C) : ℕ :=
  (Finset.univ.filter fun v ↦ c v = color).card

lemma colorCount_def {V : Type u} {C : Type v} [Fintype V] [DecidableEq C]
    (c : V → C) (color : C) :
    colorCount c color = (Finset.univ.filter fun v ↦ c v = color).card := by
  unfold colorCount; rfl

/-- `colorCount c color` equals the multiplicity of `color` in `Finset.univ.val.map c`. -/
theorem colorCount_eq_multiset_count {V : Type u} {C : Type v} [Fintype V] [DecidableEq C]
    (c : V → C) (color : C) :
    colorCount c color = (Finset.univ.val.map c).count color := by
  classical
  rw [colorCount_def, Multiset.count_map]
  have hfil :
      (Finset.univ.filter fun v ↦ c v = color).val =
        Finset.univ.val.filter (fun v ↦ color = c v) := by
    refine Multiset.ext.mpr fun v ↦ ?_
    simp only [Finset.filter_val, Multiset.count_filter]
    by_cases h : c v = color
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.card_def, hfil]

/-- Graph feature vector `[n¹,...,nˢ]` counting vertices assigned each dictionary color
`dict l`. -/
def colorFeatureVec {V : Type u} {C : Type v} [Fintype V] [DecidableEq C]
    (c : V → C) {s : ℕ} (dict : Fin s → C) : Fin s → ℕ :=
  fun l ↦ colorCount c (dict l)

lemma colorFeatureVec_def {V : Type u} {C : Type v} [Fintype V] [DecidableEq C]
    (c : V → C) {s : ℕ} (dict : Fin s → C) :
    colorFeatureVec c dict = fun l ↦ colorCount c (dict l) := by
  unfold colorFeatureVec; rfl

@[simp, grind =]
lemma colorFeatureVec_apply {V : Type u} {C : Type v} [Fintype V] [DecidableEq C]
    (c : V → C) {s : ℕ} (dict : Fin s → C) (l : Fin s) :
    colorFeatureVec c dict l = colorCount c (dict l) := by
  unfold colorFeatureVec; rfl

/-- If two vertex colorings `c₁` and `c₂` take values in `Set.range dict` and have equal
dictionary-indexed feature vectors, then their induced color multisets are equal. -/
theorem multiset_map_eq_of_colorFeatureVec_eq {V₁ : Type u} {V₂ : Type w} {C : Type v}
    [Fintype V₁] [Fintype V₂] [DecidableEq C]
    {c₁ : V₁ → C} {c₂ : V₂ → C} {s : ℕ} {dict : Fin s → C}
    (hcov₁ : ∀ u : V₁, c₁ u ∈ Set.range dict) (hcov₂ : ∀ v : V₂, c₂ v ∈ Set.range dict)
    (heq : colorFeatureVec c₁ dict = colorFeatureVec c₂ dict) :
    Finset.univ.val.map c₁ = Finset.univ.val.map c₂ := by
  refine Multiset.ext.mpr fun x ↦ ?_
  rw [← colorCount_eq_multiset_count, ← colorCount_eq_multiset_count]
  by_cases hx : x ∈ Set.range dict
  · rcases hx with ⟨l, rfl⟩
    exact congrFun heq l
  · have hz₁ : colorCount c₁ x = 0 := by
      rw [colorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hcu
      exact hx (hcu ▸ hcov₁ u)
    have hz₂ : colorCount c₂ x = 0 := by
      rw [colorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hcv
      exact hx (hcv ▸ hcov₂ v)
    rw [hz₁, hz₂]

/-- Equal covering dictionary feature vectors imply equal vertex counts. -/
theorem card_eq_of_colorFeatureVec_eq {V₁ : Type u} {V₂ : Type w} {C : Type v}
    [Fintype V₁] [Fintype V₂] [DecidableEq C]
    {c₁ : V₁ → C} {c₂ : V₂ → C} {s : ℕ} {dict : Fin s → C}
    (hcov₁ : ∀ u : V₁, c₁ u ∈ Set.range dict) (hcov₂ : ∀ v : V₂, c₂ v ∈ Set.range dict)
    (heq : colorFeatureVec c₁ dict = colorFeatureVec c₂ dict) :
    Fintype.card V₁ = Fintype.card V₂ := by
  have hm := congrArg Multiset.card (multiset_map_eq_of_colorFeatureVec_eq hcov₁ hcov₂ heq)
  simpa using hm

end Histogram

/-! ### Abstract Injective-Hash 1-WL Colorings -/

section AbstractColoring

universe u v w z

/-- Predicate asserting that a round-indexed coloring family `c p i : V i → C p` across a
family of attributed simple graphs `(G i, c₀ i)` satisfies the injective 1-WL refinement law:
round `0` agrees iff initial labels agree, and round `p + 1` agrees iff both round-`p` colors
and neighbor-color multisets agree. -/
def IsWLColoring {ι : Type w} {V : ι → Type u} {α : Type v} {C : ℕ → Type z}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (c₀ : ∀ i : ι, V i → α) (c : ∀ p : ℕ, ∀ i : ι, V i → C p) : Prop :=
  (∀ i j (u : V i) (v : V j), c 0 i u = c 0 j v ↔ c₀ i u = c₀ j v) ∧
    (∀ p i j (u : V i) (v : V j), c (p + 1) i u = c (p + 1) j v ↔
      c p i u = c p j v ∧
        ((G i).neighborFinset u).val.map (c p i) =
          ((G j).neighborFinset v).val.map (c p j))

lemma isWLColoring_def {ι : Type w} {V : ι → Type u} {α : Type v} {C : ℕ → Type z}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (c₀ : ∀ i : ι, V i → α) (c : ∀ p : ℕ, ∀ i : ι, V i → C p) :
    IsWLColoring G c₀ c =
      ((∀ i j (u : V i) (v : V j), c 0 i u = c 0 j v ↔ c₀ i u = c₀ j v) ∧
        (∀ p i j (u : V i) (v : V j), c (p + 1) i u = c (p + 1) j v ↔
          c p i u = c p j v ∧
            ((G i).neighborFinset u).val.map (c p i) =
              ((G j).neighborFinset v).val.map (c p j))) := by
  unfold IsWLColoring; rfl

@[simp, grind =]
lemma isWLColoring_iff {ι : Type w} {V : ι → Type u} {α : Type v} {C : ℕ → Type z}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (c₀ : ∀ i : ι, V i → α) (c : ∀ p : ℕ, ∀ i : ι, V i → C p) :
    IsWLColoring G c₀ c ↔
      (∀ i j (u : V i) (v : V j), c 0 i u = c 0 j v ↔ c₀ i u = c₀ j v) ∧
        (∀ p i j (u : V i) (v : V j), c (p + 1) i u = c (p + 1) j v ↔
          c p i u = c p j v ∧
            ((G i).neighborFinset u).val.map (c p i) =
              ((G j).neighborFinset v).val.map (c p j)) := by
  rw [isWLColoring_def]

/-- Canonical `wlColor` satisfies `IsWLColoring` on every family of attributed graphs. -/
theorem wlColor_isWLColoring {ι : Type w} {V : ι → Type u} {α : Type v}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (c₀ : ∀ i : ι, V i → α) :
    IsWLColoring G c₀ (fun p i ↦ wlColor (G i) (c₀ i) p) := by
  refine ⟨fun i j u v ↦ wlColor_zero_eq_iff (G i) (c₀ i) (G j) (c₀ j) u v, ?_⟩
  intro p i j u v
  exact wlColor_succ_eq_iff (G i) (c₀ i) (G j) (c₀ j) p u v

private lemma multiset_map_eq_of_rel {A : Type*} {B : Type*} {X : Type*} {Y : Type*}
    {t₁ : Multiset A} {t₂ : Multiset B} {f₁ : A → X} {f₂ : B → X}
    {g₁ : A → Y} {g₂ : B → Y}
    (himp : ∀ a b, f₁ a = f₂ b → g₁ a = g₂ b) (hmap : t₁.map f₁ = t₂.map f₂) :
    t₁.map g₁ = t₂.map g₂ := by
  classical
  induction t₁ using Multiset.induction_on generalizing t₂ with
  | empty =>
      rw [Multiset.map_zero] at hmap
      have hzero : t₂.map f₂ = 0 := hmap.symm
      rw [Multiset.map_eq_zero] at hzero
      subst hzero
      simp
  | cons a t₁ ih =>
      rw [Multiset.map_cons] at hmap
      have hmem : f₁ a ∈ t₂.map f₂ := by rw [← hmap]; simp
      obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp hmem
      obtain ⟨t₂', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.map_cons, hfb, Multiset.cons_inj_right] at hmap
      rw [Multiset.map_cons, Multiset.map_cons, himp a b hfb.symm, ih hmap]

private lemma multiset_map_eq_iff_of_rel {A : Type*} {B : Type*} {X : Type*} {Y : Type*}
    {s₁ : Multiset A} {s₂ : Multiset B} {f₁ : A → X} {f₂ : B → X}
    {g₁ : A → Y} {g₂ : B → Y}
    (hrel : ∀ a b, f₁ a = f₂ b ↔ g₁ a = g₂ b) :
    s₁.map f₁ = s₂.map f₂ ↔ s₁.map g₁ = s₂.map g₂ :=
  ⟨multiset_map_eq_of_rel (fun a b h ↦ (hrel a b).mp h),
   multiset_map_eq_of_rel (fun a b h ↦ (hrel a b).mpr h)⟩

/-- Any two `IsWLColoring` realizations induce the exact same vertex equivalence relation at
every round `p`: `c p i u = c p j v ↔ wlColor (G i) (c₀ i) p u = wlColor (G j) (c₀ j) p v`. -/
theorem IsWLColoring.eq_iff_wlColor_eq {ι : Type w} {V : ι → Type u} {α : Type v}
    {C : ℕ → Type z}
    {G : ∀ i : ι, SimpleGraph (V i)} [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    {c₀ : ∀ i : ι, V i → α} {c : ∀ p : ℕ, ∀ i : ι, V i → C p}
    (hc : IsWLColoring G c₀ c) :
    ∀ (p : ℕ) (i j : ι) (u : V i) (v : V j),
      c p i u = c p j v ↔ wlColor (G i) (c₀ i) p u = wlColor (G j) (c₀ j) p v := by
  intro p
  induction p with
  | zero =>
      intro i j u v
      rw [hc.1 i j u v, wlColor_zero_eq_iff]
  | succ p ih =>
      intro i j u v
      rw [hc.2 p i j u v, wlColor_succ_eq_iff, ih i j u v]
      have hms :
          ((G i).neighborFinset u).val.map (c p i) =
              ((G j).neighborFinset v).val.map (c p j) ↔
            ((G i).neighborFinset u).val.map (wlColor (G i) (c₀ i) p) =
              ((G j).neighborFinset v).val.map (wlColor (G j) (c₀ j) p) :=
        multiset_map_eq_iff_of_rel (ih i j)
      rw [hms]

end AbstractColoring

/-! ### Non-Vacuity Separation and Indistinguishability Witnesses -/

section Witnesses

private def path3Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private instance instDecidableRelPath3 : DecidableRel path3Graph.Adj := by
  intro a b
  unfold path3Graph SimpleGraph.fromRel
  infer_instance

/-- On the 3-vertex path `0 - 1 - 2` with constant initial labels, round-1 1-WL color
refinement identifies the endpoints `0` and `2` while separating the center `1` from `0`. -/
theorem exists_wlColor_path3_separation :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      wlColor G (fun _ ↦ ()) 1 0 = wlColor G (fun _ ↦ ()) 1 2 ∧
        wlColor G (fun _ ↦ ()) 1 0 ≠ wlColor G (fun _ ↦ ()) 1 1 := by
  refine ⟨path3Graph, instDecidableRelPath3, ?_, ?_⟩
  · decide
  · decide

private def cycle6Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b ↦ (a.val + 1) % 6 = b.val

private instance instDecidableRelCycle6 : DecidableRel cycle6Graph.Adj := by
  intro a b
  unfold cycle6Graph SimpleGraph.fromRel
  infer_instance

private def twoTriGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b ↦
    (a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val)

private instance instDecidableRelTwoTri : DecidableRel twoTriGraph.Adj := by
  intro a b
  unfold twoTriGraph SimpleGraph.fromRel
  infer_instance

private lemma cycle6Graph_all_deg_two (v : Fin 6) :
    (cycle6Graph.neighborFinset v).card = 2 := by
  revert v; decide

private lemma twoTriGraph_all_deg_two (v : Fin 6) :
    (twoTriGraph.neighborFinset v).card = 2 := by
  revert v; decide

private lemma wlColor_cycle6_eq_twoTri :
    ∀ (p : ℕ) (u v : Fin 6),
      wlColor cycle6Graph (fun _ ↦ ()) p u = wlColor twoTriGraph (fun _ ↦ ()) p v
  | 0, _, _ => rfl
  | p + 1, u, v => by
      simp only [wlColor_succ]
      refine Prod.ext (wlColor_cycle6_eq_twoTri p u v) ?_
      have hu :
          (cycle6Graph.neighborFinset u).val.map (wlColor cycle6Graph (fun _ ↦ ()) p) =
            Multiset.replicate 2 (wlColor cycle6Graph (fun _ ↦ ()) p 0) := by
        refine Multiset.eq_replicate.mpr ⟨by simp [cycle6Graph_all_deg_two u], fun x hx ↦ ?_⟩
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
        exact (wlColor_cycle6_eq_twoTri p w 0).trans (wlColor_cycle6_eq_twoTri p 0 0).symm
      have hv :
          (twoTriGraph.neighborFinset v).val.map (wlColor twoTriGraph (fun _ ↦ ()) p) =
            Multiset.replicate 2 (wlColor cycle6Graph (fun _ ↦ ()) p 0) := by
        refine Multiset.eq_replicate.mpr ⟨by simp [twoTriGraph_all_deg_two v], fun x hx ↦ ?_⟩
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
        exact (wlColor_cycle6_eq_twoTri p 0 w).symm
      rw [hu, hv]

private lemma cycle6Graph_reachable_zero (v : Fin 6) : cycle6Graph.Reachable 0 v := by
  have h01 : cycle6Graph.Adj 0 1 := by decide
  have h12 : cycle6Graph.Adj 1 2 := by decide
  have h23 : cycle6Graph.Adj 2 3 := by decide
  have h34 : cycle6Graph.Adj 3 4 := by decide
  have h45 : cycle6Graph.Adj 4 5 := by decide
  match v with
  | ⟨0, _⟩ => exact Reachable.refl 0
  | ⟨1, _⟩ => exact h01.reachable
  | ⟨2, _⟩ => exact h01.reachable.trans h12.reachable
  | ⟨3, _⟩ => exact (h01.reachable.trans h12.reachable).trans h23.reachable
  | ⟨4, _⟩ => exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  | ⟨5, _⟩ =>
      exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans
        h34.reachable).trans h45.reachable

/-- Classic 1-WL limitation witness: there exist non-isomorphic 6-vertex graphs (`C₆` and
`K₃ ⊔ K₃`) with identical 1-WL color multisets at every round `p`. -/
theorem exists_wlColorMultiset_eq_not_iso :
    ∃ (G₁ G₂ : SimpleGraph (Fin 6)) (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      (∀ p : ℕ, wlColorMultiset G₁ (fun _ ↦ ()) p = wlColorMultiset G₂ (fun _ ↦ ()) p) ∧
        IsEmpty (G₁ ≃g G₂) := by
  refine ⟨cycle6Graph, twoTriGraph, instDecidableRelCycle6, instDecidableRelTwoTri, fun p ↦ ?_,
    ⟨fun e ↦ ?_⟩⟩
  · rw [wlColorMultiset_def, wlColorMultiset_def]
    have hconst : ∀ v : Fin 6,
        wlColor twoTriGraph (fun _ ↦ ()) p v = wlColor cycle6Graph (fun _ ↦ ()) p 0 :=
      fun v ↦ (wlColor_cycle6_eq_twoTri p 0 v).symm
    have hconst₁ : ∀ v : Fin 6,
        wlColor cycle6Graph (fun _ ↦ ()) p v = wlColor cycle6Graph (fun _ ↦ ()) p 0 :=
      fun v ↦ (wlColor_cycle6_eq_twoTri p v 0).trans (wlColor_cycle6_eq_twoTri p 0 0).symm
    rw [Multiset.map_congr rfl fun v _ ↦ hconst₁ v,
      Multiset.map_congr rfl fun v _ ↦ hconst v]
  · have hconn : cycle6Graph.Connected :=
      ⟨fun u v ↦ (cycle6Graph_reachable_zero u).symm.trans (cycle6Graph_reachable_zero v)⟩
    have hconn' : twoTriGraph.Connected :=
      ⟨fun x y ↦ by
        simpa [RelIso.apply_symm_apply] using
          (hconn.preconnected (e.symm x) (e.symm y)).map e.toHom⟩
    have hadj : ∀ {a b : Fin 6}, twoTriGraph.Adj a b → (a.val < 3 ↔ b.val < 3) := by
      intro a b hab
      revert a b hab
      decide
    have hpres : ∀ {x y : Fin 6}, twoTriGraph.Reachable x y → (x.val < 3 ↔ y.val < 3) := by
      intro x y ⟨w⟩
      induction w with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hadj h).trans ih
    have hbad : (0 : Fin 6).val < 3 ↔ (3 : Fin 6).val < 3 := hpres (hconn'.preconnected 0 3)
    exact absurd (hbad.mp (by decide)) (by decide)

end Witnesses

end SimpleGraph
