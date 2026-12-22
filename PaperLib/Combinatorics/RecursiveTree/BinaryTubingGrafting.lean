module

public import PaperLib.Combinatorics.RecursiveTree.RootFiber

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Relabeling Transport and Recursive Grafting Decomposition of Binary Tubings

Extends `PaperLib.Combinatorics.RecursiveTree.RootFiber` with:

1. **Pre-order relabeling and map transport**: given trees `t` and `s` of the same unlabeled
   shape with `t.IsDistinctLabels`, constructs the canonical pre-order label bijection
   `OrderedTree.preOrderRelabel t s`, characterizes `t.map f = s` via pre-order label lists, and
   establishes transport along injective-on-vertices maps for `directedEdges`, `edgeFinset`,
   `vertexFinset`, `inducedEdgeFinset`, `IsTube`, `IsDistinctLabels`, `OrderedTree.mapTubing`,
   `IsLaminar`, `IsBinaryTubing`, `tubeRoot`, `rootFiber`, `rootMultiplicity`, `upperPart`,
   `lowerPart`, and `upperTubes`.
2. **Grafting decomposition of binary tubings (`OrderedTree.graftTubing`)**: grafting two disjoint
   distinct-label binary-tubed trees `(t₁, τ₁)` and `(t₂, τ₂)` at a contour slot `pos` of `t₂`
   yields a binary tubing of `t₂.graftAtSlot pos t₁` with upper part `t₂.vertexFinset` and lower
   part `t₁.vertexFinset`; conversely, every binary tubing on at least `2` vertices decomposes
   uniquely via `OrderedTree.extractSubtree` at `t.tubeRoot (t.lowerPart τ t.vertexFinset)`. Also
   establishes exact grafting formulas for `rootFiber`, `rootMultiplicity`, `upperPart`,
   `lowerPart`, and `upperTubes`.

## Main declarations

- `OrderedTree.eqOn_of_map_eq_map`, `OrderedTree.preOrderRelabel`,
  `OrderedTree.preOrderRelabel_def`, `OrderedTree.map_eq_iff_preOrderLabels_map_eq`,
  `OrderedTree.map_preOrderRelabel`, `OrderedTree.injOn_vertexFinset_of_map_eq`,
  `OrderedTree.isDistinctLabels_map_of_injOn`, `OrderedTree.directedEdges_map`,
  `OrderedTree.edgeFinset_map`, `OrderedTree.vertexFinset_map`,
  `OrderedTree.inducedEdgeFinset_map_image`, `OrderedTree.isTube_map_image_iff`,
  `OrderedTree.mapTubing`, `OrderedTree.isLaminar_mapTubing`,
  `OrderedTree.isBinaryTubing_mapTubing`, `OrderedTree.indexPreOrder_map_add`,
  `OrderedTree.tubeRoot_map_image`, `OrderedTree.rootFiber_map_image`,
  `OrderedTree.rootMultiplicity_map_image`, `OrderedTree.upperPart_map_image`,
  `OrderedTree.lowerPart_map_image`, `OrderedTree.upperTubes_map_image`.
- `OrderedTree.graftTubing`, `OrderedTree.isDistinctLabels_graftAtSlot_of_disjoint`,
  `OrderedTree.isBinaryTubing_graftAtSlot`, `OrderedTree.exists_extractSubtree_lowerPart_root`,
  `OrderedTree.of_extractSubtree_lowerPart_root`,
  `OrderedTree.extractSubtree_eq_of_graftAtSlot_graftTubing`,
  `OrderedTree.graftAtSlot_binaryTubing_unique`,
  `OrderedTree.rootMultiplicity_graftTubing_of_mem_left`,
  `OrderedTree.rootMultiplicity_graftTubing_of_mem_right_ne_label`,
  `OrderedTree.rootMultiplicity_graftTubing_label`,
  `OrderedTree.upperPart_graftTubing_of_mem_left`,
  `OrderedTree.lowerPart_graftTubing_of_mem_left`,
  `OrderedTree.upperPart_graftTubing_of_mem_right`,
  `OrderedTree.lowerPart_graftTubing_of_mem_right`, `OrderedTree.upperTubes_graftTubing`.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace OrderedTree

/-! ### Private Helpers: Pre-Order List Matching and Shape Reconstruction -/

section PrivateHelpers

private def listMatch {α β : Type*} [DecidableEq α] (d : β) : List α → List β → α → β
  | a :: as, b :: bs, x => if x = a then b else listMatch d as bs x
  | _, _, _ => d

private theorem listMatch_eq_lookup {α β : Type*} [DecidableEq α] (d : β) :
    ∀ (l₁ : List α) (l₂ : List β) (x : α),
      listMatch d l₁ l₂ x = ((l₁.zip l₂).lookup x).getD d
  | [], _, _ => by simp [listMatch]
  | _ :: _, [], _ => by simp [listMatch]
  | a :: as, b :: bs, x => by
    simp only [listMatch, List.zip_cons_cons, List.lookup_cons]
    by_cases hxa : x = a
    · subst hxa
      simp
    · simp [hxa, beq_false_of_ne hxa, listMatch_eq_lookup d as bs x]

private theorem listMatch_map_eq {α β : Type*} [DecidableEq α] (d : β) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.Nodup → l₁.length = l₂.length →
      l₁.map (listMatch d l₁ l₂) = l₂
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hnd, hlen => by
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
    have hlen' : as.length = bs.length := by simpa using hlen
    have htail : as.map (listMatch d (a :: as) (b :: bs)) = bs := by
      have hcongr : as.map (listMatch d (a :: as) (b :: bs)) = as.map (listMatch d as bs) := by
        refine List.map_congr_left fun x hx ↦ ?_
        have hne : x ≠ a := fun hEq ↦ ha (hEq ▸ hx)
        simp [listMatch, hne]
      rw [hcongr]
      exact listMatch_map_eq d as bs has hlen'
    rw [List.map_cons]
    refine congrArg₂ (· :: ·) ?_ htail
    simp [listMatch]

private theorem eq_listMatch_of_map_eq {α β : Type*} [DecidableEq α] (d : β) :
    ∀ (l₁ : List α) (l₂ : List β) (f : α → β), l₁.map f = l₂ →
      ∀ x ∈ l₁, f x = listMatch d l₁ l₂ x
  | [], _, _, _, _, hx => nomatch hx
  | a :: as, b :: bs, f, hmap, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    rcases List.mem_cons.mp hx with rfl | hxs
    · simp [listMatch, hmap.1]
    · by_cases hxa : x = a
      · subst hxa; simp [listMatch, hmap.1]
      · simp only [listMatch, hxa, ↓reduceIte]
        exact eq_listMatch_of_map_eq d as bs f hmap.2 x hxs

private theorem eq_of_flatten_eq_of_map_length_eq {γ : Type*} :
    ∀ {xss yss : List (List γ)},
      xss.map List.length = yss.map List.length → xss.flatten = yss.flatten → xss = yss
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | xs :: xss, ys :: yss, hlen, hflat => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    obtain ⟨hhead, htail⟩ := List.append_inj (by simpa using hflat) hlen.1
    exact List.cons_eq_cons.mpr ⟨hhead, eq_of_flatten_eq_of_map_length_eq hlen.2 htail⟩

private theorem eq_list_of_map_unit_eq_and_preOrderLabels_eq {α β : Type*} (f : α → β) :
    ∀ {cs₁ : List (OrderedTree α)} {cs₂ : List (OrderedTree β)},
      (∀ c₁ ∈ cs₁, ∀ c₂ : OrderedTree β, c₁.map (fun _ ↦ ()) = c₂.map (fun _ ↦ ()) →
        c₁.preOrderLabels.map f = c₂.preOrderLabels → c₁.map f = c₂) →
      cs₁.map (OrderedTree.map (fun _ ↦ ())) = cs₂.map (OrderedTree.map (fun _ ↦ ())) →
      cs₁.map (fun c ↦ c.preOrderLabels.map f) = cs₂.map preOrderLabels →
      cs₁.map (OrderedTree.map f) = cs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hskel, _ => by simp at hskel
  | _ :: _, [], _, hskel, _ => by simp at hskel
  | c₁ :: cs₁, c₂ :: cs₂, ih, hskel, hpre => by
    simp only [List.map_cons, List.cons.injEq] at hskel hpre
    exact List.cons_eq_cons.mpr
      ⟨ih c₁ List.mem_cons_self c₂ hskel.1 hpre.1,
        eq_list_of_map_unit_eq_and_preOrderLabels_eq f
          (fun d hd ↦ ih d (List.mem_cons_of_mem c₁ hd)) hskel.2 hpre.2⟩

private theorem list_map_add_range' (k m : ℕ) :
    (List.range' 0 m).map (· + k) = List.range' k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.range'_succ, Nat.zero_add]
    congr 1
    have h1 := ih (k + 1)
    have h2 : List.range' 1 m = (List.range' 0 m).map (· + 1) := (ih 1).symm
    rw [h2, List.map_map]
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 k] using h1

end PrivateHelpers

/-! ### 1. Pre-Order Relabeling and Map Transport -/

section RelabelingAndMapTransport

/-- If `l.map f = l.map g`, then `f` and `g` agree pointwise on every member of `l`. -/
theorem eqOn_of_map_eq_map {α β : Type*} {l : List α} {f g : α → β} (h : l.map f = l.map g) :
    ∀ x ∈ l, f x = g x :=
  List.map_eq_map_iff.mp h

/-- Pre-order relabeling function sending the `k`-th pre-order vertex of `t` to the `k`-th
pre-order vertex of `s` (defaulting to `s.label` outside the matched prefix). -/
def preOrderRelabel {α β : Type*} [DecidableEq α]
    (t : OrderedTree α) (s : OrderedTree β) : α → β :=
  listMatch s.label t.preOrderLabels s.preOrderLabels

/-- Definitional characterization of `OrderedTree.preOrderRelabel` via zipped list lookup. -/
theorem preOrderRelabel_def {α β : Type*} [DecidableEq α]
    (t : OrderedTree α) (s : OrderedTree β) :
    t.preOrderRelabel s =
      fun x ↦ ((t.preOrderLabels.zip s.preOrderLabels).lookup x).getD s.label := by
  funext x
  exact listMatch_eq_lookup s.label t.preOrderLabels s.preOrderLabels x

/-- `t.preOrderRelabel s` maps the root label `t.label` to `s.label`. -/
@[simp, grind =]
theorem preOrderRelabel_label {α β : Type*} [DecidableEq α]
    (t : OrderedTree α) (s : OrderedTree β) :
    t.preOrderRelabel s t.label = s.label := by
  cases t with
  | node l₁ cs₁ =>
    cases s with
    | node l₂ cs₂ =>
      simp [preOrderRelabel, preOrderLabels_node, listMatch]

/-- If `t.map f = s`, then `t.preOrderRelabel s` agrees with `f` on `t.vertexFinset`. -/
theorem preOrderRelabel_eq_of_map_eq {α β : Type*} [DecidableEq α]
    {t : OrderedTree α} {s : OrderedTree β} {f : α → β} (h : t.map f = s)
    {x : α} (hx : x ∈ t.vertexFinset) :
    t.preOrderRelabel s x = f x := by
  have hpre : t.preOrderLabels.map f = s.preOrderLabels := by
    rw [← preOrderLabels_map, h]
  exact (eq_listMatch_of_map_eq s.label t.preOrderLabels s.preOrderLabels f hpre x
    (mem_vertexFinset_iff.mp hx)).symm

/-- Two ordered trees of identical unlabeled shape satisfy `t.map f = s` iff their pre-order
label lists match under `f`. -/
theorem map_eq_iff_preOrderLabels_map_eq {α β : Type*} {t : OrderedTree α}
    {s : OrderedTree β} (hskel : t.map (fun _ ↦ ()) = s.map (fun _ ↦ ())) (f : α → β) :
    t.map f = s ↔ t.preOrderLabels.map f = s.preOrderLabels := by
  refine ⟨fun h ↦ by rw [← h, preOrderLabels_map], fun hpre ↦ ?_⟩
  induction t generalizing s with
  | node r₁ cs₁ ih =>
    rcases s with ⟨r₂, cs₂⟩
    simp only [preOrderLabels_node, List.map_cons, List.cons.injEq] at hpre
    have hr : f r₁ = r₂ := hpre.1
    have hcs_skel :
        cs₁.map (OrderedTree.map (fun _ ↦ ())) = cs₂.map (OrderedTree.map (fun _ ↦ ())) := by
      simpa using hskel
    have hnc₁ :
        cs₁.map nodeCount = (cs₁.map (OrderedTree.map (fun _ ↦ ()))).map nodeCount := by
      rw [List.map_map]
      exact List.map_congr_left fun c _ ↦ by simp
    have hnc₂ :
        cs₂.map nodeCount = (cs₂.map (OrderedTree.map (fun _ ↦ ()))).map nodeCount := by
      rw [List.map_map]
      exact List.map_congr_left fun c _ ↦ by simp
    have hlen :
        (cs₁.map fun c ↦ c.preOrderLabels.map f).map List.length =
          (cs₂.map preOrderLabels).map List.length := by
      simp only [List.map_map, Function.comp_def, List.length_map, length_preOrderLabels]
      rw [hnc₁, hnc₂, hcs_skel]
    have hflat :
        (cs₁.map fun c ↦ c.preOrderLabels.map f).flatten = (cs₂.map preOrderLabels).flatten := by
      simpa [List.map_flatten, List.map_map, Function.comp_def] using hpre.2
    have hcs_pre := eq_of_flatten_eq_of_map_length_eq hlen hflat
    rw [map_node, hr]
    exact congrArg (node r₂) (eq_list_of_map_unit_eq_and_preOrderLabels_eq f ih hcs_skel hcs_pre)

/-- If `t` has distinct labels and identical unlabeled shape to `s`, then mapping `t` along
`t.preOrderRelabel s` yields `s`. -/
theorem map_preOrderRelabel {α β : Type*} [DecidableEq α]
    {t : OrderedTree α} {s : OrderedTree β} (ht : t.IsDistinctLabels)
    (hskel : t.map (fun _ ↦ ()) = s.map (fun _ ↦ ())) :
    t.map (preOrderRelabel t s) = s := by
  rw [map_eq_iff_preOrderLabels_map_eq hskel]
  have hnc : t.nodeCount = s.nodeCount := by
    rw [← nodeCount_map (fun _ ↦ ()) t, hskel, nodeCount_map]
  have hlen : t.preOrderLabels.length = s.preOrderLabels.length := by
    rw [length_preOrderLabels, length_preOrderLabels, hnc]
  exact listMatch_map_eq s.label t.preOrderLabels s.preOrderLabels ht hlen

/-- If `t.map f = s` and `s` has distinct labels, then `f` is injective on `t.vertexFinset`. -/
theorem injOn_vertexFinset_of_map_eq {α β : Type*} [DecidableEq α]
    {t : OrderedTree α} {s : OrderedTree β} {f : α → β}
    (hs : s.IsDistinctLabels) (hmap : t.map f = s) :
    Set.InjOn f (t.vertexFinset : Set α) := by
  have hnd : (t.preOrderLabels.map f).Nodup := by
    rw [← preOrderLabels_map, hmap]
    exact hs
  have ht_nd : t.preOrderLabels.Nodup := List.Nodup.of_map f hnd
  have hinj := (List.nodup_map_iff_inj_on ht_nd).mp hnd
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_vertexFinset_iff] at hx hy
  exact hinj x hx y hy hxy

/-- Mapping a distinct-label tree along a function injective on `t.vertexFinset` preserves
`IsDistinctLabels`. -/
theorem isDistinctLabels_map_of_injOn {α β : Type*} [DecidableEq α]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) :
    (t.map f).IsDistinctLabels := by
  rw [isDistinctLabels_def, preOrderLabels_map, List.nodup_map_iff_inj_on ht]
  intro x hx y hy hxy
  exact hf (mem_vertexFinset_iff.mpr hx) (mem_vertexFinset_iff.mpr hy) hxy

/-- `OrderedTree.map` commutes with `directedEdges`. -/
theorem directedEdges_map {α β : Type*} (f : α → β) (t : OrderedTree α) :
    (t.map f).directedEdges = t.directedEdges.map (Prod.map f f) := by
  induction t with
  | node r cs ih =>
    rw [map_node, directedEdges_node, directedEdges_node, List.map_flatMap]
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.flatMap_cons, List.map_cons, Prod.map_apply, label_map,
        ih c List.mem_cons_self, ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

/-- `OrderedTree.map` maps `edgeFinset` via `Finset.image (Prod.map f f)`. -/
@[simp, grind =]
theorem edgeFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (t : OrderedTree α) :
    (t.map f).edgeFinset = t.edgeFinset.image (Prod.map f f) := by
  ext ⟨a, b⟩
  simp only [mem_edgeFinset_iff, directedEdges_map, List.mem_map, Finset.mem_image, Prod.exists,
    Prod.map_apply, Prod.mk.injEq]

/-- `OrderedTree.map` maps `vertexFinset` via `Finset.image f`. -/
@[simp, grind =]
theorem vertexFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (t : OrderedTree α) :
    (t.map f).vertexFinset = t.vertexFinset.image f := by
  ext y
  simp only [mem_vertexFinset_iff, preOrderLabels_map, List.mem_map, Finset.mem_image]

/-- Transport of `inducedEdgeFinset` under maps injective on `t.vertexFinset`. -/
theorem inducedEdgeFinset_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} {f : α → β} (hf : Set.InjOn f (t.vertexFinset : Set α))
    {U : Finset α} (hU : U ⊆ t.vertexFinset) :
    (t.map f).inducedEdgeFinset (U.image f) = (t.inducedEdgeFinset U).image (Prod.map f f) := by
  ext ⟨a, b⟩
  simp only [mem_inducedEdgeFinset_iff, edgeFinset_map, Finset.mem_image, Prod.exists,
    Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y, hxy, rfl, rfl⟩, ⟨x', hx', hfx⟩, ⟨y', hy', hfy⟩⟩
    have hx_v : x ∈ t.vertexFinset := fst_mem_vertexFinset_of_mem_edgeFinset hxy
    have hy_v : y ∈ t.vertexFinset := snd_mem_vertexFinset_of_mem_edgeFinset hxy
    have hx_eq : x' = x := hf (hU hx') hx_v hfx
    have hy_eq : y' = y := hf (hU hy') hy_v hfy
    exact ⟨x, y, ⟨hxy, hx_eq ▸ hx', hy_eq ▸ hy'⟩, rfl, rfl⟩
  · rintro ⟨x, y, ⟨hxy, hx, hy⟩, rfl, rfl⟩
    exact ⟨⟨x, y, hxy, rfl, rfl⟩, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩

/-- Invariance of `OrderedTree.IsTube` under maps injective on `t.vertexFinset`. -/
theorem isTube_map_image_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} {f : α → β} (hf : Set.InjOn f (t.vertexFinset : Set α))
    {U : Finset α} (hU : U ⊆ t.vertexFinset) :
    (t.map f).IsTube (U.image f) ↔ t.IsTube U := by
  rw [isTube_def, isTube_def, vertexFinset_map, Finset.image_nonempty,
    inducedEdgeFinset_map_image hf hU]
  have hinjU : Set.InjOn f (U : Set α) := hf.mono hU
  have hinjE : Set.InjOn (Prod.map f f) (t.inducedEdgeFinset U : Set (α × α)) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
    obtain ⟨_, hx₁, hy₁⟩ := mem_inducedEdgeFinset_iff.mp h₁
    obtain ⟨_, hx₂, hy₂⟩ := mem_inducedEdgeFinset_iff.mp h₂
    simp only [Prod.map_apply, Prod.mk.injEq] at hEq
    exact Prod.ext (hf (hU hx₁) (hU hx₂) hEq.1) (hf (hU hy₁) (hU hy₂) hEq.2)
  rw [Finset.card_image_of_injOn hinjU, Finset.card_image_of_injOn hinjE]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, hU, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, Finset.image_subset_image h2, h3⟩⟩

/-- Image of a finite family of subsets `τ` under `Finset.image f`. -/
def mapTubing {α β : Type*} [DecidableEq β]
    (f : α → β) (τ : Finset (Finset α)) : Finset (Finset β) :=
  τ.image (Finset.image f)

/-- Definitional characterization of `OrderedTree.mapTubing`. -/
theorem mapTubing_def {α β : Type*} [DecidableEq β]
    (f : α → β) (τ : Finset (Finset α)) :
    mapTubing f τ = τ.image (Finset.image f) := by rfl

@[simp, grind =]
theorem mem_mapTubing_iff {α β : Type*} [DecidableEq β]
    {f : α → β} {τ : Finset (Finset α)} {B : Finset β} :
    B ∈ mapTubing f τ ↔ ∃ A ∈ τ, A.image f = B := by
  rw [mapTubing_def, Finset.mem_image]

/-- Mapping a laminar family of subsets of `S` along a function injective on `S` yields a laminar
family. -/
theorem isLaminar_mapTubing {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {f : α → β} (hf : Set.InjOn f (S : Set α)) {τ : Finset (Finset α)}
    (hsub : ∀ A ∈ τ, A ⊆ S) (hL : IsLaminar τ) :
    IsLaminar (mapTubing f τ) := by
  rw [isLaminar_def]
  intro A' hA' B' hB' hne
  obtain ⟨A, hA, rfl⟩ := mem_mapTubing_iff.mp hA'
  obtain ⟨B, hB, rfl⟩ := mem_mapTubing_iff.mp hB'
  obtain ⟨y, hy⟩ := hne
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hy
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩ := hy
  have hab : a = b := hf (hsub A hA ha) (hsub B hB hb) hba.symm
  subst hab
  rcases (isLaminar_def _).mp hL A hA B hB ⟨a, Finset.mem_inter.mpr ⟨ha, hb⟩⟩ with hAB | hBA
  · exact Or.inl (Finset.image_subset_image hAB)
  · exact Or.inr (Finset.image_subset_image hBA)

/-- Transport of `OrderedTree.IsBinaryTubing` along a map injective on `t.vertexFinset`. -/
theorem isBinaryTubing_mapTubing {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} {f : α → β} (hf : Set.InjOn f (t.vertexFinset : Set α))
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    (t.map f).IsBinaryTubing (mapTubing f τ) := by
  rw [isBinaryTubing_def]
  refine ⟨isLaminar_mapTubing hf (fun A hA ↦ (hτ.isTube hA).subset_vertexFinset) hτ.isLaminar,
    ?_, ?_, ?_⟩
  · intro U' hU'
    obtain ⟨U, hU, rfl⟩ := mem_mapTubing_iff.mp hU'
    exact (isTube_map_image_iff hf (hτ.isTube hU).subset_vertexFinset).mpr (hτ.isTube hU)
  · rw [vertexFinset_map, mem_mapTubing_iff]
    exact ⟨t.vertexFinset, hτ.vertexFinset_mem, rfl⟩
  · intro A' hA' hcard
    obtain ⟨A, hA, rfl⟩ := mem_mapTubing_iff.mp hA'
    have hAsub := (hτ.isTube hA).subset_vertexFinset
    rw [Finset.card_image_of_injOn (hf.mono hAsub)] at hcard
    obtain ⟨B₁, hB₁, B₂, hB₂, hdisj, hun⟩ := hτ.exists_bipartition hA hcard
    refine ⟨B₁.image f, mem_mapTubing_iff.mpr ⟨B₁, hB₁, rfl⟩,
      B₂.image f, mem_mapTubing_iff.mpr ⟨B₂, hB₂, rfl⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_image.mp hy₂
      have hx₁₂ : x₂ = x₁ := hf ((hτ.isTube hB₂).subset_vertexFinset hx₂)
        ((hτ.isTube hB₁).subset_vertexFinset hx₁) hxEq
      exact Finset.disjoint_left.mp hdisj hx₁ (hx₁₂ ▸ hx₂)
    · rw [← Finset.image_union, hun]

@[simp, grind =]
theorem mapTubing_id {α : Type*} [DecidableEq α] (τ : Finset (Finset α)) :
    mapTubing id τ = τ := by
  ext A
  simp

/-- Functorial composition law for `OrderedTree.mapTubing`. -/
theorem mapTubing_comp {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (g : β → γ) (f : α → β) (τ : Finset (Finset α)) :
    mapTubing g (mapTubing f τ) = mapTubing (g ∘ f) τ := by
  ext A
  simp only [mem_mapTubing_iff]
  constructor
  · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, by rw [Finset.image_image]⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C.image f, ⟨C, hC, rfl⟩, by rw [Finset.image_image]⟩

/-- Congruence for `OrderedTree.mapTubing`: maps agreeing on every member of `τ` produce equal
mapped families. -/
theorem mapTubing_congr {α β : Type*} [DecidableEq β]
    {S : Finset α} {f g : α → β} (hfg : ∀ x ∈ S, f x = g x)
    {τ : Finset (Finset α)} (hsub : ∀ A ∈ τ, A ⊆ S) :
    mapTubing f τ = mapTubing g τ := by
  ext B
  simp only [mem_mapTubing_iff]
  constructor <;> rintro ⟨A, hA, rfl⟩ <;> refine ⟨A, hA, ?_⟩
  · exact (Finset.image_congr fun x hx ↦ hfg x (hsub A hA hx)).symm
  · exact Finset.image_congr fun x hx ↦ hfg x (hsub A hA hx)

/-- Shifting vertex labels of `u.indexPreOrder` by `+ k` produces `u.indexFrom k`. -/
theorem indexPreOrder_map_add (u : OrderedTree Unit) (k : ℕ) :
    u.indexPreOrder.map (· + k) = u.indexFrom k := by
  have hskel : u.indexPreOrder.map (fun _ ↦ ()) = (u.indexFrom k).map (fun _ ↦ ()) := by
    rw [map_unit_indexPreOrder, map_unit_indexFrom]
  rw [map_eq_iff_preOrderLabels_map_eq hskel, indexPreOrder_def, preOrderLabels_indexFrom,
    preOrderLabels_indexFrom]
  exact list_map_add_range' k u.nodeCount

/-- Transport of `tubeRoot` under a map injective on `t.vertexFinset`. -/
theorem tubeRoot_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {U : Finset α} (hUt : t.IsTube U) :
    (t.map f).tubeRoot (U.image f) = f (t.tubeRoot U) := by
  have htf := isDistinctLabels_map_of_injOn ht hf
  have hUft := (isTube_map_image_iff hf hUt.subset_vertexFinset).mpr hUt
  have hrt_mem := tubeRoot_mem ht hUt
  symm
  refine eq_tubeRoot_of_notMem_parent htf hUft (Finset.mem_image_of_mem f hrt_mem) ?_
  intro q hq he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  rw [edgeFinset_map, Finset.mem_image] at he
  obtain ⟨⟨a, b⟩, hab, hpair⟩ := he
  simp only [Prod.map_apply, Prod.mk.injEq] at hpair
  have ha : a = t.tubeRoot U := hf (fst_mem_vertexFinset_of_mem_edgeFinset hab)
    (hUt.subset_vertexFinset hrt_mem) hpair.1
  have hb : b = p := hf (snd_mem_vertexFinset_of_mem_edgeFinset hab)
    (hUt.subset_vertexFinset hp) hpair.2
  rw [ha, hb] at hab
  exact tubeRoot_notMem_parent ht hUt p hp hab

/-- Transport of `rootFiber` under a map injective on `t.vertexFinset`. -/
theorem rootFiber_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    (t.map f).rootFiber (mapTubing f τ) (f v) = (t.rootFiber τ v).image (Finset.image f) := by
  ext C'
  simp only [mem_rootFiber_iff, mem_mapTubing_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨C, hCτ, rfl⟩, hrt⟩
    have hCt := hτ.isTube hCτ
    rw [tubeRoot_map_image ht hf hCt] at hrt
    have hrt_eq : t.tubeRoot C = v :=
      hf (hCt.subset_vertexFinset (tubeRoot_mem ht hCt)) hv hrt
    exact ⟨C, ⟨hCτ, hrt_eq⟩, rfl⟩
  · rintro ⟨C, ⟨hCτ, rfl⟩, rfl⟩
    exact ⟨⟨C, hCτ, rfl⟩, tubeRoot_map_image ht hf (hτ.isTube hCτ)⟩

/-- Invariance of `rootMultiplicity` under a map injective on `t.vertexFinset`. -/
theorem rootMultiplicity_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    (t.map f).rootMultiplicity (mapTubing f τ) (f v) = t.rootMultiplicity τ v := by
  rw [rootMultiplicity_def, rootMultiplicity_def, rootFiber_map_image ht hf hτ hv]
  refine Finset.card_image_of_injOn ?_
  intro C₁ hC₁ C₂ hC₂ hImg
  have hsub₁ := (hτ.isTube (mem_rootFiber_iff.mp hC₁).1).subset_vertexFinset
  have hsub₂ := (hτ.isTube (mem_rootFiber_iff.mp hC₂).1).subset_vertexFinset
  ext x
  constructor
  · intro hx₁
    have hfx : f x ∈ C₂.image f := hImg ▸ Finset.mem_image_of_mem f hx₁
    obtain ⟨y, hy₂, hfy⟩ := Finset.mem_image.mp hfx
    exact (hf (hsub₂ hy₂) (hsub₁ hx₁) hfy) ▸ hy₂
  · intro hx₂
    have hfx : f x ∈ C₁.image f := hImg.symm ▸ Finset.mem_image_of_mem f hx₂
    obtain ⟨y, hy₁, hfy⟩ := Finset.mem_image.mp hfx
    exact (hf (hsub₁ hy₁) (hsub₂ hx₂) hfy) ▸ hy₁

private theorem upper_and_lowerPart_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {A : Finset α} (hA : A ∈ nonSingletonTubes τ) :
    (t.map f).upperPart (mapTubing f τ) (A.image f) = (t.upperPart τ A).image f ∧
      (t.map f).lowerPart (mapTubing f τ) (A.image f) = (t.lowerPart τ A).image f := by
  obtain ⟨hupτ, hlowτ, _, _, hrt_in, _⟩ := upperPart_and_lowerPart_spec ht hτ hA
  have hAt := hτ.isTube (mem_nonSingletonTubes_iff.mp hA).1
  have hbin := isBinaryTubing_mapTubing hf hτ
  have hdisj : Disjoint ((t.upperPart τ A).image f) ((t.lowerPart τ A).image f) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_image.mp hy₂
    have hx₁₂ : x₂ = x₁ := hf ((hτ.isTube hlowτ).subset_vertexFinset hx₂)
      ((hτ.isTube hupτ).subset_vertexFinset hx₁) hxEq
    exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A) hx₁ (hx₁₂ ▸ hx₂)
  have hun : (t.upperPart τ A).image f ∪ (t.lowerPart τ A).image f = A.image f := by
    rw [← Finset.image_union, t.upperPart_union_lowerPart τ A]
  have hrt : (t.map f).tubeRoot (A.image f) ∈ (t.upperPart τ A).image f := by
    rw [tubeRoot_map_image ht hf hAt]
    exact Finset.mem_image_of_mem f hrt_in
  exact upperPart_and_lowerPart_eq_of_bipartition hbin
    (mem_mapTubing_iff.mpr ⟨_, hupτ, rfl⟩) (mem_mapTubing_iff.mpr ⟨_, hlowτ, rfl⟩)
    hdisj hun hrt

/-- Transport of `upperPart` under a map injective on `t.vertexFinset`. -/
theorem upperPart_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {A : Finset α} (hA : A ∈ nonSingletonTubes τ) :
    (t.map f).upperPart (mapTubing f τ) (A.image f) = (t.upperPart τ A).image f :=
  (upper_and_lowerPart_map_image ht hf hτ hA).1

/-- Transport of `lowerPart` under a map injective on `t.vertexFinset`. -/
theorem lowerPart_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {A : Finset α} (hA : A ∈ nonSingletonTubes τ) :
    (t.map f).lowerPart (mapTubing f τ) (A.image f) = (t.lowerPart τ A).image f :=
  (upper_and_lowerPart_map_image ht hf hτ hA).2

/-- Transport of `upperTubes` under a map injective on `t.vertexFinset`. -/
theorem upperTubes_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) :
    (t.map f).upperTubes (mapTubing f τ) = mapTubing f (t.upperTubes τ) := by
  ext B
  simp only [upperTubes_def, mem_mapTubing_iff, Finset.mem_image, mem_nonSingletonTubes_iff]
  constructor
  · rintro ⟨A', ⟨⟨A, hAτ, rfl⟩, hA'c⟩, rfl⟩
    have hAc : 2 ≤ A.card := by
      rwa [Finset.card_image_of_injOn (hf.mono (hτ.isTube hAτ).subset_vertexFinset)] at hA'c
    have hA_ns : A ∈ nonSingletonTubes τ := mem_nonSingletonTubes_iff.mpr ⟨hAτ, hAc⟩
    refine ⟨t.upperPart τ A, ⟨A, ⟨hAτ, hAc⟩, rfl⟩, ?_⟩
    exact (upperPart_map_image ht hf hτ hA_ns).symm
  · rintro ⟨U, ⟨A, ⟨hAτ, hAc⟩, rfl⟩, rfl⟩
    have hA_ns : A ∈ nonSingletonTubes τ := mem_nonSingletonTubes_iff.mpr ⟨hAτ, hAc⟩
    have hA'c : 2 ≤ (A.image f).card := by
      rwa [Finset.card_image_of_injOn (hf.mono (hτ.isTube hAτ).subset_vertexFinset)]
    refine ⟨A.image f, ⟨⟨A, hAτ, rfl⟩, hA'c⟩, ?_⟩
    exact upperPart_map_image ht hf hτ hA_ns

end RelabelingAndMapTransport

/-! ### 2. Recursive Grafting Decomposition of Binary Tubings -/

section GraftingBinaryTubing

variable {α : Type*} [DecidableEq α]

/-- Binary tubing obtained by inserting the combined outer vertex set
`t₁.vertexFinset ∪ t₂.vertexFinset` onto the union of binary tubings `τ₁` and `τ₂`. -/
def graftTubing (t₂ t₁ : OrderedTree α) (τ₂ τ₁ : Finset (Finset α)) : Finset (Finset α) :=
  insert (t₁.vertexFinset ∪ t₂.vertexFinset) (τ₁ ∪ τ₂)

/-- Definitional characterization of `OrderedTree.graftTubing`. -/
theorem graftTubing_def (t₂ t₁ : OrderedTree α) (τ₂ τ₁ : Finset (Finset α)) :
    graftTubing t₂ t₁ τ₂ τ₁ = insert (t₁.vertexFinset ∪ t₂.vertexFinset) (τ₁ ∪ τ₂) := by rfl

@[simp, grind =]
theorem mem_graftTubing_iff {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)} {A : Finset α} :
    A ∈ graftTubing t₂ t₁ τ₂ τ₁ ↔ A = t₁.vertexFinset ∪ t₂.vertexFinset ∨ A ∈ τ₁ ∨ A ∈ τ₂ := by
  rw [graftTubing_def, Finset.mem_insert, Finset.mem_union]

/-- Grafting two disjoint distinct-label trees preserves `IsDistinctLabels`. -/
theorem isDistinctLabels_graftAtSlot_of_disjoint {t₂ t₁ : OrderedTree α}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ) :
    (t₂.graftAtSlot pos t₁).IsDistinctLabels := by
  rw [isDistinctLabels_graftAtSlot_iff]
  refine ⟨ht₁, ht₂, fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp hdisj
    (mem_vertexFinset_iff.mpr hx₁) (mem_vertexFinset_iff.mpr hx₂)⟩

private theorem inducedEdgeFinset_graftAtSlot_left {t₂ t₁ : OrderedTree α}
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ) {U : Finset α}
    (hU : U ⊆ t₁.vertexFinset) :
    (t₂.graftAtSlot pos t₁).inducedEdgeFinset U = t₁.inducedEdgeFinset U := by
  ext ⟨a, b⟩
  simp only [mem_inducedEdgeFinset_iff, edgeFinset_graftAtSlot, Finset.mem_insert,
    Finset.mem_union, Prod.mk.injEq]
  refine ⟨fun ⟨h, ha, hb⟩ ↦ ⟨?_, ha, hb⟩, fun ⟨h, ha, hb⟩ ↦ ⟨Or.inr (Or.inl h), ha, hb⟩⟩
  rcases h with ⟨rfl, rfl⟩ | h₁ | h₂
  · exact absurd (hU hb)
      (Finset.disjoint_right.mp hdisj
        (mem_vertexFinset_iff.mpr (t₂.parentAtSlot_mem_preOrderLabels pos)))
  · exact h₁
  · exact absurd (hU ha)
      (Finset.disjoint_right.mp hdisj (fst_mem_vertexFinset_of_mem_edgeFinset h₂))

private theorem inducedEdgeFinset_graftAtSlot_right {t₂ t₁ : OrderedTree α}
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ) {U : Finset α}
    (hU : U ⊆ t₂.vertexFinset) :
    (t₂.graftAtSlot pos t₁).inducedEdgeFinset U = t₂.inducedEdgeFinset U := by
  ext ⟨a, b⟩
  simp only [mem_inducedEdgeFinset_iff, edgeFinset_graftAtSlot, Finset.mem_insert,
    Finset.mem_union, Prod.mk.injEq]
  refine ⟨fun ⟨h, ha, hb⟩ ↦ ⟨?_, ha, hb⟩, fun ⟨h, ha, hb⟩ ↦ ⟨Or.inr (Or.inr h), ha, hb⟩⟩
  rcases h with ⟨rfl, rfl⟩ | h₁ | h₂
  · exact absurd (hU ha) (Finset.disjoint_left.mp hdisj t₁.label_mem_vertexFinset)
  · exact absurd (hU ha)
      (Finset.disjoint_left.mp hdisj (fst_mem_vertexFinset_of_mem_edgeFinset h₁))
  · exact h₂

private theorem isTube_graftAtSlot_left {t₂ t₁ : OrderedTree α}
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ) {U : Finset α}
    (hUt : t₁.IsTube U) :
    (t₂.graftAtSlot pos t₁).IsTube U := by
  rw [isTube_def, vertexFinset_graftAtSlot,
    inducedEdgeFinset_graftAtSlot_left hdisj pos hUt.subset_vertexFinset]
  exact ⟨hUt.nonempty, hUt.subset_vertexFinset.trans Finset.subset_union_left,
    hUt.card_inducedEdgeFinset⟩

private theorem isTube_graftAtSlot_right {t₂ t₁ : OrderedTree α}
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ) {U : Finset α}
    (hUt : t₂.IsTube U) :
    (t₂.graftAtSlot pos t₁).IsTube U := by
  rw [isTube_def, vertexFinset_graftAtSlot,
    inducedEdgeFinset_graftAtSlot_right hdisj pos hUt.subset_vertexFinset]
  exact ⟨hUt.nonempty, hUt.subset_vertexFinset.trans Finset.subset_union_right,
    hUt.card_inducedEdgeFinset⟩

private theorem tubeRoot_graftAtSlot_left {t₂ t₁ : OrderedTree α}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ) {U : Finset α}
    (hUt : t₁.IsTube U) :
    (t₂.graftAtSlot pos t₁).tubeRoot U = t₁.tubeRoot U := by
  have ht := isDistinctLabels_graftAtSlot_of_disjoint ht₁ ht₂ hdisj pos
  have hUt' := isTube_graftAtSlot_left hdisj pos hUt
  symm
  refine eq_tubeRoot_of_notMem_parent ht hUt' (tubeRoot_mem ht₁ hUt) fun p hp hEdge ↦ ?_
  rw [edgeFinset_graftAtSlot, Finset.mem_insert, Finset.mem_union] at hEdge
  rcases hEdge with hEq | h₁ | h₂
  · have hp₂ : t₂.parentAtSlot pos ∈ t₂.vertexFinset :=
      mem_vertexFinset_iff.mpr (t₂.parentAtSlot_mem_preOrderLabels pos)
    exact Finset.disjoint_left.mp hdisj (hUt.subset_vertexFinset hp)
      ((Prod.mk.inj hEq).2 ▸ hp₂)
  · exact tubeRoot_notMem_parent ht₁ hUt p hp h₁
  · exact Finset.disjoint_left.mp hdisj (hUt.subset_vertexFinset (tubeRoot_mem ht₁ hUt))
      (fst_mem_vertexFinset_of_mem_edgeFinset h₂)

private theorem tubeRoot_graftAtSlot_right {t₂ t₁ : OrderedTree α}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ) {U : Finset α}
    (hUt : t₂.IsTube U) :
    (t₂.graftAtSlot pos t₁).tubeRoot U = t₂.tubeRoot U := by
  have ht := isDistinctLabels_graftAtSlot_of_disjoint ht₁ ht₂ hdisj pos
  have hUt' := isTube_graftAtSlot_right hdisj pos hUt
  symm
  refine eq_tubeRoot_of_notMem_parent ht hUt' (tubeRoot_mem ht₂ hUt) fun p hp hEdge ↦ ?_
  rw [edgeFinset_graftAtSlot, Finset.mem_insert, Finset.mem_union] at hEdge
  rcases hEdge with hEq | h₁ | h₂
  · exact Finset.disjoint_left.mp hdisj ((Prod.mk.inj hEq).1 ▸ t₁.label_mem_vertexFinset)
      (hUt.subset_vertexFinset (tubeRoot_mem ht₂ hUt))
  · exact Finset.disjoint_left.mp hdisj (fst_mem_vertexFinset_of_mem_edgeFinset h₁)
      (hUt.subset_vertexFinset (tubeRoot_mem ht₂ hUt))
  · exact tubeRoot_notMem_parent ht₂ hUt p hp h₂

private theorem isBinaryTubing_graftAtSlot_aux {t₂ t₁ : OrderedTree α}
    {τ₂ τ₁ : Finset (Finset α)} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ) :
    (t₂.graftAtSlot pos t₁).IsDistinctLabels ∧
      (t₂.graftAtSlot pos t₁).IsBinaryTubing (graftTubing t₂ t₁ τ₂ τ₁) ∧
      (t₂.graftAtSlot pos t₁).upperPart (graftTubing t₂ t₁ τ₂ τ₁)
        (t₂.graftAtSlot pos t₁).vertexFinset = t₂.vertexFinset ∧
      (t₂.graftAtSlot pos t₁).lowerPart (graftTubing t₂ t₁ τ₂ τ₁)
        (t₂.graftAtSlot pos t₁).vertexFinset = t₁.vertexFinset := by
  have ht : (t₂.graftAtSlot pos t₁).IsDistinctLabels :=
    isDistinctLabels_graftAtSlot_of_disjoint ht₁ ht₂ hdisj pos
  have hL : IsLaminar (graftTubing t₂ t₁ τ₂ τ₁) := by
    rw [isLaminar_def]
    intro A hA B hB hne
    rw [mem_graftTubing_iff] at hA hB
    rcases hA with rfl | hA₁ | hA₂ <;> rcases hB with rfl | hB₁ | hB₂
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr ((hτ₁.isTube hB₁).subset_vertexFinset.trans Finset.subset_union_left)
    · exact Or.inr ((hτ₂.isTube hB₂).subset_vertexFinset.trans Finset.subset_union_right)
    · exact Or.inl ((hτ₁.isTube hA₁).subset_vertexFinset.trans Finset.subset_union_left)
    · exact (isLaminar_def _).mp hτ₁.isLaminar A hA₁ B hB₁ hne
    · obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_inter] at hx
      exact absurd ((hτ₂.isTube hB₂).subset_vertexFinset hx.2)
        (Finset.disjoint_left.mp hdisj ((hτ₁.isTube hA₁).subset_vertexFinset hx.1))
    · exact Or.inl ((hτ₂.isTube hA₂).subset_vertexFinset.trans Finset.subset_union_right)
    · obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_inter] at hx
      exact absurd ((hτ₂.isTube hA₂).subset_vertexFinset hx.1)
        (Finset.disjoint_left.mp hdisj ((hτ₁.isTube hB₁).subset_vertexFinset hx.2))
    · exact (isLaminar_def _).mp hτ₂.isLaminar A hA₂ B hB₂ hne
  have hbin : (t₂.graftAtSlot pos t₁).IsBinaryTubing (graftTubing t₂ t₁ τ₂ τ₁) := by
    rw [isBinaryTubing_def]
    refine ⟨hL, ?_, ?_, ?_⟩
    · intro U hU
      rw [mem_graftTubing_iff] at hU
      rcases hU with rfl | hU₁ | hU₂
      · rw [← vertexFinset_graftAtSlot t₂ pos t₁]
        exact isTube_vertexFinset ht
      · exact isTube_graftAtSlot_left hdisj pos (hτ₁.isTube hU₁)
      · exact isTube_graftAtSlot_right hdisj pos (hτ₂.isTube hU₂)
    · rw [vertexFinset_graftAtSlot, mem_graftTubing_iff]
      exact Or.inl rfl
    · intro A hA hA2
      rw [mem_graftTubing_iff] at hA
      rcases hA with rfl | hA₁ | hA₂
      · refine ⟨t₂.vertexFinset, mem_graftTubing_iff.mpr (Or.inr (Or.inr hτ₂.vertexFinset_mem)),
          t₁.vertexFinset, mem_graftTubing_iff.mpr (Or.inr (Or.inl hτ₁.vertexFinset_mem)),
          hdisj.symm, Finset.union_comm _ _⟩
      · obtain ⟨B₁, hB₁, B₂, hB₂, hBdisj, hBun⟩ := hτ₁.exists_bipartition hA₁ hA2
        exact ⟨B₁, mem_graftTubing_iff.mpr (Or.inr (Or.inl hB₁)),
          B₂, mem_graftTubing_iff.mpr (Or.inr (Or.inl hB₂)), hBdisj, hBun⟩
      · obtain ⟨B₁, hB₁, B₂, hB₂, hBdisj, hBun⟩ := hτ₂.exists_bipartition hA₂ hA2
        exact ⟨B₁, mem_graftTubing_iff.mpr (Or.inr (Or.inr hB₁)),
          B₂, mem_graftTubing_iff.mpr (Or.inr (Or.inr hB₂)), hBdisj, hBun⟩
  have hrt : (t₂.graftAtSlot pos t₁).tubeRoot (t₂.graftAtSlot pos t₁).vertexFinset ∈
      t₂.vertexFinset := by
    rw [tubeRoot_vertexFinset ht, label_graftAtSlot]
    exact t₂.label_mem_vertexFinset
  have hparts := upperPart_and_lowerPart_eq_of_bipartition hbin
    (mem_graftTubing_iff.mpr (Or.inr (Or.inr hτ₂.vertexFinset_mem)))
    (mem_graftTubing_iff.mpr (Or.inr (Or.inl hτ₁.vertexFinset_mem)))
    hdisj.symm
    (by rw [vertexFinset_graftAtSlot, Finset.union_comm])
    hrt
  exact ⟨ht, hbin, hparts.1, hparts.2⟩

/-- **Forward grafting decomposition ( part 1)**:
grafting two disjoint distinct-label binary-tubed trees `(t₁, τ₁)` and `(t₂, τ₂)` at slot
`pos ∈ [1, t₂.slotCount]` produces a distinct-label tree `t:= t₂.graftAtSlot pos t₁` with binary
tubing `graftTubing t₂ t₁ τ₂ τ₁`, upper part `t₂.vertexFinset`, and lower part `t₁.vertexFinset`.
-/
theorem isBinaryTubing_graftAtSlot {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂)
    {pos : ℕ} (_hp₁ : 1 ≤ pos) (_hp₂ : pos ≤ t₂.slotCount) :
    (t₂.graftAtSlot pos t₁).IsDistinctLabels ∧
      (t₂.graftAtSlot pos t₁).IsBinaryTubing (graftTubing t₂ t₁ τ₂ τ₁) ∧
      (t₂.graftAtSlot pos t₁).upperPart (graftTubing t₂ t₁ τ₂ τ₁)
        (t₂.graftAtSlot pos t₁).vertexFinset = t₂.vertexFinset ∧
      (t₂.graftAtSlot pos t₁).lowerPart (graftTubing t₂ t₁ τ₂ τ₁)
        (t₂.graftAtSlot pos t₁).vertexFinset = t₁.vertexFinset :=
  isBinaryTubing_graftAtSlot_aux ht₁ ht₂ hdisj hτ₁ hτ₂ pos

/-- Existence of the inverse contour subtree extraction at
`t.tubeRoot (t.lowerPart τ t.vertexFinset)` for any binary tubing `τ` on a distinct-label tree
`t` with at least `2` vertices. -/
theorem exists_extractSubtree_lowerPart_root {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (hnc : 2 ≤ t.nodeCount) {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    ∃ t₂ t₁ pos,
      t.extractSubtree (t.tubeRoot (t.lowerPart τ t.vertexFinset)) = some (t₂, t₁, pos) := by
  have hV_ns : t.vertexFinset ∈ nonSingletonTubes τ :=
    mem_nonSingletonTubes_iff.mpr
      ⟨hτ.vertexFinset_mem, by rw [card_vertexFinset_of_isDistinctLabels ht]; exact hnc⟩
  obtain ⟨heV, _, _, _, _⟩ := bipartitionEdge_spec ht hτ hV_ns
  have he_dir : t.bipartitionEdge τ t.vertexFinset ∈ t.directedEdges :=
    mem_edgeFinset_iff.mp (mem_inducedEdgeFinset_iff.mp heV).1
  obtain ⟨t₂, t₁, pos, hex, _⟩ := exists_extractSubtree_of_mem_directedEdges ht he_dir
  have hfst := (bipartitionEdge_spec ht hτ hV_ns).2.1
  rw [hfst] at hex
  exact ⟨t₂, t₁, pos, hex⟩

/-- **Converse grafting decomposition ( part 1)**:
extracting the subtree rooted at `u:= t.tubeRoot (t.lowerPart τ t.vertexFinset)` from a
distinct-label binary-tubed tree `(t, τ)` with `2 ≤ t.nodeCount` produces `(t₂, t₁, pos)` such
that `t = t₂.graftAtSlot pos t₁`, `t₁.vertexFinset = t.lowerPart τ t.vertexFinset`,
`t₂.vertexFinset = t.upperPart τ t.vertexFinset`, restricting `τ` yields binary tubings of `t₁`
and `t₂`, and `τ` equals
`insert t.vertexFinset (restrictTubing τ t₁.vertexFinset ∪ restrictTubing τ t₂.vertexFinset)`. -/
theorem of_extractSubtree_lowerPart_root {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (hnc : 2 ≤ t.nodeCount) {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ)
    {t₂ t₁ : OrderedTree α} {pos : ℕ}
    (hex : t.extractSubtree (t.tubeRoot (t.lowerPart τ t.vertexFinset)) = some (t₂, t₁, pos)) :
    t₁.IsDistinctLabels ∧
      t₂.IsDistinctLabels ∧
      Disjoint t₁.vertexFinset t₂.vertexFinset ∧
      1 ≤ pos ∧
      pos ≤ t₂.slotCount ∧
      t₂.graftAtSlot pos t₁ = t ∧
      t₁.vertexFinset = t.lowerPart τ t.vertexFinset ∧
      t₂.vertexFinset = t.upperPart τ t.vertexFinset ∧
      t₁.IsBinaryTubing (restrictTubing τ t₁.vertexFinset) ∧
      t₂.IsBinaryTubing (restrictTubing τ t₂.vertexFinset) ∧
      τ = insert t.vertexFinset
        (restrictTubing τ t₁.vertexFinset ∪ restrictTubing τ t₂.vertexFinset) := by
  have hV_ns : t.vertexFinset ∈ nonSingletonTubes τ :=
    mem_nonSingletonTubes_iff.mpr
      ⟨hτ.vertexFinset_mem, by rw [card_vertexFinset_of_isDistinctLabels ht]; exact hnc⟩
  obtain ⟨hupτ, hlowτ, _, _, hrt_up, hrt_low_not⟩ := upperPart_and_lowerPart_spec ht hτ hV_ns
  rw [tubeRoot_vertexFinset ht] at hrt_up hrt_low_not
  have hup_tube := hτ.isTube hupτ
  have hlow_tube := hτ.isTube hlowτ
  have hdisj_parts := t.disjoint_upperPart_lowerPart τ t.vertexFinset
  have hun_parts := t.upperPart_union_lowerPart τ t.vertexFinset
  obtain ⟨hl, hp₁, hp₂, hgraft⟩ := graftAtSlot_of_extractSubtree hex
  have hdist_pair : t₁.IsDistinctLabels ∧ t₂.IsDistinctLabels ∧
      List.Disjoint t₁.preOrderLabels t₂.preOrderLabels := by
    rw [← isDistinctLabels_graftAtSlot_iff (t₂ := t₂) (pos := pos) (t₁ := t₁), hgraft]
    exact ht
  obtain ⟨ht₁, ht₂, hdisj_list⟩ := hdist_pair
  have hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hdisj_list (mem_vertexFinset_iff.mp hx₁) (mem_vertexFinset_iff.mp hx₂)
  have ht_edges : t.edgeFinset =
      insert (t₁.label, t₂.parentAtSlot pos) (t₁.edgeFinset ∪ t₂.edgeFinset) := by
    rw [← hgraft, edgeFinset_graftAtSlot]
  have ht_label : t₂.label = t.label := by
    rw [← hgraft, label_graftAtSlot]
  have hsub₁_low : t₁.vertexFinset ⊆ t.lowerPart τ t.vertexFinset := by
    intro x hx₁
    by_contra hx_not_low
    have hx_up : x ∈ t.upperPart τ t.vertexFinset := by
      have hxV : x ∈ t.vertexFinset := by
        rw [← hgraft, vertexFinset_graftAtSlot]
        exact Finset.mem_union_left _ hx₁
      rcases Finset.mem_union.mp (hun_parts.symm ▸ hxV) with h | h
      · exact h
      · exact absurd h hx_not_low
    have hreach := reflTransGen_tubeRoot ht₁ (isTube_vertexFinset ht₁) hx₁
    rw [tubeRoot_vertexFinset ht₁] at hreach
    have hstay : ∀ {a b : α},
        Relation.ReflTransGen (fun p q ↦ (p, q) ∈ t₁.inducedEdgeFinset t₁.vertexFinset) a b →
        a ∈ t.upperPart τ t.vertexFinset → b ∈ t.upperPart τ t.vertexFinset := by
      intro a b hpath ha_up
      induction hpath with
      | refl => exact ha_up
      | @tail p q _ hpq ihp =>
        have hpq₁ : (p, q) ∈ t₁.edgeFinset := (mem_inducedEdgeFinset_iff.mp hpq).1
        have hp_in_1 : p ∈ t₁.vertexFinset := fst_mem_vertexFinset_of_mem_edgeFinset hpq₁
        have hp_ne_root : p ≠ t.tubeRoot (t.upperPart τ t.vertexFinset) := by
          rw [tubeRoot_eq_label_of_label_mem ht hup_tube hrt_up, ← ht_label]
          intro hEq
          exact Finset.disjoint_left.mp hdisj hp_in_1 (hEq ▸ t₂.label_mem_vertexFinset)
        have hpq_t : (p, q) ∈ t.edgeFinset := by
          rw [ht_edges]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hpq₁)
        exact parent_mem_of_isTube_of_ne_tubeRoot ht hup_tube ihp hp_ne_root hpq_t
    have hlab_up : t₁.label ∈ t.upperPart τ t.vertexFinset := hstay hreach hx_up
    rw [hl] at hlab_up
    exact Finset.disjoint_left.mp hdisj_parts hlab_up (tubeRoot_mem ht hlow_tube)
  have hsub₂_up : t₂.vertexFinset ⊆ t.upperPart τ t.vertexFinset := by
    intro x hx₂
    by_contra hx_not_up
    have hx_low : x ∈ t.lowerPart τ t.vertexFinset := by
      have hxV : x ∈ t.vertexFinset := by
        rw [← hgraft, vertexFinset_graftAtSlot]
        exact Finset.mem_union_right _ hx₂
      rcases Finset.mem_union.mp (hun_parts.symm ▸ hxV) with h | h
      · exact absurd h hx_not_up
      · exact h
    have hreach := reflTransGen_tubeRoot ht₂ (isTube_vertexFinset ht₂) hx₂
    rw [tubeRoot_vertexFinset ht₂] at hreach
    have hstay : ∀ {a b : α},
        Relation.ReflTransGen (fun p q ↦ (p, q) ∈ t₂.inducedEdgeFinset t₂.vertexFinset) a b →
        a ∈ t.lowerPart τ t.vertexFinset → b ∈ t.lowerPart τ t.vertexFinset := by
      intro a b hpath ha_low
      induction hpath with
      | refl => exact ha_low
      | @tail p q _ hpq ihp =>
        have hpq₂ : (p, q) ∈ t₂.edgeFinset := (mem_inducedEdgeFinset_iff.mp hpq).1
        have hp_in_2 : p ∈ t₂.vertexFinset := fst_mem_vertexFinset_of_mem_edgeFinset hpq₂
        have hp_ne_root : p ≠ t.tubeRoot (t.lowerPart τ t.vertexFinset) := by
          rw [← hl]
          intro hEq
          exact Finset.disjoint_right.mp hdisj hp_in_2 (hEq ▸ t₁.label_mem_vertexFinset)
        have hpq_t : (p, q) ∈ t.edgeFinset := by
          rw [ht_edges]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hpq₂)
        exact parent_mem_of_isTube_of_ne_tubeRoot ht hlow_tube ihp hp_ne_root hpq_t
    have hlab_low : t₂.label ∈ t.lowerPart τ t.vertexFinset := hstay hreach hx_low
    rw [ht_label] at hlab_low
    exact hrt_low_not hlab_low
  have heq_low : t₁.vertexFinset = t.lowerPart τ t.vertexFinset := by
    refine Finset.Subset.antisymm hsub₁_low fun x hx_low ↦ ?_
    have hxV : x ∈ t.vertexFinset := hlow_tube.subset_vertexFinset hx_low
    rw [← hgraft, vertexFinset_graftAtSlot, Finset.mem_union] at hxV
    rcases hxV with h₁ | h₂
    · exact h₁
    · exact absurd (hsub₂_up h₂) (Finset.disjoint_right.mp hdisj_parts hx_low)
  have heq_up : t₂.vertexFinset = t.upperPart τ t.vertexFinset := by
    refine Finset.Subset.antisymm hsub₂_up fun x hx_up ↦ ?_
    have hxV : x ∈ t.vertexFinset := hup_tube.subset_vertexFinset hx_up
    rw [← hgraft, vertexFinset_graftAtSlot, Finset.mem_union] at hxV
    rcases hxV with h₁ | h₂
    · exact absurd (hsub₁_low h₁) (Finset.disjoint_left.mp hdisj_parts hx_up)
    · exact h₂
  have hbin₁ : t₁.IsBinaryTubing (restrictTubing τ t₁.vertexFinset) := by
    rw [isBinaryTubing_def]
    refine ⟨hτ.isLaminar.subset fun C hC ↦ (mem_restrictTubing_iff.mp hC).1, ?_, ?_, ?_⟩
    · intro U hU
      obtain ⟨hUτ, hUsub⟩ := mem_restrictTubing_iff.mp hU
      have hUt := hτ.isTube hUτ
      rw [isTube_def]
      refine ⟨hUt.nonempty, hUsub, ?_⟩
      rw [← inducedEdgeFinset_graftAtSlot_left hdisj pos hUsub, hgraft]
      exact hUt.card_inducedEdgeFinset
    · rw [mem_restrictTubing_iff, heq_low]
      exact ⟨hlowτ, Finset.Subset.refl _⟩
    · intro A hA hA2
      obtain ⟨hAτ, hAsub⟩ := mem_restrictTubing_iff.mp hA
      obtain ⟨B₁, hB₁, B₂, hB₂, hBdisj, hBun⟩ := hτ.exists_bipartition hAτ hA2
      exact ⟨B₁, mem_restrictTubing_iff.mpr ⟨hB₁, (hBun ▸ Finset.subset_union_left).trans hAsub⟩,
        B₂, mem_restrictTubing_iff.mpr ⟨hB₂, (hBun ▸ Finset.subset_union_right).trans hAsub⟩,
        hBdisj, hBun⟩
  have hbin₂ : t₂.IsBinaryTubing (restrictTubing τ t₂.vertexFinset) := by
    rw [isBinaryTubing_def]
    refine ⟨hτ.isLaminar.subset fun C hC ↦ (mem_restrictTubing_iff.mp hC).1, ?_, ?_, ?_⟩
    · intro U hU
      obtain ⟨hUτ, hUsub⟩ := mem_restrictTubing_iff.mp hU
      have hUt := hτ.isTube hUτ
      rw [isTube_def]
      refine ⟨hUt.nonempty, hUsub, ?_⟩
      rw [← inducedEdgeFinset_graftAtSlot_right hdisj pos hUsub, hgraft]
      exact hUt.card_inducedEdgeFinset
    · rw [mem_restrictTubing_iff, heq_up]
      exact ⟨hupτ, Finset.Subset.refl _⟩
    · intro A hA hA2
      obtain ⟨hAτ, hAsub⟩ := mem_restrictTubing_iff.mp hA
      obtain ⟨B₁, hB₁, B₂, hB₂, hBdisj, hBun⟩ := hτ.exists_bipartition hAτ hA2
      exact ⟨B₁, mem_restrictTubing_iff.mpr ⟨hB₁, (hBun ▸ Finset.subset_union_left).trans hAsub⟩,
        B₂, mem_restrictTubing_iff.mpr ⟨hB₂, (hBun ▸ Finset.subset_union_right).trans hAsub⟩,
        hBdisj, hBun⟩
  have hτ_eq : τ = insert t.vertexFinset
      (restrictTubing τ t₁.vertexFinset ∪ restrictTubing τ t₂.vertexFinset) := by
    ext C
    simp only [Finset.mem_insert, Finset.mem_union, mem_restrictTubing_iff]
    constructor
    · intro hCτ
      by_cases hCV : C = t.vertexFinset
      · exact Or.inl hCV
      · have hCss : C ⊂ t.vertexFinset :=
          Finset.ssubset_iff_subset_ne.mpr ⟨(hτ.isTube hCτ).subset_vertexFinset, hCV⟩
        rcases ssubset_subset_bipartition hτ.isLaminar hupτ hlowτ hup_tube.nonempty
          hdisj_parts hun_parts hCτ (hτ.isTube hCτ).nonempty hCss with hC_up | hC_low
        · exact Or.inr (Or.inr ⟨hCτ, heq_up ▸ hC_up⟩)
        · exact Or.inr (Or.inl ⟨hCτ, heq_low ▸ hC_low⟩)
    · rintro (rfl | ⟨hCτ, _⟩ | ⟨hCτ, _⟩)
      · exact hτ.vertexFinset_mem
      · exact hCτ
      · exact hCτ
  exact ⟨ht₁, ht₂, hdisj, hp₁, hp₂, hgraft, heq_low, heq_up, hbin₁, hbin₂, hτ_eq⟩

/-- Any grafting presentation `(t₁, τ₁, t₂, τ₂, pos)` producing `(t, τ)` is recovered by
`t.extractSubtree (t.tubeRoot (t.lowerPart τ t.vertexFinset))` and `restrictTubing`. -/
theorem extractSubtree_eq_of_graftAtSlot_graftTubing {t t₁ t₂ : OrderedTree α}
    {τ τ₁ τ₂ : Finset (Finset α)} {pos : ℕ}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂)
    (hp₁ : 1 ≤ pos) (hp₂ : pos ≤ t₂.slotCount)
    (hg : t₂.graftAtSlot pos t₁ = t) (hgt : graftTubing t₂ t₁ τ₂ τ₁ = τ) :
    t.extractSubtree (t.tubeRoot (t.lowerPart τ t.vertexFinset)) = some (t₂, t₁, pos) ∧
      τ₁ = restrictTubing τ t₁.vertexFinset ∧
      τ₂ = restrictTubing τ t₂.vertexFinset := by
  obtain ⟨ht, _, _, hlow_eq⟩ := isBinaryTubing_graftAtSlot ht₁ ht₂ hdisj hτ₁ hτ₂ hp₁ hp₂
  rw [hg] at ht
  rw [hg, hgt] at hlow_eq
  have ht₁_lab : t.tubeRoot t₁.vertexFinset = t₁.label := by
    rw [← hg]
    exact (tubeRoot_graftAtSlot_left ht₁ ht₂ hdisj pos (isTube_vertexFinset ht₁)).trans
      (tubeRoot_vertexFinset ht₁)
  have hnot : t₁.label ∉ t₂.preOrderLabels := fun hmem ↦
    Finset.disjoint_left.mp hdisj t₁.label_mem_vertexFinset (mem_vertexFinset_iff.mpr hmem)
  have hex :
      t.extractSubtree (t.tubeRoot (t.lowerPart τ t.vertexFinset)) = some (t₂, t₁, pos) := by
    rw [hlow_eq, ht₁_lab, ← hg]
    exact extractSubtree_graftAtSlot hp₁ hp₂ hnot
  have hτ₁_eq : τ₁ = restrictTubing τ t₁.vertexFinset := by
    ext C
    rw [mem_restrictTubing_iff, ← hgt, mem_graftTubing_iff]
    constructor
    · intro hC
      exact ⟨Or.inr (Or.inl hC), (hτ₁.isTube hC).subset_vertexFinset⟩
    · rintro ⟨rfl | hC₁ | hC₂, hCsub⟩
      · obtain ⟨y, hy₂⟩ := t₂.vertexFinset_nonempty
        exact absurd (hCsub (Finset.mem_union_right _ hy₂)) (Finset.disjoint_right.mp hdisj hy₂)
      · exact hC₁
      · obtain ⟨y, hyC⟩ := (hτ₂.isTube hC₂).nonempty
        exact absurd (hCsub hyC)
          (Finset.disjoint_right.mp hdisj ((hτ₂.isTube hC₂).subset_vertexFinset hyC))
  have hτ₂_eq : τ₂ = restrictTubing τ t₂.vertexFinset := by
    ext C
    rw [mem_restrictTubing_iff, ← hgt, mem_graftTubing_iff]
    constructor
    · intro hC
      exact ⟨Or.inr (Or.inr hC), (hτ₂.isTube hC).subset_vertexFinset⟩
    · rintro ⟨rfl | hC₁ | hC₂, hCsub⟩
      · obtain ⟨y, hy₁⟩ := t₁.vertexFinset_nonempty
        exact absurd (hCsub (Finset.mem_union_left _ hy₁)) (Finset.disjoint_left.mp hdisj hy₁)
      · obtain ⟨y, hyC⟩ := (hτ₁.isTube hC₁).nonempty
        exact absurd (hCsub hyC)
          (Finset.disjoint_left.mp hdisj ((hτ₁.isTube hC₁).subset_vertexFinset hyC))
      · exact hC₂
  exact ⟨hex, hτ₁_eq, hτ₂_eq⟩

/-- **Uniqueness of grafting decomposition ( part
1)**: any two disjoint distinct-label binary-tubed quintuples `(t₁, τ₁, t₂, τ₂, pos)` and
`(t₁', τ₁', t₂', τ₂', pos')` grafting to the same pair `(t, τ)` are identically equal. -/
theorem graftAtSlot_binaryTubing_unique {t t₁ t₁' t₂ t₂' : OrderedTree α}
    {τ τ₁ τ₁' τ₂ τ₂' : Finset (Finset α)} {pos pos' : ℕ}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂)
    (hp₁ : 1 ≤ pos) (hp₂ : pos ≤ t₂.slotCount)
    (hg : t₂.graftAtSlot pos t₁ = t) (hgt : graftTubing t₂ t₁ τ₂ τ₁ = τ)
    (ht₁' : t₁'.IsDistinctLabels) (ht₂' : t₂'.IsDistinctLabels)
    (hdisj' : Disjoint t₁'.vertexFinset t₂'.vertexFinset)
    (hτ₁' : t₁'.IsBinaryTubing τ₁') (hτ₂' : t₂'.IsBinaryTubing τ₂')
    (hp₁' : 1 ≤ pos') (hp₂' : pos' ≤ t₂'.slotCount)
    (hg' : t₂'.graftAtSlot pos' t₁' = t) (hgt' : graftTubing t₂' t₁' τ₂' τ₁' = τ) :
    t₁ = t₁' ∧ τ₁ = τ₁' ∧ t₂ = t₂' ∧ τ₂ = τ₂' ∧ pos = pos' := by
  obtain ⟨hex, hτ₁_eq, hτ₂_eq⟩ :=
    extractSubtree_eq_of_graftAtSlot_graftTubing ht₁ ht₂ hdisj hτ₁ hτ₂ hp₁ hp₂ hg hgt
  obtain ⟨hex', hτ₁'_eq, hτ₂'_eq⟩ :=
    extractSubtree_eq_of_graftAtSlot_graftTubing ht₁' ht₂' hdisj' hτ₁' hτ₂' hp₁' hp₂' hg' hgt'
  rw [hex] at hex'
  rcases Option.some.inj hex' with hEq
  rcases Prod.mk.inj hEq with ⟨ht₂_eq, hrest⟩
  rcases Prod.mk.inj hrest with ⟨ht₁_eq, hpos_eq⟩
  refine ⟨ht₁_eq, ?_, ht₂_eq, ?_, hpos_eq⟩
  · rw [hτ₁_eq, hτ₁'_eq, ht₁_eq]
  · rw [hτ₂_eq, hτ₂'_eq, ht₂_eq]

/-- Root fiber of `graftTubing t₂ t₁ τ₂ τ₁` at any vertex `v ∈ t₁.vertexFinset` coincides with
`t₁.rootFiber τ₁ v`. -/
theorem rootFiber_graftTubing_of_mem_left {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {v : α} (hv : v ∈ t₁.vertexFinset) :
    (t₂.graftAtSlot pos t₁).rootFiber (graftTubing t₂ t₁ τ₂ τ₁) v = t₁.rootFiber τ₁ v := by
  have ht := isDistinctLabels_graftAtSlot_of_disjoint ht₁ ht₂ hdisj pos
  ext C
  simp only [mem_rootFiber_iff, mem_graftTubing_iff]
  constructor
  · rintro ⟨rfl | hC₁ | hC₂, hrt⟩
    · rw [← vertexFinset_graftAtSlot t₂ pos t₁, tubeRoot_vertexFinset ht, label_graftAtSlot] at hrt
      exact absurd hv (hrt ▸ Finset.disjoint_right.mp hdisj t₂.label_mem_vertexFinset)
    · rw [tubeRoot_graftAtSlot_left ht₁ ht₂ hdisj pos (hτ₁.isTube hC₁)] at hrt
      exact ⟨hC₁, hrt⟩
    · have hC₂t := hτ₂.isTube hC₂
      rw [tubeRoot_graftAtSlot_right ht₁ ht₂ hdisj pos hC₂t] at hrt
      have hrt_mem : v ∈ t₂.vertexFinset := hrt ▸ hC₂t.subset_vertexFinset (tubeRoot_mem ht₂ hC₂t)
      exact absurd hv (Finset.disjoint_right.mp hdisj hrt_mem)
  · rintro ⟨hC₁, hrt⟩
    exact ⟨Or.inr (Or.inl hC₁),
      (tubeRoot_graftAtSlot_left ht₁ ht₂ hdisj pos (hτ₁.isTube hC₁)).trans hrt⟩

/-- Root multiplicity of `graftTubing t₂ t₁ τ₂ τ₁` at any vertex `v ∈ t₁.vertexFinset` equals
`t₁.rootMultiplicity τ₁ v`. -/
theorem rootMultiplicity_graftTubing_of_mem_left {t₂ t₁ : OrderedTree α}
    {τ₂ τ₁ : Finset (Finset α)} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {v : α} (hv : v ∈ t₁.vertexFinset) :
    (t₂.graftAtSlot pos t₁).rootMultiplicity (graftTubing t₂ t₁ τ₂ τ₁) v =
      t₁.rootMultiplicity τ₁ v := by
  rw [rootMultiplicity_def, rootMultiplicity_def,
    rootFiber_graftTubing_of_mem_left ht₁ ht₂ hdisj hτ₁ hτ₂ pos hv]

/-- Root fiber of `graftTubing t₂ t₁ τ₂ τ₁` at any non-root vertex `v ∈ t₂.vertexFinset`
coincides with `t₂.rootFiber τ₂ v`. -/
theorem rootFiber_graftTubing_of_mem_right_ne_label {t₂ t₁ : OrderedTree α}
    {τ₂ τ₁ : Finset (Finset α)} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {v : α} (hv : v ∈ t₂.vertexFinset) (hne : v ≠ t₂.label) :
    (t₂.graftAtSlot pos t₁).rootFiber (graftTubing t₂ t₁ τ₂ τ₁) v = t₂.rootFiber τ₂ v := by
  have ht := isDistinctLabels_graftAtSlot_of_disjoint ht₁ ht₂ hdisj pos
  ext C
  simp only [mem_rootFiber_iff, mem_graftTubing_iff]
  constructor
  · rintro ⟨rfl | hC₁ | hC₂, hrt⟩
    · rw [← vertexFinset_graftAtSlot t₂ pos t₁, tubeRoot_vertexFinset ht, label_graftAtSlot] at hrt
      exact absurd hrt.symm hne
    · have hC₁t := hτ₁.isTube hC₁
      rw [tubeRoot_graftAtSlot_left ht₁ ht₂ hdisj pos hC₁t] at hrt
      have hrt_mem : v ∈ t₁.vertexFinset := hrt ▸ hC₁t.subset_vertexFinset (tubeRoot_mem ht₁ hC₁t)
      exact absurd hv (Finset.disjoint_left.mp hdisj hrt_mem)
    · rw [tubeRoot_graftAtSlot_right ht₁ ht₂ hdisj pos (hτ₂.isTube hC₂)] at hrt
      exact ⟨hC₂, hrt⟩
  · rintro ⟨hC₂, hrt⟩
    exact ⟨Or.inr (Or.inr hC₂),
      (tubeRoot_graftAtSlot_right ht₁ ht₂ hdisj pos (hτ₂.isTube hC₂)).trans hrt⟩

/-- Root multiplicity of `graftTubing t₂ t₁ τ₂ τ₁` at any non-root vertex `v ∈ t₂.vertexFinset`
equals `t₂.rootMultiplicity τ₂ v`. -/
theorem rootMultiplicity_graftTubing_of_mem_right_ne_label {t₂ t₁ : OrderedTree α}
    {τ₂ τ₁ : Finset (Finset α)} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {v : α} (hv : v ∈ t₂.vertexFinset) (hne : v ≠ t₂.label) :
    (t₂.graftAtSlot pos t₁).rootMultiplicity (graftTubing t₂ t₁ τ₂ τ₁) v =
      t₂.rootMultiplicity τ₂ v := by
  rw [rootMultiplicity_def, rootMultiplicity_def,
    rootFiber_graftTubing_of_mem_right_ne_label ht₁ ht₂ hdisj hτ₁ hτ₂ pos hv hne]

/-- Root fiber of `graftTubing t₂ t₁ τ₂ τ₁` at `t₂.label` equals
`insert (t₁.vertexFinset ∪ t₂.vertexFinset) (t₂.rootFiber τ₂ t₂.label)`. -/
theorem rootFiber_graftTubing_label {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ) :
    (t₂.graftAtSlot pos t₁).rootFiber (graftTubing t₂ t₁ τ₂ τ₁) t₂.label =
      insert (t₁.vertexFinset ∪ t₂.vertexFinset) (t₂.rootFiber τ₂ t₂.label) := by
  have ht := isDistinctLabels_graftAtSlot_of_disjoint ht₁ ht₂ hdisj pos
  ext C
  simp only [mem_rootFiber_iff, Finset.mem_insert, mem_graftTubing_iff]
  constructor
  · rintro ⟨rfl | hC₁ | hC₂, hrt⟩
    · exact Or.inl rfl
    · have hC₁t := hτ₁.isTube hC₁
      rw [tubeRoot_graftAtSlot_left ht₁ ht₂ hdisj pos hC₁t] at hrt
      have hrt_mem : t₂.label ∈ t₁.vertexFinset :=
        hrt ▸ hC₁t.subset_vertexFinset (tubeRoot_mem ht₁ hC₁t)
      exact absurd hrt_mem (Finset.disjoint_right.mp hdisj t₂.label_mem_vertexFinset)
    · rw [tubeRoot_graftAtSlot_right ht₁ ht₂ hdisj pos (hτ₂.isTube hC₂)] at hrt
      exact Or.inr ⟨hC₂, hrt⟩
  · rintro (rfl | ⟨hC₂, hrt⟩)
    · refine ⟨Or.inl rfl, ?_⟩
      rw [← vertexFinset_graftAtSlot t₂ pos t₁, tubeRoot_vertexFinset ht, label_graftAtSlot]
    · exact ⟨Or.inr (Or.inr hC₂),
        (tubeRoot_graftAtSlot_right ht₁ ht₂ hdisj pos (hτ₂.isTube hC₂)).trans hrt⟩

/-- Root multiplicity of `graftTubing t₂ t₁ τ₂ τ₁` at `t₂.label` increases by `1`:
`(t₂.graftAtSlot pos t₁).rootMultiplicity (graftTubing t₂ t₁ τ₂ τ₁) t₂.label` equals
`t₂.rootMultiplicity τ₂ t₂.label + 1`. -/
theorem rootMultiplicity_graftTubing_label {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ) :
    (t₂.graftAtSlot pos t₁).rootMultiplicity (graftTubing t₂ t₁ τ₂ τ₁) t₂.label =
      t₂.rootMultiplicity τ₂ t₂.label + 1 := by
  have hnot : t₁.vertexFinset ∪ t₂.vertexFinset ∉ t₂.rootFiber τ₂ t₂.label := by
    intro hmem
    have hsub := (hτ₂.isTube (mem_rootFiber_iff.mp hmem).1).subset_vertexFinset
    obtain ⟨x, hx₁⟩ := t₁.vertexFinset_nonempty
    exact Finset.disjoint_left.mp hdisj hx₁ (hsub (Finset.mem_union_left _ hx₁))
  rw [rootMultiplicity_def, rootMultiplicity_def,
    rootFiber_graftTubing_label ht₁ ht₂ hdisj hτ₁ hτ₂ pos, Finset.card_insert_of_notMem hnot]

private theorem upper_and_lowerPart_graftTubing_of_mem_left {t₂ t₁ : OrderedTree α}
    {τ₂ τ₁ : Finset (Finset α)} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {A : Finset α} (hA : A ∈ nonSingletonTubes τ₁) :
    (t₂.graftAtSlot pos t₁).upperPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₁.upperPart τ₁ A ∧
      (t₂.graftAtSlot pos t₁).lowerPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₁.lowerPart τ₁ A := by
  have hbin := (isBinaryTubing_graftAtSlot_aux ht₁ ht₂ hdisj hτ₁ hτ₂ pos).2.1
  obtain ⟨hupτ, hlowτ, _, _, hrt_in, _⟩ := upperPart_and_lowerPart_spec ht₁ hτ₁ hA
  have hrt : (t₂.graftAtSlot pos t₁).tubeRoot A ∈ t₁.upperPart τ₁ A := by
    rw [tubeRoot_graftAtSlot_left ht₁ ht₂ hdisj pos
      (hτ₁.isTube (mem_nonSingletonTubes_iff.mp hA).1)]
    exact hrt_in
  exact upperPart_and_lowerPart_eq_of_bipartition hbin
    (mem_graftTubing_iff.mpr (Or.inr (Or.inl hupτ)))
    (mem_graftTubing_iff.mpr (Or.inr (Or.inl hlowτ)))
    (t₁.disjoint_upperPart_lowerPart τ₁ A)
    (t₁.upperPart_union_lowerPart τ₁ A)
    hrt

private theorem upper_and_lowerPart_graftTubing_of_mem_right {t₂ t₁ : OrderedTree α}
    {τ₂ τ₁ : Finset (Finset α)} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {A : Finset α} (hA : A ∈ nonSingletonTubes τ₂) :
    (t₂.graftAtSlot pos t₁).upperPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₂.upperPart τ₂ A ∧
      (t₂.graftAtSlot pos t₁).lowerPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₂.lowerPart τ₂ A := by
  have hbin := (isBinaryTubing_graftAtSlot_aux ht₁ ht₂ hdisj hτ₁ hτ₂ pos).2.1
  obtain ⟨hupτ, hlowτ, _, _, hrt_in, _⟩ := upperPart_and_lowerPart_spec ht₂ hτ₂ hA
  have hrt : (t₂.graftAtSlot pos t₁).tubeRoot A ∈ t₂.upperPart τ₂ A := by
    rw [tubeRoot_graftAtSlot_right ht₁ ht₂ hdisj pos
      (hτ₂.isTube (mem_nonSingletonTubes_iff.mp hA).1)]
    exact hrt_in
  exact upperPart_and_lowerPart_eq_of_bipartition hbin
    (mem_graftTubing_iff.mpr (Or.inr (Or.inr hupτ)))
    (mem_graftTubing_iff.mpr (Or.inr (Or.inr hlowτ)))
    (t₂.disjoint_upperPart_lowerPart τ₂ A)
    (t₂.upperPart_union_lowerPart τ₂ A)
    hrt

/-- For any non-singleton tube `A` of `τ₁`, `upperPart` in `graftTubing t₂ t₁ τ₂ τ₁` coincides
with `t₁.upperPart τ₁ A`. -/
theorem upperPart_graftTubing_of_mem_left {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {A : Finset α} (hA : A ∈ nonSingletonTubes τ₁) :
    (t₂.graftAtSlot pos t₁).upperPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₁.upperPart τ₁ A :=
  (upper_and_lowerPart_graftTubing_of_mem_left ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA).1

/-- For any non-singleton tube `A` of `τ₁`, `lowerPart` in `graftTubing t₂ t₁ τ₂ τ₁` coincides
with `t₁.lowerPart τ₁ A`. -/
theorem lowerPart_graftTubing_of_mem_left {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {A : Finset α} (hA : A ∈ nonSingletonTubes τ₁) :
    (t₂.graftAtSlot pos t₁).lowerPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₁.lowerPart τ₁ A :=
  (upper_and_lowerPart_graftTubing_of_mem_left ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA).2

/-- For any non-singleton tube `A` of `τ₂`, `upperPart` in `graftTubing t₂ t₁ τ₂ τ₁` coincides
with `t₂.upperPart τ₂ A`. -/
theorem upperPart_graftTubing_of_mem_right {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {A : Finset α} (hA : A ∈ nonSingletonTubes τ₂) :
    (t₂.graftAtSlot pos t₁).upperPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₂.upperPart τ₂ A :=
  (upper_and_lowerPart_graftTubing_of_mem_right ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA).1

/-- For any non-singleton tube `A` of `τ₂`, `lowerPart` in `graftTubing t₂ t₁ τ₂ τ₁` coincides
with `t₂.lowerPart τ₂ A`. -/
theorem lowerPart_graftTubing_of_mem_right {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ)
    {A : Finset α} (hA : A ∈ nonSingletonTubes τ₂) :
    (t₂.graftAtSlot pos t₁).lowerPart (graftTubing t₂ t₁ τ₂ τ₁) A = t₂.lowerPart τ₂ A :=
  (upper_and_lowerPart_graftTubing_of_mem_right ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA).2

/-- Upper tubes of `graftTubing t₂ t₁ τ₂ τ₁` equal
`insert t₂.vertexFinset (t₁.upperTubes τ₁ ∪ t₂.upperTubes τ₂)`. -/
theorem upperTubes_graftTubing {t₂ t₁ : OrderedTree α} {τ₂ τ₁ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂) (pos : ℕ) :
    (t₂.graftAtSlot pos t₁).upperTubes (graftTubing t₂ t₁ τ₂ τ₁) =
      insert t₂.vertexFinset (t₁.upperTubes τ₁ ∪ t₂.upperTubes τ₂) := by
  have hg := isBinaryTubing_graftAtSlot_aux ht₁ ht₂ hdisj hτ₁ hτ₂ pos
  have hup_top :
      (t₂.graftAtSlot pos t₁).upperPart (graftTubing t₂ t₁ τ₂ τ₁)
        (t₁.vertexFinset ∪ t₂.vertexFinset) = t₂.vertexFinset := by
    simpa only [vertexFinset_graftAtSlot] using hg.2.2.1
  have htop_card : 2 ≤ (t₁.vertexFinset ∪ t₂.vertexFinset).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    have h1 := t₁.vertexFinset_nonempty.card_pos
    have h2 := t₂.vertexFinset_nonempty.card_pos
    omega
  ext B
  simp only [upperTubes_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    mem_nonSingletonTubes_iff, mem_graftTubing_iff]
  constructor
  · rintro ⟨A, ⟨rfl | hA₁ | hA₂, hAc⟩, rfl⟩
    · exact Or.inl hup_top
    · exact Or.inr (Or.inl ⟨A, ⟨hA₁, hAc⟩,
        (upperPart_graftTubing_of_mem_left ht₁ ht₂ hdisj hτ₁ hτ₂ pos
          (mem_nonSingletonTubes_iff.mpr ⟨hA₁, hAc⟩)).symm⟩)
    · exact Or.inr (Or.inr ⟨A, ⟨hA₂, hAc⟩,
        (upperPart_graftTubing_of_mem_right ht₁ ht₂ hdisj hτ₁ hτ₂ pos
          (mem_nonSingletonTubes_iff.mpr ⟨hA₂, hAc⟩)).symm⟩)
  · rintro (rfl | ⟨A, ⟨hA₁, hAc⟩, rfl⟩ | ⟨A, ⟨hA₂, hAc⟩, rfl⟩)
    · exact ⟨t₁.vertexFinset ∪ t₂.vertexFinset, ⟨Or.inl rfl, htop_card⟩, hup_top⟩
    · exact ⟨A, ⟨Or.inr (Or.inl hA₁), hAc⟩,
        upperPart_graftTubing_of_mem_left ht₁ ht₂ hdisj hτ₁ hτ₂ pos
          (mem_nonSingletonTubes_iff.mpr ⟨hA₁, hAc⟩)⟩
    · exact ⟨A, ⟨Or.inr (Or.inr hA₂), hAc⟩,
        upperPart_graftTubing_of_mem_right ht₁ ht₂ hdisj hτ₁ hτ₂ pos
          (mem_nonSingletonTubes_iff.mpr ⟨hA₂, hAc⟩)⟩

end GraftingBinaryTubing

end OrderedTree
