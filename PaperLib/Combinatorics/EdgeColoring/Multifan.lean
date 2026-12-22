module

public import PaperLib.Combinatorics.EdgeColoring.Criticality

/-!
# Kempe Chains, Multifans, and Vizing's Adjacency Lemma

Kempe two-color subgraphs, Kempe linkage, component color swaps, single-edge uncolored shifts,
simple-graph multifans, the Stiebitz--Scheide--Toft--Favrholdt multifan theorem, and Vizing's
adjacency lemma on Mathlib's `SimpleGraph` and `SimpleGraph.EdgeLabeling` types.

## Main declarations

- `SimpleGraph.EdgeLabeling.kempeGraph`, `SimpleGraph.EdgeLabeling.AreKempeLinked`,
  `SimpleGraph.EdgeLabeling.kempeSwap`, `SimpleGraph.IsProperEdgeColoring.kempeSwap`:
  `(α, β)`-Kempe subgraphs, Kempe linkage, and Kempe component color swaps, together with degree
  bounds, endpoint-exclusion lemmas
  `SimpleGraph.IsProperEdgeColoring.not_areKempeLinked_both_of_mem_missingColorSet` and
  `SimpleGraph.IsProperEdgeColoring.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet`,
  and exact one-edge and two-edge Kempe component characterizations.
- `SimpleGraph.shiftUncoloredEdge`, `SimpleGraph.IsProperEdgeColoring.shiftUncoloredEdge`:
  single-edge uncolored shift from `G.deleteEdges {s(a, b)}` to `G.deleteEdges {s(b, c)}` with
  exact evaluation and `missingColorSet` equations.
- `SimpleGraph.EdgeLabeling.IsMultifan`, `SimpleGraph.EdgeLabeling.IsMultifan.isElementary`,
  `SimpleGraph.EdgeLabeling.IsMultifan.areKempeLinked`: simple-graph multifans and the
  Stiebitz--Scheide--Toft--Favrholdt multifan elementarity and Kempe-linkage theorem.
- `SimpleGraph.IsClassTwo.vizing_adjacency_ncard`, `SimpleGraph.IsClassTwo.vizing_adjacency_card`,
  `SimpleGraph.IsClassTwo.maxDegree_add_two_le_degree_add_degree`,
  `SimpleGraph.IsClassTwo.two_le_degree_of_isIndexCriticalEdge`: Vizing's adjacency lemma and
  degree-sum lower bounds for index-critical edges of Class 2 simple graphs, with concrete
  length-`2` multifan and tight adjacency witnesses on `K_3`.

## References

* Yan Cao, Guantao Chen, Songling Shan, *An improvement to the vertex-splitting conjecture*,
  arXiv:2103.05171 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Kempe subgraphs, `(α, β)`-linkage, and Kempe component swaps -/

namespace EdgeLabeling

section KempeDefs

variable {V K : Type*} {G : SimpleGraph V}

/-- The `(α, β)`-*Kempe subgraph* `φ.labelGraph α ⊔ φ.labelGraph β` spanned by edges of color
`α` or `β` under an edge labeling `φ : G.EdgeLabeling K`. -/
def kempeGraph (φ : G.EdgeLabeling K) (α β : K) : SimpleGraph V := φ.labelGraph α ⊔ φ.labelGraph β

lemma kempeGraph_def (φ : G.EdgeLabeling K) (α β : K) :
    φ.kempeGraph α β = φ.labelGraph α ⊔ φ.labelGraph β := rfl

@[simp, grind =] theorem kempeGraph_adj {φ : G.EdgeLabeling K} {α β : K} {x y : V} :
    (φ.kempeGraph α β).Adj x y ↔ ∃ h : G.Adj x y, φ.get x y h = α ∨ φ.get x y h = β := by
  simp only [kempeGraph_def, sup_adj, labelGraph_adj, get_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨ha, hc⟩ ↦ ⟨ha, Or.inl hc⟩) (fun ⟨ha, hc⟩ ↦ ⟨ha, Or.inr hc⟩),
    fun ⟨ha, hc⟩ ↦ hc.elim (fun hc ↦ Or.inl ⟨ha, hc⟩) (fun hc ↦ Or.inr ⟨ha, hc⟩)⟩

/-- Symmetry of `EdgeLabeling.kempeGraph` in the two colors `α` and `β`. -/
theorem kempeGraph_comm (φ : G.EdgeLabeling K) (α β : K) :
    φ.kempeGraph α β = φ.kempeGraph β α := sup_comm _ _

@[simp] theorem kempeGraph_self (φ : G.EdgeLabeling K) (α : K) :
    φ.kempeGraph α α = φ.labelGraph α := sup_idem _

/-- Every Kempe subgraph of `φ : G.EdgeLabeling K` is a spanning subgraph of `G`. -/
theorem kempeGraph_le (φ : G.EdgeLabeling K) (α β : K) : φ.kempeGraph α β ≤ G :=
  sup_le φ.labelGraph_le φ.labelGraph_le

/-- Decidability of adjacency in `EdgeLabeling.kempeGraph`. -/
instance instDecidableRelKempeGraphAdj [DecidableRel G.Adj] [DecidableEq K]
    (φ : G.EdgeLabeling K) (α β : K) : DecidableRel (φ.kempeGraph α β).Adj :=
  fun _ _ ↦ decidable_of_iff' _ kempeGraph_adj

/-- If both `α` and `β` are missing at `v` under `φ`, then `v` is isolated in `φ.kempeGraph α β`. -/
theorem not_kempeGraph_adj_of_mem_missingColorSet_both {φ : G.EdgeLabeling K} {α β : K} {v w : V}
    (hα : α ∈ φ.missingColorSet v) (hβ : β ∈ φ.missingColorSet v) :
    ¬ (φ.kempeGraph α β).Adj v w := by
  rw [kempeGraph_adj]; rintro ⟨h, rfl | rfl⟩
  · exact mem_missingColorSet_iff.mp hα (φ.mem_incidentColorSet_of_adj h)
  · exact mem_missingColorSet_iff.mp hβ (φ.mem_incidentColorSet_of_adj h)

/-- Two vertices `x, y : V` are *`(α, β)`-Kempe linked* under `φ` if they belong to the same
connected component of `φ.kempeGraph α β`. -/
def AreKempeLinked (φ : G.EdgeLabeling K) (α β : K) (x y : V) : Prop :=
  (φ.kempeGraph α β).Reachable x y

lemma areKempeLinked_def (φ : G.EdgeLabeling K) (α β : K) (x y : V) :
    φ.AreKempeLinked α β x y = (φ.kempeGraph α β).Reachable x y := rfl

@[simp, grind =] theorem areKempeLinked_iff {φ : G.EdgeLabeling K} {α β : K} {x y : V} :
    φ.AreKempeLinked α β x y ↔ (φ.kempeGraph α β).Reachable x y := Iff.rfl

/-- Reflexivity of `EdgeLabeling.AreKempeLinked`. -/
@[refl] theorem AreKempeLinked.refl (φ : G.EdgeLabeling K) (α β : K) (x : V) :
    φ.AreKempeLinked α β x x := Reachable.refl x

/-- Symmetry of `EdgeLabeling.AreKempeLinked` in the two vertices. -/
@[symm] theorem AreKempeLinked.symm {φ : G.EdgeLabeling K} {α β : K} {x y : V}
    (h : φ.AreKempeLinked α β x y) : φ.AreKempeLinked α β y x := Reachable.symm h

/-- Transitivity of `EdgeLabeling.AreKempeLinked`. -/
@[trans] theorem AreKempeLinked.trans {φ : G.EdgeLabeling K} {α β : K} {x y z : V}
    (hxy : φ.AreKempeLinked α β x y) (hyz : φ.AreKempeLinked α β y z) :
    φ.AreKempeLinked α β x z := Reachable.trans hxy hyz

/-- Symmetry of `EdgeLabeling.AreKempeLinked` in the color pair `(α, β)`. -/
theorem areKempeLinked_comm {φ : G.EdgeLabeling K} {α β : K} {x y : V} :
    φ.AreKempeLinked α β x y ↔ φ.AreKempeLinked β α x y := by
  rw [areKempeLinked_iff, areKempeLinked_iff, kempeGraph_comm]

/-- Vertex-symmetry equivalence for `EdgeLabeling.AreKempeLinked`. -/
theorem areKempeLinked_symm_iff {φ : G.EdgeLabeling K} {α β : K} {x y : V} :
    φ.AreKempeLinked α β x y ↔ φ.AreKempeLinked α β y x :=
  ⟨AreKempeLinked.symm, AreKempeLinked.symm⟩

/-- If both `α` and `β` are missing at `x` under `φ`, then `x` is `(α, β)`-linked only to itself. -/
theorem areKempeLinked_iff_eq_of_mem_missingColorSet_both {φ : G.EdgeLabeling K} {α β : K}
    {x y : V} (hα : α ∈ φ.missingColorSet x) (hβ : β ∈ φ.missingColorSet x) :
    φ.AreKempeLinked α β x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl φ α β x⟩
  obtain ⟨_ | ⟨hadj, _⟩⟩ := areKempeLinked_iff.mp h
  · rfl
  · exact False.elim (not_kempeGraph_adj_of_mem_missingColorSet_both hα hβ hadj)

/-- The *Kempe component swap* exchanging colors `α` and `β` on all edges of `G` having an
endpoint `(α, β)`-Kempe linked to `x` under `φ`, and leaving all other edges unchanged. -/
noncomputable def kempeSwap (φ : G.EdgeLabeling K) (α β : K) (x : V) : G.EdgeLabeling K :=
  fun e ↦ by
    classical
    exact if ∃ w ∈ e.val, φ.AreKempeLinked α β x w then Equiv.swap α β (φ e) else φ e

lemma kempeSwap_def (φ : G.EdgeLabeling K) (α β : K) (x : V) (e : G.edgeSet) :
    φ.kempeSwap α β x e = by
      classical
      exact if ∃ w ∈ e.val, φ.AreKempeLinked α β x w then Equiv.swap α β (φ e) else φ e := rfl

/-- On any edge incident to a vertex `u` that is `(α, β)`-linked to `x`, `φ.kempeSwap α β x`
applies `Equiv.swap α β` to its color. -/
theorem kempeSwap_get_of_areKempeLinked [DecidableEq K] {φ : G.EdgeLabeling K} {α β : K}
    {x u v : V} (hxu : φ.AreKempeLinked α β x u) (h : G.Adj u v) :
    (φ.kempeSwap α β x).get u v h = Equiv.swap α β (φ.get u v h) := by
  rw [get_eq, kempeSwap_def]
  have hex : ∃ w ∈ s(u, v), φ.AreKempeLinked α β x w := ⟨u, Sym2.mem_mk_left u v, hxu⟩
  simp only [hex, ↓reduceIte, get_eq]
  exact congrArg (fun inst ↦ @Equiv.swap K inst α β (φ.get u v h)) (Subsingleton.elim _ _)

/-- On any edge incident to a vertex `u` that is not `(α, β)`-linked to `x`, `φ.kempeSwap α β x`
preserves its color. -/
theorem kempeSwap_get_of_not_areKempeLinked {φ : G.EdgeLabeling K} {α β : K} {x u v : V}
    (hnot : ¬ φ.AreKempeLinked α β x u) (h : G.Adj u v) :
    (φ.kempeSwap α β x).get u v h = φ.get u v h := by
  classical
  rw [get_eq, kempeSwap_def, get_eq]; split_ifs with hex
  · obtain ⟨w, hw, hxw⟩ := hex
    rcases Sym2.mem_iff.mp hw with hw_eq | hw_eq
    · exact False.elim (hnot (hw_eq ▸ hxw))
    · subst hw_eq
      have hneα : φ.get u w h ≠ α := fun hc ↦ hnot <| hxw.trans <| areKempeLinked_iff.mpr
        ((kempeGraph_adj.mpr ⟨h.symm, Or.inl (by rw [get_comm, hc])⟩).reachable)
      have hneβ : φ.get u w h ≠ β := fun hc ↦ hnot <| hxw.trans <| areKempeLinked_iff.mpr
        ((kempeGraph_adj.mpr ⟨h.symm, Or.inr (by rw [get_comm, hc])⟩).reachable)
      exact Equiv.swap_apply_of_ne_of_ne hneα hneβ
  · rfl

/-- Any edge whose `φ`-color is neither `α` nor `β` is unchanged by `φ.kempeSwap α β x`. -/
theorem kempeSwap_get_of_ne {φ : G.EdgeLabeling K} {α β : K} {x u v : V} {h : G.Adj u v}
    (hα : φ.get u v h ≠ α) (hβ : φ.get u v h ≠ β) :
    (φ.kempeSwap α β x).get u v h = φ.get u v h := by
  classical
  rw [get_eq, kempeSwap_def, get_eq]; split_ifs with hex
  · exact Equiv.swap_apply_of_ne_of_ne hα hβ
  · rfl

/-- Membership in `missingColorSet` at an `(α, β)`-linked vertex `v` transforms by
`Equiv.swap α β` under `φ.kempeSwap α β x`. -/
theorem mem_missingColorSet_kempeSwap_of_areKempeLinked [DecidableEq K] {φ : G.EdgeLabeling K}
    {α β c : K} {x v : V} (hxv : φ.AreKempeLinked α β x v) :
    c ∈ (φ.kempeSwap α β x).missingColorSet v ↔ Equiv.swap α β c ∈ φ.missingColorSet v := by
  simp only [mem_missingColorSet_iff, mem_incidentColorSet_iff, not_exists]
  refine ⟨fun h u hu hcol ↦ h u hu ?_, fun h u hu hcol ↦ h u hu ?_⟩
  · rw [kempeSwap_get_of_areKempeLinked hxv hu, hcol, Equiv.swap_apply_self]
  · rw [kempeSwap_get_of_areKempeLinked hxv hu] at hcol; rw [← hcol, Equiv.swap_apply_self]

/-- At an `(α, β)`-linked vertex `v`, `(φ.kempeSwap α β x).missingColorSet v` is the image of
`φ.missingColorSet v` under `Equiv.swap α β`. -/
theorem missingColorSet_kempeSwap_of_areKempeLinked [DecidableEq K] {φ : G.EdgeLabeling K}
    {α β : K} {x v : V} (hxv : φ.AreKempeLinked α β x v) :
    (φ.kempeSwap α β x).missingColorSet v = Equiv.swap α β '' φ.missingColorSet v := by
  ext c; rw [mem_missingColorSet_kempeSwap_of_areKempeLinked hxv, Set.mem_image]
  exact ⟨fun hc ↦ ⟨Equiv.swap α β c, hc, Equiv.swap_apply_self α β c⟩,
    fun ⟨d, hd, heq⟩ ↦ heq ▸ (Equiv.swap_apply_self α β d).symm ▸ hd⟩

/-- At a vertex `v` not `(α, β)`-linked to `x`, `missingColorSet v` is unchanged by
`φ.kempeSwap α β x`. -/
theorem missingColorSet_kempeSwap_of_not_areKempeLinked {φ : G.EdgeLabeling K} {α β : K}
    {x v : V} (hnot : ¬ φ.AreKempeLinked α β x v) :
    (φ.kempeSwap α β x).missingColorSet v = φ.missingColorSet v := by
  ext c; simp only [mem_missingColorSet_iff, mem_incidentColorSet_iff]
  exact not_congr <| exists_congr fun u ↦ exists_congr fun hu ↦ by
    rw [kempeSwap_get_of_not_areKempeLinked hnot hu]

/-- For any color `c ∉ {α, β}`, membership `c ∈ missingColorSet v` is unchanged by
`φ.kempeSwap α β x` at every vertex `v`. -/
theorem mem_missingColorSet_kempeSwap_of_ne {φ : G.EdgeLabeling K} {α β c : K} (x v : V)
    (hcα : c ≠ α) (hcβ : c ≠ β) :
    c ∈ (φ.kempeSwap α β x).missingColorSet v ↔ c ∈ φ.missingColorSet v := by
  classical
  by_cases hxv : φ.AreKempeLinked α β x v
  · rw [mem_missingColorSet_kempeSwap_of_areKempeLinked hxv, Equiv.swap_apply_of_ne_of_ne hcα hcβ]
  · rw [missingColorSet_kempeSwap_of_not_areKempeLinked hxv]

end KempeDefs

end EdgeLabeling

section ProperKempe

variable {V K : Type*} {G : SimpleGraph V}

/-- Under a proper edge coloring `φ`, any three neighbors of a vertex `z` in `φ.kempeGraph α β`
contain a duplicate (every vertex has at most `2` neighbors in `φ.kempeGraph α β`). -/
theorem IsProperEdgeColoring.kempeGraph_adj_three_eq {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) {α β : K} {z w₁ w₂ w₃ : V}
    (h₁ : (φ.kempeGraph α β).Adj z w₁) (h₂ : (φ.kempeGraph α β).Adj z w₂)
    (h₃ : (φ.kempeGraph α β).Adj z w₃) :
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  obtain ⟨ha₁, hc₁⟩ := EdgeLabeling.kempeGraph_adj.mp h₁
  obtain ⟨ha₂, hc₂⟩ := EdgeLabeling.kempeGraph_adj.mp h₂
  obtain ⟨ha₃, hc₃⟩ := EdgeLabeling.kempeGraph_adj.mp h₃
  have hp := isProperEdgeColoring_iff_forall_adj.mp hφ z
  rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂ <;> rcases hc₃ with hc₃ | hc₃
  · exact Or.inl (hp w₁ w₂ ha₁ ha₂ (hc₁.trans hc₂.symm))
  · exact Or.inl (hp w₁ w₂ ha₁ ha₂ (hc₁.trans hc₂.symm))
  · exact Or.inr (Or.inl (hp w₁ w₃ ha₁ ha₃ (hc₁.trans hc₃.symm)))
  · exact Or.inr (Or.inr (hp w₂ w₃ ha₂ ha₃ (hc₂.trans hc₃.symm)))
  · exact Or.inr (Or.inr (hp w₂ w₃ ha₂ ha₃ (hc₂.trans hc₃.symm)))
  · exact Or.inr (Or.inl (hp w₁ w₃ ha₁ ha₃ (hc₁.trans hc₃.symm)))
  · exact Or.inl (hp w₁ w₂ ha₁ ha₂ (hc₁.trans hc₂.symm))
  · exact Or.inl (hp w₁ w₂ ha₁ ha₂ (hc₁.trans hc₂.symm))

/-- Under a proper edge coloring `φ`, every locally finite vertex `z` of `φ.kempeGraph α β` has
degree at most `2`. -/
theorem IsProperEdgeColoring.kempeGraph_degree_le_two {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) (α β : K) (z : V)
    [Fintype ((φ.kempeGraph α β).neighborSet z)] :
    (φ.kempeGraph α β).degree z ≤ 2 := by
  rw [← card_neighborSet_eq_degree]; by_contra! hlt
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hlt
  rcases hφ.kempeGraph_adj_three_eq a.property b.property c.property with h | h | h
  exacts [hab (Subtype.ext h), hac (Subtype.ext h), hbc (Subtype.ext h)]

/-- Under a proper edge coloring `φ`, if `α ∈ φ.missingColorSet v`, then `v` has at most one
neighbor in `φ.kempeGraph α β`. -/
theorem IsProperEdgeColoring.kempeGraph_adj_eq_of_mem_missingColorSet_left {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) {α β : K} {v w₁ w₂ : V} (hα : α ∈ φ.missingColorSet v)
    (h₁ : (φ.kempeGraph α β).Adj v w₁) (h₂ : (φ.kempeGraph α β).Adj v w₂) : w₁ = w₂ := by
  obtain ⟨ha₁, hc₁⟩ := EdgeLabeling.kempeGraph_adj.mp h₁
  obtain ⟨ha₂, hc₂⟩ := EdgeLabeling.kempeGraph_adj.mp h₂
  have hnα₁ : φ.get v w₁ ha₁ ≠ α := fun hc ↦
    EdgeLabeling.mem_missingColorSet_iff.mp hα (hc ▸ φ.mem_incidentColorSet_of_adj ha₁)
  have hnα₂ : φ.get v w₂ ha₂ ≠ α := fun hc ↦
    EdgeLabeling.mem_missingColorSet_iff.mp hα (hc ▸ φ.mem_incidentColorSet_of_adj ha₂)
  exact isProperEdgeColoring_iff_forall_adj.mp hφ v w₁ w₂ ha₁ ha₂
    ((hc₁.resolve_left hnα₁).trans (hc₂.resolve_left hnα₂).symm)

/-- Under a proper edge coloring `φ`, if `β ∈ φ.missingColorSet v`, then `v` has at most one
neighbor in `φ.kempeGraph α β`. -/
theorem IsProperEdgeColoring.kempeGraph_adj_eq_of_mem_missingColorSet_right {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) {α β : K} {v w₁ w₂ : V} (hβ : β ∈ φ.missingColorSet v)
    (h₁ : (φ.kempeGraph α β).Adj v w₁) (h₂ : (φ.kempeGraph α β).Adj v w₂) : w₁ = w₂ := by
  rw [EdgeLabeling.kempeGraph_comm] at h₁ h₂
  exact hφ.kempeGraph_adj_eq_of_mem_missingColorSet_left hβ h₁ h₂

/-- Under a proper edge coloring `φ`, if `α ∈ φ.missingColorSet v ∨ β ∈ φ.missingColorSet v`,
then `v` has at most one neighbor in `φ.kempeGraph α β`. -/
theorem IsProperEdgeColoring.kempeGraph_adj_eq_of_mem_missingColorSet_or {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) {α β : K} {v w₁ w₂ : V}
    (hv : α ∈ φ.missingColorSet v ∨ β ∈ φ.missingColorSet v)
    (h₁ : (φ.kempeGraph α β).Adj v w₁) (h₂ : (φ.kempeGraph α β).Adj v w₂) : w₁ = w₂ :=
  hv.elim (fun hα ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_left hα h₁ h₂)
    (fun hβ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_right hβ h₁ h₂)

private lemma eq_of_isPath_of_deg_le_two_aux {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : V} (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : V} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | _, _, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq =>
    False.elim (hrq (Walk.support_cons h₂ q' ▸
      List.mem_cons_of_mem u ((ha v r h₂ hr) ▸ q'.start_mem_support)))
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ =>
    False.elim (hrp (Walk.support_cons h₁ p' ▸
      List.mem_cons_of_mem u ((hb v r h₁ hr) ▸ p'.start_mem_support)))
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := fun h ↦
      hrp (Walk.support_cons h₁ p' ▸ List.mem_cons_of_mem u (h ▸ p'.start_mem_support))
    have hv₂r : r ≠ v₂ := fun h ↦
      hrq (Walk.support_cons h₂ q' ▸ List.mem_cons_of_mem u (h ▸ q'.start_mem_support))
    have hv : v₁ = v₂ := (hdeg2 u r v₁ v₂ hr h₁ h₂).elim (fun h ↦ False.elim (hv₁r h))
      (fun h ↦ h.elim (fun h ↦ False.elim (hv₂r h)) id)
    subst hv
    exact eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1

/-- **Kempe endpoint exclusion.** Under a proper edge coloring `φ`, no `(α, β)`-Kempe component
can contain three pairwise distinct vertices `x, y, z` each missing at least one of `α, β`. -/
theorem IsProperEdgeColoring.not_areKempeLinked_both_of_mem_missingColorSet {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) {α β : K} {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : α ∈ φ.missingColorSet x ∨ β ∈ φ.missingColorSet x)
    (hy : α ∈ φ.missingColorSet y ∨ β ∈ φ.missingColorSet y)
    (hz : α ∈ φ.missingColorSet z ∨ β ∈ φ.missingColorSet z) :
    ¬ φ.AreKempeLinked α β x y ∨ ¬ φ.AreKempeLinked α β x z := by
  by_contra h; push Not at h
  obtain ⟨p, hp⟩ := (EdgeLabeling.areKempeLinked_iff.mp h.1).exists_isPath
  obtain ⟨q, hq⟩ := (EdgeLabeling.areKempeLinked_iff.mp h.2).exists_isPath
  cases p with
  | nil => exact hxy rfl
  | cons h₁ p' =>
    cases q with
    | nil => exact hxz rfl
    | cons h₂ q' =>
      have hv := hφ.kempeGraph_adj_eq_of_mem_missingColorSet_or hx h₁ h₂; subst hv
      exact hyz (eq_of_isPath_of_deg_le_two_aux
        (fun _ _ _ _ ↦ hφ.kempeGraph_adj_three_eq)
        (fun _ _ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_or hy)
        (fun _ _ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_or hz)
        p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1)

/-- If two distinct vertices `x` and `y` are `(α, β)`-linked under a proper edge coloring `φ`
and each of `x, y, z` (`z ≠ x`, `z ≠ y`) misses at least one of `α, β`, then `z` is
`(α, β)`-unlinked from both `x` and `y`. -/
theorem IsProperEdgeColoring.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet
    {φ : G.EdgeLabeling K} (hφ : G.IsProperEdgeColoring φ) {α β : K} {x y z : V}
    (hxy : x ≠ y) (hlink : φ.AreKempeLinked α β x y)
    (hx : α ∈ φ.missingColorSet x ∨ β ∈ φ.missingColorSet x)
    (hy : α ∈ φ.missingColorSet y ∨ β ∈ φ.missingColorSet y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : α ∈ φ.missingColorSet z ∨ β ∈ φ.missingColorSet z) :
    ¬ φ.AreKempeLinked α β z x ∧ ¬ φ.AreKempeLinked α β z y := by
  have hzx' : ¬ φ.AreKempeLinked α β z x := fun hzx_link ↦
    (hφ.not_areKempeLinked_both_of_mem_missingColorSet hxy hzx.symm hzy.symm hx hy hz).elim
      (fun hnot ↦ hnot hlink) (fun hnot ↦ hnot hzx_link.symm)
  exact ⟨hzx', fun hzy_link ↦ hzx' (hzy_link.trans hlink.symm)⟩

private lemma reachable_of_adj_closed {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S) {a w : V} (ha : a ∈ S) (hr : H.Reachable a w) :
    w ∈ S := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)

/-- **One-edge Kempe component characterization.** If `a` and `b` are joined by an edge of color
`β` under a proper edge coloring `φ` and both `a` and `b` miss `α`, then the `(α, β)`-Kempe
component of `a` consists solely of `{a, b}`. -/
theorem IsProperEdgeColoring.areKempeLinked_iff_eq_or_eq {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) {α β : K} {a b : V} (hab : G.Adj a b)
    (hαa : α ∈ φ.missingColorSet a) (hcol : φ.get a b hab = β)
    (hαb : α ∈ φ.missingColorSet b) (w : V) :
    φ.AreKempeLinked α β a w ↔ w = a ∨ w = b := by
  have hadj_ab : (φ.kempeGraph α β).Adj a b := EdgeLabeling.kempeGraph_adj.mpr ⟨hab, Or.inr hcol⟩
  refine ⟨fun hr ↦ reachable_of_adj_closed (S := {u | u = a ∨ u = b}) ?_ (Or.inl rfl)
    (EdgeLabeling.areKempeLinked_iff.mp hr), ?_⟩
  · intro u hu z huz; rcases hu with hu | hu <;> subst u
    · exact Or.inr (hφ.kempeGraph_adj_eq_of_mem_missingColorSet_left hαa huz hadj_ab)
    · exact Or.inl (hφ.kempeGraph_adj_eq_of_mem_missingColorSet_left hαb huz hadj_ab.symm)
  · rintro (hw | hw) <;> subst w
    exacts [.refl φ α β a, EdgeLabeling.areKempeLinked_iff.mpr hadj_ab.reachable]

/-- **Two-edge Kempe component characterization.** If `s(a, b)` has color `β` and `s(b, c)` has
color `α` under a proper edge coloring `φ`, with `α ∈ φ.missingColorSet a` and
`β ∈ φ.missingColorSet c`, then the `(α, β)`-Kempe component of `a` has vertex set `{a, b, c}`. -/
theorem IsProperEdgeColoring.areKempeLinked_iff_eq_or_eq_or_eq {φ : G.EdgeLabeling K}
    (hφ : G.IsProperEdgeColoring φ) {α β : K} {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hαa : α ∈ φ.missingColorSet a) (hcol_ab : φ.get a b hab = β)
    (hcol_bc : φ.get b c hbc = α) (hβc : β ∈ φ.missingColorSet c) (w : V) :
    φ.AreKempeLinked α β a w ↔ w = a ∨ w = b ∨ w = c := by
  have hadj_ab : (φ.kempeGraph α β).Adj a b := EdgeLabeling.kempeGraph_adj.mpr ⟨hab, Or.inr hcol_ab⟩
  have hadj_bc : (φ.kempeGraph α β).Adj b c := EdgeLabeling.kempeGraph_adj.mpr ⟨hbc, Or.inl hcol_bc⟩
  refine ⟨fun hr ↦ reachable_of_adj_closed (S := {u | u = a ∨ u = b ∨ u = c}) ?_ (Or.inl rfl)
    (EdgeLabeling.areKempeLinked_iff.mp hr), ?_⟩
  · intro u hu z huz; rcases hu with hu | hu | hu <;> subst u
    · exact Or.inr (Or.inl (hφ.kempeGraph_adj_eq_of_mem_missingColorSet_left hαa huz hadj_ab))
    · obtain ⟨hbz, hcz | hcz⟩ := EdgeLabeling.kempeGraph_adj.mp huz
      · exact Or.inr (Or.inr (isProperEdgeColoring_iff_forall_adj.mp hφ b z c hbz hbc
          (hcz.trans hcol_bc.symm)))
      · have hba_col : φ.get b a hab.symm = β := by rw [EdgeLabeling.get_comm, hcol_ab]
        exact Or.inl (isProperEdgeColoring_iff_forall_adj.mp hφ b z a hbz hab.symm
          (hcz.trans hba_col.symm))
    · exact Or.inr (Or.inl (hφ.kempeGraph_adj_eq_of_mem_missingColorSet_right hβc huz hadj_bc.symm))
  · rintro (hw | hw | hw) <;> subst w
    exacts [.refl φ α β a, EdgeLabeling.areKempeLinked_iff.mpr hadj_ab.reachable,
      EdgeLabeling.areKempeLinked_iff.mpr (hadj_ab.reachable.trans hadj_bc.reachable)]

/-- Swapping `α` and `β` on a Kempe component preserves `SimpleGraph.IsProperEdgeColoring`. -/
theorem IsProperEdgeColoring.kempeSwap {φ : G.EdgeLabeling K} (hφ : G.IsProperEdgeColoring φ)
    {α β : K} {x : V} : G.IsProperEdgeColoring (φ.kempeSwap α β x) := by
  classical
  rw [isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ hcol
  change (φ.kempeSwap α β x).get v w₁ h₁ = (φ.kempeSwap α β x).get v w₂ h₂ at hcol
  by_cases hrv : φ.AreKempeLinked α β x v
  · rw [φ.kempeSwap_get_of_areKempeLinked hrv h₁, φ.kempeSwap_get_of_areKempeLinked hrv h₂] at hcol
    exact isProperEdgeColoring_iff_forall_adj.mp hφ v w₁ w₂ h₁ h₂ ((Equiv.swap α β).injective hcol)
  · rw [φ.kempeSwap_get_of_not_areKempeLinked hrv h₁,
      φ.kempeSwap_get_of_not_areKempeLinked hrv h₂] at hcol
    exact isProperEdgeColoring_iff_forall_adj.mp hφ v w₁ w₂ h₁ h₂ hcol

end ProperKempe

/-! ### Single-edge extension and uncolored-edge shift (`shiftUncoloredEdge`) -/

section SingleEdgeShift

variable {V K : Type*} {G : SimpleGraph V}

/-- If `φ` is a proper `K`-edge-coloring of `G.deleteEdges {s(a, b)}` and a common color `γ` is
missing at both `a` and `b`, then `φ` extends to a proper `K`-edge-coloring of `G`. -/
theorem IsProperEdgeColoring.exists_isProperEdgeColoring_of_mem_missingColorSet {a b : V}
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) {γ : K}
    (ha : γ ∈ φ.missingColorSet a) (hb : γ ∈ φ.missingColorSet b) :
    ∃ ψ : G.EdgeLabeling K, G.IsProperEdgeColoring ψ := by
  classical
  let ψ : G.EdgeLabeling K := EdgeLabeling.mk
    (fun u v huv ↦ if h : s(u, v) = s(a, b) then γ else φ.get u v (deleteEdges_adj.mpr ⟨huv, h⟩))
    (fun u v huv ↦ by
      have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
      by_cases h : s(u, v) = s(a, b)
      · simp [hswap, h]
      · simp only [hswap, h, ↓reduceDIte]; exact EdgeLabeling.get_comm u v _)
  refine ⟨ψ, isProperEdgeColoring_iff_forall_adj.mpr fun v w₁ w₂ h₁ h₂ hcol ↦ ?_⟩
  change ψ.get v w₁ h₁ = ψ.get v w₂ h₂ at hcol; simp only [ψ, EdgeLabeling.get_mk] at hcol
  have hmem_end : ∀ w, s(v, w) = s(a, b) → γ ∈ φ.missingColorSet v := fun w hvw ↦ by
    rcases Sym2.mem_iff.mp (hvw ▸ Sym2.mem_mk_left v w) with hv | hv <;> subst v
    exacts [ha, hb]
  split_ifs at hcol with he₁ he₂ he₂
  · rcases Sym2.eq_iff.mp (he₁.trans he₂.symm) with ⟨_, hw⟩ | ⟨_, hw⟩
    exacts [hw, False.elim (G.loopless.irrefl v (hw ▸ h₁))]
  · exact False.elim (EdgeLabeling.mem_missingColorSet_iff.mp (hmem_end w₁ he₁)
      (hcol ▸ φ.mem_incidentColorSet_of_adj (deleteEdges_adj.mpr ⟨h₂, he₂⟩)))
  · exact False.elim (EdgeLabeling.mem_missingColorSet_iff.mp (hmem_end w₂ he₂)
      (hcol.symm ▸ φ.mem_incidentColorSet_of_adj (deleteEdges_adj.mpr ⟨h₁, he₁⟩)))
  · exact isProperEdgeColoring_iff_forall_adj.mp hφ v w₁ w₂ _ _ hcol

/-- In a finite Class 2 graph `G`, for any pair `a, b : V` and any proper `G.maxDegree`-coloring
`φ` of `G.deleteEdges {s(a, b)}`, the missing-color sets at `a` and `b` are disjoint. -/
theorem IsClassTwo.disjoint_missingColorSet_of_deleteEdges [Fintype V] [DecidableRel G.Adj]
    (hc2 : G.IsClassTwo) {a b : V}
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    Disjoint (φ.missingColorSet a) (φ.missingColorSet b) :=
  Set.disjoint_left.mpr fun _ ha hb ↦
    (isClassTwo_iff_not_colorable_lineGraph.mp hc2) <|
      colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
        (hφ.exists_isProperEdgeColoring_of_mem_missingColorSet ha hb)

/-- Missing-color cardinality at the left endpoint `a` of a deleted edge `s(a, b)` in a finite
simple graph under a proper `G.maxDegree`-coloring of `G.deleteEdges {s(a, b)}`. -/
theorem IsProperEdgeColoring.ncard_missingColorSet_deleteEdges_left [Fintype V]
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    (φ.missingColorSet a).ncard = G.maxDegree - G.degree a + 1 := by
  classical
  rw [hφ.ncard_missingColorSet_eq a, degree_deleteEdges_singleton_left hab]
  have hpos : 1 ≤ G.degree a := Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
  have := G.degree_le_maxDegree a; omega

/-- Missing-color cardinality at the right endpoint `b` of a deleted edge `s(a, b)` in a finite
simple graph under a proper `G.maxDegree`-coloring of `G.deleteEdges {s(a, b)}`. -/
theorem IsProperEdgeColoring.ncard_missingColorSet_deleteEdges_right [Fintype V]
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    (φ.missingColorSet b).ncard = G.maxDegree - G.degree b + 1 := by
  classical
  rw [hφ.ncard_missingColorSet_eq b, degree_deleteEdges_singleton_right hab]
  have hpos : 1 ≤ G.degree b := Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩
  have := G.degree_le_maxDegree b; omega

/-- Missing-color cardinality at any vertex `v ∉ {a, b}` under a proper `G.maxDegree`-coloring of
`G.deleteEdges {s(a, b)}`. -/
theorem IsProperEdgeColoring.ncard_missingColorSet_deleteEdges_of_ne [Fintype V]
    [DecidableRel G.Adj] {a b v : V} (hva : v ≠ a) (hvb : v ≠ b)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    (φ.missingColorSet v).ncard = G.maxDegree - G.degree v := by
  classical
  rw [hφ.ncard_missingColorSet_eq v, degree_deleteEdges_singleton_of_ne hva hvb]

/-- At the endpoint `a` of a deleted edge `s(a, b)`, `φ.missingColorSet a` is nonempty for any
proper `G.maxDegree`-coloring `φ` of `G.deleteEdges {s(a, b)}`. -/
theorem IsProperEdgeColoring.missingColorSet_deleteEdges_nonempty_left [Fintype V]
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    (φ.missingColorSet a).Nonempty := by
  refine (Set.ncard_pos (Set.toFinite _)).mp ?_
  rw [hφ.ncard_missingColorSet_deleteEdges_left hab]; omega

/-- If `G.Adj b c` and `a ≠ c`, then `b` and `c` remain adjacent in `G.deleteEdges {s(a, b)}`. -/
theorem adj_deleteEdges_singleton_of_ne {a b c : V} (hbc : G.Adj b c) (hac : a ≠ c) :
    (G.deleteEdges {s(a, b)}).Adj b c := by
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hbc, fun heq ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, hcb⟩ | ⟨_, hca⟩
  exacts [G.loopless.irrefl b (hcb ▸ hbc), hac hca.symm]

/-- If `G.Adj a b` and `a ≠ c`, then `a` and `b` are adjacent in `G.deleteEdges {s(b, c)}`. -/
theorem adj_deleteEdges_singleton_left_of_ne {a b c : V} (hab : G.Adj a b) (hac : a ≠ c) :
    (G.deleteEdges {s(b, c)}).Adj a b := by
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hab, fun heq ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨hab_eq, _⟩ | ⟨hac', _⟩
  exacts [G.loopless.irrefl a (hab_eq ▸ hab), hac hac']

/-- **Single-edge uncolored shift.** Given `hbc : G.Adj b c`, `hac : a ≠ c`, and an edge labeling
`φ` of `G.deleteEdges {s(a, b)}`, `shiftUncoloredEdge hbc hac φ` shifts the uncolored edge from
`s(a, b)` to `s(b, c)` by assigning `s(a, b)` the `φ`-color of `s(b, c)` and retaining `φ` on all
other edges of `G.deleteEdges {s(b, c)}`. -/
noncomputable def shiftUncoloredEdge {a b c : V} (hbc : G.Adj b c) (hac : a ≠ c)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K) :
    (G.deleteEdges {s(b, c)}).EdgeLabeling K := by
  classical
  exact EdgeLabeling.mk
    (fun u v huv ↦ if h : s(u, v) = s(a, b) then
      φ.get b c (adj_deleteEdges_singleton_of_ne hbc hac)
      else φ.get u v (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp huv).1, h⟩))
    (fun u v huv ↦ by
      have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
      by_cases h : s(u, v) = s(a, b)
      · simp [hswap, h]
      · simp only [hswap, h, ↓reduceDIte]; exact EdgeLabeling.get_comm u v _)

lemma shiftUncoloredEdge_def {a b c u v : V} (hbc : G.Adj b c) (hac : a ≠ c)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K) (huv : (G.deleteEdges {s(b, c)}).Adj u v) :
    (shiftUncoloredEdge hbc hac φ).get u v huv = by
      classical
      exact if h : s(u, v) = s(a, b) then φ.get b c (adj_deleteEdges_singleton_of_ne hbc hac)
      else φ.get u v (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp huv).1, h⟩) := rfl

/-- Evaluation of `shiftUncoloredEdge` on the newly colored edge `s(a, b)`. -/
@[simp] theorem shiftUncoloredEdge_get_ab {a b c : V} (hbc : G.Adj b c) (hac : a ≠ c)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K) (hab' : (G.deleteEdges {s(b, c)}).Adj a b) :
    (shiftUncoloredEdge hbc hac φ).get a b hab' =
      φ.get b c (adj_deleteEdges_singleton_of_ne hbc hac) := by
  rw [shiftUncoloredEdge_def]; simp

/-- Evaluation of `shiftUncoloredEdge` on the newly colored edge oriented `(b, a)`. -/
@[simp] theorem shiftUncoloredEdge_get_ba {a b c : V} (hbc : G.Adj b c) (hac : a ≠ c)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K) (hba' : (G.deleteEdges {s(b, c)}).Adj b a) :
    (shiftUncoloredEdge hbc hac φ).get b a hba' =
      φ.get b c (adj_deleteEdges_singleton_of_ne hbc hac) := by
  rw [EdgeLabeling.get_comm, shiftUncoloredEdge_get_ab]

/-- Evaluation of `shiftUncoloredEdge` on any edge `s(u, v) ≠ s(a, b)`. -/
theorem shiftUncoloredEdge_get_of_ne {a b c u v : V} (hbc : G.Adj b c) (hac : a ≠ c)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K)
    (huv : (G.deleteEdges {s(b, c)}).Adj u v) (hne : s(u, v) ≠ s(a, b)) :
    (shiftUncoloredEdge hbc hac φ).get u v huv =
      φ.get u v (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp huv).1, hne⟩) := by
  rw [shiftUncoloredEdge_def]; simp [hne]

/-- If `φ` is a proper edge coloring of `G.deleteEdges {s(a, b)}` and the color of `s(b, c)` is
missing at `a`, then `shiftUncoloredEdge hbc hac φ` is a proper edge coloring of
`G.deleteEdges {s(b, c)}`. -/
theorem IsProperEdgeColoring.shiftUncoloredEdge {a b c : V} {hbc : G.Adj b c} {hac : a ≠ c}
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hmem : φ.get b c (adj_deleteEdges_singleton_of_ne hbc hac) ∈ φ.missingColorSet a) :
    (G.deleteEdges {s(b, c)}).IsProperEdgeColoring (SimpleGraph.shiftUncoloredEdge hbc hac φ) := by
  rw [isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ hcol
  change (SimpleGraph.shiftUncoloredEdge hbc hac φ).get v w₁ h₁ =
    (SimpleGraph.shiftUncoloredEdge hbc hac φ).get v w₂ h₂ at hcol
  have hbc' := adj_deleteEdges_singleton_of_ne hbc hac
  have h_imp : ∀ w (hw : (G.deleteEdges {s(b, c)}).Adj v w) (hne : s(v, w) ≠ s(a, b))
      {u} (_ : s(v, u) = s(a, b)),
      φ.get b c hbc' ≠ φ.get v w (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hw).1, hne⟩) := by
    intro w hw hne u hvu heq
    have hadj_vw : (G.deleteEdges {s(a, b)}).Adj v w :=
      deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hw).1, hne⟩
    rcases Sym2.mem_iff.mp (hvu ▸ Sym2.mem_mk_left v u) with hv | hv <;> subst v
    · exact EdgeLabeling.mem_missingColorSet_iff.mp hmem
        (heq.symm ▸ φ.mem_incidentColorSet_of_adj hadj_vw)
    · have hcw : c = w := isProperEdgeColoring_iff_forall_adj.mp hφ b c w hbc' hadj_vw heq
      exact (deleteEdges_adj.mp hw).2 (hcw ▸ Set.mem_singleton _)
  rw [shiftUncoloredEdge_def, shiftUncoloredEdge_def] at hcol
  split_ifs at hcol with he₁ he₂ he₂
  · rcases Sym2.eq_iff.mp (he₁.trans he₂.symm) with ⟨_, hw⟩ | ⟨_, hw⟩
    exacts [hw, False.elim ((G.deleteEdges {s(b, c)}).loopless.irrefl v (hw ▸ h₁))]
  · exact False.elim (h_imp w₂ h₂ he₂ he₁ hcol)
  · exact False.elim (h_imp w₁ h₁ he₁ he₂ hcol.symm)
  · exact isProperEdgeColoring_iff_forall_adj.mp hφ v w₁ w₂ _ _ hcol

/-- Under `shiftUncoloredEdge`, vertex `a` loses the color of `s(b, c)` from its missing-color
set. -/
theorem missingColorSet_shiftUncoloredEdge_left {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K) :
    (shiftUncoloredEdge hbc hac φ).missingColorSet a =
      φ.missingColorSet a \ {φ.get b c (adj_deleteEdges_singleton_of_ne hbc hac)} := by
  have hab' := adj_deleteEdges_singleton_left_of_ne hab hac
  ext γ; simp only [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff,
    Set.mem_sdiff, Set.mem_singleton_iff, not_exists]
  refine ⟨fun h ↦ ⟨fun u hu hcol ↦ ?_, fun hγ ↦ h b hab' (by simp [hγ])⟩,
    fun ⟨hφ_miss, hne⟩ u hu hcol ↦ ?_⟩
  · have hne_bc : s(a, u) ≠ s(b, c) := fun heq ↦
      (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left a u)).elim (G.ne_of_adj hab) hac
    have hau' : (G.deleteEdges {s(b, c)}).Adj a u :=
      deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hu).1, hne_bc⟩
    exact h u hau' ((shiftUncoloredEdge_get_of_ne hbc hac φ hau'
      (deleteEdges_adj.mp hu).2).trans hcol)
  · rw [shiftUncoloredEdge_def] at hcol; split_ifs at hcol with heq
    exacts [hne hcol.symm, hφ_miss u _ hcol]

/-- Under `shiftUncoloredEdge`, the pivot vertex `b` retains the exact same `missingColorSet`. -/
theorem missingColorSet_shiftUncoloredEdge_mid {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K) :
    (shiftUncoloredEdge hbc hac φ).missingColorSet b = φ.missingColorSet b := by
  have hba' := (adj_deleteEdges_singleton_left_of_ne hab hac).symm
  have hbc' := adj_deleteEdges_singleton_of_ne hbc hac
  ext γ; simp only [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff,
    not_exists]
  refine ⟨fun h u hu hcol ↦ ?_, fun h u hu hcol ↦ ?_⟩
  · by_cases huc : s(b, u) = s(b, c)
    · rcases Sym2.eq_iff.mp huc with ⟨_, rfl⟩ | ⟨hbc_eq, _⟩
      exacts [h a hba' (by simp [hcol]), G.loopless.irrefl b (hbc_eq ▸ hbc)]
    · have hbu' : (G.deleteEdges {s(b, c)}).Adj b u :=
        deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hu).1, huc⟩
      exact h u hbu' ((shiftUncoloredEdge_get_of_ne hbc hac φ hbu'
        (deleteEdges_adj.mp hu).2).trans hcol)
  · rw [shiftUncoloredEdge_def] at hcol; split_ifs at hcol with hua
    exacts [h c hbc' hcol, h u _ hcol]

/-- Under `shiftUncoloredEdge`, when `φ` is proper, vertex `c` gains the color of `s(b, c)` in its
`missingColorSet`. -/
theorem IsProperEdgeColoring.missingColorSet_shiftUncoloredEdge_right {a b c : V}
    {hbc : G.Adj b c} {hac : a ≠ c} {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    (SimpleGraph.shiftUncoloredEdge hbc hac φ).missingColorSet c =
      insert (φ.get b c (adj_deleteEdges_singleton_of_ne hbc hac)) (φ.missingColorSet c) := by
  have hbc' := adj_deleteEdges_singleton_of_ne hbc hac
  have hcb_ne : ∀ u, s(c, u) ≠ s(a, b) := fun u heq ↦
    (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left c u)).elim
      (fun h ↦ hac h.symm) (fun h ↦ G.ne_of_adj hbc h.symm)
  ext γ; simp only [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff,
    Set.mem_insert_iff, not_exists]
  refine ⟨fun h ↦ ?_, fun h u hu hcol ↦ ?_⟩
  · by_cases hγ : γ = φ.get b c hbc'
    · exact Or.inl hγ
    · refine Or.inr fun u hu hcol ↦ ?_
      have hcu_ne_bc : s(c, u) ≠ s(b, c) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hcb, _⟩ | ⟨_, rfl⟩
        exacts [G.ne_of_adj hbc hcb.symm, hγ (by rw [← hcol, EdgeLabeling.get_comm])]
      have hcu' : (G.deleteEdges {s(b, c)}).Adj c u :=
        deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hu).1, hcu_ne_bc⟩
      exact h u hcu' ((shiftUncoloredEdge_get_of_ne hbc hac φ hcu' (hcb_ne u)).trans hcol)
  · rw [shiftUncoloredEdge_get_of_ne hbc hac φ hu (hcb_ne u)] at hcol
    rcases h with rfl | hmiss
    · have hcb_col : φ.get c b hbc'.symm = φ.get b c hbc' := EdgeLabeling.get_comm b c hbc'.symm
      have hub : u = b := isProperEdgeColoring_iff_forall_adj.mp hφ c u b _ hbc'.symm
        (hcol.trans hcb_col.symm)
      exact (deleteEdges_adj.mp hu).2 (hub ▸ Sym2.eq_swap)
    · exact hmiss u _ hcol

/-- Under `shiftUncoloredEdge`, every vertex `w ∉ {a, b, c}` retains the exact same
`missingColorSet`. -/
theorem missingColorSet_shiftUncoloredEdge_of_ne {a b c w : V} (hbc : G.Adj b c) (hac : a ≠ c)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling K) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    (shiftUncoloredEdge hbc hac φ).missingColorSet w = φ.missingColorSet w := by
  have hne_ab : ∀ u, s(w, u) ≠ s(a, b) := fun u heq ↦
    (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left w u)).elim hwa hwb
  have hne_bc : ∀ u, s(w, u) ≠ s(b, c) := fun u heq ↦
    (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left w u)).elim hwb hwc
  ext γ; simp only [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff,
    not_exists]
  refine ⟨fun h u hu hcol ↦ ?_, fun h u hu hcol ↦ ?_⟩
  · have hwu' : (G.deleteEdges {s(b, c)}).Adj w u :=
      deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hu).1, hne_bc u⟩
    exact h u hwu' ((shiftUncoloredEdge_get_of_ne hbc hac φ hwu' (hne_ab u)).trans hcol)
  · rw [shiftUncoloredEdge_get_of_ne hbc hac φ hu (hne_ab u)] at hcol
    exact h u _ hcol

end SingleEdgeShift

/-! ### Simple-graph multifans and the Stiebitz--Scheide--Toft--Favrholdt theorem -/

namespace EdgeLabeling

section MultifanBasic

variable {V K : Type*}

/-- A *multifan* centered at `r` with respect to an uncolored edge `e` and an edge labeling
`φ : (G.deleteEdges {e}).EdgeLabeling K` is a duplicate-free nonempty list `s = s₁ :: rest` of
neighbors of `r` in `G` with `e = s(r, s₁)` such that for every `1 ≤ i < s.length`, the `φ`-color
of `s(r, s[i])` is missing at `s[j]` for some earlier index `j < i`. -/
def IsMultifan (G : SimpleGraph V) (e : Sym2 V) (φ : (G.deleteEdges {e}).EdgeLabeling K)
    (r : V) (s : List V) : Prop :=
  (∃ s₁ rest, s = s₁ :: rest ∧ e = s(r, s₁)) ∧
  s.Nodup ∧
  (∀ w ∈ s, G.Adj r w) ∧
  ∀ (i : ℕ) (hi : i < s.length), 1 ≤ i →
    ∃ (j : ℕ) (hj : j < i) (h : (G.deleteEdges {e}).Adj r s[i]),
      φ.get r s[i] h ∈ φ.missingColorSet s[j]

lemma isMultifan_def (G : SimpleGraph V) (e : Sym2 V) (φ : (G.deleteEdges {e}).EdgeLabeling K)
    (r : V) (s : List V) :
    φ.IsMultifan G e r s =
      ((∃ s₁ rest, s = s₁ :: rest ∧ e = s(r, s₁)) ∧ s.Nodup ∧ (∀ w ∈ s, G.Adj r w) ∧
      ∀ (i : ℕ) (hi : i < s.length), 1 ≤ i →
        ∃ (j : ℕ) (hj : j < i) (h : (G.deleteEdges {e}).Adj r s[i]),
          φ.get r s[i] h ∈ φ.missingColorSet s[j]) := rfl

@[simp, grind =] theorem isMultifan_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r : V} {s : List V} :
    φ.IsMultifan G e r s ↔
      (∃ s₁ rest, s = s₁ :: rest ∧ e = s(r, s₁)) ∧ s.Nodup ∧ (∀ w ∈ s, G.Adj r w) ∧
      ∀ (i : ℕ) (hi : i < s.length), 1 ≤ i →
        ∃ (j : ℕ) (hj : j < i) (h : (G.deleteEdges {e}).Adj r s[i]),
          φ.get r s[i] h ∈ φ.missingColorSet s[j] := Iff.rfl

/-- Characterization of a singleton multifan `[s₁]`. -/
theorem isMultifan_singleton_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r s₁ : V} :
    φ.IsMultifan G e r [s₁] ↔ e = s(r, s₁) ∧ G.Adj r s₁ := by
  rw [isMultifan_iff]
  exact ⟨fun ⟨⟨_, _, hcons, he⟩, _, hadj, _⟩ ↦
      ⟨(List.cons.inj hcons).1 ▸ he, hadj s₁ (by simp)⟩,
    fun ⟨he, hadj⟩ ↦ ⟨⟨s₁, [], rfl, he⟩, List.nodup_singleton s₁, by simp [hadj],
      fun _ hi h1 ↦ by simp at hi; omega⟩⟩

/-- Characterization of a two-vertex multifan `[s₁, s₂]`. -/
theorem isMultifan_pair_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r s₁ s₂ : V} :
    φ.IsMultifan G e r [s₁, s₂] ↔
      e = s(r, s₁) ∧ s₁ ≠ s₂ ∧ G.Adj r s₁ ∧ G.Adj r s₂ ∧
      ∃ h : (G.deleteEdges {e}).Adj r s₂, φ.get r s₂ h ∈ φ.missingColorSet s₁ := by
  rw [isMultifan_iff]; constructor
  · rintro ⟨⟨_, _, hcons, he⟩, hnodup, hadj, hstep⟩
    obtain ⟨rfl, _⟩ := List.cons.inj hcons
    obtain ⟨j, hj, hr₂, hmem⟩ := hstep 1 (by simp) le_rfl
    have hj0 : j = 0 := by omega
    subst hj0; exact ⟨he, by simpa using hnodup, hadj s₁ (by simp), hadj s₂ (by simp), hr₂, hmem⟩
  · rintro ⟨he, hne, hadj₁, hadj₂, hr₂, hmem⟩
    refine ⟨⟨s₁, [s₂], rfl, he⟩, by simpa using hne, fun w hw ↦ ?_, fun i hi h1 ↦ ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      exacts [hadj₁, (List.mem_singleton.mp hw) ▸ hadj₂]
    · have hi1 : i = 1 := by simp at hi; omega
      subst hi1; exact ⟨0, Nat.zero_lt_one, hr₂, hmem⟩

/-- Every multifan list is nonempty. -/
theorem IsMultifan.ne_nil {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) : s ≠ [] := by
  obtain ⟨⟨s₁, rest, rfl, _⟩, _⟩ := hF; exact List.cons_ne_nil s₁ rest

/-- Every multifan has positive length. -/
theorem IsMultifan.length_pos {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) : 0 < s.length :=
  List.length_pos_of_ne_nil hF.ne_nil

/-- The uncolored edge `e` of a multifan belongs to `G.edgeSet`. -/
theorem IsMultifan.edge_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) : e ∈ G.edgeSet := by
  obtain ⟨⟨s₁, rest, rfl, rfl⟩, _, hadj, _⟩ := hF; exact G.mem_edgeSet.mpr (hadj s₁ (by simp))

/-- The center `r` of a multifan does not appear in its neighbor sequence `s`. -/
theorem IsMultifan.r_notMem {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) : r ∉ s :=
  fun hr ↦ G.loopless.irrefl r (hF.2.2.1 r hr)

/-- Any nonempty prefix `s.take k` (`1 ≤ k`) of a multifan `s` is again a multifan. -/
theorem IsMultifan.take {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) {k : ℕ} (hk : 1 ≤ k) :
    φ.IsMultifan G e r (s.take k) := by
  obtain ⟨⟨s₁, rest, hs, he⟩, hnodup, hadj, hstep⟩ := hF
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨⟨s₁, rest.take m, by simp [hs], he⟩, hnodup.take,
    fun w hw ↦ hadj w (List.mem_of_mem_take hw), fun i hi h1 ↦ ?_⟩
  have hi_s : i < s.length := by rw [List.length_take] at hi; omega
  obtain ⟨j, hj, hr_si, hmem⟩ := hstep i hi_s h1
  exact ⟨j, hj, by simpa [List.getElem_take] using hr_si, by simpa [List.getElem_take] using hmem⟩

/-- Appending a new neighbor `z ∉ s` of `r` in `G.deleteEdges {e}` whose `φ`-color is missing at
some `u ∈ s` extends `s` to a multifan `s ++ [z]`. -/
theorem IsMultifan.concat {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r u z : V} {s : List V}
    (hF : φ.IsMultifan G e r s) (hz_not : z ∉ s) (hrz : (G.deleteEdges {e}).Adj r z)
    (hu_s : u ∈ s) (hmem_u : φ.get r z hrz ∈ φ.missingColorSet u) :
    φ.IsMultifan G e r (s ++ [z]) := by
  obtain ⟨⟨s₁, rest, hs_eq, he_eq⟩, hnodup, hadj_s, hstep_s⟩ := hF
  refine ⟨⟨s₁, rest ++ [z], by simp [hs_eq], he_eq⟩,
    List.nodup_append.mpr ⟨hnodup, List.nodup_singleton z,
      fun a ha b hb hab ↦ hz_not (by rw [← List.mem_singleton.mp hb, ← hab]; exact ha)⟩,
    fun w hw ↦ (List.mem_append.mp hw).elim (hadj_s w)
      (fun hwz ↦ List.mem_singleton.mp hwz ▸ (deleteEdges_adj.mp hrz).1),
    fun i hi h1 ↦ ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  by_cases hi_lt : i < s.length
  · obtain ⟨j, hj, hr_si, hmem⟩ := hstep_s i hi_lt h1
    have hj_lt : j < s.length := Nat.lt_trans hj hi_lt
    exact ⟨j, hj, by simpa only [List.getElem_append_left hi_lt] using hr_si,
      by simpa only [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt] using hmem⟩
  · have hi_eq : i = s.length := by omega
    subst i; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu_s
    exact ⟨j, hj,
      by simpa only [List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero] using hrz,
      by simpa only [List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero, List.getElem_append_left hj] using hmem_u⟩

private lemma IsMultifan.kempeSwap_of_not_areKempeLinked {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {r x : V} {s : List V} {α β : K}
    (hF : φ.IsMultifan G e r s) (hαr : α ∈ φ.missingColorSet r)
    (hnot_r : ¬ φ.AreKempeLinked α β x r)
    (hnot_β : ∀ (j : ℕ) (hj : j + 1 < s.length),
      β ∈ φ.missingColorSet (s[j]'(Nat.lt_of_succ_lt hj)) →
      ¬ φ.AreKempeLinked α β x (s[j]'(Nat.lt_of_succ_lt hj))) :
    (φ.kempeSwap α β x).IsMultifan G e r s := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, fun i hi h1 ↦ ?_⟩
  obtain ⟨j, hj, hr_si, hδ⟩ := hF.2.2.2 i hi h1
  refine ⟨j, hj, hr_si, ?_⟩
  rw [φ.kempeSwap_get_of_not_areKempeLinked hnot_r hr_si]
  set δ := φ.get r s[i] hr_si
  have hδα : δ ≠ α := fun hc ↦
    mem_missingColorSet_iff.mp hαr (hc ▸ φ.mem_incidentColorSet_of_adj hr_si)
  by_cases hδβ : δ = β
  · subst hδβ
    rwa [φ.missingColorSet_kempeSwap_of_not_areKempeLinked (hnot_β j (by omega) hδ)]
  · exact (φ.mem_missingColorSet_kempeSwap_of_ne x (s[j]'(by omega)) hδα hδβ).mpr hδ

end MultifanBasic

section StiebitzTheorem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma stiebitz_multifan_aux (hc2 : G.IsClassTwo) {e : Sym2 V} (r : V) :
    ∀ (n : ℕ) {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
      (_ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {s : List V},
      s.length = n → φ.IsMultifan G e r s →
      φ.IsElementary (insert r {w | w ∈ s}) ∧
      ∀ α ∈ φ.missingColorSet r, ∀ w ∈ s, ∀ β ∈ φ.missingColorSet w,
        α ≠ β ∧ φ.AreKempeLinked α β r w
  | 0, _, _, _, hlen, hF => absurd hF.length_pos (by omega)
  | 1, φ, hφ, s, hlen, hF => by
    obtain ⟨s₁, hs⟩ := List.length_eq_one_iff.mp hlen; subst s
    obtain ⟨rfl, _⟩ := isMultifan_singleton_iff.mp hF
    have helem : φ.IsElementary (insert r {w | w ∈ [s₁]}) := by
      rw [isElementary_iff]; intro u hu v hv huv
      simp only [Set.mem_insert_iff, List.mem_singleton, Set.mem_ofPred_eq] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [absurd rfl huv, hc2.disjoint_missingColorSet_of_deleteEdges hφ,
        (hc2.disjoint_missingColorSet_of_deleteEdges hφ).symm, absurd rfl huv]
    refine ⟨helem, fun α hα w hw β hβ ↦ ?_⟩
    rw [List.mem_singleton] at hw; subst w
    refine ⟨fun h ↦ Set.disjoint_left.mp
      (hc2.disjoint_missingColorSet_of_deleteEdges hφ) hα (h ▸ hβ), ?_⟩
    by_contra hnot
    have hnot' : ¬ φ.AreKempeLinked α β s₁ r := fun h ↦ hnot h.symm
    have hα_r : α ∈ (φ.kempeSwap α β s₁).missingColorSet r := by
      rwa [φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot']
    have hα_s₁ : α ∈ (φ.kempeSwap α β s₁).missingColorSet s₁ := by
      rwa [φ.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ α β s₁),
        Equiv.swap_apply_left]
    exact Set.disjoint_left.mp (hc2.disjoint_missingColorSet_of_deleteEdges hφ.kempeSwap)
      hα_r hα_s₁
  | p + 2, φ, hφ, s, hlen, hF => by
    have hp1 : 1 ≤ p + 1 := Nat.le_add_left 1 p
    have step1 : ∀ {ψ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
        (hψ : (G.deleteEdges {e}).IsProperEdgeColoring ψ) {t : List V}
        (ht_len : t.length = p + 2) (hFt : ψ.IsMultifan G e r t),
        Disjoint (ψ.missingColorSet r) (ψ.missingColorSet (t[p + 1]'(by omega))) := by
      intro ψ hψ t ht_len hFt
      let t' := t.take (p + 1)
      have ht'_len : t'.length = p + 1 := by simp [t', ht_len]
      have iht := stiebitz_multifan_aux hc2 r (p + 1) hψ ht'_len (hFt.take hp1)
      refine Set.disjoint_left.mpr fun α hαr hαtp ↦ ?_
      obtain ⟨j, hj, hr_tp, hγ_mem⟩ := hFt.2.2.2 (p + 1) (by omega) hp1
      have htj_eq : t'[j]'(by omega) = t[j]'(by omega) := List.getElem_take
      have hlink := (iht.2 α hαr _ (htj_eq ▸ List.getElem_mem _) _ hγ_mem).2
      rcases (hψ.areKempeLinked_iff_eq_or_eq hr_tp hαr rfl hαtp (t[j]'(by omega))).mp hlink with
        heq | heq
      · exact hFt.r_notMem (heq ▸ List.getElem_mem _)
      · exact absurd ((List.Nodup.getElem_inj_iff hFt.2.1).mp heq) (by omega)
    let s' := s.take (p + 1)
    have hs'_len : s'.length = p + 1 := by simp [s', hlen]
    have ih := stiebitz_multifan_aux hc2 r (p + 1) hφ hs'_len (hF.take hp1)
    let sp := s[p + 1]'(by omega)
    have hs_split : s = s' ++ [sp] := by
      have h1 : s.take (p + 2) = s := List.take_of_length_le (by omega)
      rw [← h1, List.take_succ_eq_append_getElem (by omega)]
    have hsp_notMem : sp ∉ s' := fun h ↦
      (List.nodup_append.mp (hs_split ▸ hF.2.1)).2.2 sp h sp (List.mem_singleton_self sp) rfl
    have hsp_ne_r : sp ≠ r := fun h ↦ hF.r_notMem (h ▸ List.getElem_mem _)
    rcases hF.1 with ⟨s₁, _, hs_cons, rfl⟩
    have hrs₁ : G.Adj r s₁ := hF.2.2.1 s₁ (hs_cons ▸ List.mem_cons_self)
    have step2 : ∀ u ∈ s', Disjoint (φ.missingColorSet u) (φ.missingColorSet sp) := by
      intro u hu; refine Set.disjoint_left.mpr fun β hβu hβsp ↦ ?_
      obtain ⟨α, hαr⟩ := hφ.missingColorSet_deleteEdges_nonempty_left hrs₁
      have hru_ne : r ≠ u := fun h ↦ hF.r_notMem (h ▸ List.mem_of_mem_take hu)
      have hsp_ne_u : sp ≠ u := fun h ↦ hsp_notMem (h ▸ hu)
      obtain ⟨hnot_r, hnot_u⟩ :=
        hφ.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hru_ne
          (ih.2 α hαr u hu β hβu).2 (Or.inl hαr) (Or.inr hβu) hsp_ne_r hsp_ne_u (Or.inr hβsp)
      have hF_φ' := hF.kempeSwap_of_not_areKempeLinked hαr hnot_r fun j hj hβj ↦ by
        have hsj_mem : s[j]'(by omega) ∈ s' := by
          have : s'[j]'(by omega) = s[j]'(by omega) := List.getElem_take
          exact this ▸ List.getElem_mem _
        have hsj_eq_u : s[j]'(by omega) = u := by
          by_contra hne
          exact Set.disjoint_left.mp
            (ih.1 (Set.mem_insert_of_mem r hsj_mem) (Set.mem_insert_of_mem r hu) hne) hβj hβu
        exact hsj_eq_u ▸ hnot_u
      have hα_r' : α ∈ (φ.kempeSwap α β sp).missingColorSet r := by
        rwa [φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_r]
      have hα_sp' : α ∈ (φ.kempeSwap α β sp).missingColorSet sp := by
        rwa [φ.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ α β sp),
          Equiv.swap_apply_left]
      exact Set.disjoint_left.mp (step1 hφ.kempeSwap hlen hF_φ') hα_r' hα_sp'
    have helem : φ.IsElementary (insert r {w | w ∈ s}) := by
      rw [isElementary_iff]; intro x hx y hy hxy
      have hmem_iff : ∀ z, z ∈ insert r {w | w ∈ s} ↔ z = sp ∨ z ∈ insert r {w | w ∈ s'} := by
        intro z; simp only [hs_split, List.mem_append, List.mem_singleton, Set.mem_insert_iff,
          Set.mem_ofPred_eq]; tauto
      rcases (hmem_iff x).mp hx with rfl | hx' <;> rcases (hmem_iff y).mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact (Set.mem_insert_iff.mp hy').elim (fun h ↦ h ▸ (step1 hφ hlen hF).symm)
          (fun hy_s' ↦ (step2 y hy_s').symm)
      · exact (Set.mem_insert_iff.mp hx').elim (fun h ↦ h ▸ step1 hφ hlen hF) (step2 x)
      · exact ih.1 hx' hy' hxy
    refine ⟨helem, fun α hαr w hw β hβw ↦ ?_⟩
    rcases List.mem_append.mp (hs_split ▸ hw) with hw' | hw_sp
    · exact ih.2 α hαr w hw' β hβw
    · rw [List.mem_singleton.mp hw_sp] at hβw ⊢
      refine ⟨fun h ↦ Set.disjoint_left.mp (step1 hφ hlen hF) hαr (h ▸ hβw), ?_⟩
      by_contra hnot
      have hnot_r : ¬ φ.AreKempeLinked α β sp r := fun h ↦ hnot h.symm
      have hF_φ' := hF.kempeSwap_of_not_areKempeLinked hαr hnot_r fun j hj hβj ↦ by
        have hsj_mem : s[j]'(by omega) ∈ s' := by
          have : s'[j]'(by omega) = s[j]'(by omega) := List.getElem_take
          exact this ▸ List.getElem_mem _
        exact False.elim (Set.disjoint_left.mp (step2 _ hsj_mem) hβj hβw)
      have hα_r' : α ∈ (φ.kempeSwap α β sp).missingColorSet r := by
        rwa [φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_r]
      have hα_sp' : α ∈ (φ.kempeSwap α β sp).missingColorSet sp := by
        rwa [φ.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ α β sp),
          Equiv.swap_apply_left]
      exact Set.disjoint_left.mp (step1 hφ.kempeSwap hlen hF_φ') hα_r' hα_sp'

/-- **Stiebitz--Scheide--Toft--Favrholdt Multifan Theorem (elementarity).** In any finite Class 2
simple graph `G`, for every proper `G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {e}` and
every multifan `s` centered at `r`, the vertex set `insert r {w | w ∈ s}` is `φ`-elementary. -/
theorem IsMultifan.isElementary {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)} {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) (hc2 : G.IsClassTwo)
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) :
    φ.IsElementary (insert r {w | w ∈ s}) :=
  (stiebitz_multifan_aux hc2 r s.length hφ rfl hF).1

/-- **Stiebitz--Scheide--Toft--Favrholdt Multifan Theorem (`(α, β)`-Kempe linkage).** In any
finite Class 2 simple graph `G`, for every proper `G.maxDegree`-edge-coloring `φ` of
`G.deleteEdges {e}` and every multifan `s` centered at `r`, every missing color `α` at `r` and
every missing color `β` at any `w ∈ s` satisfy `α ≠ β` and `φ.AreKempeLinked α β r w`. -/
theorem IsMultifan.areKempeLinked {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)} {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) (hc2 : G.IsClassTwo)
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) :
    ∀ α ∈ φ.missingColorSet r, ∀ w ∈ s, ∀ β ∈ φ.missingColorSet w,
      α ≠ β ∧ φ.AreKempeLinked α β r w :=
  (stiebitz_multifan_aux hc2 r s.length hφ rfl hF).2

end StiebitzTheorem

end EdgeLabeling

/-! ### Vizing's Adjacency Lemma -/

section VizingAdjacency

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Vizing's Adjacency Lemma (`Set.ncard` form).** In a finite Class 2 simple graph `G`, if
`s(x, y)` is an index-critical edge, then `x` has at least `G.maxDegree - G.degree y + 1`
neighbors `z ≠ y` of maximum degree `G.maxDegree`. -/
theorem IsClassTwo.vizing_adjacency_ncard (hc2 : G.IsClassTwo) {x y : V}
    (hcrit : G.IsIndexCriticalEdge s(x, y)) :
    G.maxDegree - G.degree y + 1 ≤
      {z ∈ G.neighborSet x \ {y} | G.degree z = G.maxDegree}.ncard := by
  classical
  obtain ⟨hxy_mem, hcol⟩ := hc2.isIndexCriticalEdge_iff_colorable.mp hcrit
  have hxy : G.Adj x y := G.mem_edgeSet.mp hxy_mem
  have hx_ne_y : x ≠ y := G.ne_of_adj hxy
  obtain ⟨φ, hφ⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun n ↦
    ∃ s : List V, s.length = n ∧ φ.IsMultifan G s(x, y) x s
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by have := hc2.three_le_card; omega), [y], rfl,
    EdgeLabeling.isMultifan_singleton_iff.mpr ⟨rfl, hxy⟩⟩
  obtain ⟨s, hs_len, hF⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1_mem⟩)).2
  have hmax : ∀ s' : List V, φ.IsMultifan G s(x, y) x s' → s'.length ≤ s.length := fun s' hF' ↦ by
    rw [hs_len]; refine Finset.le_max' S s'.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, s', rfl, hF'⟩)
    have hle : s'.length ≤ Fintype.card V :=
      (List.toFinset_card_of_nodup hF'.2.1).symm.trans_le (Finset.card_le_univ _)
    omega
  have helem := hF.isElementary hc2 hφ
  have hx_notMem : x ∉ s := hF.r_notMem
  rcases hF.1 with ⟨s₁, rest, hs_eq, he_eq⟩
  have hs₁_eq : s₁ = y := (Sym2.eq_iff.mp he_eq).elim (fun h ↦ h.2.symm)
    (fun ⟨rfl, h⟩ ↦ False.elim (hx_ne_y h.symm))
  subst s₁
  let X : Finset V := s.toFinset
  have hX_coe : (X : Set V) = {w | w ∈ s} := by ext w; simp [X]
  have hX_elem : φ.IsElementary (X : Set V) := helem.subset (hX_coe ▸ Set.subset_insert x _)
  have hU_sum := EdgeLabeling.ncard_missingColorUnion_eq_sum hX_elem
  have hnodup_cons := List.nodup_cons.mp (hs_eq ▸ hF.2.1)
  have hadj_rest : ∀ w ∈ rest, (G.deleteEdges {s(x, y)}).Adj x w := fun w hw ↦ by
    have hxw : G.Adj x w := hF.2.2.1 w (hs_eq ▸ List.mem_cons_of_mem y hw)
    refine deleteEdges_adj.mpr ⟨hxw, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hw_eq⟩ | ⟨hx_eq, _⟩
    exacts [hnodup_cons.1 (hw_eq ▸ hw), hx_ne_y hx_eq]
  let imgColors : Finset (Fin G.maxDegree) :=
    rest.toFinset.attach.image fun w ↦ φ.get x w.val (hadj_rest w.val
        (List.mem_toFinset.mp w.property))
  have hU_sub : φ.missingColorUnion (X : Set V) ⊆ (imgColors : Set (Fin G.maxDegree)) := by
    intro γ hγ
    obtain ⟨u, huX, hγu⟩ := EdgeLabeling.mem_missingColorUnion_iff.mp hγ
    have hu_s : u ∈ s := List.mem_toFinset.mp huX
    have hγ_not_x : γ ∉ φ.missingColorSet x := fun hγx ↦ Set.disjoint_left.mp
      (helem (Set.mem_insert x _) (Set.mem_insert_of_mem x hu_s)
        (fun h ↦ hx_notMem (h ▸ hu_s))) hγx hγu
    rw [EdgeLabeling.mem_missingColorSet_iff, Classical.not_not] at hγ_not_x
    obtain ⟨z, hxz_del, hxz_col⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hγ_not_x
    have hz_in_s : z ∈ s := by
      by_contra hz_not
      have hle := hmax (s ++ [z]) (hF.concat hz_not hxz_del hu_s (hxz_col ▸ hγu))
      simp at hle
    have hzy : z ≠ y := fun h ↦ (deleteEdges_adj.mp hxz_del).2 (h ▸ Set.mem_singleton _)
    have hz_rest : z ∈ rest := (List.mem_cons.mp (hs_eq ▸ hz_in_s)).resolve_left hzy
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨z, List.mem_toFinset.mpr hz_rest⟩, Finset.mem_attach _ _, hxz_col⟩)
  have hrest_card : rest.toFinset.card = rest.length := List.toFinset_card_of_nodup hnodup_cons.2
  have hU_le : (φ.missingColorUnion (X : Set V)).ncard ≤ rest.length :=
    (Set.ncard_le_ncard hU_sub imgColors.finite_toSet).trans
      ((Set.ncard_coe_finset imgColors).trans_le
        (Finset.card_image_le.trans (by simp [hrest_card])))
  have hy_notMem : y ∉ rest.toFinset := by simpa using hnodup_cons.1
  have hsum_split : ∑ w ∈ X, (φ.missingColorSet w).ncard =
      (φ.missingColorSet y).ncard + ∑ w ∈ rest.toFinset, (φ.missingColorSet w).ncard := by
    rw [show X = insert y rest.toFinset by simp [X, hs_eq], Finset.sum_insert hy_notMem]
  let M : Finset V := rest.toFinset.filter fun w ↦ G.degree w = G.maxDegree
  let R : Finset V := rest.toFinset.filter fun w ↦ ¬ G.degree w = G.maxDegree
  have hMR : M.card + R.card = rest.length := by
    simpa [M, R, hrest_card] using
      Finset.card_filter_add_card_filter_not (s := rest.toFinset) (fun w ↦ G.degree w = G.maxDegree)
  have hR_le : R.card ≤ ∑ w ∈ rest.toFinset, (φ.missingColorSet w).ncard :=
    calc R.card = ∑ _w ∈ R, 1 := by simp
      _ ≤ ∑ w ∈ R, (φ.missingColorSet w).ncard := Finset.sum_le_sum fun w hw ↦ by
          obtain ⟨hw_rest, hw_deg⟩ := Finset.mem_filter.mp hw
          have hw_s : w ∈ s := hs_eq ▸ List.mem_cons_of_mem y (List.mem_toFinset.mp hw_rest)
          rw [hφ.ncard_missingColorSet_deleteEdges_of_ne
            (fun h : w = x ↦ hx_notMem (h.symm ▸ hw_s)) (fun h : w = y ↦ hy_notMem (h ▸ hw_rest))]
          have := G.degree_le_maxDegree w; omega
      _ ≤ ∑ w ∈ rest.toFinset, (φ.missingColorSet w).ncard :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hy_ncard := hφ.ncard_missingColorSet_deleteEdges_right hxy
  have hM_bound : G.maxDegree - G.degree y + 1 ≤ M.card := by omega
  have hM_sub : (M : Set V) ⊆ {z ∈ G.neighborSet x \ {y} | G.degree z = G.maxDegree} := fun z hz ↦
    let ⟨hz_rest, hz_deg⟩ := Finset.mem_filter.mp hz
    ⟨⟨hF.2.2.1 z (hs_eq ▸ List.mem_cons_of_mem y (List.mem_toFinset.mp hz_rest)),
      fun hzy ↦ hy_notMem ((Set.mem_singleton_iff.mp hzy) ▸ hz_rest)⟩, hz_deg⟩
  exact hM_bound.trans ((Set.ncard_coe_finset M).symm.trans_le
    (Set.ncard_le_ncard hM_sub (Set.toFinite _)))

/-- **Vizing's Adjacency Lemma (`Finset.card` form).** In a finite Class 2 simple graph `G`, if
`s(x, y)` is an index-critical edge, then `x` has at least `G.maxDegree - G.degree y + 1`
neighbors `z ∈ G.neighborFinset x \ {y}` of degree `G.maxDegree`. -/
theorem IsClassTwo.vizing_adjacency_card [DecidableEq V] (hc2 : G.IsClassTwo) {x y : V}
    (hcrit : G.IsIndexCriticalEdge s(x, y)) :
    G.maxDegree - G.degree y + 1 ≤
      ((G.neighborFinset x \ {y}).filter fun z ↦ G.degree z = G.maxDegree).card := by
  have heq : (((G.neighborFinset x \ {y}).filter fun z ↦ G.degree z = G.maxDegree : Finset V) :
      Set V) = {z ∈ G.neighborSet x \ {y} | G.degree z = G.maxDegree} := by ext z; simp
  rw [← Set.ncard_coe_finset, heq]; exact hc2.vizing_adjacency_ncard hcrit

/-- For any index-critical edge `s(x, y)` of a finite Class 2 simple graph `G`,
`G.maxDegree + 2 ≤ G.degree x + G.degree y`. -/
theorem IsClassTwo.maxDegree_add_two_le_degree_add_degree (hc2 : G.IsClassTwo) {x y : V}
    (hcrit : G.IsIndexCriticalEdge s(x, y)) :
    G.maxDegree + 2 ≤ G.degree x + G.degree y := by
  classical
  have hval := hc2.vizing_adjacency_card hcrit
  have hxy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr (G.mem_edgeSet.mp hcrit.1)
  have hle : ((G.neighborFinset x \ {y}).filter fun z ↦ G.degree z = G.maxDegree).card ≤
      G.degree x - 1 :=
    (Finset.card_filter_le _ _).trans_eq <| by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxy,
        G.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ G.degree x := Finset.card_pos.mpr ⟨y, hxy⟩
  have := G.degree_le_maxDegree y; omega

/-- Every endpoint of an index-critical edge in a finite Class 2 simple graph has degree at least
`2`. -/
theorem IsClassTwo.two_le_degree_of_isIndexCriticalEdge (hc2 : G.IsClassTwo) {x y : V}
    (hcrit : G.IsIndexCriticalEdge s(x, y)) :
    2 ≤ G.degree x := by
  have := hc2.maxDegree_add_two_le_degree_add_degree hcrit
  have := G.degree_le_maxDegree y; omega

end VizingAdjacency

/-! ### Concrete benchmark witnesses on `K_3` -/

section Benchmark

/-- Explicit `Fin 2`-edge-coloring of `(⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}` assigning
color `0` to `s(0, 2)` and color `1` to `s(1, 2)`. -/
def topFinThreeDeleteEdgeColoring :
    ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).EdgeLabeling (Fin 2) :=
  fun e ↦ if (0 : Fin 3) ∈ e.val then 0 else 1

/-- `topFinThreeDeleteEdgeColoring` is a proper edge coloring of `K_3 - s(0, 1)`. -/
theorem isProperEdgeColoring_topFinThreeDelete :
    ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).IsProperEdgeColoring
      topFinThreeDeleteEdgeColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ hcol
  have ha₁ := deleteEdges_adj.mp h₁; have ha₂ := deleteEdges_adj.mp h₂
  change topFinThreeDeleteEdgeColoring ⟨s(v, w₁), h₁⟩ =
    topFinThreeDeleteEdgeColoring ⟨s(v, w₂), h₂⟩ at hcol
  fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
    simp [topFinThreeDeleteEdgeColoring] at ha₁ ha₂ hcol ⊢

/-- Concrete length-`2` multifan `[1, 2]` centered at `0` on `K_3 - s(0, 1)` under
`topFinThreeDeleteEdgeColoring`, with elementary vertex set `{0, 1, 2}`. -/
theorem isMultifan_topFinThreeDelete :
    topFinThreeDeleteEdgeColoring.IsMultifan (⊤ : SimpleGraph (Fin 3)) s(0, 1) 0 [1, 2] ∧
    topFinThreeDeleteEdgeColoring.IsElementary
      (insert 0 {w : Fin 3 | w ∈ ([1, 2] : List (Fin 3))}) := by
  have hF :
      topFinThreeDeleteEdgeColoring.IsMultifan (⊤ : SimpleGraph (Fin 3)) s(0, 1) 0 [1, 2] := by
    rw [EdgeLabeling.isMultifan_pair_iff]
    refine ⟨rfl, by decide, by decide, by decide, by decide, ?_⟩
    rw [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff]
    rintro ⟨u, hu, hcol⟩; have ha := deleteEdges_adj.mp hu
    fin_cases u <;> simp [EdgeLabeling.get_eq, topFinThreeDeleteEdgeColoring] at ha hcol
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by simp
  let ψ := topFinThreeDeleteEdgeColoring.compRight (finCongr hmax.symm)
  have hψ : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).IsProperEdgeColoring ψ :=
    isProperEdgeColoring_topFinThreeDelete.compRight_of_injective (finCongr hmax.symm).injective
  have hFψ : ψ.IsMultifan (⊤ : SimpleGraph (Fin 3)) s(0, 1) 0 [1, 2] := by
    rw [EdgeLabeling.isMultifan_pair_iff] at hF ⊢
    obtain ⟨he, hne, ha₁, ha₂, hr₂, hm⟩ := hF
    refine ⟨he, hne, ha₁, ha₂, hr₂, ?_⟩
    rw [EdgeLabeling.mem_missingColorSet_iff] at hm ⊢
    rw [EdgeLabeling.compRight_get, EdgeLabeling.incidentColorSet_compRight]
    rintro ⟨d, hd, heq⟩; exact hm (((finCongr hmax.symm).injective heq) ▸ hd)
  have helemψ := hFψ.isElementary isClassTwo_top_fin_three hψ
  refine ⟨hF, EdgeLabeling.isElementary_iff.mpr fun x hx y hy hxy ↦
    Set.disjoint_left.mpr fun c hcx hcy ↦ ?_⟩
  have hmx : ∀ z, c ∈ topFinThreeDeleteEdgeColoring.missingColorSet z →
      finCongr hmax.symm c ∈ ψ.missingColorSet z := fun z hz ↦ by
    rw [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.incidentColorSet_compRight]
    exact fun ⟨_, hd, heq⟩ ↦ EdgeLabeling.mem_missingColorSet_iff.mp hz
      ((finCongr hmax.symm).injective heq ▸ hd)
  exact Set.disjoint_left.mp (helemψ hx hy hxy) (hmx x hcx) (hmx y hcy)

/-- Concrete tight witness for Vizing's Adjacency Lemma on `K_3` at the index-critical edge
`s(0, 1)`: both the bound `(K_3).maxDegree - (K_3).degree 1 + 1` and the count of maximum-degree
neighbors of `0` outside `{1}` equal `1`. -/
theorem vizing_adjacency_ncard_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsIndexCriticalEdge s(0, 1) ∧
    (⊤ : SimpleGraph (Fin 3)).maxDegree - (⊤ : SimpleGraph (Fin 3)).degree 1 + 1 = 1 ∧
    {z ∈ (⊤ : SimpleGraph (Fin 3)).neighborSet 0 \ {1} |
      (⊤ : SimpleGraph (Fin 3)).degree z = (⊤ : SimpleGraph (Fin 3)).maxDegree}.ncard = 1 := by
  have hcrit : (⊤ : SimpleGraph (Fin 3)).IsIndexCriticalEdge s(0, 1) :=
    isDeltaCritical_top_fin_three.isIndexCriticalEdge (by decide)
  have hset : {z ∈ (⊤ : SimpleGraph (Fin 3)).neighborSet 0 \ {1} |
      (⊤ : SimpleGraph (Fin 3)).degree z = (⊤ : SimpleGraph (Fin 3)).maxDegree} =
      {(2 : Fin 3)} := by ext z; fin_cases z <;> simp
  refine ⟨hcrit, ?_, by rw [hset, Set.ncard_singleton]⟩
  have : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by simp
  have : (⊤ : SimpleGraph (Fin 3)).degree 1 = 2 := by simp
  omega

end Benchmark

end SimpleGraph
