module

public import PaperLib.Combinatorics.EdgeColoring.Multifan

/-!
# Kierstead Paths and Four-Vertex Elementarity

Kierstead alternating paths, small-length characterizations and multifan equivalences, and the
Stiebitz--Scheide--Toft--Favrholdt four-vertex Kierstead path elementarity and missing-color
intersection theorem on Mathlib's `SimpleGraph` and `SimpleGraph.EdgeLabeling` types.

## Main declarations

- `SimpleGraph.EdgeLabeling.IsKiersteadPath`, `SimpleGraph.EdgeLabeling.isKiersteadPath_iff`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.two_le_length`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.ne_nil`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.edge_mem_edgeSet`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.edges_nodup`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.take`: Kierstead paths starting at an uncolored edge
  `e = s(v₀, v₁)` and their structural properties.
- `SimpleGraph.EdgeLabeling.isKiersteadPath_pair_iff`,
  `SimpleGraph.EdgeLabeling.isKiersteadPath_pair_iff_isMultifan_left`,
  `SimpleGraph.EdgeLabeling.isKiersteadPath_pair_iff_isMultifan_right`,
  `SimpleGraph.EdgeLabeling.isKiersteadPath_triple_iff`,
  `SimpleGraph.EdgeLabeling.isKiersteadPath_quad_iff`,
  `SimpleGraph.EdgeLabeling.isKiersteadPath_quint_iff`: explicit characterizations of `2`-, `3`-,
  `4`-, and `5`-vertex Kierstead paths and equivalences with multifans for at most `3` vertices.
- `SimpleGraph.EdgeLabeling.IsKiersteadPath.isElementary_triple`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.isElementary_of_min_degree_lt`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.isElementary_setOf_mem_of_min_degree_lt`,
  `SimpleGraph.EdgeLabeling.IsKiersteadPath.ncard_missingColorSet_inter_le_one`: elementarity of
  `3`-vertex Kierstead paths and the four-vertex Kierstead path theorem, accompanied by a concrete
  `4`-vertex Kierstead path witness on the vertex split of `K_4`.

## References

* Yan Cao, Guantao Chen, Songling Shan, *An improvement to the vertex-splitting conjecture*,
  arXiv:2103.05171 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

namespace EdgeLabeling

/-! ### Kierstead paths and structural properties -/

section KiersteadBasic

variable {V K : Type*}

/-- A *Kierstead path* with respect to an uncolored edge `e` and an edge labeling
`φ : (G.deleteEdges {e}).EdgeLabeling K` is a duplicate-free vertex list `v = v₀ :: v₁ :: rest`
tracing a path in `G` with `e = s(v₀, v₁)` such that for every `1 ≤ i` with `i + 1 < v.length`,
the `φ`-color of `s(v[i], v[i + 1])` is missing at `v[j]` for some earlier vertex `j < i`. -/
def IsKiersteadPath (G : SimpleGraph V) (e : Sym2 V) (φ : (G.deleteEdges {e}).EdgeLabeling K)
    (v : List V) : Prop :=
  (∃ v₀ v₁ rest, v = v₀ :: v₁ :: rest ∧ e = s(v₀, v₁)) ∧
  v.Nodup ∧
  (∀ (i : ℕ) (hi : i + 1 < v.length), G.Adj v[i] v[i + 1]) ∧
  ∀ (i : ℕ) (hi : i + 1 < v.length), 1 ≤ i →
    ∃ (j : ℕ) (hj : j < i) (h : (G.deleteEdges {e}).Adj v[i] v[i + 1]),
      φ.get v[i] v[i + 1] h ∈ φ.missingColorSet v[j]

lemma isKiersteadPath_def (G : SimpleGraph V) (e : Sym2 V)
    (φ : (G.deleteEdges {e}).EdgeLabeling K) (v : List V) :
    φ.IsKiersteadPath G e v =
      ((∃ v₀ v₁ rest, v = v₀ :: v₁ :: rest ∧ e = s(v₀, v₁)) ∧
      v.Nodup ∧
      (∀ (i : ℕ) (hi : i + 1 < v.length), G.Adj v[i] v[i + 1]) ∧
      ∀ (i : ℕ) (hi : i + 1 < v.length), 1 ≤ i →
        ∃ (j : ℕ) (hj : j < i) (h : (G.deleteEdges {e}).Adj v[i] v[i + 1]),
          φ.get v[i] v[i + 1] h ∈ φ.missingColorSet v[j]) := rfl

@[simp, grind =] theorem isKiersteadPath_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v : List V} :
    φ.IsKiersteadPath G e v ↔
      (∃ v₀ v₁ rest, v = v₀ :: v₁ :: rest ∧ e = s(v₀, v₁)) ∧
      v.Nodup ∧
      (∀ (i : ℕ) (hi : i + 1 < v.length), G.Adj v[i] v[i + 1]) ∧
      ∀ (i : ℕ) (hi : i + 1 < v.length), 1 ≤ i →
        ∃ (j : ℕ) (hj : j < i) (h : (G.deleteEdges {e}).Adj v[i] v[i + 1]),
          φ.get v[i] v[i + 1] h ∈ φ.missingColorSet v[j] := Iff.rfl

/-- Every Kierstead path has at least `2` vertices. -/
theorem IsKiersteadPath.two_le_length {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v : List V}
    (hK : φ.IsKiersteadPath G e v) : 2 ≤ v.length := by
  obtain ⟨⟨_, _, _, rfl, _⟩, _⟩ := hK; simp

/-- Every Kierstead path is nonempty. -/
theorem IsKiersteadPath.ne_nil {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v : List V}
    (hK : φ.IsKiersteadPath G e v) : v ≠ [] := by
  obtain ⟨⟨v₀, v₁, rest, rfl, _⟩, _⟩ := hK; exact List.cons_ne_nil v₀ (v₁ :: rest)

/-- The initial uncolored edge `e` of a Kierstead path belongs to `G.edgeSet`. -/
theorem IsKiersteadPath.edge_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v : List V}
    (hK : φ.IsKiersteadPath G e v) : e ∈ G.edgeSet := by
  obtain ⟨⟨v₀, v₁, rest, rfl, rfl⟩, _, hadj, _⟩ := hK
  exact G.mem_edgeSet.mpr (hadj 0 (by simp))

/-- Consecutive edges along a Kierstead path are pairwise distinct. -/
theorem IsKiersteadPath.edges_nodup {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v : List V}
    (hK : φ.IsKiersteadPath G e v) :
    (List.ofFn fun i : Fin (v.length - 1) ↦ s(v[i.val], v[i.val + 1])).Nodup := by
  refine List.nodup_ofFn.mpr fun i j heq ↦ ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hK.2.1).mp h1)
  · have := (List.Nodup.getElem_inj_iff hK.2.1).mp h1
    have := (List.Nodup.getElem_inj_iff hK.2.1).mp h2
    omega

/-- Any prefix `v.take k` of length `2 ≤ k` of a Kierstead path is again a Kierstead path. -/
theorem IsKiersteadPath.take {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v : List V}
    (hK : φ.IsKiersteadPath G e v) {k : ℕ} (hk : 2 ≤ k) :
    φ.IsKiersteadPath G e (v.take k) := by
  obtain ⟨⟨v₀, v₁, rest, hv, he⟩, hnodup, hadj, hstep⟩ := hK
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨⟨v₀, v₁, rest.take m, by simp [hv], he⟩, hnodup.take,
    fun i hi ↦ ?_, fun i hi h1 ↦ ?_⟩
  · have hi_v : i + 1 < v.length := by rw [List.length_take] at hi; omega
    simpa [List.getElem_take] using hadj i hi_v
  · have hi_v : i + 1 < v.length := by rw [List.length_take] at hi; omega
    obtain ⟨j, hj, hadj_del, hmem⟩ := hstep i hi_v h1
    exact ⟨j, hj, by simpa [List.getElem_take] using hadj_del,
      by simpa [List.getElem_take] using hmem⟩

/-! ### Small-length characterizations and multifan equivalences -/

/-- Characterization of a `2`-vertex Kierstead path `[v₀, v₁]`. -/
theorem isKiersteadPath_pair_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v₀ v₁ : V} :
    φ.IsKiersteadPath G e [v₀, v₁] ↔ e = s(v₀, v₁) ∧ G.Adj v₀ v₁ := by
  rw [isKiersteadPath_iff]
  refine ⟨fun ⟨⟨_, _, _, hcons, he⟩, _, hadj, _⟩ ↦ ?_, fun ⟨he, hadj⟩ ↦ ?_⟩
  · obtain ⟨rfl, hcons'⟩ := List.cons.inj hcons
    obtain ⟨rfl, _⟩ := List.cons.inj hcons'
    exact ⟨he, hadj 0 (by simp)⟩
  · refine ⟨⟨v₀, v₁, [], rfl, he⟩, by simp [G.ne_of_adj hadj], fun i hi ↦ ?_,
      fun _ hi h1 ↦ by simp at hi; omega⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hadj

/-- A `2`-vertex sequence `[v₀, v₁]` is a Kierstead path iff `[v₁]` is a multifan centered at
`v₀`. -/
theorem isKiersteadPath_pair_iff_isMultifan_left {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v₀ v₁ : V} :
    φ.IsKiersteadPath G e [v₀, v₁] ↔ φ.IsMultifan G e v₀ [v₁] := by
  rw [isKiersteadPath_pair_iff, isMultifan_singleton_iff]

/-- A `2`-vertex sequence `[v₀, v₁]` is a Kierstead path iff `[v₀]` is a multifan centered at
`v₁`. -/
theorem isKiersteadPath_pair_iff_isMultifan_right {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v₀ v₁ : V} :
    φ.IsKiersteadPath G e [v₀, v₁] ↔ φ.IsMultifan G e v₁ [v₀] := by
  rw [isKiersteadPath_pair_iff, isMultifan_singleton_iff, Sym2.eq_swap, adj_comm]

/-- A `3`-vertex sequence `[v₀, v₁, v₂]` is a Kierstead path with respect to `e` and `φ` if and
only if `[v₀, v₂]` is a multifan centered at `v₁` with respect to `e` and `φ`. -/
theorem isKiersteadPath_triple_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v₀ v₁ v₂ : V} :
    φ.IsKiersteadPath G e [v₀, v₁, v₂] ↔ φ.IsMultifan G e v₁ [v₀, v₂] := by
  rw [isKiersteadPath_iff, isMultifan_pair_iff]
  constructor
  · rintro ⟨⟨_, _, _, hcons, he⟩, hnodup, hadj, hstep⟩
    obtain ⟨rfl, hcons'⟩ := List.cons.inj hcons
    obtain ⟨rfl, _⟩ := List.cons.inj hcons'
    obtain ⟨j, hj, h12, hmem⟩ := hstep 1 (by simp) le_rfl
    have hj0 : j = 0 := by omega
    subst hj0
    have hv02 : v₀ ≠ v₂ := fun heq ↦
      (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem v₁ (heq ▸ List.mem_singleton_self v₂))
    exact ⟨he.trans Sym2.eq_swap, hv02, (hadj 0 (by simp)).symm, hadj 1 (by simp), h12, hmem⟩
  · rintro ⟨he, hv02, hadj10, hadj12, h12, hmem⟩
    have hnodup : [v₀, v₁, v₂].Nodup := by
      simp [G.ne_of_adj hadj10.symm, hv02, G.ne_of_adj hadj12]
    refine ⟨⟨v₀, v₁, [v₂], rfl, he.trans Sym2.eq_swap⟩, hnodup, fun i hi ↦ ?_, fun i hi h1 ↦ ?_⟩
    · rcases (show i = 0 ∨ i = 1 by simp at hi; omega) with rfl | rfl
      exacts [hadj10.symm, hadj12]
    · have hi1 : i = 1 := by simp at hi; omega
      subst hi1; exact ⟨0, Nat.zero_lt_one, h12, hmem⟩

/-- Explicit characterization of a `4`-vertex Kierstead path `[v₀, v₁, v₂, v₃]`. -/
theorem isKiersteadPath_quad_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v₀ v₁ v₂ v₃ : V} :
    φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃] ↔
      e = s(v₀, v₁) ∧
      [v₀, v₁, v₂, v₃].Nodup ∧
      G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧
      (∃ h₁₂ : (G.deleteEdges {e}).Adj v₁ v₂, φ.get v₁ v₂ h₁₂ ∈ φ.missingColorSet v₀) ∧
      ∃ h₂₃ : (G.deleteEdges {e}).Adj v₂ v₃,
        φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₀ ∪ φ.missingColorSet v₁ := by
  rw [isKiersteadPath_iff]
  constructor
  · rintro ⟨⟨_, _, _, hcons, he⟩, hnodup, hadj, hstep⟩
    obtain ⟨rfl, hcons'⟩ := List.cons.inj hcons
    obtain ⟨rfl, _⟩ := List.cons.inj hcons'
    obtain ⟨j₁, hj₁, h12, hm12⟩ := hstep 1 (by simp) le_rfl
    obtain ⟨j₂, hj₂, h23, hm23⟩ := hstep 2 (by simp) (by decide)
    have hj₁0 : j₁ = 0 := by omega
    subst hj₁0
    have hm23' : φ.get v₂ v₃ h23 ∈ φ.missingColorSet v₀ ∪ φ.missingColorSet v₁ := by
      rcases (show j₂ = 0 ∨ j₂ = 1 by omega) with rfl | rfl
      exacts [Or.inl hm23, Or.inr hm23]
    exact ⟨he, hnodup, hadj 0 (by simp), hadj 1 (by simp), hadj 2 (by simp),
      ⟨h12, hm12⟩, ⟨h23, hm23'⟩⟩
  · rintro ⟨he, hnodup, ha01, ha12, ha23, ⟨h12, hm12⟩, ⟨h23, hm23⟩⟩
    refine ⟨⟨v₀, v₁, [v₂, v₃], rfl, he⟩, hnodup, fun i hi ↦ ?_, fun i hi h1 ↦ ?_⟩
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by simp at hi; omega) with rfl | rfl | rfl
      exacts [ha01, ha12, ha23]
    · rcases (show i = 1 ∨ i = 2 by simp at hi; omega) with rfl | rfl
      · exact ⟨0, Nat.zero_lt_one, h12, hm12⟩
      · exact hm23.elim (fun h0 ↦ ⟨0, by decide, h23, h0⟩) (fun h1' ↦ ⟨1, by decide, h23, h1'⟩)

/-- Explicit characterization of a `5`-vertex Kierstead path `[v₀, v₁, v₂, v₃, v₄]`. -/
theorem isKiersteadPath_quint_iff {G : SimpleGraph V} {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling K} {v₀ v₁ v₂ v₃ v₄ : V} :
    φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃, v₄] ↔
      e = s(v₀, v₁) ∧
      [v₀, v₁, v₂, v₃, v₄].Nodup ∧
      G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧
      (∃ h₁₂ : (G.deleteEdges {e}).Adj v₁ v₂, φ.get v₁ v₂ h₁₂ ∈ φ.missingColorSet v₀) ∧
      (∃ h₂₃ : (G.deleteEdges {e}).Adj v₂ v₃,
        φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₀ ∪ φ.missingColorSet v₁) ∧
      ∃ h₃₄ : (G.deleteEdges {e}).Adj v₃ v₄,
        φ.get v₃ v₄ h₃₄ ∈
          φ.missingColorSet v₀ ∪ φ.missingColorSet v₁ ∪ φ.missingColorSet v₂ := by
  rw [isKiersteadPath_iff]
  constructor
  · rintro ⟨⟨_, _, _, hcons, he⟩, hnodup, hadj, hstep⟩
    obtain ⟨rfl, hcons'⟩ := List.cons.inj hcons
    obtain ⟨rfl, _⟩ := List.cons.inj hcons'
    obtain ⟨j₁, hj₁, h12, hm12⟩ := hstep 1 (by simp) le_rfl
    obtain ⟨j₂, hj₂, h23, hm23⟩ := hstep 2 (by simp) (by decide)
    obtain ⟨j₃, hj₃, h34, hm34⟩ := hstep 3 (by simp) (by decide)
    have hj₁0 : j₁ = 0 := by omega
    subst hj₁0
    have hm23' : φ.get v₂ v₃ h23 ∈ φ.missingColorSet v₀ ∪ φ.missingColorSet v₁ := by
      rcases (show j₂ = 0 ∨ j₂ = 1 by omega) with rfl | rfl
      exacts [Or.inl hm23, Or.inr hm23]
    have hm34' : φ.get v₃ v₄ h34 ∈
        φ.missingColorSet v₀ ∪ φ.missingColorSet v₁ ∪ φ.missingColorSet v₂ := by
      rcases (show j₃ = 0 ∨ j₃ = 1 ∨ j₃ = 2 by omega) with rfl | rfl | rfl
      exacts [Or.inl (Or.inl hm34), Or.inl (Or.inr hm34), Or.inr hm34]
    exact ⟨he, hnodup, hadj 0 (by simp), hadj 1 (by simp), hadj 2 (by simp), hadj 3 (by simp),
      ⟨h12, hm12⟩, ⟨h23, hm23'⟩, ⟨h34, hm34'⟩⟩
  · rintro ⟨he, hnodup, ha01, ha12, ha23, ha34, ⟨h12, hm12⟩, ⟨h23, hm23⟩, ⟨h34, hm34⟩⟩
    refine ⟨⟨v₀, v₁, [v₂, v₃, v₄], rfl, he⟩, hnodup, fun i hi ↦ ?_, fun i hi h1 ↦ ?_⟩
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by simp at hi; omega) with
        rfl | rfl | rfl | rfl
      exacts [ha01, ha12, ha23, ha34]
    · rcases (show i = 1 ∨ i = 2 ∨ i = 3 by simp at hi; omega) with rfl | rfl | rfl
      · exact ⟨0, Nat.zero_lt_one, h12, hm12⟩
      · exact hm23.elim (fun h0 ↦ ⟨0, by decide, h23, h0⟩) (fun h1' ↦ ⟨1, by decide, h23, h1'⟩)
      · rcases hm34 with (h0 | h1') | h2
        exacts [⟨0, by decide, h34, h0⟩, ⟨1, by decide, h34, h1'⟩, ⟨2, by decide, h34, h2⟩]

end KiersteadBasic

/-! ### Four-Vertex Kierstead Path Theorem -/

section KiersteadHelpers

variable {V K : Type*} {G : SimpleGraph V}

private lemma missingColorSet_kempeSwap_eq_of_notMem {H : SimpleGraph V}
    {ψ : H.EdgeLabeling K} {α β : K} {x w : V}
    (hα : α ∉ ψ.missingColorSet w) (hβ : β ∉ ψ.missingColorSet w) :
    (ψ.kempeSwap α β x).missingColorSet w = ψ.missingColorSet w := by
  classical
  by_cases hlink : ψ.AreKempeLinked α β x w
  · ext c
    rw [ψ.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink]
    by_cases hcα : c = α
    · subst hcα; rw [Equiv.swap_apply_left]; exact iff_of_false hβ hα
    · by_cases hcβ : c = β
      · subst hcβ; rw [Equiv.swap_apply_right]; exact iff_of_false hα hβ
      · rw [Equiv.swap_apply_of_ne_of_ne hcα hcβ]
  · exact ψ.missingColorSet_kempeSwap_of_not_areKempeLinked hlink

private lemma nodup_quad_ne {v₀ v₁ v₂ v₃ : V} (hnodup : [v₀, v₁, v₂, v₃].Nodup) :
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  simp only [List.nodup_cons, List.mem_cons, not_or,
    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  exact ⟨hnodup.1.1, hnodup.1.2.1, hnodup.1.2.2, hnodup.2.1.1, hnodup.2.1.2, hnodup.2.2⟩

private def relabelDeleteEdges {e₁ e₂ : Sym2 V} (he : e₁ = e₂)
    (ψ : (G.deleteEdges {e₁}).EdgeLabeling K) : (G.deleteEdges {e₂}).EdgeLabeling K :=
  EdgeLabeling.mk (fun u v huv ↦ ψ.get u v (he ▸ huv)) (fun _ _ _ ↦ EdgeLabeling.get_comm _ _ _)

private lemma relabelDeleteEdges_get {e₁ e₂ : Sym2 V} (he : e₁ = e₂)
    (ψ : (G.deleteEdges {e₁}).EdgeLabeling K) {u v : V} (huv : (G.deleteEdges {e₂}).Adj u v) :
    (relabelDeleteEdges he ψ).get u v huv = ψ.get u v (he ▸ huv) := rfl

private lemma relabelDeleteEdges_missingColorSet {e₁ e₂ : Sym2 V} (he : e₁ = e₂)
    (ψ : (G.deleteEdges {e₁}).EdgeLabeling K) (w : V) :
    (relabelDeleteEdges he ψ).missingColorSet w = ψ.missingColorSet w := by
  subst he; rfl

private lemma relabelDeleteEdges_isProper {e₁ e₂ : Sym2 V} (he : e₁ = e₂)
    {ψ : (G.deleteEdges {e₁}).EdgeLabeling K} (hψ : (G.deleteEdges {e₁}).IsProperEdgeColoring ψ) :
    (G.deleteEdges {e₂}).IsProperEdgeColoring (relabelDeleteEdges he ψ) := by
  subst he
  refine isProperEdgeColoring_iff_forall_adj.mpr fun u w₁ w₂ h₁ h₂ hcol ↦
    isProperEdgeColoring_iff_forall_adj.mp hψ u w₁ w₂ h₁ h₂ hcol

private lemma exists_reverse_shift {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) {ψ : (G.deleteEdges {s(b, c)}).EdgeLabeling K}
    (hψ : (G.deleteEdges {s(b, c)}).IsProperEdgeColoring ψ)
    (hab_bc : (G.deleteEdges {s(b, c)}).Adj a b)
    (hmem : ψ.get a b hab_bc ∈ ψ.missingColorSet c) :
    ∃ φ' : (G.deleteEdges {s(a, b)}).EdgeLabeling K,
      (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ' ∧
      φ'.get b c (adj_deleteEdges_singleton_of_ne hbc hac) = ψ.get a b hab_bc ∧
      (∀ u v (huv₁ : (G.deleteEdges {s(a, b)}).Adj u v)
        (huv₂ : (G.deleteEdges {s(b, c)}).Adj u v),
        s(u, v) ≠ s(b, c) → φ'.get u v huv₁ = ψ.get u v huv₂) ∧
      φ'.missingColorSet a = insert (ψ.get a b hab_bc) (ψ.missingColorSet a) ∧
      φ'.missingColorSet b = ψ.missingColorSet b ∧
      φ'.missingColorSet c = ψ.missingColorSet c \ {ψ.get a b hab_bc} ∧
      ∀ w, w ≠ a → w ≠ b → w ≠ c → φ'.missingColorSet w = ψ.missingColorSet w := by
  let ψ' : (G.deleteEdges {s(c, b)}).EdgeLabeling K := relabelDeleteEdges Sym2.eq_swap ψ
  have hψ' : (G.deleteEdges {s(c, b)}).IsProperEdgeColoring ψ' :=
    relabelDeleteEdges_isProper Sym2.eq_swap hψ
  have hba_cb : (G.deleteEdges {s(c, b)}).Adj b a :=
    adj_deleteEdges_singleton_of_ne hab.symm hac.symm
  have hcol_eq : ψ'.get b a hba_cb = ψ.get a b hab_bc := by
    rw [relabelDeleteEdges_get, EdgeLabeling.get_comm]
  let χ' := shiftUncoloredEdge hab.symm hac.symm ψ'
  let χ : (G.deleteEdges {s(a, b)}).EdgeLabeling K := relabelDeleteEdges Sym2.eq_swap χ'
  refine ⟨χ, relabelDeleteEdges_isProper Sym2.eq_swap
    (hψ'.shiftUncoloredEdge (by rw [hcol_eq, relabelDeleteEdges_missingColorSet]; exact hmem)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [relabelDeleteEdges_get, shiftUncoloredEdge_get_ba, hcol_eq]
  · intro u v huv₁ huv₂ hne
    have hne' : s(u, v) ≠ s(c, b) := by simpa [Sym2.eq_swap] using hne
    rw [relabelDeleteEdges_get, shiftUncoloredEdge_get_of_ne hab.symm hac.symm ψ' _ hne',
      relabelDeleteEdges_get]
  · rw [relabelDeleteEdges_missingColorSet, hψ'.missingColorSet_shiftUncoloredEdge_right,
      hcol_eq, relabelDeleteEdges_missingColorSet]
  · rw [relabelDeleteEdges_missingColorSet,
      missingColorSet_shiftUncoloredEdge_mid hbc.symm hab.symm hac.symm ψ',
      relabelDeleteEdges_missingColorSet]
  · rw [relabelDeleteEdges_missingColorSet,
      missingColorSet_shiftUncoloredEdge_left hbc.symm hab.symm hac.symm ψ',
      hcol_eq, relabelDeleteEdges_missingColorSet]
  · intro w hwa hwb hwc
    rw [relabelDeleteEdges_missingColorSet,
      missingColorSet_shiftUncoloredEdge_of_ne hab.symm hac.symm ψ' hwc hwb hwa,
      relabelDeleteEdges_missingColorSet]

private lemma isElementary_quad_of_triple {e : Sym2 V} {φ : (G.deleteEdges {e}).EdgeLabeling K}
    {v₀ v₁ v₂ v₃ : V} (helem3 : φ.IsElementary ({v₀, v₁, v₂} : Set V))
    (h03 : Disjoint (φ.missingColorSet v₀) (φ.missingColorSet v₃))
    (h13 : Disjoint (φ.missingColorSet v₁) (φ.missingColorSet v₃))
    (h23 : Disjoint (φ.missingColorSet v₂) (φ.missingColorSet v₃)) :
    φ.IsElementary ({v₀, v₁, v₂, v₃} : Set V) := by
  rw [isElementary_iff]; intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact helem3 (by simp) (by simp) hxy
  · exact helem3 (by simp) (by simp) hxy
  · exact h03
  · exact helem3 (by simp) (by simp) hxy
  · exact absurd rfl hxy
  · exact helem3 (by simp) (by simp) hxy
  · exact h13
  · exact helem3 (by simp) (by simp) hxy
  · exact helem3 (by simp) (by simp) hxy
  · exact absurd rfl hxy
  · exact h23
  · exact h03.symm
  · exact h13.symm
  · exact h23.symm
  · exact absurd rfl hxy

end KiersteadHelpers

section KiersteadFour

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every `3`-vertex Kierstead path `[v₀, v₁, v₂]` in a finite Class 2 simple graph has
`φ`-elementary vertex set `{v₀, v₁, v₂}`. -/
theorem IsKiersteadPath.isElementary_triple {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)} {v₀ v₁ v₂ : V}
    (hK : φ.IsKiersteadPath G e [v₀, v₁, v₂]) (hc2 : G.IsClassTwo)
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) :
    φ.IsElementary ({v₀, v₁, v₂} : Set V) := by
  have helem := (isKiersteadPath_triple_iff.mp hK).isElementary hc2 hφ
  have hset : (insert v₁ {w | w ∈ [v₀, v₂]} : Set V) = {v₀, v₁, v₂} := by
    ext w; simp [or_left_comm]
  exact hset ▸ helem

private lemma not_areKempeLinked_of_isMultifan {e : Sym2 V}
    {ψ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)} {r u x : V} {s : List V}
    {α β : Fin G.maxDegree} (hF : ψ.IsMultifan G e r s) (hc2 : G.IsClassTwo)
    (hψ : (G.deleteEdges {e}).IsProperEdgeColoring ψ)
    (hα : α ∈ ψ.missingColorSet r) (hu : u ∈ s) (hβ : β ∈ ψ.missingColorSet u)
    (hxr : x ≠ r) (hxu : x ≠ u) (hx : α ∈ ψ.missingColorSet x ∨ β ∈ ψ.missingColorSet x) :
    ¬ ψ.AreKempeLinked α β x r ∧ ¬ ψ.AreKempeLinked α β x u :=
  have hru : r ≠ u := fun h ↦ hF.r_notMem (h ▸ hu)
  hψ.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hru
    (hF.areKempeLinked hc2 hψ α hα u hu β hβ).2 (Or.inl hα) (Or.inr hβ) hxr hxu hx

private lemma isMultifan_v2_of_mem_missingColorSet {v₁ v₂ v₃ : V} (hadj₁₂ : G.Adj v₁ v₂)
    (hadj₂₃ : G.Adj v₂ v₃) (hv₁₃ : v₁ ≠ v₃)
    {ψ : (G.deleteEdges {s(v₁, v₂)}).EdgeLabeling (Fin G.maxDegree)}
    {h₂₃ : (G.deleteEdges {s(v₁, v₂)}).Adj v₂ v₃}
    (hmem : ψ.get v₂ v₃ h₂₃ ∈ ψ.missingColorSet v₁) :
    ψ.IsMultifan G s(v₁, v₂) v₂ [v₁, v₃] :=
  isMultifan_pair_iff.mpr ⟨Sym2.eq_swap, hv₁₃, hadj₁₂.symm, hadj₂₃, h₂₃, hmem⟩

private lemma case1_disjoint (hc2 : G.IsClassTwo) {v₀ v₁ v₂ v₃ : V}
    {φ : (G.deleteEdges {s(v₀, v₁)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(v₀, v₁)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃])
    {h₁₂ : (G.deleteEdges {s(v₀, v₁)}).Adj v₁ v₂}
    {h₂₃ : (G.deleteEdges {s(v₀, v₁)}).Adj v₂ v₃}
    (hγ₂_v₁ : φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₁) :
    Disjoint (φ.missingColorSet v₁) (φ.missingColorSet v₃) ∧
    Disjoint (φ.missingColorSet v₂) (φ.missingColorSet v₃) ∧
    φ.get v₁ v₂ h₁₂ ∉ φ.missingColorSet v₃ := by
  obtain ⟨_, hnodup, ha01, ha12, ha23, ⟨_, hm12⟩, _⟩ := isKiersteadPath_quad_iff.mp hK
  obtain ⟨_, hv02, hv03, _, hv13, hv23⟩ := nodup_quad_ne hnodup
  let φ₀ := shiftUncoloredEdge ha12 hv02 φ
  have hφ₀ : (G.deleteEdges {s(v₁, v₂)}).IsProperEdgeColoring φ₀ := hφ.shiftUncoloredEdge hm12
  have h23_0 := adj_deleteEdges_singleton_of_ne ha23 hv13
  have hcol23 : φ₀.get v₂ v₃ h23_0 = φ.get v₂ v₃ h₂₃ :=
    shiftUncoloredEdge_get_of_ne ha12 hv02 φ h23_0 (deleteEdges_adj.mp h₂₃).2
  have hm_v1 := missingColorSet_shiftUncoloredEdge_mid ha01 ha12 hv02 φ
  have hm_v2 : φ₀.missingColorSet v₂ =
      insert (φ.get v₁ v₂ h₁₂) (φ.missingColorSet v₂) :=
    hφ.missingColorSet_shiftUncoloredEdge_right
  have hm_v3 := missingColorSet_shiftUncoloredEdge_of_ne ha12 hv02 φ
    hv03.symm hv13.symm hv23.symm
  have hF₀ := isMultifan_v2_of_mem_missingColorSet ha12 ha23 hv13
    (h₂₃ := h23_0) (by rw [hcol23, hm_v1]; exact hγ₂_v₁)
  have helem₀ := hF₀.isElementary hc2 hφ₀
  have hd13 : Disjoint (φ₀.missingColorSet v₁) (φ₀.missingColorSet v₃) :=
    helem₀ (by simp) (by simp) hv13
  have hd23 : Disjoint (φ₀.missingColorSet v₂) (φ₀.missingColorSet v₃) :=
    helem₀ (by simp) (by simp) hv23
  rw [hm_v1, hm_v3] at hd13; rw [hm_v2, hm_v3] at hd23
  exact ⟨hd13, hd23.mono_left (Set.subset_insert _ _),
    fun hγ₁_3 ↦ Set.disjoint_left.mp hd23 (Set.mem_insert _ _) hγ₁_3⟩

private lemma case1_isElementary (hc2 : G.IsClassTwo) {v₀ v₁ v₂ v₃ : V}
    {φ : (G.deleteEdges {s(v₀, v₁)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(v₀, v₁)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃])
    {h₂₃ : (G.deleteEdges {s(v₀, v₁)}).Adj v₂ v₃}
    (hγ₂_v₁ : φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₁)
    (hmin : min (G.degree v₁) (G.degree v₂) < G.maxDegree) :
    φ.IsElementary ({v₀, v₁, v₂, v₃} : Set V) := by
  obtain ⟨_, hnodup, ha01, ha12, ha23, ⟨h12, hm12⟩, _⟩ := isKiersteadPath_quad_iff.mp hK
  obtain ⟨hv01, hv02, hv03, hv12, hv13, hv23⟩ := nodup_quad_ne hnodup
  have hK3 := hK.take (k := 3) (by decide)
  have helem3 := hK3.isElementary_triple hc2 hφ
  have hF := isKiersteadPath_triple_iff.mp hK3
  obtain ⟨hd13, hd23, hγ₁_not3⟩ := case1_disjoint hc2 hφ hK (h₁₂ := h12) hγ₂_v₁
  have hd01 := helem3 (by simp) (by simp) hv01
  have hd02 := helem3 (by simp) (by simp) hv02
  have hd12 := helem3 (by simp) (by simp) hv12
  refine isElementary_quad_of_triple helem3 ?_ hd13 hd23
  refine Set.disjoint_left.mpr fun β hβ0 hβ3 ↦ ?_
  set γ₁ := φ.get v₁ v₂ h12
  set γ₂ := φ.get v₂ v₃ h₂₃
  rcases min_lt_iff.mp hmin with hdeg1 | hdeg2
  · have hcard1 := hφ.ncard_missingColorSet_deleteEdges_right ha01
    have hdiff_pos : 0 < (φ.missingColorSet v₁ \ {γ₂}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hγ₂_v₁, hcard1]; omega
    obtain ⟨δ, hδ1, hδ_ne_γ₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff_pos
    rw [Set.mem_singleton_iff] at hδ_ne_γ₂
    obtain ⟨hnot_31, hnot_30⟩ := not_areKempeLinked_of_isMultifan hF hc2 hφ hδ1 (by simp) hβ0
      hv13.symm hv03.symm (Or.inr hβ3)
    let φ' := φ.kempeSwap δ β v₃
    have hm'_0 := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_30
    have hm'_1 := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_31
    have hcol'_12 := φ.kempeSwap_get_of_not_areKempeLinked hnot_31 h12
    have hγ₂_ne_β : γ₂ ≠ β := fun h ↦ Set.disjoint_left.mp hd01 hβ0 (h ▸ hγ₂_v₁)
    have hcol'_23 := φ.kempeSwap_get_of_ne (x := v₃) (Ne.symm hδ_ne_γ₂) hγ₂_ne_β (h := h₂₃)
    have hK' : φ'.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃] :=
      isKiersteadPath_quad_iff.mpr ⟨rfl, hnodup, ha01, ha12, ha23,
        ⟨h12, by rw [hcol'_12, hm'_0]; exact hm12⟩,
        ⟨h₂₃, Or.inr (by rw [hcol'_23, hm'_1]; exact hγ₂_v₁)⟩⟩
    have hd13' := (case1_disjoint hc2 hφ.kempeSwap hK' (h₁₂ := h12) (h₂₃ := h₂₃)
      (by rw [hcol'_23, hm'_1]; exact hγ₂_v₁)).1
    have hδ_in_3' : δ ∈ φ'.missingColorSet v₃ := by
      rw [φ.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ δ β v₃),
        Equiv.swap_apply_left]; exact hβ3
    exact Set.disjoint_left.mp hd13' (hm'_1 ▸ hδ1) hδ_in_3'
  · have hcard2 := hφ.ncard_missingColorSet_deleteEdges_of_ne hv02.symm hv12.symm
    obtain ⟨η, hη2⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hcard2]; omega)
    have hγ₁_ne_η : γ₁ ≠ η := fun h ↦ Set.disjoint_left.mp hd02 hm12 (h ▸ hη2)
    have hγ₁_ne_β : γ₁ ≠ β := fun h ↦ hγ₁_not3 (h ▸ hβ3)
    have hγ₂_ne_η : γ₂ ≠ η := fun h ↦ Set.disjoint_left.mp hd12 hγ₂_v₁ (h ▸ hη2)
    have hγ₂_ne_β : γ₂ ≠ β := fun h ↦ Set.disjoint_left.mp hd01 hβ0 (h ▸ hγ₂_v₁)
    let φ₀ := shiftUncoloredEdge ha12 hv02 φ
    have hφ₀ : (G.deleteEdges {s(v₁, v₂)}).IsProperEdgeColoring φ₀ := hφ.shiftUncoloredEdge hm12
    have h23_0 := adj_deleteEdges_singleton_of_ne ha23 hv13
    have hcol23_0 : φ₀.get v₂ v₃ h23_0 = γ₂ :=
      shiftUncoloredEdge_get_of_ne ha12 hv02 φ h23_0 (deleteEdges_adj.mp h₂₃).2
    have hm0_v1 := missingColorSet_shiftUncoloredEdge_mid ha01 ha12 hv02 φ
    let φ₀₀ := shiftUncoloredEdge ha23 hv13 φ₀
    have hφ₀₀ : (G.deleteEdges {s(v₂, v₃)}).IsProperEdgeColoring φ₀₀ :=
      hφ₀.shiftUncoloredEdge (by rw [hcol23_0, hm0_v1]; exact hγ₂_v₁)
    have h01_0 := adj_deleteEdges_singleton_left_of_ne ha01 hv02
    have h01_ne23 : s(v₀, v₁) ≠ s(v₂, v₃) := fun heq ↦
      (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left v₀ v₁)).elim hv02 hv03
    have h01_00 : (G.deleteEdges {s(v₂, v₃)}).Adj v₀ v₁ := deleteEdges_adj.mpr ⟨ha01, h01_ne23⟩
    have h12_00 := adj_deleteEdges_singleton_left_of_ne ha12 hv13
    have hcol01_00 : φ₀₀.get v₀ v₁ h01_00 = γ₁ := by
      rw [shiftUncoloredEdge_get_of_ne ha23 hv13 φ₀ h01_00 (deleteEdges_adj.mp h01_0).2,
        shiftUncoloredEdge_get_ab]
    have hcol12_00 : φ₀₀.get v₁ v₂ h12_00 = γ₂ := by rw [shiftUncoloredEdge_get_ab, hcol23_0]
    have hm00_0 : φ₀₀.missingColorSet v₀ = φ.missingColorSet v₀ \ {γ₁} := by
      rw [missingColorSet_shiftUncoloredEdge_of_ne ha23 hv13 φ₀ hv01 hv02 hv03,
        missingColorSet_shiftUncoloredEdge_left ha01 ha12 hv02 φ]
    have hm00_2 : φ₀₀.missingColorSet v₂ = insert γ₁ (φ.missingColorSet v₂) := by
      rw [missingColorSet_shiftUncoloredEdge_mid ha12 ha23 hv13 φ₀,
        hφ.missingColorSet_shiftUncoloredEdge_right]
    have hm00_3 : φ₀₀.missingColorSet v₃ = insert γ₂ (φ.missingColorSet v₃) := by
      rw [hφ₀.missingColorSet_shiftUncoloredEdge_right, hcol23_0,
        missingColorSet_shiftUncoloredEdge_of_ne ha12 hv02 φ hv03.symm hv13.symm hv23.symm]
    have hF₀₀ : φ₀₀.IsMultifan G s(v₂, v₃) v₂ [v₃] := isMultifan_singleton_iff.mpr ⟨rfl, ha23⟩
    have hβ_in_00_0 : β ∈ φ₀₀.missingColorSet v₀ := by
      rw [hm00_0]; exact ⟨hβ0, Ne.symm hγ₁_ne_β⟩
    obtain ⟨hnot_02, hnot_03⟩ := not_areKempeLinked_of_isMultifan hF₀₀ hc2 hφ₀₀
      (hm00_2 ▸ Set.mem_insert_of_mem _ hη2) (by simp)
      (hm00_3 ▸ Set.mem_insert_of_mem _ hβ3) hv02 hv03 (Or.inr hβ_in_00_0)
    let ψ₀₀ := φ₀₀.kempeSwap η β v₀
    have hψ₀₀_01 : ψ₀₀.get v₀ v₁ h01_00 = γ₁ := by
      rw [φ₀₀.kempeSwap_get_of_ne (hcol01_00 ▸ hγ₁_ne_η) (hcol01_00 ▸ hγ₁_ne_β), hcol01_00]
    have hψ₀₀_12 : ψ₀₀.get v₁ v₂ h12_00 = γ₂ := by
      rw [φ₀₀.kempeSwap_get_of_ne (hcol12_00 ▸ hγ₂_ne_η) (hcol12_00 ▸ hγ₂_ne_β), hcol12_00]
    have hψ₀₀_m2 := φ₀₀.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_02
    have hψ₀₀_m3 := φ₀₀.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_03
    have hη_ψ₀₀_0 : η ∈ ψ₀₀.missingColorSet v₀ := by
      rw [φ₀₀.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ₀₀ η β v₀),
        Equiv.swap_apply_left]; exact hβ_in_00_0
    obtain ⟨ψ₀, hψ₀, _, hψ₀_get_ne, _, hψ₀_m2_eq, _, hψ₀_mne⟩ :=
      exists_reverse_shift ha12 ha23 hv13 hφ₀₀.kempeSwap h12_00
        (by rw [hψ₀₀_12, hψ₀₀_m3, hm00_3]; exact Set.mem_insert _ _)
    have hψ₀_01 : ψ₀.get v₀ v₁ h01_0 = γ₁ :=
      (hψ₀_get_ne v₀ v₁ h01_0 h01_00 h01_ne23).trans hψ₀₀_01
    have hψ₀_m0 := hψ₀_mne v₀ hv01 hv02 hv03
    obtain ⟨ψ, hψ, hψ_12, _, hψ_m0, _, hψ_m2, _⟩ :=
      exists_reverse_shift ha01 ha12 hv02 hψ₀ h01_0
        (by rw [hψ₀_01, hψ₀_m2_eq, hψ₀₀_m2, hm00_2]; exact Set.mem_insert _ _)
    have hK_ψ : ψ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂] := by
      rw [isKiersteadPath_triple_iff, isMultifan_pair_iff]
      exact ⟨Sym2.eq_swap, hv02, ha01.symm, ha12, h12,
        by rw [hψ_12, hψ_m0]; exact Set.mem_insert _ _⟩
    have hη_ψ_0 : η ∈ ψ.missingColorSet v₀ := by
      rw [hψ_m0, hψ₀_m0]; exact Set.mem_insert_of_mem _ hη_ψ₀₀_0
    have hη_ψ_2 : η ∈ ψ.missingColorSet v₂ := by
      rw [hψ_m2, hψ₀_m2_eq, hψ₀₀_m2, hm00_2]
      exact ⟨Set.mem_insert_of_mem _ hη2, fun h ↦
        hγ₁_ne_η (by rw [hψ₀_01] at h; exact (Set.mem_singleton_iff.mp h).symm)⟩
    exact Set.disjoint_left.mp ((hK_ψ.isElementary_triple hc2 hψ) (by simp) (by simp) hv02)
      hη_ψ_0 hη_ψ_2

private lemma case1_ncard_le_one (hc2 : G.IsClassTwo) {v₀ v₁ v₂ v₃ : V}
    {φ : (G.deleteEdges {s(v₀, v₁)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(v₀, v₁)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃])
    {h₂₃ : (G.deleteEdges {s(v₀, v₁)}).Adj v₂ v₃}
    (hγ₂_v₁ : φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₁) :
    (φ.missingColorSet v₃ ∩ (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁)).ncard ≤ 1 := by
  obtain ⟨_, hnodup, ha01, ha12, ha23, ⟨h12, hm12⟩, _⟩ := isKiersteadPath_quad_iff.mp hK
  obtain ⟨hv01, hv02, hv03, _, hv13, hv23⟩ := nodup_quad_ne hnodup
  have helem3 := (hK.take (k := 3) (by decide)).isElementary_triple hc2 hφ
  obtain ⟨hd13, _, hγ₁_not3⟩ := case1_disjoint hc2 hφ hK (h₁₂ := h12) hγ₂_v₁
  have hd01 := helem3 (by simp) (by simp) hv01
  rw [Set.inter_union_distrib_left, hd13.symm.inter_eq, Set.union_empty]
  refine (Set.ncard_le_one (Set.toFinite _)).mpr fun α ⟨hα3, hα0⟩ β ⟨hβ3, hβ0⟩ ↦ ?_
  by_contra hαβ
  set γ₁ := φ.get v₁ v₂ h12
  set γ₂ := φ.get v₂ v₃ h₂₃
  have hγ₁_ne_γ₂ : γ₁ ≠ γ₂ := fun heq ↦ hv13 (isProperEdgeColoring_iff_forall_adj.mp hφ
    v₂ v₁ v₃ h12.symm h₂₃ ((EdgeLabeling.get_comm v₁ v₂ h12.symm).trans heq))
  have hγ₁_ne_α : γ₁ ≠ α := fun h ↦ hγ₁_not3 (h ▸ hα3)
  have hγ₁_ne_β : γ₁ ≠ β := fun h ↦ hγ₁_not3 (h ▸ hβ3)
  have hγ₂_ne_α : γ₂ ≠ α := fun h ↦ Set.disjoint_left.mp hd01 hα0 (h ▸ hγ₂_v₁)
  have hγ₂_ne_β : γ₂ ≠ β := fun h ↦ Set.disjoint_left.mp hd01 hβ0 (h ▸ hγ₂_v₁)
  let φ₀ := shiftUncoloredEdge ha12 hv02 φ
  have hφ₀ : (G.deleteEdges {s(v₁, v₂)}).IsProperEdgeColoring φ₀ := hφ.shiftUncoloredEdge hm12
  have h01_0 := adj_deleteEdges_singleton_left_of_ne ha01 hv02
  have h23_0 := adj_deleteEdges_singleton_of_ne ha23 hv13
  have h01_0_col : φ₀.get v₀ v₁ h01_0 = γ₁ := shiftUncoloredEdge_get_ab ha12 hv02 φ h01_0
  have h23_0_col : φ₀.get v₂ v₃ h23_0 = γ₂ :=
    shiftUncoloredEdge_get_of_ne ha12 hv02 φ h23_0 (deleteEdges_adj.mp h₂₃).2
  have hm0_0 := missingColorSet_shiftUncoloredEdge_left ha01 ha12 hv02 φ
  have hm0_1 := missingColorSet_shiftUncoloredEdge_mid ha01 ha12 hv02 φ
  have hm0_2 : φ₀.missingColorSet v₂ = insert γ₁ (φ.missingColorSet v₂) :=
    hφ.missingColorSet_shiftUncoloredEdge_right
  have hm0_3 := missingColorSet_shiftUncoloredEdge_of_ne ha12 hv02 φ
    hv03.symm hv13.symm hv23.symm
  have hα_00 : α ∈ φ₀.missingColorSet v₀ := by rw [hm0_0]; exact ⟨hα0, Ne.symm hγ₁_ne_α⟩
  have hβ_00 : β ∈ φ₀.missingColorSet v₀ := by rw [hm0_0]; exact ⟨hβ0, Ne.symm hγ₁_ne_β⟩
  have hγ₁_n00 : γ₁ ∉ φ₀.missingColorSet v₀ := fun h ↦ by rw [hm0_0] at h; exact h.2 rfl
  have hγ₂_n00 : γ₂ ∉ φ₀.missingColorSet v₀ := fun h ↦
    Set.disjoint_left.mp hd01 (hm0_0 ▸ h).1 hγ₂_v₁
  have hγ₁_n01 : γ₁ ∉ φ₀.missingColorSet v₁ := fun h ↦ EdgeLabeling.mem_missingColorSet_iff.mp h
    (h01_0_col ▸ (EdgeLabeling.get_comm v₀ v₁ h01_0.symm ▸
      φ₀.mem_incidentColorSet_of_adj h01_0.symm))
  have hα_n01 : α ∉ φ₀.missingColorSet v₁ := fun h ↦ Set.disjoint_left.mp hd01 hα0 (hm0_1 ▸ h)
  have hβ_n01 : β ∉ φ₀.missingColorSet v₁ := fun h ↦ Set.disjoint_left.mp hd01 hβ0 (hm0_1 ▸ h)
  have hF₀ := isMultifan_v2_of_mem_missingColorSet ha12 ha23 hv13
    (h₂₃ := h23_0) (by rw [h23_0_col, hm0_1]; exact hγ₂_v₁)
  -- Step (i): swap (γ₁, α) at v₀
  obtain ⟨hnot1_2, hnot1_3⟩ := not_areKempeLinked_of_isMultifan hF₀ hc2 hφ₀
    (hm0_2 ▸ Set.mem_insert _ _) (by simp) (hm0_3 ▸ hα3) hv02 hv03 (Or.inr hα_00)
  let φ₁ := φ₀.kempeSwap γ₁ α v₀
  have hφ₁ : (G.deleteEdges {s(v₁, v₂)}).IsProperEdgeColoring φ₁ := hφ₀.kempeSwap
  have hm1_1 : φ₁.missingColorSet v₁ = φ₀.missingColorSet v₁ :=
    missingColorSet_kempeSwap_eq_of_notMem hγ₁_n01 hα_n01
  have hm1_2 := φ₀.missingColorSet_kempeSwap_of_not_areKempeLinked hnot1_2
  have hm1_3 := φ₀.missingColorSet_kempeSwap_of_not_areKempeLinked hnot1_3
  have h01_1_col : φ₁.get v₀ v₁ h01_0 = α := by
    rw [φ₀.kempeSwap_get_of_areKempeLinked (.refl φ₀ γ₁ α v₀) h01_0, h01_0_col,
      Equiv.swap_apply_left]
  have h23_1_col : φ₁.get v₂ v₃ h23_0 = γ₂ := by
    rw [φ₀.kempeSwap_get_of_not_areKempeLinked hnot1_2 h23_0, h23_0_col]
  have hγ₁_10 : γ₁ ∈ φ₁.missingColorSet v₀ := by
    rw [φ₀.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ₀ γ₁ α v₀),
      Equiv.swap_apply_left]; exact hα_00
  have hβ_10 : β ∈ φ₁.missingColorSet v₀ :=
    (φ₀.mem_missingColorSet_kempeSwap_of_ne v₀ v₀ hγ₁_ne_β.symm (Ne.symm hαβ)).mpr hβ_00
  have hγ₂_n10 : γ₂ ∉ φ₁.missingColorSet v₀ := fun h ↦
    hγ₂_n00 ((φ₀.mem_missingColorSet_kempeSwap_of_ne v₀ v₀ hγ₁_ne_γ₂.symm hγ₂_ne_α).mp h)
  have hF₁ := isMultifan_v2_of_mem_missingColorSet ha12 ha23 hv13
    (h₂₃ := h23_0) (by rw [h23_1_col, hm1_1, hm0_1]; exact hγ₂_v₁)
  -- Step (ii): swap (γ₁, γ₂) at v₀
  obtain ⟨hnot2_2, hnot2_1⟩ := not_areKempeLinked_of_isMultifan (r := v₂) (u := v₁) (x := v₀)
    hF₁ hc2 hφ₁ (hm1_2 ▸ hm0_2 ▸ Set.mem_insert _ _) (by simp) (hm1_1 ▸ hm0_1 ▸ hγ₂_v₁)
    hv02 hv01 (Or.inl hγ₁_10)
  have hnot2_3 : ¬ φ₁.AreKempeLinked γ₁ γ₂ v₀ v₃ := fun h ↦ hnot2_2
    (h.trans (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨h23_0, Or.inr h23_1_col⟩).symm.reachable))
  let φ₂ := φ₁.kempeSwap γ₁ γ₂ v₀
  have hφ₂ : (G.deleteEdges {s(v₁, v₂)}).IsProperEdgeColoring φ₂ := hφ₁.kempeSwap
  have hm2_1 := φ₁.missingColorSet_kempeSwap_of_not_areKempeLinked hnot2_1
  have hm2_2 := φ₁.missingColorSet_kempeSwap_of_not_areKempeLinked hnot2_2
  have hm2_3 := φ₁.missingColorSet_kempeSwap_of_not_areKempeLinked hnot2_3
  have h01_2_col : φ₂.get v₀ v₁ h01_0 = α := by
    rw [EdgeLabeling.get_comm, φ₁.kempeSwap_get_of_not_areKempeLinked hnot2_1 h01_0.symm,
      EdgeLabeling.get_comm, h01_1_col]
  have h23_2_col : φ₂.get v₂ v₃ h23_0 = γ₂ := by
    rw [φ₁.kempeSwap_get_of_not_areKempeLinked hnot2_2 h23_0, h23_1_col]
  have hγ₂_20 : γ₂ ∈ φ₂.missingColorSet v₀ := by
    rw [φ₁.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ₁ γ₁ γ₂ v₀),
      Equiv.swap_apply_right]; exact hγ₁_10
  have hβ_20 : β ∈ φ₂.missingColorSet v₀ :=
    (φ₁.mem_missingColorSet_kempeSwap_of_ne v₀ v₀ hγ₁_ne_β.symm hγ₂_ne_β.symm).mpr hβ_10
  have hF₂ := isMultifan_v2_of_mem_missingColorSet ha12 ha23 hv13
    (h₂₃ := h23_0) (by rw [h23_2_col, hm2_1, hm1_1, hm0_1]; exact hγ₂_v₁)
  -- Step (iii): swap (γ₁, β) at v₀
  obtain ⟨hnot3_2, hnot3_3⟩ := not_areKempeLinked_of_isMultifan hF₂ hc2 hφ₂
    (hm2_2 ▸ hm1_2 ▸ hm0_2 ▸ Set.mem_insert _ _) (by simp) (hm2_3 ▸ hm1_3 ▸ hm0_3 ▸ hβ3)
    hv02 hv03 (Or.inr hβ_20)
  let φ₃ := φ₂.kempeSwap γ₁ β v₀
  have hφ₃ : (G.deleteEdges {s(v₁, v₂)}).IsProperEdgeColoring φ₃ := hφ₂.kempeSwap
  have hm3_1 : φ₃.missingColorSet v₁ = φ₂.missingColorSet v₁ :=
    missingColorSet_kempeSwap_eq_of_notMem (hm2_1 ▸ hm1_1 ▸ hγ₁_n01) (hm2_1 ▸ hm1_1 ▸ hβ_n01)
  have hm3_2 := φ₂.missingColorSet_kempeSwap_of_not_areKempeLinked hnot3_2
  have hm3_3 := φ₂.missingColorSet_kempeSwap_of_not_areKempeLinked hnot3_3
  have h01_3_col : φ₃.get v₀ v₁ h01_0 = α := by
    rw [φ₂.kempeSwap_get_of_ne (h01_2_col ▸ hγ₁_ne_α.symm) (h01_2_col ▸ hαβ), h01_2_col]
  have h23_3_col : φ₃.get v₂ v₃ h23_0 = γ₂ := by
    rw [φ₂.kempeSwap_get_of_not_areKempeLinked hnot3_2 h23_0, h23_2_col]
  have hγ₁_30 : γ₁ ∈ φ₃.missingColorSet v₀ := by
    rw [φ₂.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ₂ γ₁ β v₀),
      Equiv.swap_apply_left]; exact hβ_20
  have hγ₂_30 : γ₂ ∈ φ₃.missingColorSet v₀ :=
    (φ₂.mem_missingColorSet_kempeSwap_of_ne v₀ v₀ hγ₁_ne_γ₂.symm hγ₂_ne_β).mpr hγ₂_20
  have hF₃ := isMultifan_v2_of_mem_missingColorSet ha12 ha23 hv13
    (h₂₃ := h23_0) (by rw [h23_3_col, hm3_1, hm2_1, hm1_1, hm0_1]; exact hγ₂_v₁)
  -- Step (iv): swap (γ₁, α) at v₂
  obtain ⟨hnot4_0, _⟩ := not_areKempeLinked_of_isMultifan (r := v₂) (u := v₃) (x := v₀)
    hF₃ hc2 hφ₃ (hm3_2 ▸ hm2_2 ▸ hm1_2 ▸ hm0_2 ▸ Set.mem_insert _ _) (by simp)
    (hm3_3 ▸ hm2_3 ▸ hm1_3 ▸ hm0_3 ▸ hα3) hv02 hv03 (Or.inl hγ₁_30)
  have hnot4_20 : ¬ φ₃.AreKempeLinked γ₁ α v₂ v₀ := fun h ↦ hnot4_0 h.symm
  have hlink3_01 : φ₃.AreKempeLinked γ₁ α v₀ v₁ := areKempeLinked_iff.mpr
    (kempeGraph_adj.mpr ⟨h01_0, Or.inr h01_3_col⟩).reachable
  have hnot4_21 : ¬ φ₃.AreKempeLinked γ₁ α v₂ v₁ := fun h ↦ hnot4_20 (h.trans hlink3_01.symm)
  let φ₄ := φ₃.kempeSwap γ₁ α v₂
  have hφ₄ : (G.deleteEdges {s(v₁, v₂)}).IsProperEdgeColoring φ₄ := hφ₃.kempeSwap
  have h01_4_col : φ₄.get v₀ v₁ h01_0 = α := by
    rw [φ₃.kempeSwap_get_of_not_areKempeLinked hnot4_20 h01_0, h01_3_col]
  have hγ₂_40 : γ₂ ∈ φ₄.missingColorSet v₀ :=
    (φ₃.missingColorSet_kempeSwap_of_not_areKempeLinked hnot4_20).symm ▸ hγ₂_30
  have hγ₂_41 : γ₂ ∈ φ₄.missingColorSet v₁ := by
    rw [φ₃.missingColorSet_kempeSwap_of_not_areKempeLinked hnot4_21, hm3_1, hm2_1, hm1_1, hm0_1]
    exact hγ₂_v₁
  have hα_42 : α ∈ φ₄.missingColorSet v₂ := by
    rw [φ₃.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ₃ γ₁ α v₂),
      Equiv.swap_apply_right, hm3_2, hm2_2, hm1_2, hm0_2]; exact Set.mem_insert _ _
  classical
  let χ : G.EdgeLabeling (Fin G.maxDegree) := EdgeLabeling.mk
    (fun u v huv ↦ if s(u, v) = s(v₀, v₁) then γ₂ else if h12 : s(u, v) = s(v₁, v₂) then α
      else φ₄.get u v (deleteEdges_adj.mpr ⟨huv, h12⟩))
    (fun u v huv ↦ by
      have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
      by_cases h1 : s(u, v) = s(v₀, v₁)
      · simp [hswap, h1]
      · by_cases h2 : s(u, v) = s(v₁, v₂)
        · simp [hswap, h2]
        · simp only [hswap, h1, h2, ↓reduceIte, ↓reduceDIte]; exact EdgeLabeling.get_comm u v _)
  have hχ : G.IsProperEdgeColoring χ := by
    rw [isProperEdgeColoring_iff_forall_adj]; intro u w₁ w₂ hw₁ hw₂ hcol
    change χ.get u w₁ hw₁ = χ.get u w₂ hw₂ at hcol; simp only [χ, EdgeLabeling.get_mk] at hcol
    have h_diff_01 : ∀ w (hw : G.Adj u w) (hne12 : s(u, w) ≠ s(v₁, v₂)) {z}
        (_ : s(u, z) = s(v₀, v₁)), γ₂ ≠ φ₄.get u w (deleteEdges_adj.mpr ⟨hw, hne12⟩) := by
      intro w hw hne12 z huz heq
      have hmem_inc := heq.symm ▸ φ₄.mem_incidentColorSet_of_adj (deleteEdges_adj.mpr ⟨hw, hne12⟩)
      rcases Sym2.mem_iff.mp (huz ▸ Sym2.mem_mk_left u z) with rfl | rfl
      exacts [EdgeLabeling.mem_missingColorSet_iff.mp hγ₂_40 hmem_inc,
        EdgeLabeling.mem_missingColorSet_iff.mp hγ₂_41 hmem_inc]
    have h_diff_12 : ∀ w (hw : G.Adj u w) (hne01 : s(u, w) ≠ s(v₀, v₁))
        (hne12 : s(u, w) ≠ s(v₁, v₂)) {z} (_ : s(u, z) = s(v₁, v₂)),
        α ≠ φ₄.get u w (deleteEdges_adj.mpr ⟨hw, hne12⟩) := by
      intro w hw hne01 hne12 z huz heq
      have hadj_del : (G.deleteEdges {s(v₁, v₂)}).Adj u w := deleteEdges_adj.mpr ⟨hw, hne12⟩
      rcases Sym2.mem_iff.mp (huz ▸ Sym2.mem_mk_left u z) with huv₁ | huv₂ <;> subst u
      · have hba_col : φ₄.get v₁ v₀ h01_0.symm = α :=
          (EdgeLabeling.get_comm v₀ v₁ h01_0.symm).trans h01_4_col
        have hw0 : w = v₀ := isProperEdgeColoring_iff_forall_adj.mp hφ₄ v₁ w v₀
          hadj_del h01_0.symm (heq.symm.trans hba_col.symm)
        exact hne01 (hw0 ▸ Sym2.eq_swap)
      · exact EdgeLabeling.mem_missingColorSet_iff.mp hα_42
          (heq.symm ▸ φ₄.mem_incidentColorSet_of_adj hadj_del)
    by_cases h1_01 : s(u, w₁) = s(v₀, v₁) <;> by_cases h2_01 : s(u, w₂) = s(v₀, v₁)
    · rcases Sym2.eq_iff.mp (h1_01.trans h2_01.symm) with ⟨_, hw⟩ | ⟨_, hw⟩
      exacts [hw, False.elim (G.loopless.irrefl u (hw ▸ hw₁))]
    · simp only [h1_01, ↓reduceIte, h2_01] at hcol; split_ifs at hcol with h2_12
      exacts [False.elim (hγ₂_ne_α hcol), False.elim (h_diff_01 w₂ hw₂ h2_12 h1_01 hcol)]
    · simp only [h1_01, ↓reduceIte, h2_01] at hcol; split_ifs at hcol with h1_12
      exacts [False.elim (hγ₂_ne_α hcol.symm),
        False.elim (h_diff_01 w₁ hw₁ h1_12 h2_01 hcol.symm)]
    · simp only [h1_01, ↓reduceIte, h2_01] at hcol; split_ifs at hcol with h1_12 h2_12 h2_12
      · rcases Sym2.eq_iff.mp (h1_12.trans h2_12.symm) with ⟨_, hw⟩ | ⟨_, hw⟩
        exacts [hw, False.elim (G.loopless.irrefl u (hw ▸ hw₁))]
      · exact False.elim (h_diff_12 w₂ hw₂ h2_01 h2_12 h1_12 hcol)
      · exact False.elim (h_diff_12 w₁ hw₁ h1_01 h1_12 h2_12 hcol.symm)
      · exact isProperEdgeColoring_iff_forall_adj.mp hφ₄ u w₁ w₂ _ _ hcol
  exact (isClassTwo_iff_not_colorable_lineGraph.mp hc2)
    (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨χ, hχ⟩)

private lemma subcase21_reduction (hc2 : G.IsClassTwo) {v₀ v₁ v₂ v₃ : V}
    {φ : (G.deleteEdges {s(v₀, v₁)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(v₀, v₁)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃])
    {h₂₃ : (G.deleteEdges {s(v₀, v₁)}).Adj v₂ v₃}
    (hγ₂_v₀ : φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₀)
    {δ : Fin G.maxDegree} (hδ1 : δ ∈ φ.missingColorSet v₁)
    (hnot_02 : ¬ φ.AreKempeLinked δ (φ.get v₂ v₃ h₂₃) v₀ v₂) :
    (min (G.degree v₁) (G.degree v₂) < G.maxDegree →
      φ.IsElementary ({v₀, v₁, v₂, v₃} : Set V)) ∧
    (φ.missingColorSet v₃ ∩ (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁)).ncard ≤ 1 := by
  obtain ⟨_, hnodup, ha01, ha12, ha23, ⟨h12, hm12⟩, _⟩ := isKiersteadPath_quad_iff.mp hK
  obtain ⟨hv01, hv02, hv03, _, hv13, _⟩ := nodup_quad_ne hnodup
  have helem3 := (hK.take (k := 3) (by decide)).isElementary_triple hc2 hφ
  have hF := isKiersteadPath_triple_iff.mp (hK.take (k := 3) (by decide))
  set γ₁ := φ.get v₁ v₂ h12
  set γ₂ := φ.get v₂ v₃ h₂₃
  have hlink_01 := (hF.areKempeLinked hc2 hφ δ hδ1 v₀ (by simp) γ₂ hγ₂_v₀).2.symm
  have hnot_03 : ¬ φ.AreKempeLinked δ γ₂ v₀ v₃ := fun h ↦
    hnot_02 (h.trans (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨h₂₃, Or.inr rfl⟩).symm.reachable))
  have hγ₁_ne_δ : γ₁ ≠ δ := fun h ↦
    Set.disjoint_left.mp (helem3 (by simp) (by simp) hv01) hm12 (h ▸ hδ1)
  have hγ₁_ne_γ₂ : γ₁ ≠ γ₂ := fun heq ↦ hv13 (isProperEdgeColoring_iff_forall_adj.mp hφ
    v₂ v₁ v₃ h12.symm h₂₃ ((EdgeLabeling.get_comm v₁ v₂ h12.symm).trans heq))
  let φ' := φ.kempeSwap δ γ₂ v₀
  have hcol'_12 := φ.kempeSwap_get_of_ne (x := v₀) hγ₁_ne_δ hγ₁_ne_γ₂ (h := h12)
  have hcol'_23 := φ.kempeSwap_get_of_not_areKempeLinked hnot_02 h₂₃
  have hm'_0 : γ₁ ∈ φ'.missingColorSet v₀ :=
    (φ.mem_missingColorSet_kempeSwap_of_ne v₀ v₀ hγ₁_ne_δ hγ₁_ne_γ₂).mpr hm12
  have hm'_1 : γ₂ ∈ φ'.missingColorSet v₁ := by
    rw [φ.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_01, Equiv.swap_apply_right]
    exact hδ1
  have hm'_2 := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_02
  have hm'_3 := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_03
  have hunion : φ'.missingColorSet v₀ ∪ φ'.missingColorSet v₁ =
      φ.missingColorSet v₀ ∪ φ.missingColorSet v₁ := by
    ext c; simp only [Set.mem_union]
    rw [φ.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ δ γ₂ v₀),
      φ.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_01]
    by_cases hcδ : c = δ
    · subst hcδ; rw [Equiv.swap_apply_left]; exact ⟨fun _ ↦ Or.inr hδ1, fun _ ↦ Or.inl hγ₂_v₀⟩
    · by_cases hcγ : c = γ₂
      · subst hcγ; rw [Equiv.swap_apply_right]; exact ⟨fun _ ↦ Or.inl hγ₂_v₀, fun _ ↦ Or.inr hδ1⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hcδ hcγ]
  have hK' : φ'.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃] :=
    isKiersteadPath_quad_iff.mpr ⟨rfl, hnodup, ha01, ha12, ha23,
      ⟨h12, hcol'_12 ▸ hm'_0⟩, ⟨h₂₃, Or.inr (hcol'_23 ▸ hm'_1)⟩⟩
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have helem' := case1_isElementary hc2 hφ.kempeSwap hK' (h₂₃ := h₂₃) (hcol'_23 ▸ hm'_1) hmin
    have hd_01_3 : Disjoint (φ.missingColorSet v₃)
        (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁) := by
      rw [← hunion, ← hm'_3]
      exact Set.disjoint_union_right.mpr
        ⟨helem' (by simp) (by simp) hv03.symm, helem' (by simp) (by simp) hv13.symm⟩
    exact isElementary_quad_of_triple helem3 (hd_01_3.mono_right Set.subset_union_left).symm
      (hd_01_3.mono_right Set.subset_union_right).symm
      (by rw [← hm'_2, ← hm'_3]; exact helem' (by simp) (by simp) (by tauto))
  · rw [← hm'_3, ← hunion]
    exact case1_ncard_le_one hc2 hφ.kempeSwap hK' (h₂₃ := h₂₃) (hcol'_23 ▸ hm'_1)

private lemma subcase22_swap_reduces (hc2 : G.IsClassTwo) {v₀ v₁ v₂ v₃ : V}
    {φ : (G.deleteEdges {s(v₀, v₁)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(v₀, v₁)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃])
    {h₂₃ : (G.deleteEdges {s(v₀, v₁)}).Adj v₂ v₃}
    (hγ₂_v₀ : φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₀)
    {δ μ : Fin G.maxDegree} (hδ1 : δ ∈ φ.missingColorSet v₁)
    (hμ3 : μ ∈ φ.missingColorSet v₃) (hγ₂_ne_μ : φ.get v₂ v₃ h₂₃ ≠ μ)
    (hnot_31 : ¬ φ.AreKempeLinked δ μ v₃ v₁)
    (hm0_eq : (φ.kempeSwap δ μ v₃).missingColorSet v₀ = φ.missingColorSet v₀) :
    let ψ := φ.kempeSwap δ μ v₃
    (G.deleteEdges {s(v₀, v₁)}).IsProperEdgeColoring ψ ∧
    ψ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃] ∧
    ψ.get v₂ v₃ h₂₃ ∈ ψ.missingColorSet v₀ ∧
    δ ∈ ψ.missingColorSet v₁ ∧ δ ∈ ψ.missingColorSet v₃ ∧
    ¬ ψ.AreKempeLinked δ (ψ.get v₂ v₃ h₂₃) v₀ v₂ := by
  obtain ⟨_, hnodup, ha01, ha12, ha23, ⟨h12, hm12⟩, _⟩ := isKiersteadPath_quad_iff.mp hK
  obtain ⟨hv01, _, hv03, _, hv13, _⟩ := nodup_quad_ne hnodup
  have helem3 := (hK.take (k := 3) (by decide)).isElementary_triple hc2 hφ
  set γ₁ := φ.get v₁ v₂ h12
  set γ₂ := φ.get v₂ v₃ h₂₃
  have hγ₂_ne_δ : γ₂ ≠ δ := fun h ↦
    Set.disjoint_left.mp (helem3 (by simp) (by simp) hv01) hγ₂_v₀ (h ▸ hδ1)
  let ψ := φ.kempeSwap δ μ v₃
  have h12_col := φ.kempeSwap_get_of_not_areKempeLinked hnot_31 h12
  have h23_col := φ.kempeSwap_get_of_ne (x := v₃) hγ₂_ne_δ hγ₂_ne_μ (h := h₂₃)
  have hm1_eq := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_31
  have hδ3' : δ ∈ ψ.missingColorSet v₃ := by
    rw [φ.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl φ δ μ v₃),
      Equiv.swap_apply_left]; exact hμ3
  have hK' : ψ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃] :=
    isKiersteadPath_quad_iff.mpr ⟨rfl, hnodup, ha01, ha12, ha23,
      ⟨h12, by rw [h12_col, hm0_eq]; exact hm12⟩,
      ⟨h₂₃, Or.inl (by rw [h23_col, hm0_eq]; exact hγ₂_v₀)⟩⟩
  have hF' := isKiersteadPath_triple_iff.mp (hK'.take (k := 3) (by decide))
  have hlink_10 := (hF'.areKempeLinked hc2 hφ.kempeSwap δ (hm1_eq ▸ hδ1) v₀ (by simp) γ₂
    (hm0_eq ▸ hγ₂_v₀)).2
  have hnot_30' := (hφ.kempeSwap.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet
    hv01.symm hlink_10 (Or.inl (hm1_eq ▸ hδ1)) (Or.inr (hm0_eq ▸ hγ₂_v₀))
    hv13.symm hv03.symm (Or.inl hδ3')).2
  have hnot_02' : ¬ ψ.AreKempeLinked δ γ₂ v₀ v₂ := fun h ↦ hnot_30'
    ((areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨h₂₃, Or.inr h23_col⟩).symm.reachable).trans
      h.symm)
  refine ⟨hφ.kempeSwap, hK', by rw [h23_col, hm0_eq]; exact hγ₂_v₀, hm1_eq ▸ hδ1, hδ3', ?_⟩
  change ¬ ψ.AreKempeLinked δ (ψ.get v₂ v₃ h₂₃) v₀ v₂; rw [h23_col]; exact hnot_02'

private lemma case2_four_thm (hc2 : G.IsClassTwo) {v₀ v₁ v₂ v₃ : V}
    {φ : (G.deleteEdges {s(v₀, v₁)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(v₀, v₁)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(v₀, v₁) [v₀, v₁, v₂, v₃])
    {h₂₃ : (G.deleteEdges {s(v₀, v₁)}).Adj v₂ v₃}
    (hγ₂_v₀ : φ.get v₂ v₃ h₂₃ ∈ φ.missingColorSet v₀) :
    (min (G.degree v₁) (G.degree v₂) < G.maxDegree →
      φ.IsElementary ({v₀, v₁, v₂, v₃} : Set V)) ∧
    (φ.missingColorSet v₃ ∩ (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁)).ncard ≤ 1 := by
  by_cases hsub : ∃ δ ∈ φ.missingColorSet v₁, ¬ φ.AreKempeLinked δ (φ.get v₂ v₃ h₂₃) v₀ v₂
  · obtain ⟨δ, hδ1, hnot_02⟩ := hsub; exact subcase21_reduction hc2 hφ hK hγ₂_v₀ hδ1 hnot_02
  · push Not at hsub
    obtain ⟨_, hnodup, ha01, _, _, _, _⟩ := isKiersteadPath_quad_iff.mp hK
    obtain ⟨hv01, hv02, hv03, hv12, hv13, hv23⟩ := nodup_quad_ne hnodup
    have hK3 := hK.take (k := 3) (by decide)
    have helem3 := hK3.isElementary_triple hc2 hφ
    have hF := isKiersteadPath_triple_iff.mp hK3
    set γ₂ := φ.get v₂ v₃ h₂₃
    have hd13 : Disjoint (φ.missingColorSet v₁) (φ.missingColorSet v₃) := by
      refine Set.disjoint_left.mpr fun δ hδ1 hδ3 ↦ ?_
      have hlink01 := (hF.areKempeLinked hc2 hφ δ hδ1 v₀ (by simp) γ₂ hγ₂_v₀).2.symm
      have hlink03 := (hsub δ hδ1).trans
        (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨h₂₃, Or.inr rfl⟩).reachable)
      exact (hφ.not_areKempeLinked_both_of_mem_missingColorSet hv01 hv03 hv13
        (Or.inr hγ₂_v₀) (Or.inl hδ1) (Or.inl hδ3)).elim (· hlink01) (· hlink03)
    have hδ_ex : (φ.missingColorSet v₁).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp
      (by rw [hφ.ncard_missingColorSet_deleteEdges_right ha01]; omega)
    obtain ⟨δ, hδ1⟩ := hδ_ex
    have hd23 : Disjoint (φ.missingColorSet v₂) (φ.missingColorSet v₃) := by
      refine Set.disjoint_left.mpr fun η hη2 hη3 ↦ ?_
      have hdeg2 : G.degree v₂ < G.maxDegree := by
        have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨η, hη2⟩
        rw [hφ.ncard_missingColorSet_deleteEdges_of_ne hv02.symm hv12.symm] at hpos; omega
      have hγ₂_ne_η : γ₂ ≠ η := fun heq ↦ EdgeLabeling.mem_missingColorSet_iff.mp hη2
        (heq ▸ φ.mem_incidentColorSet_of_adj h₂₃)
      obtain ⟨hnot_31, _⟩ := not_areKempeLinked_of_isMultifan (r := v₁) (u := v₂) (x := v₃)
        hF hc2 hφ hδ1 (by simp) hη2 hv13.symm hv23.symm (Or.inr hη3)
      have hδ_n0 : δ ∉ φ.missingColorSet v₀ := fun h ↦
        Set.disjoint_left.mp (helem3 (by simp) (by simp) hv01) h hδ1
      have hη_n0 : η ∉ φ.missingColorSet v₀ := fun h ↦
        Set.disjoint_left.mp (helem3 (by simp) (by simp) hv02) h hη2
      obtain ⟨hψ, hK', hγ₂_0', hδ1', hδ3', hnot_02'⟩ := subcase22_swap_reduces hc2 hφ hK hγ₂_v₀
        hδ1 hη3 hγ₂_ne_η hnot_31 (missingColorSet_kempeSwap_eq_of_notMem hδ_n0 hη_n0)
      have helem' := (subcase21_reduction hc2 hψ hK' hγ₂_0' hδ1' hnot_02').1
        (min_lt_of_right_lt hdeg2)
      exact Set.disjoint_left.mp (helem' (by simp) (by simp) hv13) hδ1' hδ3'
    have hα_case : ∀ α ∈ φ.missingColorSet v₀ ∩ φ.missingColorSet v₃,
        (min (G.degree v₁) (G.degree v₂) < G.maxDegree → False) ∧
        ∀ β ∈ φ.missingColorSet v₀ ∩ φ.missingColorSet v₃, β = α := by
      intro α ⟨hα0, hα3⟩
      have hγ₂_ne_α : γ₂ ≠ α := fun heq ↦ EdgeLabeling.mem_missingColorSet_iff.mp hα3
        (heq ▸ (show φ.get v₂ v₃ h₂₃ ∈ φ.incidentColorSet v₃ from
          EdgeLabeling.get_comm v₃ v₂ h₂₃ ▸ φ.mem_incidentColorSet_of_adj h₂₃.symm))
      obtain ⟨hnot_31, hnot_30⟩ := not_areKempeLinked_of_isMultifan (r := v₁) (u := v₀) (x := v₃)
        hF hc2 hφ hδ1 (by simp) hα0 hv13.symm hv03.symm (Or.inr hα3)
      have hm0_eq := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_30
      obtain ⟨hψ, hK', hγ₂_0', hδ1', hδ3', hnot_02'⟩ :=
        subcase22_swap_reduces hc2 hφ hK hγ₂_v₀ hδ1 hα3 hγ₂_ne_α hnot_31 hm0_eq
      have hsub21 := subcase21_reduction hc2 hψ hK' hγ₂_0' hδ1' hnot_02'
      refine ⟨fun hmin ↦ Set.disjoint_left.mp (hsub21.1 hmin (by simp) (by simp) hv13) hδ1' hδ3',
        fun β ⟨hβ0, hβ3⟩ ↦ ?_⟩
      by_contra hβα
      have hβ_ne_δ : β ≠ δ := fun heq ↦
        Set.disjoint_left.mp (helem3 (by simp) (by simp) hv01) hβ0 (heq ▸ hδ1)
      have hβ3' : β ∈ (φ.kempeSwap δ α v₃).missingColorSet v₃ :=
        (φ.mem_missingColorSet_kempeSwap_of_ne v₃ v₃ hβ_ne_δ hβα).mpr hβ3
      have hpair_sub : ({δ, β} : Set (Fin G.maxDegree)) ⊆
          (φ.kempeSwap δ α v₃).missingColorSet v₃ ∩
            ((φ.kempeSwap δ α v₃).missingColorSet v₀ ∪
              (φ.kempeSwap δ α v₃).missingColorSet v₁) := by
        intro c hc; rcases Set.mem_insert_iff.mp hc with rfl | hc'
        · exact ⟨hδ3', Or.inr hδ1'⟩
        · rw [Set.mem_singleton_iff.mp hc']; exact ⟨hβ3', Or.inl (hm0_eq ▸ hβ0)⟩
      have htwo : 2 ≤ ({δ, β} : Set (Fin G.maxDegree)).ncard := by
        rw [Set.ncard_pair hβ_ne_δ.symm]
      have hle := (Set.ncard_le_ncard hpair_sub (Set.toFinite _)).trans hsub21.2
      omega
    refine ⟨fun hmin ↦ isElementary_quad_of_triple helem3
      (Set.disjoint_left.mpr fun α hα0 hα3 ↦ (hα_case α ⟨hα0, hα3⟩).1 hmin) hd13 hd23, ?_⟩
    rw [Set.inter_union_distrib_left, hd13.symm.inter_eq, Set.union_empty,
      Set.ncard_le_one (Set.toFinite _)]
    exact fun α hα β hβ ↦ (hα_case β ⟨hβ.2, hβ.1⟩).2 α ⟨hα.2, hα.1⟩

/-- **Four-Vertex Kierstead Path Theorem (elementarity).** In a finite Class 2 simple graph `G`,
if `φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)` is a proper edge coloring and
`[v₀, v₁, v₂, v₃]` is a `4`-vertex Kierstead path with
`min (G.degree v₁) (G.degree v₂) < G.maxDegree`, then `{v₀, v₁, v₂, v₃}` is `φ`-elementary. -/
theorem IsKiersteadPath.isElementary_of_min_degree_lt {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hc2 : G.IsClassTwo) (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {v₀ v₁ v₂ v₃ : V}
    (hK : φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃])
    (hmin : min (G.degree v₁) (G.degree v₂) < G.maxDegree) :
    φ.IsElementary ({v₀, v₁, v₂, v₃} : Set V) := by
  obtain ⟨rfl, _, _, _, _, _, h23, hm23⟩ := isKiersteadPath_quad_iff.mp hK
  rcases hm23 with hγ₂_v₀ | hγ₂_v₁
  · exact (case2_four_thm hc2 hφ hK hγ₂_v₀).1 hmin
  · exact case1_isElementary hc2 hφ hK hγ₂_v₁ hmin

/-- **Four-Vertex Kierstead Path Theorem (list-membership set form).** Variant of
`IsKiersteadPath.isElementary_of_min_degree_lt` phrased over `{w | w ∈ [v₀, v₁, v₂, v₃]}`. -/
theorem IsKiersteadPath.isElementary_setOf_mem_of_min_degree_lt {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hc2 : G.IsClassTwo) (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {v₀ v₁ v₂ v₃ : V}
    (hK : φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃])
    (hmin : min (G.degree v₁) (G.degree v₂) < G.maxDegree) :
    φ.IsElementary {w | w ∈ [v₀, v₁, v₂, v₃]} := by
  have hset : ({w : V | w ∈ [v₀, v₁, v₂, v₃]} : Set V) = {v₀, v₁, v₂, v₃} := by ext w; simp
  exact hset ▸ hK.isElementary_of_min_degree_lt hc2 hφ hmin

/-- **Four-Vertex Kierstead Path Theorem (missing-color intersection bound).** In a finite Class 2
simple graph `G`, for any proper `G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {e}` and any
`4`-vertex Kierstead path `[v₀, v₁, v₂, v₃]`,
`(φ.missingColorSet v₃ ∩ (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁)).ncard ≤ 1`. -/
theorem IsKiersteadPath.ncard_missingColorSet_inter_le_one {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hc2 : G.IsClassTwo) (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {v₀ v₁ v₂ v₃ : V}
    (hK : φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃]) :
    (φ.missingColorSet v₃ ∩ (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁)).ncard ≤ 1 := by
  obtain ⟨rfl, _, _, _, _, _, h23, hm23⟩ := isKiersteadPath_quad_iff.mp hK
  rcases hm23 with hγ₂_v₀ | hγ₂_v₁
  · exact (case2_four_thm hc2 hφ hK hγ₂_v₀).2
  · exact case1_ncard_le_one hc2 hφ hK hγ₂_v₁

end KiersteadFour

end EdgeLabeling

/-! ### Concrete 4-vertex Kierstead benchmark witness -/

section Benchmark

/-- Explicit `Fin 3`-edge-coloring of
`((⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}).deleteEdges {s(none, some 0)}`,
coloring `s(none, some 1)` and `s(some 2, some 3)` with `0`, `s(some 0, some 2)` and
`s(some 1, some 3)` with `1`, and `s(some 0, some 3)` and `s(some 1, some 2)` with `2`. -/
def vertexSplitTopFinFourDeleteColoring :
    (((⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}).deleteEdges
      {s(none, some 0)}).EdgeLabeling (Fin 3) :=
  fun e ↦
    if e.val = s(none, some 1) ∨ e.val = s(some 2, some 3) then 0
    else if e.val = s(some 0, some 2) ∨ e.val = s(some 1, some 3) then 1
    else 2

/-- `vertexSplitTopFinFourDeleteColoring` is a proper `3`-edge-coloring of the vertex split of
`K_4` with `s(none, some 0)` deleted. -/
theorem isProperEdgeColoring_vertexSplitTopFinFourDelete :
    (((⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}).deleteEdges
      {s(none, some 0)}).IsProperEdgeColoring vertexSplitTopFinFourDeleteColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro u w₁ w₂ h₁ h₂ hcol
  have ha₁ := deleteEdges_adj.mp h₁
  have ha₂ := deleteEdges_adj.mp h₂
  change vertexSplitTopFinFourDeleteColoring ⟨s(u, w₁), h₁⟩ =
    vertexSplitTopFinFourDeleteColoring ⟨s(u, w₂), h₂⟩ at hcol
  rcases u with _ | u <;> rcases w₁ with _ | w₁ <;> rcases w₂ with _ | w₂
  all_goals
    try fin_cases u
    all_goals
      try fin_cases w₁
      all_goals
        try fin_cases w₂
        all_goals
          simp [vertexSplitTopFinFourDeleteColoring] at ha₁ ha₂ hcol ⊢

/-- Concrete `4`-vertex Kierstead path `[some 0, none, some 1, some 2]` in the Class 2 vertex
split `(⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}` with uncolored edge
`s(some 0, none)` and `min (G.degree none) (G.degree (some 1)) = 2 < 3 = G.maxDegree`,
having elementary vertex set `{some 0, none, some 1, some 2}`. -/
theorem isKiersteadPath_vertexSplitTopFinFourDelete :
    let G := (⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}
    let φ : (G.deleteEdges {s(some 0, none)}).EdgeLabeling (Fin 3) :=
      EdgeLabeling.mk
        (fun u v huv ↦ vertexSplitTopFinFourDeleteColoring.get u v (Sym2.eq_swap ▸ huv))
        (fun _ _ _ ↦ EdgeLabeling.get_comm _ _ _)
    φ.IsKiersteadPath G s(some 0, none) [some 0, none, some 1, some 2] ∧
    φ.IsElementary ({some 0, none, some 1, some 2} : Set (Option (Fin 4))) := by
  classical
  let G := (⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}
  let φ : (G.deleteEdges {s(some 0, none)}).EdgeLabeling (Fin 3) :=
    EdgeLabeling.mk
      (fun u v huv ↦ vertexSplitTopFinFourDeleteColoring.get u v (Sym2.eq_swap ▸ huv))
      (fun _ _ _ ↦ EdgeLabeling.get_comm _ _ _)
  have hsplit := isVertexSplitAt_top_fin_four.isVertexSplit_vertexSplitGraph
  have hc2 : G.IsClassTwo :=
    hsplit.isClassTwo_of_isRegularOfDegree_of_isClassOne IsRegularOfDegree.top
      isClassOne_top_fin_four
  have hmax : G.maxDegree = 3 :=
    hsplit.maxDegree_eq_of_isRegularOfDegree IsRegularOfDegree.top
  have hφ : (G.deleteEdges {s(some 0, none)}).IsProperEdgeColoring φ := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro u w₁ w₂ h₁ h₂ hcol
    exact isProperEdgeColoring_iff_forall_adj.mp isProperEdgeColoring_vertexSplitTopFinFourDelete
      u w₁ w₂ _ _ hcol
  have h12 : (G.deleteEdges {s(some 0, none)}).Adj none (some 1) := by simp [G]
  have h23 : (G.deleteEdges {s(some 0, none)}).Adj (some 1) (some 2) := by simp [G]
  have hm12 : φ.get none (some 1) h12 ∈ φ.missingColorSet (some 0) := by
    have hcol : φ.get none (some 1) h12 = 0 := by
      dsimp [φ]; rw [EdgeLabeling.get_mk, EdgeLabeling.get_eq]
      simp [vertexSplitTopFinFourDeleteColoring]
    rw [hcol, EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff]
    rintro ⟨u, hu, hucol⟩
    have ha := deleteEdges_adj.mp hu
    dsimp [φ] at hucol; rw [EdgeLabeling.get_mk, EdgeLabeling.get_eq] at hucol
    rcases u with _ | u <;> [skip; fin_cases u] <;>
      simp [G, vertexSplitTopFinFourDeleteColoring] at ha hucol
  have hm23 : φ.get (some 1) (some 2) h23 ∈
      φ.missingColorSet (some 0) ∪ φ.missingColorSet none := by
    refine Or.inr ?_
    have hcol : φ.get (some 1) (some 2) h23 = 2 := by
      dsimp [φ]; rw [EdgeLabeling.get_mk, EdgeLabeling.get_eq]
      simp [vertexSplitTopFinFourDeleteColoring]
    rw [hcol, EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.mem_incidentColorSet_iff]
    rintro ⟨u, hu, hucol⟩
    have ha := deleteEdges_adj.mp hu
    dsimp [φ] at hucol; rw [EdgeLabeling.get_mk, EdgeLabeling.get_eq] at hucol
    rcases u with _ | u <;> [skip; fin_cases u] <;>
      simp [G, vertexSplitTopFinFourDeleteColoring] at ha hucol
  have hK : φ.IsKiersteadPath G s(some 0, none) [some 0, none, some 1, some 2] :=
    EdgeLabeling.isKiersteadPath_quad_iff.mpr
      ⟨rfl, by decide, by simp [G], by simp [G], by simp [G], ⟨h12, hm12⟩, ⟨h23, hm23⟩⟩
  let eFin := finCongr hmax.symm
  let ψ := φ.compRight eFin
  have hψ : (G.deleteEdges {s(some 0, none)}).IsProperEdgeColoring ψ :=
    hφ.compRight_of_injective eFin.injective
  have hKψ : ψ.IsKiersteadPath G s(some 0, none) [some 0, none, some 1, some 2] := by
    rw [EdgeLabeling.isKiersteadPath_quad_iff]
    refine ⟨rfl, by decide, by simp [G], by simp [G], by simp [G], ⟨h12, ?_⟩, ⟨h23, ?_⟩⟩
    · rw [EdgeLabeling.compRight_get, EdgeLabeling.mem_missingColorSet_iff,
        EdgeLabeling.incidentColorSet_compRight]
      rintro ⟨c, hc, heq⟩
      exact EdgeLabeling.mem_missingColorSet_iff.mp hm12 ((eFin.injective heq) ▸ hc)
    · rcases hm23 with hm0 | hm1
      · refine Or.inl ?_
        rw [EdgeLabeling.compRight_get, EdgeLabeling.mem_missingColorSet_iff,
          EdgeLabeling.incidentColorSet_compRight]
        rintro ⟨c, hc, heq⟩
        exact EdgeLabeling.mem_missingColorSet_iff.mp hm0 ((eFin.injective heq) ▸ hc)
      · refine Or.inr ?_
        rw [EdgeLabeling.compRight_get, EdgeLabeling.mem_missingColorSet_iff,
          EdgeLabeling.incidentColorSet_compRight]
        rintro ⟨c, hc, heq⟩
        exact EdgeLabeling.mem_missingColorSet_iff.mp hm1 ((eFin.injective heq) ▸ hc)
  have hdeg_none : G.degree none = 2 := by
    have hns : G.neighborSet none = {some 0, some 1} := by
      ext (_ | u)
      · simp [G]
      · fin_cases u <;> simp [G]
    rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      show Nat.card ↑(G.neighborSet none) = (G.neighborSet none).ncard from rfl, hns,
      Set.ncard_pair (by decide)]
  have hmin : min (G.degree none) (G.degree (some 1)) < G.maxDegree := by
    rw [hdeg_none, hmax]; exact min_lt_of_left_lt (by decide)
  have helemψ := hKψ.isElementary_of_min_degree_lt hc2 hψ hmin
  refine ⟨hK, EdgeLabeling.isElementary_iff.mpr fun x hx y hy hxy ↦
    Set.disjoint_left.mpr fun c hcx hcy ↦ ?_⟩
  have hmx : ∀ z, c ∈ φ.missingColorSet z → eFin c ∈ ψ.missingColorSet z := fun z hz ↦ by
    rw [EdgeLabeling.mem_missingColorSet_iff, EdgeLabeling.incidentColorSet_compRight]
    exact fun ⟨_, hd, heq⟩ ↦ EdgeLabeling.mem_missingColorSet_iff.mp hz ((eFin.injective heq) ▸ hd)
  exact Set.disjoint_left.mp (helemψ hx hy hxy) (hmx x hcx) (hmx y hcy)

end Benchmark

end SimpleGraph

