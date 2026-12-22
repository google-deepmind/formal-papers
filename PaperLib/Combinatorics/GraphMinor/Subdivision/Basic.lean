module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Subdivisions and Topological Minor Basics

This module develops the foundational theory of elementary edge subdivisions, topological minor
models (subdivision embeddings), and the topological minor relation on `SimpleGraph`, establishing
their preorder structure, contraction recovery, minor domination, and open-neighborhood / degree
monotonicity at branch vertices:

1. **Topological minor models, topological minors, and elementary edge subdivisions
   (`SimpleGraph.IsTopologicalMinorModel`, `SimpleGraph.IsTopologicalMinor`,
   `SimpleGraph.subdivideEdge`)**: realizations of a pattern graph `H` inside a host graph `G` via
   an injective branch-vertex map and pairwise internally vertex-disjoint simple paths (including
   canonical symmetrization of directed edge-path assignments via
   `SimpleGraph.IsTopologicalMinorModel.of_unsymmetrized`), together with the elementary edge
   subdivision `G.subdivideEdge e` on `V ⊕ Unit`.
2. **Preorder structure, subdivision contractions, and minor domination**: topological minor
   containment from subgraph copies (`SimpleGraph.Copy.isTopologicalMinor`,
   `SimpleGraph.IsContained.isTopologicalMinor`), reflexivity, isomorphism invariance on both
   sides, topological minor embedding into elementary edge subdivisions
   (`SimpleGraph.Adj.isTopologicalMinor_subdivideEdge`) and contraction-recovery isomorphism
   (`SimpleGraph.map_subdivideEdge_elim`, `SimpleGraph.subdivideEdgeQuotientIso`), full
   transitivity (`SimpleGraph.IsTopologicalMinor.trans`) by concatenating simple path realizations,
   implication to connected branch-set minors (`SimpleGraph.IsTopologicalMinorModel.isMinor`,
   `SimpleGraph.IsTopologicalMinor.isMinor`), and open-neighborhood / degree monotonicity at branch
   vertices (`SimpleGraph.IsTopologicalMinorModel.neighborSetEmbedding`,
   `SimpleGraph.IsTopologicalMinorModel.encard_neighborSet_le`,
   `SimpleGraph.IsTopologicalMinorModel.ncard_neighborSet_le`,
   `SimpleGraph.IsTopologicalMinorModel.degree_le`).

## Main declarations

* `SimpleGraph.IsTopologicalMinorModel`, `SimpleGraph.IsTopologicalMinor`: topological minor models
  and the topological minor relation, together with `SimpleGraph.isTopologicalMinorModel_def`,
  `SimpleGraph.isTopologicalMinorModel_iff`, `SimpleGraph.IsTopologicalMinorModel.injective`,
  `SimpleGraph.IsTopologicalMinorModel.of_unsymmetrized`, `SimpleGraph.isTopologicalMinor_def`, and
  `SimpleGraph.isTopologicalMinor_iff`.
* `SimpleGraph.subdivideEdge`: elementary edge subdivision on `V ⊕ Unit`, together with
  `SimpleGraph.subdivideEdge_def`, `SimpleGraph.subdivideEdge_adj_inl_inl`,
  `SimpleGraph.subdivideEdge_adj_inl_inr`, `SimpleGraph.subdivideEdge_adj_inr_inl`, and
  `SimpleGraph.subdivideEdge_adj_inr_inr`.
* `SimpleGraph.Copy.isTopologicalMinorModel`, `SimpleGraph.Copy.isTopologicalMinor`,
  `SimpleGraph.IsContained.isTopologicalMinor`, `SimpleGraph.IsTopologicalMinor.refl`,
  `SimpleGraph.Iso.isTopologicalMinor_congr_left`,
  `SimpleGraph.Iso.isTopologicalMinor_congr_right`: subgraph containment, reflexivity, and
  isomorphism invariance.
* `SimpleGraph.Adj.isTopologicalMinorModel_subdivideEdge`,
  `SimpleGraph.Adj.isTopologicalMinor_subdivideEdge`, `SimpleGraph.map_subdivideEdge_elim`,
  `SimpleGraph.subdivideEdgeQuotientIso`, `SimpleGraph.subdivideEdgeQuotientIso_apply_mk`,
  `SimpleGraph.subdivideEdgeQuotientIso_symm_apply`: subdivision embeddings and contraction
  recovery.
* `SimpleGraph.IsTopologicalMinorModel.comp`, `SimpleGraph.IsTopologicalMinor.trans`: composition
  and transitivity of topological minors.
* `SimpleGraph.IsTopologicalMinorModel.isMinor`, `SimpleGraph.IsTopologicalMinor.isMinor`,
  `SimpleGraph.IsTopologicalMinorModel.neighborSetEmbedding`,
  `SimpleGraph.IsTopologicalMinorModel.neighborSetEmbedding_apply_coe`,
  `SimpleGraph.IsTopologicalMinorModel.encard_neighborSet_le`,
  `SimpleGraph.IsTopologicalMinorModel.ncard_neighborSet_le`,
  `SimpleGraph.IsTopologicalMinorModel.degree_le`,
  `SimpleGraph.not_isTopologicalMinor_completeGraph_fin2_bot_fin2`: minor domination, branch-vertex
  degree bounds, and negative witness.

## References

* Jan Dreier, Philipp Kuinke, Ba Le Xuan, Peter Rossmanith, *Local Structure Theorems for
  Erdős–Rényi Graphs and their Algorithmic Applications*, arXiv:1709.09152 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section TopologicalMinorDefs

variable {U W V : Type*}

/-- An injective map $f \colon W \to V$ extends to a *topological minor model* (or subdivision
embedding) of $H$ in $G$ if there is an unoriented family of simple paths $P(h)$ in $G$ between
$f(u)$ and $f(v)$ for each edge $u \sim_H v$ (with $P(h^{\mathrm{symm}}) = P(h)^{\mathrm{rev}}$
so each unordered edge carries a single underlying path) whose internal vertices avoid $f(W)$ and
are pairwise disjoint across distinct edges of $H$. -/
def IsTopologicalMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)

/-- Definitional expansion of `SimpleGraph.IsTopologicalMinorModel`. -/
lemma isTopologicalMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsTopologicalMinorModel H G f =
      (Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) := rfl

/-- Unfolding characterization of `SimpleGraph.IsTopologicalMinorModel`. -/
@[simp, grind =]
lemma isTopologicalMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsTopologicalMinorModel H G f ↔
      Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂) := Iff.rfl

/-- Every topological minor model has an injective branch-vertex embedding. -/
theorem IsTopologicalMinorModel.injective {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : IsTopologicalMinorModel H G f) : Function.Injective f :=
  hf.1

/-- Constructor for `SimpleGraph.IsTopologicalMinorModel` that canonically symmetrizes any directed
assignment of internally disjoint simple paths along unordered edges using `Quot.out` and walk
reversal. -/
theorem IsTopologicalMinorModel.of_unsymmetrized {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Function.Injective f)
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) :
    IsTopologicalMinorModel H G f := by
  classical
  let Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v) := fun u v h ↦
    if (Quot.out s(u, v)).1 = u then P h else (P h.symm).reverse
  have hQ_or : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h = P h ∨ Q h = (P h.symm).reverse := by
    intro u v h
    dsimp [Q]
    split_ifs <;> simp
  refine ⟨hf, Q, ?_, ?_, ?_, ?_⟩
  · intro u v h
    have hmem : (Quot.out s(u, v)).1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
    rw [Sym2.mem_iff] at hmem
    have hne : u ≠ v := h.ne
    have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
    dsimp [Q]
    rw [hcomm]
    rcases hmem with h1 | h2
    · rw [ite_eq_left h1, ite_eq_right (h1.trans_ne hne)]
    · rw [ite_eq_left h2, ite_eq_right (h2.trans_ne hne.symm), Walk.reverse_reverse]
  · intro u v h
    rcases hQ_or h with hQ | hQ <;> rw [hQ]
    · exact hpath h
    · exact (hpath h.symm).reverse
  · intro u v h w hw
    rcases hQ_or h with hQ | hQ
    · rw [hQ] at hw
      exact havoid h w hw
    · rw [hQ, Walk.support_reverse, List.mem_reverse] at hw
      exact (havoid h.symm w hw).symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rcases hQ_or h₁ with hQ₁ | hQ₁ <;> rcases hQ_or h₂ with hQ₂ | hQ₂
    · rw [hQ₁] at hz₁
      rw [hQ₂] at hz₂
      exact hdisj h₁ h₂ hne z hz₁ hz₂
    · rw [hQ₁] at hz₁
      rw [hQ₂, Walk.support_reverse, List.mem_reverse] at hz₂
      have hd := hdisj h₁ h₂.symm (by rwa [Sym2.eq_swap (a := v₂)]) z hz₁ hz₂
      exact ⟨hd.1, hd.2.symm⟩
    · rw [hQ₁, Walk.support_reverse, List.mem_reverse] at hz₁
      rw [hQ₂] at hz₂
      have hd := hdisj h₁.symm h₂ (by rwa [Sym2.eq_swap (a := v₁)]) z hz₁ hz₂
      exact ⟨hd.1.symm, hd.2⟩
    · rw [hQ₁, Walk.support_reverse, List.mem_reverse] at hz₁
      rw [hQ₂, Walk.support_reverse, List.mem_reverse] at hz₂
      have hd := hdisj h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)]) z hz₁ hz₂
      exact ⟨hd.1.symm, hd.2.symm⟩

/-- A simple graph $H$ on $W$ is a *topological minor* of a simple graph $G$ on $V$ if there exists
an injective map $f \colon W \to V$ extending to a topological minor model of $H$ in $G$. -/
def IsTopologicalMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, IsTopologicalMinorModel H G f

/-- Definitional expansion of `SimpleGraph.IsTopologicalMinor`. -/
lemma isTopologicalMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsTopologicalMinor H G = ∃ f : W → V, IsTopologicalMinorModel H G f := rfl

/-- Unfolding characterization of `SimpleGraph.IsTopologicalMinor`. -/
@[simp, grind =]
lemma isTopologicalMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsTopologicalMinor H G ↔ ∃ f : W → V, IsTopologicalMinorModel H G f := Iff.rfl

/-- Given a simple graph $G$ on $V$ and an unordered pair $e \in \mathrm{Sym}^2(V)$, the
*elementary edge subdivision* `G.subdivideEdge e` on `V ⊕ Unit` removes $e$ on $V$ and adjoins one
new subdivision vertex `Sum.inr ()` adjacent exclusively to the members of $e$. -/
def subdivideEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph (V ⊕ Unit) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ e
    | Sum.inl x, Sum.inr () => x ∈ e
    | Sum.inr (), Sum.inl y => y ∈ e
    | Sum.inr (), Sum.inr () => False
  symm.symm a b := by
    cases a <;> cases b
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact id
    · exact id
    · exact id
  loopless.irrefl a := by
    cases a
    · rintro ⟨h1, _⟩
      exact h1.ne rfl
    · exact id

/-- Definitional characterization of adjacency in `SimpleGraph.subdivideEdge`. -/
lemma subdivideEdge_def (G : SimpleGraph V) (e : Sym2 V) (a b : V ⊕ Unit) :
    (G.subdivideEdge e).Adj a b =
      match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ e
      | Sum.inl x, Sum.inr () => x ∈ e
      | Sum.inr (), Sum.inl y => y ∈ e
      | Sum.inr (), Sum.inr () => False := rfl

/-- Adjacency between original vertices in `SimpleGraph.subdivideEdge`: edges of $G$ distinct from
`e`. -/
@[simp, grind =]
lemma subdivideEdge_adj_inl_inl (G : SimpleGraph V) (e : Sym2 V) (x y : V) :
    (G.subdivideEdge e).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y ∧ s(x, y) ≠ e := Iff.rfl

/-- Adjacency from an original vertex to the subdivision vertex in `SimpleGraph.subdivideEdge`. -/
@[simp, grind =]
lemma subdivideEdge_adj_inl_inr (G : SimpleGraph V) (e : Sym2 V) (x : V) (p : Unit) :
    (G.subdivideEdge e).Adj (Sum.inl x) (Sum.inr p) ↔ x ∈ e := by
  cases p
  rfl

/-- Adjacency from the subdivision vertex to an original vertex in `SimpleGraph.subdivideEdge`. -/
@[simp, grind =]
lemma subdivideEdge_adj_inr_inl (G : SimpleGraph V) (e : Sym2 V) (p : Unit) (y : V) :
    (G.subdivideEdge e).Adj (Sum.inr p) (Sum.inl y) ↔ y ∈ e := by
  cases p
  rfl

/-- No two subdivision vertices in `SimpleGraph.subdivideEdge` are adjacent. -/
lemma subdivideEdge_adj_inr_inr (G : SimpleGraph V) (e : Sym2 V) (p q : Unit) :
    ¬ (G.subdivideEdge e).Adj (Sum.inr p) (Sum.inr q) := by
  cases p
  cases q
  exact id

end TopologicalMinorDefs

section BasicProperties

variable {U W V : Type*}

/-- Every injective graph homomorphism `f : Copy H G` defines a topological minor model of $H$ in
$G$ witnessed by single-edge paths of length $1$. -/
theorem Copy.isTopologicalMinorModel {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
    IsTopologicalMinorModel H G f := by
  refine ⟨f.injective, fun u v h ↦ (f.toHom.map_adj h).toWalk, ?_, ?_, ?_, ?_⟩
  · intro u v h
    simp
  · intro u v h
    exact (f.toHom.map_adj h).isPath_toWalk
  · intro u v h w hw
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    exact hw.imp (fun h1 ↦ f.injective h1) (fun h2 ↦ f.injective h2)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz₁ hz₂
    exact ⟨hz₁, hz₂⟩

/-- Every subgraph copy `f : Copy H G` exhibits $H$ as a topological minor of $G$. -/
theorem Copy.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
    IsTopologicalMinor H G :=
  ⟨f, f.isTopologicalMinorModel⟩

/-- Subgraph containment (`H ⊑ G`) implies topological minor containment. -/
theorem IsContained.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V} (h : H ⊑ G) :
    IsTopologicalMinor H G :=
  let ⟨f⟩ := h
  f.isTopologicalMinor

/-- Reflexivity of the topological minor relation: every simple graph is a topological minor of
itself. -/
@[refl]
theorem IsTopologicalMinor.refl (G : SimpleGraph V) : IsTopologicalMinor G G :=
  (Copy.id G).isTopologicalMinor

/-- For every edge $u \sim_G v$, the canonical inclusion `Sum.inl : V → V ⊕ Unit` extends to a
topological minor model of $G$ in its elementary edge subdivision `G.subdivideEdge s(u, v)`. -/
theorem Adj.isTopologicalMinorModel_subdivideEdge {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    IsTopologicalMinorModel G (G.subdivideEdge s(u, v)) Sum.inl := by
  classical
  have h_used : u ≠ v := hadj.ne
  let P : ∀ ⦃x y : V⦄, G.Adj x y → (G.subdivideEdge s(u, v)).Walk (Sum.inl x) (Sum.inl y) :=
    fun x y hxy ↦
      if h : s(x, y) = s(u, v) then
        have hxu : (G.subdivideEdge s(u, v)).Adj (Sum.inl x) (Sum.inr ()) :=
          (subdivideEdge_adj_inl_inr G s(u, v) x ()).mpr (h ▸ Sym2.mem_mk_left x y)
        have hyv : (G.subdivideEdge s(u, v)).Adj (Sum.inr ()) (Sum.inl y) :=
          (subdivideEdge_adj_inr_inl G s(u, v) () y).mpr (h ▸ Sym2.mem_mk_right x y)
        Walk.cons hxu (Walk.cons hyv Walk.nil)
      else
        have hxy' : (G.subdivideEdge s(u, v)).Adj (Sum.inl x) (Sum.inl y) :=
          (subdivideEdge_adj_inl_inl G s(u, v) x y).mpr ⟨hxy, h⟩
        Walk.cons hxy' Walk.nil
  refine ⟨Sum.inl_injective, P, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp [P]
    by_cases h : s(x, y) = s(u, v)
    · have h' : s(y, x) = s(u, v) := Sym2.eq_swap.trans h
      rw [dite_eq_left h', dite_eq_left h]
      simp [Walk.reverse_cons]
    · have h' : s(y, x) ≠ s(u, v) := fun heq ↦ h (Sym2.eq_swap.trans heq)
      rw [dite_eq_right h', dite_eq_right h]
      simp [Walk.reverse_cons]
  · intro x y hxy
    dsimp [P]
    split_ifs with h
    · refine Walk.IsPath.mk' ?_
      have hne_xy : x ≠ y := fun h_eq ↦ h_used (by
        rw [h_eq, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      simp [hne_xy]
    · exact Walk.IsPath.of_adj ((subdivideEdge_adj_inl_inl G s(u, v) x y).mpr ⟨hxy, h⟩)
  · intro x y hxy w hw
    dsimp [P] at hw
    split_ifs at hw with h
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false, reduceCtorEq, false_or, Sum.inl.injEq] at hw
      exact hw
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false, Sum.inl.injEq] at hw
      exact hw
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne z hz₁ hz₂
    dsimp [P] at hz₁ hz₂
    split_ifs at hz₁ with he₁ <;> split_ifs at hz₂ with he₂
    · exact False.elim (hne (he₁.trans he₂.symm))
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz₁ hz₂
      refine ⟨?_, hz₂⟩
      rcases hz₁ with h | h | h
      · exact Or.inl h
      · subst h
        rcases hz₂ with h₂' | h₂' <;> cases h₂'
      · exact Or.inr h
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz₁ hz₂
      refine ⟨hz₁, ?_⟩
      rcases hz₂ with h | h | h
      · exact Or.inl h
      · subst h
        rcases hz₁ with h₁' | h₁' <;> cases h₁'
      · exact Or.inr h
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz₁ hz₂
      exact ⟨hz₁, hz₂⟩

/-- Every simple graph is a topological minor of the elementary subdivision of any of its edges. -/
theorem Adj.isTopologicalMinor_subdivideEdge {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    IsTopologicalMinor G (G.subdivideEdge s(u, v)) :=
  ⟨Sum.inl, hadj.isTopologicalMinorModel_subdivideEdge⟩

/-- Pushing `G.subdivideEdge s(u, v)` forward along `Sum.elim id (fun _ ↦ u)` (collapsing the
subdivision vertex onto the endpoint $u$) recovers $G$ whenever $u \sim_G v$. -/
theorem map_subdivideEdge_elim {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (G.subdivideEdge s(u, v)).map (Sum.elim id fun _ ↦ u) = G := by
  ext x y
  rw [map_adj']
  constructor
  · rintro ⟨hxy, a, b, hab, rfl, rfl⟩
    cases a with
    | inl x =>
      cases b with
      | inl y => exact hab.1
      | inr p =>
        rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inl_inr G s(u, v) x p).mp hab) with rfl | rfl
        · exact absurd rfl hxy
        · exact hadj.symm
    | inr p =>
      cases b with
      | inl y =>
        rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inr_inl G s(u, v) p y).mp hab) with rfl | rfl
        · exact absurd rfl hxy
        · exact hadj
      | inr q => exact False.elim (subdivideEdge_adj_inr_inr G s(u, v) p q hab)
  · intro hxy
    refine ⟨hxy.ne, ?_⟩
    by_cases he : s(x, y) = s(u, v)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Sum.inr (), Sum.inl y, by simp, rfl, rfl⟩
      · exact ⟨Sum.inl x, Sum.inr (), by simp, rfl, rfl⟩
    · exact ⟨Sum.inl x, Sum.inl y, ⟨hxy, he⟩, rfl, rfl⟩

/-- Contracting the edge `{Sum.inl u, Sum.inr ()}` in the elementary subdivision
`G.subdivideEdge s(u, v)` (for $u \sim_G v$) via the quotient projection of any equivalence
relation `s` identifying exclusively `Sum.inl u` and `Sum.inr ()` yields a simple graph
canonically isomorphic to $G$. -/
def subdivideEdgeQuotientIso {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (s : Setoid (V ⊕ Unit))
    (hs : ∀ a b : V ⊕ Unit, s a b ↔ a = b ∨ s(a, b) = s(Sum.inl u, Sum.inr ())) :
    (G.subdivideEdge s(u, v)).map (Quotient.mk s) ≃g G where
  toFun := Quotient.lift (Sum.elim id fun _ ↦ u) fun a b hab ↦ by
    rcases (hs a b).mp hab with rfl | heq
    · rfl
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  invFun x := Quotient.mk s (Sum.inl x)
  left_inv q := Quotient.inductionOn q fun
    | .inl _ => rfl
    | .inr () => Quotient.sound ((hs _ _).mpr (Or.inr rfl))
  right_inv _ := rfl
  map_rel_iff' := by
    let π := Sum.elim id fun _ : Unit ↦ u
    have hπ_inj : ∀ {a b : V ⊕ Unit}, π a = π b ↔ Quotient.mk s a = Quotient.mk s b := by
      intro a b
      rw [Quotient.eq, hs]
      cases a with
      | inl x => cases b with | inl y => simp [π] | inr p => cases p; simp [π]
      | inr p => cases p; cases b with | inl y => simp [π, eq_comm] | inr q => cases q; simp [π]
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ?_
    change G.Adj (π a) (π b) ↔ ((G.subdivideEdge s(u, v)).map (Quotient.mk s)).Adj
      (Quotient.mk s a) (Quotient.mk s b)
    have hG : ((G.subdivideEdge s(u, v)).map π).Adj (π a) (π b) ↔ G.Adj (π a) (π b) := by
      rw [map_subdivideEdge_elim hadj]
    rw [← hG, map_adj', map_adj', ne_eq, hπ_inj]
    exact and_congr_right' (exists₂_congr fun a' b' ↦
      and_congr_right' (and_congr hπ_inj hπ_inj))

/-- Forward evaluation of `SimpleGraph.subdivideEdgeQuotientIso` on a quotient class. -/
@[simp]
lemma subdivideEdgeQuotientIso_apply_mk {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (s : Setoid (V ⊕ Unit))
    (hs : ∀ a b : V ⊕ Unit, s a b ↔ a = b ∨ s(a, b) = s(Sum.inl u, Sum.inr ()))
    (a : V ⊕ Unit) :
    subdivideEdgeQuotientIso hadj s hs (Quotient.mk s a) = Sum.elim id (fun _ ↦ u) a := rfl

/-- Inverse evaluation of `SimpleGraph.subdivideEdgeQuotientIso`. -/
@[simp]
lemma subdivideEdgeQuotientIso_symm_apply {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (s : Setoid (V ⊕ Unit))
    (hs : ∀ a b : V ⊕ Unit, s a b ↔ a = b ∨ s(a, b) = s(Sum.inl u, Sum.inr ()))
    (x : V) :
    (subdivideEdgeQuotientIso hadj s hs).symm x = Quotient.mk s (Sum.inl x) := rfl

private def expandWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)) :
    ∀ {u v : W}, H.Walk u v → G.Walk (g u) (g v)
  | _, _, .nil => .nil
  | _, _, .cons h p => (Q h).append (expandWalk Q p)

private lemma expandWalk_append {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)) :
    ∀ {u v w : W} (p : H.Walk u v) (q : H.Walk v w),
      expandWalk Q (p.append q) = (expandWalk Q p).append (expandWalk Q q)
  | _, _, _, .nil, _ => by simp [expandWalk]
  | _, _, _, .cons h p, q => by simp [expandWalk, expandWalk_append Q p q, Walk.append_assoc]

private lemma expandWalk_reverse {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse) :
    ∀ {u v : W} (p : H.Walk u v), expandWalk Q p.reverse = (expandWalk Q p).reverse
  | _, _, .nil => by simp [expandWalk]
  | _, _, .cons h p => by
    rw [Walk.reverse_cons, expandWalk_append, expandWalk, expandWalk, Walk.append_nil,
      hQ_symm h, expandWalk_reverse hQ_symm p, ← Walk.reverse_append, expandWalk]

private lemma mem_support_expandWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse) :
    ∀ {u v : W} (p : H.Walk u v) {z : V},
      z ∈ (expandWalk Q p).support ↔
        z = g u ∨ ∃ (a b : W) (hab : H.Adj a b), s(a, b) ∈ p.edges ∧ z ∈ (Q hab).support
  | _, _, .nil, _ => by simp [expandWalk]
  | _, _, .cons (u := u) (v := w) h p, z => by
    rw [expandWalk, Walk.mem_support_append_iff, mem_support_expandWalk hQ_symm p, Walk.edges_cons]
    constructor
    · rintro (hz | hz | ⟨a, b, hab, he, hz⟩)
      · exact Or.inr ⟨u, w, h, List.mem_cons_self, hz⟩
      · subst hz
        exact Or.inr ⟨u, w, h, List.mem_cons_self, (Q h).end_mem_support⟩
      · exact Or.inr ⟨a, b, hab, List.mem_cons_of_mem _ he, hz⟩
    · rintro (rfl | ⟨a, b, hab, he, hz⟩)
      · exact Or.inl (Q h).start_mem_support
      · rcases List.mem_cons.mp he with heq | he'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hz
          · have hz' : z ∈ (Q h).support := by
              have hrev : Q hab = (Q h).reverse := hQ_symm h
              rw [hrev, Walk.support_reverse, List.mem_reverse] at hz
              exact hz
            exact Or.inl hz'
        · exact Or.inr (Or.inr ⟨a, b, hab, he', hz⟩)

private lemma mem_dropLast_support_of_isPath {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support.dropLast) : z ∈ q.support ∧ z ≠ y := by
  refine ⟨List.mem_of_mem_dropLast hz, fun hzy ↦ ?_⟩
  have hnodup : q.support.Nodup := hq.support_nodup
  have hconcat : q.support.dropLast ++ [y] = q.support := by
    have hlast := Walk.getLast_support q
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rwa [hlast] at happ
  rw [← hconcat, List.nodup_append'] at hnodup
  exact hnodup.2.2 hz (hzy ▸ List.mem_singleton.mpr rfl)

private lemma isPath_expandWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (hg : Function.Injective g)
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse)
    (hQ_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (Q h).IsPath)
    (hQ_disj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (Q h₁).support → z ∈ (Q h₂).support →
        (z = g u₁ ∨ z = g v₁) ∧ (z = g u₂ ∨ z = g v₂)) :
    ∀ {u v : W} {p : H.Walk u v}, p.IsPath → (expandWalk Q p).IsPath
  | _, _, .nil, _ => by simp [expandWalk]
  | _, _, .cons (u := u) (v := w) h p, hp => by
    rw [Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hp_path, hu_not_mem⟩
    have hexp_path := isPath_expandWalk hg hQ_symm hQ_path hQ_disj hp_path
    rw [expandWalk, Walk.isPath_append']
    refine ⟨(hQ_path h).dropLast, hexp_path, ?_⟩
    intro z hz₁ hz₂
    obtain ⟨hz₁_supp, hz_ne_gw⟩ := mem_dropLast_support_of_isPath (hQ_path h) hz₁
    rw [mem_support_expandWalk hQ_symm p] at hz₂
    rcases hz₂ with rfl | ⟨a, b, hab, he, hz₂_supp⟩
    · exact hz_ne_gw rfl
    · have hne_edge : s(u, w) ≠ s(a, b) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu_not_mem (p.fst_mem_support_of_mem_edges he)
        · exact hu_not_mem (p.snd_mem_support_of_mem_edges he)
      obtain ⟨hz_uw, hz_ab⟩ := hQ_disj h hab hne_edge z hz₁_supp hz₂_supp
      have hz_eq : z = g u := hz_uw.resolve_right hz_ne_gw
      rcases hz_ab with hza | hzb
      · exact hu_not_mem (hg (hz_eq.symm.trans hza) ▸ p.fst_mem_support_of_mem_edges he)
      · exact hu_not_mem (hg (hz_eq.symm.trans hzb) ▸ p.snd_mem_support_of_mem_edges he)

/-- Composition of topological minor models: if `f` extends to a topological minor model of $F$ in
$H$ and `g` extends to a topological minor model of $H$ in $G$, then `g ∘ f` extends to a
topological minor model of $F$ in $G$. -/
theorem IsTopologicalMinorModel.comp {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : U → W} {g : W → V} (hf : IsTopologicalMinorModel F H f)
    (hg : IsTopologicalMinorModel H G g) :
    IsTopologicalMinorModel F G (g ∘ f) := by
  rcases hf with ⟨hf_inj, P, hP_symm, hP_path, hP_avoid, hP_disj⟩
  rcases hg with ⟨hg_inj, Q, hQ_symm, hQ_path, hQ_avoid, hQ_disj⟩
  let R : ∀ ⦃u v : U⦄, F.Adj u v → G.Walk (g (f u)) (g (f v)) :=
    fun _ _ h ↦ expandWalk Q (P h)
  refine ⟨hg_inj.comp hf_inj, R, ?_, ?_, ?_, ?_⟩
  · intro u v h
    dsimp [R]
    rw [hP_symm h, expandWalk_reverse hQ_symm]
  · intro u v h
    exact isPath_expandWalk hg_inj hQ_symm hQ_path hQ_disj (hP_path h)
  · intro u v h x hx
    dsimp [R] at hx
    rw [mem_support_expandWalk hQ_symm] at hx
    rcases hx with heq | ⟨a, b, hab, he, hmem⟩
    · exact Or.inl (hf_inj (hg_inj heq))
    · have hw_supp : f x ∈ (P h).support := by
        rcases hQ_avoid hab (f x) hmem with rfl | rfl
        · exact (P h).fst_mem_support_of_mem_edges he
        · exact (P h).snd_mem_support_of_mem_edges he
      exact hP_avoid h x hw_supp
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    dsimp [R] at hz₁ hz₂
    rw [mem_support_expandWalk hQ_symm] at hz₁ hz₂
    rcases hz₁ with rfl | ⟨a₁, b₁, hab₁, he₁, hz₁_Q⟩
    · rcases hz₂ with heq | ⟨a₂, b₂, hab₂, he₂, hz₂_Q⟩
      · exact ⟨Or.inl rfl, Or.inl heq⟩
      · have hfu₁ : f u₁ ∈ (P h₂).support := by
          rcases hQ_avoid hab₂ (f u₁) hz₂_Q with rfl | rfl
          · exact (P h₂).fst_mem_support_of_mem_edges he₂
          · exact (P h₂).snd_mem_support_of_mem_edges he₂
        rcases hP_avoid h₂ u₁ hfu₁ with rfl | rfl
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · rcases hz₂ with rfl | ⟨a₂, b₂, hab₂, he₂, hz₂_Q⟩
      · have hfu₂ : f u₂ ∈ (P h₁).support := by
          rcases hQ_avoid hab₁ (f u₂) hz₁_Q with rfl | rfl
          · exact (P h₁).fst_mem_support_of_mem_edges he₁
          · exact (P h₁).snd_mem_support_of_mem_edges he₁
        rcases hP_avoid h₁ u₂ hfu₂ with rfl | rfl
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr rfl, Or.inl rfl⟩
      · have hedge_ne : s(a₁, b₁) ≠ s(a₂, b₂) := by
          intro heq
          have he₂' : s(a₁, b₁) ∈ (P h₂).edges := heq ▸ he₂
          have ha₁_supp₁ : a₁ ∈ (P h₁).support := (P h₁).fst_mem_support_of_mem_edges he₁
          have hb₁_supp₁ : b₁ ∈ (P h₁).support := (P h₁).snd_mem_support_of_mem_edges he₁
          have ha₁_supp₂ : a₁ ∈ (P h₂).support := (P h₂).fst_mem_support_of_mem_edges he₂'
          have hb₁_supp₂ : b₁ ∈ (P h₂).support := (P h₂).snd_mem_support_of_mem_edges he₂'
          obtain ⟨ha₁_1, ha₁_2⟩ := hP_disj h₁ h₂ hne a₁ ha₁_supp₁ ha₁_supp₂
          obtain ⟨hb₁_1, hb₁_2⟩ := hP_disj h₁ h₂ hne b₁ hb₁_supp₁ hb₁_supp₂
          have hab_ne : a₁ ≠ b₁ := hab₁.ne
          have hsym1 : s(a₁, b₁) = s(f u₁, f v₁) := by
            rcases ha₁_1 with rfl | rfl <;> rcases hb₁_1 with h | h
            · exact absurd h.symm hab_ne
            · rw [h]
            · rw [h, Sym2.eq_swap]
            · exact absurd h.symm hab_ne
          have hsym2 : s(a₁, b₁) = s(f u₂, f v₂) := by
            rcases ha₁_2 with rfl | rfl <;> rcases hb₁_2 with h | h
            · exact absurd h.symm hab_ne
            · rw [h]
            · rw [h, Sym2.eq_swap]
            · exact absurd h.symm hab_ne
          have hsym_eq : s(f u₁, f v₁) = s(f u₂, f v₂) := hsym1.symm.trans hsym2
          rw [Sym2.eq_iff] at hsym_eq
          rcases hsym_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (by rw [hf_inj h1, hf_inj h2])
          · exact hne (by rw [hf_inj h1, hf_inj h2, Sym2.eq_swap])
        obtain ⟨hz_1, hz_2⟩ := hQ_disj hab₁ hab₂ hedge_ne z hz₁_Q hz₂_Q
        have hw : ∃ w : W, z = g w ∧ w ∈ (P h₁).support ∧ w ∈ (P h₂).support := by
          rcases hz_1 with rfl | rfl
          · refine ⟨a₁, rfl, (P h₁).fst_mem_support_of_mem_edges he₁, ?_⟩
            rcases hz_2 with h | h
            · exact hg_inj h ▸ (P h₂).fst_mem_support_of_mem_edges he₂
            · exact hg_inj h ▸ (P h₂).snd_mem_support_of_mem_edges he₂
          · refine ⟨b₁, rfl, (P h₁).snd_mem_support_of_mem_edges he₁, ?_⟩
            rcases hz_2 with h | h
            · exact hg_inj h ▸ (P h₂).fst_mem_support_of_mem_edges he₂
            · exact hg_inj h ▸ (P h₂).snd_mem_support_of_mem_edges he₂
        rcases hw with ⟨w, rfl, hw₁, hw₂⟩
        obtain ⟨hw_end₁, hw_end₂⟩ := hP_disj h₁ h₂ hne w hw₁ hw₂
        exact ⟨hw_end₁.imp (congrArg g) (congrArg g), hw_end₂.imp (congrArg g) (congrArg g)⟩

/-- Transitivity of the topological minor relation: if $F$ is a topological minor of $H$ and $H$
is a topological minor of $G$, then $F$ is a topological minor of $G$. -/
@[trans]
theorem IsTopologicalMinor.trans {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hFH : IsTopologicalMinor F H) (hHG : IsTopologicalMinor H G) :
    IsTopologicalMinor F G := by
  rcases hFH with ⟨f, hf⟩
  rcases hHG with ⟨g, hg⟩
  exact ⟨g ∘ f, hf.comp hg⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsTopologicalMinor` in the left argument. -/
theorem Iso.isTopologicalMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) :
    IsTopologicalMinor H₁ G ↔ IsTopologicalMinor H₂ G :=
  ⟨e.symm.toCopy.isTopologicalMinor.trans, e.toCopy.isTopologicalMinor.trans⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsTopologicalMinor` in the right argument. -/
theorem Iso.isTopologicalMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ≃g G₂) :
    IsTopologicalMinor H G₁ ↔ IsTopologicalMinor H G₂ :=
  ⟨fun h ↦ h.trans e.toCopy.isTopologicalMinor,
    fun h ↦ h.trans e.symm.toCopy.isTopologicalMinor⟩

private lemma reachable_induce_dropLast_of_walk {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ¬ p.Nil)
    (hsub : ∀ x ∈ p.support.dropLast, x ∈ S)
    {x : V} (hx_mem : x ∈ p.support.dropLast) :
    (G.induce S).Reachable ⟨u, hsub u (by
      cases p with
      | nil => exact False.elim (hp .nil)
      | cons _ q => simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)])⟩
      ⟨x, hsub x hx_mem⟩ := by
  induction p with
  | nil => exact False.elim (hp .nil)
  | @cons a b c hadj q ih =>
    have hq_ne : q.support ≠ [] := Walk.support_ne_nil q
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne, List.mem_cons] at hx_mem
    rcases hx_mem with rfl | hx_q
    · exact .refl _
    · have hq_not_nil : ¬ q.Nil := by
        intro hnil
        rw [Walk.nil_iff_support_eq.mp hnil] at hx_q
        simp at hx_q
      have hsub_q : ∀ y ∈ q.support.dropLast, y ∈ S := fun y hy ↦
        hsub y (by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne]
          exact List.mem_cons_of_mem _ hy)
      have hb_mem : b ∈ q.support.dropLast := by
        cases q with
        | nil => exact False.elim (hq_not_nil .nil)
        | cons _ r =>
          simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
      have hadj_ind : (G.induce S).Adj
          ⟨a, hsub a (by simp [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne])⟩
          ⟨b, hsub_q b hb_mem⟩ := hadj
      exact hadj_ind.reachable.trans (ih hq_not_nil hsub_q hx_q)

/-- Every topological minor model induces a connected branch-set minor model of $H$ in $G$, hence
exhibits $H$ as a minor of $G$. -/
theorem IsTopologicalMinorModel.isMinor {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : IsTopologicalMinorModel H G f) : IsMinor H G := by
  classical
  rcases hf with ⟨hf_inj, P, hP_symm, hP_path, hP_avoid, hP_disj⟩
  let B : W → Set V := fun w ↦
    {x : V | x = f w ∨
      ∃ (v : W) (h : H.Adj w v), (Quot.out s(w, v)).1 = w ∧ x ∈ (P h).support.dropLast}
  have hfw_mem : ∀ w : W, f w ∈ B w := fun w ↦ Or.inl rfl
  rw [isMinor_iff]
  refine ⟨B, ?_⟩
  rw [isMinorModel_iff]
  refine ⟨fun w ↦ ⟨f w, hfw_mem w⟩, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [connected_iff]
    have hreach_base : ∀ x (hx : x ∈ B w), (G.induce (B w)).Reachable ⟨f w, hfw_mem w⟩ ⟨x, hx⟩ := by
      intro x hx
      rcases hx with rfl | ⟨v, h, hout, hx_dl⟩
      · exact .refl _
      · have hnot_nil : ¬ (P h).Nil := by
          intro hnil
          exact hf_inj.ne h.ne hnil.eq
        have hsub : ∀ y ∈ (P h).support.dropLast, y ∈ B w :=
          fun y hy ↦ Or.inr ⟨v, h, hout, hy⟩
        exact reachable_induce_dropLast_of_walk (P h) hnot_nil hsub hx_dl
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hreach_base x hx).symm.trans (hreach_base y hy),
      ⟨⟨f w, hfw_mem w⟩⟩⟩
  · change Disjoint (B w₁) (B w₂)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with rfl | ⟨v₁, h₁, hout₁, hz₁_dl⟩
    · rcases hz₂ with heq | ⟨v₂, h₂, hout₂, hz₂_dl⟩
      · exact hne (hf_inj heq)
      · obtain ⟨hz_supp, hz_ne_fv₂⟩ := mem_dropLast_support_of_isPath (hP_path h₂) hz₂_dl
        rcases hP_avoid h₂ w₁ hz_supp with rfl | rfl
        · exact hne rfl
        · exact hz_ne_fv₂ rfl
    · rcases hz₂ with rfl | ⟨v₂, h₂, hout₂, hz₂_dl⟩
      · obtain ⟨hz_supp, hz_ne_fv₁⟩ := mem_dropLast_support_of_isPath (hP_path h₁) hz₁_dl
        rcases hP_avoid h₁ w₂ hz_supp with rfl | rfl
        · exact hne rfl
        · exact hz_ne_fv₁ rfl
      · obtain ⟨hz₁_supp, hz_ne_fv₁⟩ := mem_dropLast_support_of_isPath (hP_path h₁) hz₁_dl
        obtain ⟨hz₂_supp, hz_ne_fv₂⟩ := mem_dropLast_support_of_isPath (hP_path h₂) hz₂_dl
        have hedge_ne : s(w₁, v₁) ≠ s(w₂, v₂) := by
          intro heq
          have hsrc : w₁ = w₂ := by
            rw [← hout₁, ← hout₂, heq]
          exact hne hsrc
        obtain ⟨hz_end₁, hz_end₂⟩ := hP_disj h₁ h₂ hedge_ne z hz₁_supp hz₂_supp
        have hz_eq₁ : z = f w₁ := hz_end₁.resolve_right hz_ne_fv₁
        have hz_eq₂ : z = f w₂ := hz_end₂.resolve_right hz_ne_fv₂
        exact hne (hf_inj (hz_eq₁.symm.trans hz_eq₂))
  · have hmem_out : (Quot.out s(u, v)).1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
    rw [Sym2.mem_iff] at hmem_out
    rcases hmem_out with hout_u | hout_v
    · have hnot_nil : ¬ (P huv).Nil := fun hnil ↦ hf_inj.ne huv.ne hnil.eq
      exact ⟨(P huv).penultimate,
        Or.inr ⟨v, huv, hout_u, Walk.penultimate_mem_dropLast_support hnot_nil⟩,
        f v, hfw_mem v, Walk.adj_penultimate hnot_nil⟩
    · have hout_v' : (Quot.out s(v, u)).1 = v := by
        rw [Sym2.eq_swap]
        exact hout_v
      have hnot_nil : ¬ (P huv.symm).Nil := fun hnil ↦ hf_inj.ne huv.symm.ne hnil.eq
      exact ⟨f u, hfw_mem u, (P huv.symm).penultimate,
        Or.inr ⟨u, huv.symm, hout_v', Walk.penultimate_mem_dropLast_support hnot_nil⟩,
        (Walk.adj_penultimate hnot_nil).symm⟩

/-- Every topological minor of $G$ is a minor of $G$. -/
theorem IsTopologicalMinor.isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsTopologicalMinor H G) : IsMinor H G := by
  rcases h with ⟨f, hf⟩
  exact hf.isMinor

/-- Given a topological minor model of $H$ in $G$ with branch-vertex map `f`, the open neighborhood
`H.neighborSet w` embeds injectively into `G.neighborSet (f w)` by sending each neighbor $u$ of $w$
to the second vertex along the simple path realizing the edge $\{w, u\}$. -/
noncomputable def IsTopologicalMinorModel.neighborSetEmbedding {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : IsTopologicalMinorModel H G f) (w : W) :
    H.neighborSet w ↪ G.neighborSet (f w) := by
  let P := hf.2.choose
  have hP_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath := hf.2.choose_spec.2.1
  have hP_disj := hf.2.choose_spec.2.2.2
  refine ⟨fun u ↦ ⟨(P u.property).snd, ?_⟩, ?_⟩
  · have hnot_nil : ¬ (P u.property).Nil := fun hnil ↦ hf.injective.ne u.property.ne hnil.eq
    exact Walk.adj_snd hnot_nil
  · intro u₁ u₂ heq
    apply Subtype.ext
    by_contra hne
    have hval : (P u₁.property).snd = (P u₂.property).snd := congrArg Subtype.val heq
    have hnot_nil₁ : ¬ (P u₁.property).Nil := fun hnil ↦ hf.injective.ne u₁.property.ne hnil.eq
    have hnot_nil₂ : ¬ (P u₂.property).Nil := fun hnil ↦ hf.injective.ne u₂.property.ne hnil.eq
    have hadj_snd₁ : G.Adj (f w) (P u₁.property).snd := Walk.adj_snd hnot_nil₁
    have hsnd_ne_fw : (P u₁.property).snd ≠ f w := hadj_snd₁.ne.symm
    have hsnd_mem₁ : (P u₁.property).snd ∈ (P u₁.property).support :=
        (P u₁.property).getVert_mem_support 1
    have hsnd_mem₂ : (P u₁.property).snd ∈ (P u₂.property).support := by
      rw [hval]
      exact (P u₂.property).getVert_mem_support 1
    have hedge_ne : s(w, u₁.val) ≠ s(w, u₂.val) := by
      intro hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h12⟩ | ⟨hw₂, hu₁w⟩
      · exact hne h12
      · exact u₂.property.ne hw₂
    obtain ⟨hend₁, hend₂⟩ :=
        hP_disj u₁.property u₂.property hedge_ne (P u₁.property).snd hsnd_mem₁ hsnd_mem₂
    have heq₁ : (P u₁.property).snd = f u₁.val := hend₁.resolve_left hsnd_ne_fw
    have heq₂ : (P u₁.property).snd = f u₂.val := hend₂.resolve_left hsnd_ne_fw
    exact hne (hf.injective (heq₁.symm.trans heq₂))

/-- Underlying vertex value of `SimpleGraph.IsTopologicalMinorModel.neighborSetEmbedding`. -/
@[simp]
lemma IsTopologicalMinorModel.neighborSetEmbedding_apply_coe {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : IsTopologicalMinorModel H G f) (w : W)
    (u : H.neighborSet w) :
    ((hf.neighborSetEmbedding w u : G.neighborSet (f w)) : V) = (hf.2.choose u.property).snd := rfl

/-- Extended-cardinality neighborhood monotonicity at every branch vertex of a topological minor
model: $|N_H(w)| \le |N_G(f(w))|$ in `ℕ∞` without finiteness assumptions. -/
theorem IsTopologicalMinorModel.encard_neighborSet_le {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : IsTopologicalMinorModel H G f) (w : W) :
    (H.neighborSet w).encard ≤ (G.neighborSet (f w)).encard :=
  (hf.neighborSetEmbedding w).encard_le

/-- Natural-cardinality neighborhood monotonicity at a branch vertex of a topological minor model
when the host open neighborhood `G.neighborSet (f w)` is finite (implying `H.neighborSet w` is also
finite). -/
theorem IsTopologicalMinorModel.ncard_neighborSet_le {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : IsTopologicalMinorModel H G f) (w : W)
    (hGfin : (G.neighborSet (f w)).Finite) :
    (H.neighborSet w).ncard ≤ (G.neighborSet (f w)).ncard := by
  have hle := hf.encard_neighborSet_le w
  have hHfin : (H.neighborSet w).Finite := hGfin.finite_of_encard_le hle
  rwa [← Nat.cast_le (α := ℕ∞), hHfin.cast_ncard_eq, hGfin.cast_ncard_eq]

/-- Degree monotonicity at a branch vertex of a topological minor model:
$\deg_H(w) \le \deg_G(f(w))$. -/
theorem IsTopologicalMinorModel.degree_le {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : IsTopologicalMinorModel H G f) (w : W)
    [Fintype (H.neighborSet w)] [Fintype (G.neighborSet (f w))] :
    H.degree w ≤ G.degree (f w) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_embedding (hf.neighborSetEmbedding w)

/-- Negative topological-minor witness on `Fin 2`: `completeGraph (Fin 2)` is not a topological
minor of the edgeless graph on `Fin 2`. -/
theorem not_isTopologicalMinor_completeGraph_fin2_bot_fin2 :
    ¬ IsTopologicalMinor (completeGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨f, hf⟩
  have h := (hf.neighborSetEmbedding (0 : Fin 2) ⟨1, by decide⟩).property
  exact h

end BasicProperties

end SimpleGraph
