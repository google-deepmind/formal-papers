module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.Grid.InfinitePath
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

/-!
# Complementary Prisms of Simple Graphs

Given a simple graph `G : SimpleGraph V`, its *complementary prism* $G \overline{G}$
(`SimpleGraph.complementaryPrism G`) is the simple graph on the disjoint union $V \oplus V$ formed
by taking one copy of $G$ on the left summand, one copy of the complement $G^c$ on the right
summand, and adding the perfect matching joining each vertex $v \in V$ on the left to its twin
$\overline{v} \in V$ on the right.

This module develops the foundational structural, metric/connectivity, clique, simplicial-vertex,
and induced-path API for complementary prisms on universe-polymorphic vertex types under standard
Lean axioms.

## Main declarations

- **Construction & decidability**: `SimpleGraph.complementaryPrism`,
  `SimpleGraph.instDecidableRelComplementaryPrismAdj`, `SimpleGraph.complementaryPrism_def`,
  `SimpleGraph.complementaryPrism_adj_inl`, `SimpleGraph.complementaryPrism_adj_inr`,
  `SimpleGraph.complementaryPrism_adj_inl_inr`, `SimpleGraph.complementaryPrism_adj_inr_inl`.
- **Induced embeddings & graph isomorphisms**: `SimpleGraph.complementaryPrismInl`,
  `SimpleGraph.complementaryPrismInl_apply`, `SimpleGraph.complementaryPrismInr`,
  `SimpleGraph.complementaryPrismInr_apply`, `SimpleGraph.complementaryPrismMap`,
  `SimpleGraph.complementaryPrismMap_apply_inl`, `SimpleGraph.complementaryPrismMap_apply_inr`,
  `SimpleGraph.complementaryPrismMap_symm_apply_inl`,
  `SimpleGraph.complementaryPrismMap_symm_apply_inr`, `SimpleGraph.complementaryPrismMap_refl`,
  `SimpleGraph.complementaryPrismMap_symm`, `SimpleGraph.complementaryPrismMap_trans`,
  `SimpleGraph.complementaryPrismComplEquiv`,
  `SimpleGraph.complementaryPrismComplEquiv_apply_inl`,
  `SimpleGraph.complementaryPrismComplEquiv_apply_inr`,
  `SimpleGraph.complementaryPrismComplEquiv_symm_apply_inl`,
  `SimpleGraph.complementaryPrismComplEquiv_symm_apply_inr`.
- **Structural properties**: `SimpleGraph.connected_complementaryPrism`,
  `SimpleGraph.isSimplicial_complementaryPrism_inl_iff`,
  `SimpleGraph.isSimplicial_complementaryPrism_inr_iff`,
  `SimpleGraph.isClique_complementaryPrism_inl_image_iff`,
  `SimpleGraph.isClique_complementaryPrism_inr_image_iff`.
- **Induced-path builders**: `SimpleGraph.Walk.IsInducedPath.complementaryPrism_append_inr`,
  `SimpleGraph.Walk.IsInducedPath.complementaryPrism_compl_append_inl`,
  `SimpleGraph.isInducedPath_complementaryPrism_four_of_not_adj`.

## References

* Neethu P. K., Ullas Chandran S. V., Julliano R. Nascimento, *On the monophonic convexity in
  complementary prisms*, arXiv:2208.10215 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ConstructionAndEquivariance

variable {V W : Type*}

/-- The *complementary prism* $G \overline{G}$ of a simple graph `G : SimpleGraph V` is the simple
graph on `V ⊕ V` obtained from the disjoint union of `G` (on `Sum.inl '' Set.univ`) and its
complement `Gᶜ` (on `Sum.inr '' Set.univ`) by adding the matching edge between `Sum.inl v` and
`Sum.inr v` for every vertex `v : V`. -/
def complementaryPrism (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => Gᶜ.Adj u v
    | .inl u, .inr v => u = v
    | .inr u, .inl v => u = v
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => Gᶜ.adj_symm
    | .inl _, .inr _ => Eq.symm
    | .inr _, .inl _ => Eq.symm
  loopless := ⟨by
    rintro (u | u)
    · exact G.loopless.irrefl u
    · exact Gᶜ.loopless.irrefl u⟩

/-- Definitional pattern-matching expansion of adjacency in `SimpleGraph.complementaryPrism`. -/
theorem complementaryPrism_def (G : SimpleGraph V) (x y : V ⊕ V) :
    G.complementaryPrism.Adj x y =
      match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inr u, .inr v => Gᶜ.Adj u v
      | .inl u, .inr v => u = v
      | .inr u, .inl v => u = v := by
  cases x <;> cases y <;> rfl

@[simp, grind =]
theorem complementaryPrism_adj_inl (G : SimpleGraph V) (u v : V) :
    G.complementaryPrism.Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rw [complementaryPrism_def]

@[simp, grind =]
theorem complementaryPrism_adj_inr (G : SimpleGraph V) (u v : V) :
    G.complementaryPrism.Adj (.inr u) (.inr v) ↔ Gᶜ.Adj u v := by
  rw [complementaryPrism_def]

@[simp, grind =]
theorem complementaryPrism_adj_inl_inr (G : SimpleGraph V) (u v : V) :
    G.complementaryPrism.Adj (.inl u) (.inr v) ↔ u = v := by
  rw [complementaryPrism_def]

@[simp, grind =]
theorem complementaryPrism_adj_inr_inl (G : SimpleGraph V) (u v : V) :
    G.complementaryPrism.Adj (.inr u) (.inl v) ↔ u = v := by
  rw [complementaryPrism_def]

/-- Decidable adjacency on `G.complementaryPrism` from decidable adjacency on `G` and decidable
equality on `V`. -/
instance instDecidableRelComplementaryPrismAdj (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] : DecidableRel G.complementaryPrism.Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) (complementaryPrism_adj_inl G u v).symm
  | .inr u, .inr v =>
    decidable_of_iff (u ≠ v ∧ ¬ G.Adj u v)
      ((complementaryPrism_adj_inr G u v).trans (compl_adj G u v)).symm
  | .inl u, .inr v => decidable_of_iff (u = v) (complementaryPrism_adj_inl_inr G u v).symm
  | .inr u, .inl v => decidable_of_iff (u = v) (complementaryPrism_adj_inr_inl G u v).symm

/-- Canonical induced graph embedding of `G` into the left half of `G.complementaryPrism`. -/
@[expose]
def complementaryPrismInl (G : SimpleGraph V) : G ↪g G.complementaryPrism where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := complementaryPrism_adj_inl G _ _

@[simp, grind =]
theorem complementaryPrismInl_apply (G : SimpleGraph V) (v : V) :
    G.complementaryPrismInl v = .inl v :=
  rfl

/-- Canonical induced graph embedding of `Gᶜ` into the right half of `G.complementaryPrism`. -/
@[expose]
def complementaryPrismInr (G : SimpleGraph V) : Gᶜ ↪g G.complementaryPrism where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := complementaryPrism_adj_inr G _ _

@[simp, grind =]
theorem complementaryPrismInr_apply (G : SimpleGraph V) (v : V) :
    G.complementaryPrismInr v = .inr v :=
  rfl

/-- Functorial graph isomorphism `G.complementaryPrism ≃g H.complementaryPrism` induced by a graph
isomorphism `e : G ≃g H`. -/
def complementaryPrismMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.complementaryPrism ≃g H.complementaryPrism where
  toEquiv := e.toEquiv.sumCongr e.toEquiv
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, complementaryPrism_adj_inl,
        RelIso.coe_fn_toEquiv, e.map_adj_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, complementaryPrism_adj_inl_inr,
        RelIso.coe_fn_toEquiv, e.injective.eq_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, complementaryPrism_adj_inr_inl,
        RelIso.coe_fn_toEquiv, e.injective.eq_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, complementaryPrism_adj_inr, compl_adj,
        RelIso.coe_fn_toEquiv, ne_eq, e.injective.eq_iff, e.map_adj_iff]

@[simp, grind =]
theorem complementaryPrismMap_apply_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) :
    complementaryPrismMap e (.inl v) = .inl (e v) := by
  rfl

@[simp, grind =]
theorem complementaryPrismMap_apply_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) :
    complementaryPrismMap e (.inr v) = .inr (e v) := by
  rfl

@[simp, grind =]
theorem complementaryPrismMap_symm_apply_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : W) :
    (complementaryPrismMap e).symm (.inl w) = .inl (e.symm w) := by
  rfl

@[simp, grind =]
theorem complementaryPrismMap_symm_apply_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : W) :
    (complementaryPrismMap e).symm (.inr w) = .inr (e.symm w) := by
  rfl

/-- `SimpleGraph.complementaryPrismMap` sends the identity graph isomorphism to the identity graph
isomorphism. -/
@[simp]
theorem complementaryPrismMap_refl (G : SimpleGraph V) :
    complementaryPrismMap (Iso.refl : G ≃g G) = Iso.refl := by
  ext (v | v) <;> simp

/-- `SimpleGraph.complementaryPrismMap` commutes with taking inverse graph isomorphisms. -/
theorem complementaryPrismMap_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (complementaryPrismMap e).symm = complementaryPrismMap e.symm := by
  ext (w | w) <;> simp

/-- `SimpleGraph.complementaryPrismMap` commutes with composition of graph isomorphisms. -/
theorem complementaryPrismMap_trans {U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (e₁ : G ≃g H) (e₂ : H ≃g K) :
    (complementaryPrismMap e₁).trans (complementaryPrismMap e₂) =
      complementaryPrismMap (e₁.trans e₂) := by
  ext (v | v) <;> simp

/-- Canonical graph isomorphism `G.complementaryPrism ≃g Gᶜ.complementaryPrism` swapping the two
copies of `V` via `Equiv.sumComm`. -/
def complementaryPrismComplEquiv (G : SimpleGraph V) :
    G.complementaryPrism ≃g Gᶜ.complementaryPrism where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> simp

@[simp, grind =]
theorem complementaryPrismComplEquiv_apply_inl (G : SimpleGraph V) (v : V) :
    G.complementaryPrismComplEquiv (.inl v) = .inr v := by
  rfl

@[simp, grind =]
theorem complementaryPrismComplEquiv_apply_inr (G : SimpleGraph V) (v : V) :
    G.complementaryPrismComplEquiv (.inr v) = .inl v := by
  rfl

@[simp, grind =]
theorem complementaryPrismComplEquiv_symm_apply_inl (G : SimpleGraph V) (v : V) :
    G.complementaryPrismComplEquiv.symm (.inl v) = .inr v := by
  rfl

@[simp, grind =]
theorem complementaryPrismComplEquiv_symm_apply_inr (G : SimpleGraph V) (v : V) :
    G.complementaryPrismComplEquiv.symm (.inr v) = .inl v := by
  rfl

end ConstructionAndEquivariance

section StructuralProperties

variable {V : Type*}

private lemma reachable_complementaryPrism_inl (G : SimpleGraph V) (u v : V) :
    G.complementaryPrism.Reachable (.inl u) (.inl v) := by
  by_cases heq : u = v
  · subst heq; exact Reachable.rfl
  · by_cases hadj : G.Adj u v
    · exact Adj.reachable (by simpa using hadj)
    · have h1 : G.complementaryPrism.Adj (.inl u) (.inr u) := by simp
      have h2 : G.complementaryPrism.Adj (.inr u) (.inr v) := by simp [heq, hadj]
      have h3 : G.complementaryPrism.Adj (.inr v) (.inl v) := by simp
      exact h1.reachable.trans (h2.reachable.trans h3.reachable)

/-- For every nonempty vertex type `V`, the complementary prism `G.complementaryPrism` is
connected. -/
theorem connected_complementaryPrism [Nonempty V] (G : SimpleGraph V) :
    G.complementaryPrism.Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨.inl v₀⟩
  have hreach_left : ∀ z : V ⊕ V, ∃ a : V, G.complementaryPrism.Reachable z (.inl a) := by
    rintro (a | a)
    · exact ⟨a, Reachable.rfl⟩
    · exact ⟨a, Adj.reachable (by simp)⟩
  obtain ⟨a, ha⟩ := hreach_left x
  obtain ⟨b, hb⟩ := hreach_left y
  exact ha.trans ((reachable_complementaryPrism_inl G a b).trans hb.symm)

/-- A left vertex `Sum.inl v` is simplicial in `G.complementaryPrism` if and only if `v` is
isolated in `G` (`G.neighborSet v = ∅`). -/
theorem isSimplicial_complementaryPrism_inl_iff (G : SimpleGraph V) (v : V) :
    G.complementaryPrism.IsSimplicial (.inl v) ↔ G.neighborSet v = ∅ := by
  rw [isSimplicial_iff, isClique_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hcl u hu
    have hu_mem : Sum.inl u ∈ G.complementaryPrism.neighborSet (.inl v) := by
      simpa [mem_neighborSet] using hu
    have hv_mem : Sum.inr v ∈ G.complementaryPrism.neighborSet (.inl v) := by
      simp [mem_neighborSet]
    have hadj := hcl hu_mem hv_mem (by simp)
    rw [complementaryPrism_adj_inl_inr] at hadj
    subst hadj
    exact G.loopless.irrefl u hu
  · intro hiso x hx y hy hne
    rcases x with a | a <;> rcases y with b | b
    · exact False.elim (hiso a (by simpa [mem_neighborSet] using hx))
    · exact False.elim (hiso a (by simpa [mem_neighborSet] using hx))
    · exact False.elim (hiso b (by simpa [mem_neighborSet] using hy))
    · have ha : v = a := by simpa [mem_neighborSet] using hx
      have hb : v = b := by simpa [mem_neighborSet] using hy
      exact False.elim (hne (by rw [← ha, ← hb]))

/-- A right vertex `Sum.inr v` is simplicial in `G.complementaryPrism` if and only if `v` is
isolated in `Gᶜ` (`Gᶜ.neighborSet v = ∅`, i.e., `v` is dominating in `G`). -/
theorem isSimplicial_complementaryPrism_inr_iff (G : SimpleGraph V) (v : V) :
    G.complementaryPrism.IsSimplicial (.inr v) ↔ Gᶜ.neighborSet v = ∅ := by
  have heq : (Sum.inr v : V ⊕ V) = G.complementaryPrismComplEquiv.symm (.inl v) := by simp
  rw [heq, G.complementaryPrismComplEquiv.symm.isSimplicial_iff,
    isSimplicial_complementaryPrism_inl_iff]

/-- A subset `Sum.inl '' S` of the left copy is a clique in `G.complementaryPrism` if and only if
`S` is a clique in `G`. -/
theorem isClique_complementaryPrism_inl_image_iff (G : SimpleGraph V) (S : Set V) :
    G.complementaryPrism.IsClique (Sum.inl '' S) ↔ G.IsClique S := by
  simp only [isClique_iff, Set.Pairwise]
  constructor
  · intro h u hu v hv hne
    exact (complementaryPrism_adj_inl G u v).mp
      (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (Sum.inl_injective.ne hne))
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact (complementaryPrism_adj_inl G u v).mpr (h hu hv fun huv ↦ hne (congrArg Sum.inl huv))

/-- A subset `Sum.inr '' S` of the right copy is a clique in `G.complementaryPrism` if and only if
`S` is an independent set in `G`. -/
theorem isClique_complementaryPrism_inr_image_iff (G : SimpleGraph V) (S : Set V) :
    G.complementaryPrism.IsClique (Sum.inr '' S) ↔ G.IsIndepSet S := by
  simp only [isClique_iff, isIndepSet_iff, Set.Pairwise]
  constructor
  · intro h u hu v hv hne
    have hadj : Gᶜ.Adj u v := (complementaryPrism_adj_inr G u v).mp
      (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (Sum.inr_injective.ne hne))
    exact (compl_adj G u v).mp hadj |>.2
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have hne' : u ≠ v := fun huv ↦ hne (congrArg Sum.inr huv)
    exact (complementaryPrism_adj_inr G u v).mpr ((compl_adj G u v).mpr ⟨hne', h hu hv hne'⟩)

end StructuralProperties

section InducedPaths

variable {V : Type*} {G : SimpleGraph V}

private lemma isInducedPath_map_embedding {W : Type*} {H : SimpleGraph W} (f : G ↪g H)
    {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    (p.map f.toHom).IsInducedPath := by
  rw [Walk.isInducedPath_iff] at hp ⊢
  refine ⟨Walk.IsPath.mk' ?_, fun x hx y hy hadj ↦ ?_⟩
  · rw [Walk.support_map]
    exact hp.1.support_nodup.map f.injective
  · rw [Walk.support_map, List.mem_map] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have he₀ := hp.2 x₀ hx₀ y₀ hy₀ (f.map_adj_iff.mp hadj)
    rw [Walk.edges_map, List.mem_map]
    exact ⟨s(x₀, y₀), he₀, rfl⟩

/-- Appending the matching edge `Sum.inl v — Sum.inr v` to an induced path `p : G.Walk u v` mapped
into the left half of `G.complementaryPrism` produces an induced path in
`G.complementaryPrism`. -/
theorem Walk.IsInducedPath.complementaryPrism_append_inr {u v : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) :
    ((p.map G.complementaryPrismInl.toHom).append
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl v) (.inr v)) .nil)).IsInducedPath := by
  have hp' : (p.map G.complementaryPrismInl.toHom).IsInducedPath :=
    isInducedPath_map_embedding G.complementaryPrismInl hp
  have hstep : G.complementaryPrism.Adj (G.complementaryPrismInl.toHom v) (.inr v) := by simp
  refine hp'.append (q := Walk.cons hstep .nil) hstep.isInducedPath_toWalk ?_ ?_
  · intro x hx y hy hxy
    subst hxy
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hy
    rcases hy with h | h
    · exact h
    · simp only [Embedding.coe_toHom, complementaryPrismInl_apply] at h
      exact False.elim (nomatch h)
  · intro x hx hxv y hy hyv hadj
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hyv rfl
    · simp only [Embedding.coe_toHom, complementaryPrismInl_apply,
        complementaryPrism_adj_inl_inr] at hadj hxv
      exact hxv (congrArg Sum.inl hadj)

/-- Appending the matching edge `Sum.inr v — Sum.inl v` to an induced path `p : Gᶜ.Walk u v` mapped
into the right half of `G.complementaryPrism` produces an induced path in
`G.complementaryPrism`. -/
theorem Walk.IsInducedPath.complementaryPrism_compl_append_inl {u v : V} {p : Gᶜ.Walk u v}
    (hp : p.IsInducedPath) :
    ((p.map G.complementaryPrismInr.toHom).append
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inr v) (.inl v)) .nil)).IsInducedPath := by
  have hp' : (p.map G.complementaryPrismInr.toHom).IsInducedPath :=
    isInducedPath_map_embedding G.complementaryPrismInr hp
  have hstep : G.complementaryPrism.Adj (G.complementaryPrismInr.toHom v) (.inl v) := by simp
  refine hp'.append (q := Walk.cons hstep .nil) hstep.isInducedPath_toWalk ?_ ?_
  · intro x hx y hy hxy
    subst hxy
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hy
    rcases hy with h | h
    · exact h
    · simp only [Embedding.coe_toHom, complementaryPrismInr_apply] at h
      exact False.elim (nomatch h)
  · intro x hx hxv y hy hyv hadj
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hyv rfl
    · simp only [Embedding.coe_toHom, complementaryPrismInr_apply,
        complementaryPrism_adj_inr_inl] at hadj hxv
      exact hxv (congrArg Sum.inr hadj)

/-- Whenever `u ≠ v` and `¬ G.Adj u v`, the $3$-edge walk
`Sum.inl u — Sum.inr u — Sum.inr v — Sum.inl v` is an induced path in `G.complementaryPrism`. -/
theorem isInducedPath_complementaryPrism_four_of_not_adj {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (Walk.cons (by simp : G.complementaryPrism.Adj (.inl u) (.inr u))
      (Walk.cons (by simp [hne, hnadj] : G.complementaryPrism.Adj (.inr u) (.inr v))
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr v) (.inl v))
          .nil))).IsInducedPath := by
  have hc : Gᶜ.Adj u v := (compl_adj G u v).mpr ⟨hne, hnadj⟩
  have htail :
      (Walk.cons (by simp [hne, hnadj] : G.complementaryPrism.Adj (.inr u) (.inr v))
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr v) (.inl v))
          .nil)).IsInducedPath :=
    hc.isInducedPath_toWalk.complementaryPrism_compl_append_inl
  have hhead : G.complementaryPrism.Adj (.inl u) (.inr u) := by simp
  have heq :
      Walk.cons hhead
        (Walk.cons (by simp [hne, hnadj] : G.complementaryPrism.Adj (.inr u) (.inr v))
          (Walk.cons (by simp : G.complementaryPrism.Adj (.inr v) (.inl v)) .nil)) =
      (Walk.cons hhead .nil).append
        (Walk.cons (by simp [hne, hnadj] : G.complementaryPrism.Adj (.inr u) (.inr v))
          (Walk.cons (by simp : G.complementaryPrism.Adj (.inr v) (.inl v)) .nil)) := rfl
  rw [heq]
  refine hhead.isInducedPath_toWalk.append htail ?_ ?_
  · intro x hx y hy hxy
    subst hxy
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with h | h | h
      · exact False.elim (nomatch h)
      · exact False.elim (nomatch h)
      · exact False.elim (hne (Sum.inl.inj h))
    · rfl
  · intro x hx hxu y hy hyu hadj
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl | rfl
      · exact hyu rfl
      · simp only [complementaryPrism_adj_inl_inr] at hadj
        exact hne hadj
      · simp only [complementaryPrism_adj_inl] at hadj
        exact hnadj hadj
    · exact hxu rfl

end InducedPaths

end SimpleGraph
