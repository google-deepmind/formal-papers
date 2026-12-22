module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Linked Graphs: Definitions, Basic Criteria, and Menger Lifting

This module develops the foundational theory of $k$-linked simple graphs:

1. **`PaperLib.SimpleGraph.IsLinked`**: a simple graph $G$ on $V$ is $k$-linked if $|V| \ge 2k$
   and every injection $f \colon \mathrm{Fin}\,k \oplus \mathrm{Fin}\,k \hookrightarrow V$ of $2k$
   distinct terminals admits $k$ pairwise vertex-disjoint simple paths in $G$ joining
   $f(\mathrm{inl}\,i)$ to $f(\mathrm{inr}\,i)$ for all $i \in \mathrm{Fin}\,k$. Includes `_def`,
   `_iff`, monotonicity under graph inclusion, downward closure in $k$, isomorphism invariance, and
   base cases ($k = 0$ and complete graphs).
2. **Minimum-degree and connected-density linkage criteria**:
   - `PaperLib.SimpleGraph.isLinked_of_two_mul_minDegree`: if $2k \le |V|$ and
     $|V| + 3k \le 2\,\delta(G)$, then $G$ is $k$-linked via paths of length at most $2$.
   - `PaperLib.SimpleGraph.mul_minDegree_add_one_le_card_of_min_length`: independent closed
     neighborhoods along a shortest walk of length at least $3(b - 1)$ give
     $b(\delta(H) + 1) \le |V|$.
   - `PaperLib.SimpleGraph.isLinked_of_isVertexConnected_of_minDegree`: for any ball count
     $b \ge 2$ and $k \ge 1$, if $G$ is $(3(b - 1)(k - 1) + 1)$-vertex-connected, $2k \le |V|$, and
     $|V| + b \cdot 3(b - 1)(k - 1) < b(\delta(G) + 1)$, then $G$ is $k$-linked via greedy
     shortest paths of length at most $3b - 4$.
3. **Menger lifting from a $k$-linked induced subgraph**:
   - `PaperLib.SimpleGraph.isLinked_of_isVertexConnected_of_induce`: if a finite graph $G$ is
     $2k$-vertex-connected and contains a subset $S \subseteq V$ with $2k \le S.\mathrm{ncard}$
     such that $G[S]$ is $k$-linked, then $G$ is $k$-linked.

## Main declarations

* `PaperLib.SimpleGraph.IsLinked`, `PaperLib.SimpleGraph.isLinked_def`,
  `PaperLib.SimpleGraph.isLinked_iff`, `PaperLib.SimpleGraph.IsLinked.card_le`,
  `PaperLib.SimpleGraph.IsLinked.mono`, `PaperLib.SimpleGraph.IsLinked.anti`,
  `PaperLib.SimpleGraph.Iso.isLinked_iff`, `PaperLib.SimpleGraph.isLinked_zero`,
  `PaperLib.SimpleGraph.isLinked_top`.
* `PaperLib.SimpleGraph.isLinked_of_two_mul_minDegree`,
  `PaperLib.SimpleGraph.mul_minDegree_add_one_le_card_of_min_length`,
  `PaperLib.SimpleGraph.isLinked_of_isVertexConnected_of_minDegree`.
* `PaperLib.SimpleGraph.isLinked_of_isVertexConnected_of_induce`.

## References

* Wanting Sun, Guanghui Wang, Pingchuan Yang, *Subdivision-free graphs with the maximum spectral
  radius*, arXiv:2507.04257 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Definitions

variable {V W : Type*}

/-- A simple graph $G$ on $V$ is *$k$-linked* if $V$ has at least $2k$ vertices and for every
$2k$ distinct vertices $s_0, \dots, s_{k-1}, t_0, \dots, t_{k-1} \in V$, there exist $k$ pairwise
vertex-disjoint simple paths $P_0, \dots, P_{k-1}$ in $G$ such that $P_i$ joins $s_i$ to $t_i$.
-/
@[expose] def IsLinked (k : ℕ) (G : SimpleGraph V) : Prop :=
  (2 * k : ℕ∞) ≤ ENat.card V ∧
    ∀ f : Fin k ⊕ Fin k ↪ V,
      ∃ P : ∀ i : Fin k, G.Walk (f (.inl i)) (f (.inr i)),
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).support.Disjoint (P j).support

/-- Definitional expansion of `PaperLib.SimpleGraph.IsLinked`. -/
lemma isLinked_def (k : ℕ) (G : SimpleGraph V) :
    IsLinked k G =
      ((2 * k : ℕ∞) ≤ ENat.card V ∧
        ∀ f : Fin k ⊕ Fin k ↪ V,
          ∃ P : ∀ i : Fin k, G.Walk (f (.inl i)) (f (.inr i)),
            (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).support.Disjoint (P j).support) :=
  rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsLinked`. -/
lemma isLinked_iff (k : ℕ) (G : SimpleGraph V) :
    IsLinked k G ↔
      (2 * k : ℕ∞) ≤ ENat.card V ∧
        ∀ f : Fin k ⊕ Fin k ↪ V,
          ∃ P : ∀ i : Fin k, G.Walk (f (.inl i)) (f (.inr i)),
            (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).support.Disjoint (P j).support :=
  Iff.rfl

/-- A $k$-linked graph has at least $2k$ vertices. -/
theorem IsLinked.card_le {k : ℕ} {G : SimpleGraph V} (h : IsLinked k G) :
    (2 * k : ℕ∞) ≤ ENat.card V :=
  h.1

/-- `IsLinked` is monotone under taking supergraphs (`G ≤ H`). -/
theorem IsLinked.mono {k : ℕ} {G H : SimpleGraph V} (hGH : G ≤ H) (h : IsLinked k G) :
    IsLinked k H := by
  refine ⟨h.1, fun f ↦ ?_⟩
  obtain ⟨P, hP, hdisj⟩ := h.2 f
  refine ⟨fun i ↦ (P i).mapLe hGH, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa using hP i
  · simpa using hdisj hij

/-- `IsLinked` is antitone in the parameter $k$. -/
theorem IsLinked.anti {k l : ℕ} (hlk : l ≤ k) {G : SimpleGraph V} (h : IsLinked k G) :
    IsLinked l G := by
  classical
  refine ⟨le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 hlk) h.1, fun f ↦ ?_⟩
  have hex : ∃ g : Fin (k - l) ⊕ Fin (k - l) ↪ ↑(Set.range f)ᶜ, True := by
    rcases finite_or_infinite V with hfin | hinf
    · let _ := Fintype.ofFinite V
      have hV_le : 2 * k ≤ Fintype.card V := by
        have h1 := h.1
        rw [ENat.card_eq_coe_fintype_card] at h1
        exact_mod_cast h1
      have hcard_range : (Finset.univ.image f).card = 2 * l := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, two_mul]
      have hcard_compl : 2 * (k - l) ≤ Fintype.card ↑(Set.range f)ᶜ := by
        have heq : (Finset.univ \ Finset.univ.image f : Finset V).card =
            Fintype.card ↑(Set.range f)ᶜ := by
          rw [Fintype.card_subtype]
          congr 1
          ext x
          simp
        rw [← heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hcard_range]
        omega
      let finEmb : Fin (k - l) ⊕ Fin (k - l) ↪ Fin (2 * (k - l)) :=
        ⟨Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun i ↦ ⟨(k - l) + i.val, by omega⟩), by
          rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h
          · exact congrArg Sum.inl (Fin.ext h)
          · omega
          · omega
          · exact congrArg Sum.inr (Fin.ext (by omega))⟩
      let eqv2 := Fintype.equivFin ↑(Set.range f)ᶜ
      let emb : Fin (k - l) ⊕ Fin (k - l) ↪ ↑(Set.range f)ᶜ :=
        finEmb.trans ((Fin.castLEEmb hcard_compl).trans eqv2.symm.toEmbedding)
      exact ⟨emb, trivial⟩
    · have hinf_compl : Infinite ↑(Set.range f)ᶜ :=
        (Set.finite_range f).infinite_compl.to_subtype
      let natEmb := Infinite.natEmbedding ↑(Set.range f)ᶜ
      let finEmb : Fin (k - l) ⊕ Fin (k - l) ↪ ℕ :=
        ⟨Sum.elim (fun i ↦ i.val) (fun i ↦ (k - l) + i.val), by
          rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
          · exact congrArg Sum.inl (Fin.ext h)
          · exact False.elim (by omega)
          · exact False.elim (by omega)
          · exact congrArg Sum.inr (Fin.ext (by omega))⟩
      exact ⟨finEmb.trans natEmb, trivial⟩
  obtain ⟨g, -⟩ := hex
  let F : Fin k ⊕ Fin k → V := fun x ↦
    match x with
    | .inl j =>
      if hj : j.val < l then f (.inl ⟨j.val, hj⟩)
      else (g (.inl ⟨j.val - l, by omega⟩)).val
    | .inr j =>
      if hj : j.val < l then f (.inr ⟨j.val, hj⟩)
      else (g (.inr ⟨j.val - l, by omega⟩)).val
  have hF_inj : Function.Injective F := by
    rintro (a | a) (b | b) hab
    · simp only [F] at hab
      split_ifs at hab with ha hb hb
      · exact congrArg Sum.inl (Fin.ext (by
          have := f.injective hab; simp only [Sum.inl.injEq, Fin.ext_iff] at this; exact this))
      · exfalso; exact (g (.inl ⟨b.val - l, by omega⟩)).property ⟨.inl ⟨a.val, ha⟩, hab⟩
      · exfalso; exact (g (.inl ⟨a.val - l, by omega⟩)).property ⟨.inl ⟨b.val, hb⟩, hab.symm⟩
      · have heq := g.injective (Subtype.ext hab)
        simp only [Sum.inl.injEq, Fin.ext_iff] at heq
        exact congrArg Sum.inl (Fin.ext (by omega))
    · simp only [F] at hab
      split_ifs at hab with ha hb hb
      · cases f.injective hab
      · exfalso; exact (g (.inr ⟨b.val - l, by omega⟩)).property ⟨.inl ⟨a.val, ha⟩, hab⟩
      · exfalso; exact (g (.inl ⟨a.val - l, by omega⟩)).property ⟨.inr ⟨b.val, hb⟩, hab.symm⟩
      · cases g.injective (Subtype.ext hab)
    · simp only [F] at hab
      split_ifs at hab with ha hb hb
      · cases f.injective hab
      · exfalso; exact (g (.inl ⟨b.val - l, by omega⟩)).property ⟨.inr ⟨a.val, ha⟩, hab⟩
      · exfalso; exact (g (.inr ⟨a.val - l, by omega⟩)).property ⟨.inl ⟨b.val, hb⟩, hab.symm⟩
      · cases g.injective (Subtype.ext hab)
    · simp only [F] at hab
      split_ifs at hab with ha hb hb
      · exact congrArg Sum.inr (Fin.ext (by
          have := f.injective hab; simp only [Sum.inr.injEq, Fin.ext_iff] at this; exact this))
      · exfalso; exact (g (.inr ⟨b.val - l, by omega⟩)).property ⟨.inr ⟨a.val, ha⟩, hab⟩
      · exfalso; exact (g (.inr ⟨a.val - l, by omega⟩)).property ⟨.inr ⟨b.val, hb⟩, hab.symm⟩
      · have heq := g.injective (Subtype.ext hab)
        simp only [Sum.inr.injEq, Fin.ext_iff] at heq
        exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨P, hP, hdisj⟩ := h.2 ⟨F, hF_inj⟩
  have hFl : ∀ (i : Fin l), F (.inl (Fin.castLE hlk i)) = f (.inl i) := fun i ↦ by
    simp [F, i.isLt]
  have hFr : ∀ (i : Fin l), F (.inr (Fin.castLE hlk i)) = f (.inr i) := fun i ↦ by
    simp [F, i.isLt]
  refine ⟨fun i ↦ (P (Fin.castLE hlk i)).copy (hFl i) (hFr i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa using hP (Fin.castLE hlk i)
  · simpa using hdisj ((Fin.castLE_injective hlk).ne hij)

namespace Iso

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsLinked`. -/
theorem isLinked_iff {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsLinked k H ↔ IsLinked k G := by
  constructor
  · intro h
    refine ⟨by simpa [ENat.card_congr e.toEquiv] using h.1, fun f ↦ ?_⟩
    obtain ⟨P, hP, hdisj⟩ := h.2 (f.trans e.toEquiv.toEmbedding)
    refine ⟨fun i ↦ ((P i).map e.symm.toHom).copy (by simp) (by simp), fun i ↦ ?_,
      fun i j hij ↦ ?_⟩
    · rw [Walk.isPath_copy]
      exact (hP i).map (show Function.Injective e.symm.toHom from e.symm.injective)
    · dsimp only
      rw [Walk.support_copy, Walk.support_copy, Walk.support_map, Walk.support_map]
      exact (hdisj hij).map (show Function.Injective e.symm.toHom from e.symm.injective)
  · intro h
    refine ⟨by simpa [← ENat.card_congr e.toEquiv] using h.1, fun f ↦ ?_⟩
    obtain ⟨P, hP, hdisj⟩ := h.2 (f.trans e.symm.toEquiv.toEmbedding)
    refine ⟨fun i ↦ ((P i).map e.toHom).copy (by simp) (by simp), fun i ↦ ?_,
      fun i j hij ↦ ?_⟩
    · rw [Walk.isPath_copy]
      exact (hP i).map (show Function.Injective e.toHom from e.injective)
    · dsimp only
      rw [Walk.support_copy, Walk.support_copy, Walk.support_map, Walk.support_map]
      exact (hdisj hij).map (show Function.Injective e.toHom from e.injective)

end Iso

/-- Every simple graph is `0`-linked. -/
theorem isLinked_zero (G : SimpleGraph V) : IsLinked 0 G :=
  ⟨by simp, fun _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

/-- Every complete graph on at least $2k$ vertices is $k$-linked. -/
theorem isLinked_top (k : ℕ) (hcard : (2 * k : ℕ∞) ≤ ENat.card V) :
    IsLinked k (⊤ : SimpleGraph V) := by
  refine ⟨hcard, fun f ↦ ?_⟩
  have hadj : ∀ i : Fin k, (⊤ : SimpleGraph V).Adj (f (.inl i)) (f (.inr i)) := fun i ↦ by
    rw [top_adj]
    intro heq
    cases f.injective heq
  refine ⟨fun i ↦ (hadj i).toWalk, fun i ↦ (hadj i).isPath_toWalk, fun i j hij ↦ ?_⟩
  simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.disjoint_cons_left,
    List.mem_cons, List.not_mem_nil, or_false, List.disjoint_nil_left,
    f.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, hij,
    and_self]

end Definitions

section DegreeCriteria

variable {V : Type*}

private lemma exists_mem_sdiff_of_card_lt {S A : Finset V} (h : #A < #S) :
    ∃ w ∈ S, w ∉ A := by
  by_contra hall
  push Not at hall
  exact h.not_ge (card_le_card hall)

private lemma card_internal_le_of_prefix [DecidableEq V] {G : SimpleGraph V}
    {k m : ℕ} (hm : m ≤ k) (f : Fin k ⊕ Fin k ↪ V)
    (P : ∀ i : Fin m, G.Walk (f (.inl (Fin.castLE hm i))) (f (.inr (Fin.castLE hm i))))
    {r : ℕ} (hlen : ∀ i, (P i).length ≤ r + 1) :
    #((Finset.univ.image f) ∪
      Finset.univ.biUnion (fun i : Fin m ↦ (P i).support.toFinset)) ≤ 2 * k + r * m := by
  have hsplit : (Finset.univ.image f) ∪
      Finset.univ.biUnion (fun i : Fin m ↦ (P i).support.toFinset) =
      (Finset.univ.image f) ∪
        Finset.univ.biUnion (fun i : Fin m ↦
          (P i).support.toFinset \ {f (.inl (Fin.castLE hm i)), f (.inr (Fin.castLE hm i))}) := by
    ext x
    simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton,
      List.mem_toFinset]
    constructor
    · rintro (hx | ⟨i, hxi⟩)
      · exact Or.inl hx
      · by_cases h1 : x = f (.inl (Fin.castLE hm i))
        · exact Or.inl (h1 ▸ mem_image_of_mem f (mem_univ _))
        · by_cases h2 : x = f (.inr (Fin.castLE hm i))
          · exact Or.inl (h2 ▸ mem_image_of_mem f (mem_univ _))
          · exact Or.inr ⟨i, hxi, by rintro (rfl | rfl) <;> contradiction⟩
    · rintro (hx | ⟨i, hxi, -⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨i, hxi⟩
  rw [hsplit]
  have h1 : #(Finset.univ.image f) ≤ 2 * k := by
    calc #(Finset.univ.image f) ≤ #((Finset.univ : Finset (Fin k ⊕ Fin k))) := card_image_le
      _ = 2 * k := by simp [two_mul]
  have hstep : ∀ i : Fin m,
      #((P i).support.toFinset \ {f (.inl (Fin.castLE hm i)), f (.inr (Fin.castLE hm i))}) ≤ r := by
    intro i
    have hst_ne : f (.inl (Fin.castLE hm i)) ≠ f (.inr (Fin.castLE hm i)) := fun h ↦ by
      cases f.injective h
    have hsub : ({f (.inl (Fin.castLE hm i)), f (.inr (Fin.castLE hm i))} : Finset V) ⊆
        (P i).support.toFinset := by
      intro x hx
      simp only [mem_insert, mem_singleton, List.mem_toFinset] at hx ⊢
      rcases hx with rfl | rfl
      · exact (P i).start_mem_support
      · exact (P i).end_mem_support
    have hcard_p : #((P i).support.toFinset) ≤ (P i).length + 1 := by
      calc #((P i).support.toFinset) ≤ (P i).support.length := List.toFinset_card_le _
        _ = (P i).length + 1 := Walk.length_support _
    rw [card_sdiff_of_subset hsub, card_pair hst_ne]
    have := hlen i
    omega
  have h2 : #(Finset.univ.biUnion fun i : Fin m ↦
      (P i).support.toFinset \ {f (.inl (Fin.castLE hm i)), f (.inr (Fin.castLE hm i))}) ≤
      r * m := by
    calc #(Finset.univ.biUnion fun i : Fin m ↦ _) ≤
          ∑ i : Fin m, #((P i).support.toFinset \
            {f (.inl (Fin.castLE hm i)), f (.inr (Fin.castLE hm i))}) := card_biUnion_le
      _ ≤ ∑ _i : Fin m, r := Finset.sum_le_sum fun i _ ↦ hstep i
      _ = r * m := by simp [mul_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- Extending a partial family of pairwise disjoint simple paths avoiding all unused terminals by
one new simple path avoiding `used \ {s₀, t₀}`. -/
private lemma extend_prefix_paths [DecidableEq V] {G : SimpleGraph V}
    {k m : ℕ} (hm : m < k) (f : Fin k ⊕ Fin k ↪ V)
    (P : ∀ i : Fin m, G.Walk (f (.inl (Fin.castLE hm.le i))) (f (.inr (Fin.castLE hm.le i))))
    (hP : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support)
    (havoid : ∀ i, ∀ x ∈ (P i).support, x ∈ Set.range f →
      x = f (.inl (Fin.castLE hm.le i)) ∨ x = f (.inr (Fin.castLE hm.le i)))
    (Q : G.Walk (f (.inl ⟨m, hm⟩)) (f (.inr ⟨m, hm⟩)))
    (hQ : Q.IsPath)
    (hQavoid : ∀ x ∈ Q.support,
      x ∈ (Finset.univ.image f) ∪ Finset.univ.biUnion (fun i : Fin m ↦ (P i).support.toFinset) →
      x = f (.inl ⟨m, hm⟩) ∨ x = f (.inr ⟨m, hm⟩)) :
    ∃ P' : ∀ i : Fin (m + 1),
        G.Walk (f (.inl (Fin.castLE hm i))) (f (.inr (Fin.castLE hm i))),
      (∀ i, (P' i).IsPath) ∧
      (Pairwise fun i j ↦ (P' i).support.Disjoint (P' j).support) ∧
      (∀ i, ∀ x ∈ (P' i).support, x ∈ Set.range f →
        x = f (.inl (Fin.castLE hm i)) ∨ x = f (.inr (Fin.castLE hm i))) ∧
      (∀ i : Fin m, P' i.castSucc = P i) ∧ P' (Fin.last m) = Q := by
  let P' : ∀ i : Fin (m + 1), G.Walk (f (.inl (Fin.castLE hm i))) (f (.inr (Fin.castLE hm i))) :=
    fun i ↦ Fin.lastCases Q P i
  refine ⟨P', ?_, ?_, ?_, fun i ↦ Fin.lastCases_castSucc .., Fin.lastCases_last ..⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [P'] using hQ
    | cast i => simpa [P'] using hP i
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j =>
        simp only [P', Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [List.disjoint_left]
        intro x hxQ hxP
        have hmem : x ∈ (Finset.univ.image f) ∪
            Finset.univ.biUnion (fun i : Fin m ↦ (P i).support.toFinset) :=
          mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, List.mem_toFinset.mpr hxP⟩)
        rcases hQavoid x hxQ hmem with rfl | rfl
        · have := havoid j _ hxP ⟨.inl ⟨m, hm⟩, rfl⟩
          rcases this with h | h
          · have h1 := f.injective h; simp only [Sum.inl.injEq, Fin.ext_iff] at h1
            dsimp at h1; omega
          · cases f.injective h
        · have := havoid j _ hxP ⟨.inr ⟨m, hm⟩, rfl⟩
          rcases this with h | h
          · cases f.injective h
          · have h1 := f.injective h; simp only [Sum.inr.injEq, Fin.ext_iff] at h1
            dsimp at h1; omega
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [P', Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [List.disjoint_right]
        intro x hxQ hxP
        have hmem : x ∈ (Finset.univ.image f) ∪
            Finset.univ.biUnion (fun i : Fin m ↦ (P i).support.toFinset) :=
          mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, List.mem_toFinset.mpr hxP⟩)
        rcases hQavoid x hxQ hmem with rfl | rfl
        · have := havoid i _ hxP ⟨.inl ⟨m, hm⟩, rfl⟩
          rcases this with h | h
          · have h1 := f.injective h; simp only [Sum.inl.injEq, Fin.ext_iff] at h1
            dsimp at h1; omega
          · cases f.injective h
        · have := havoid i _ hxP ⟨.inr ⟨m, hm⟩, rfl⟩
          rcases this with h | h
          · cases f.injective h
          · have h1 := f.injective h; simp only [Sum.inr.injEq, Fin.ext_iff] at h1
            dsimp at h1; omega
      | cast j =>
        simp only [P', Fin.lastCases_castSucc]
        exact hdisj fun h ↦ hij (congrArg Fin.castSucc h)
  · intro i x hx hxr
    induction i using Fin.lastCases with
    | last =>
      simp only [P', Fin.lastCases_last] at hx ⊢
      obtain ⟨y, rfl⟩ := hxr
      exact hQavoid (f y) hx (mem_union_left _ (mem_image_of_mem f (mem_univ y)))
    | cast i =>
      simp only [P', Fin.lastCases_castSucc] at hx ⊢
      exact havoid i x hx hxr

/-- If $G$ is a finite simple graph with $2k \le |V|$ and $|V| + 3k \le 2\,\delta(G)$, then $G$
is $k$-linked (via paths of length at most $2$). -/
theorem isLinked_of_two_mul_minDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 * k ≤ Fintype.card V)
    (hdeg : Fintype.card V + 3 * k ≤ 2 * G.minDegree) : IsLinked k G := by
  classical
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hk, fun f ↦ ?_⟩
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ P : ∀ i : Fin m, G.Walk (f (.inl (Fin.castLE hm i))) (f (.inr (Fin.castLE hm i))),
        (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).support.Disjoint (P j).support) ∧
        (∀ i, (P i).length ≤ 2) ∧
        (∀ i, ∀ x ∈ (P i).support, x ∈ Set.range f →
          x = f (.inl (Fin.castLE hm i)) ∨ x = f (.inr (Fin.castLE hm i))) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      intro hm
      have hmk : m < k := hm
      obtain ⟨P, hP, hdisj, hlen, havoid⟩ := ih (Nat.le_of_succ_le hm)
      set i₀ : Fin k := ⟨m, hm⟩
      set s₀ : V := f (.inl i₀)
      set t₀ : V := f (.inr i₀)
      have hst : s₀ ≠ t₀ := fun h ↦ by cases f.injective h
      let used : Finset V :=
        (Finset.univ.image f) ∪ Finset.univ.biUnion (fun i : Fin m ↦ (P i).support.toFinset)
      have hcard_used : #used ≤ 2 * k + m := by
        simpa [used, one_mul] using card_internal_le_of_prefix (Nat.le_of_succ_le hm) f P hlen
      let C : Finset V := G.neighborFinset s₀ ∩ G.neighborFinset t₀
      have hC_card : 3 * k ≤ #C := by
        have h1 : #(G.neighborFinset s₀ ∪ G.neighborFinset t₀) ≤ Fintype.card V := card_le_univ _
        have h2 := card_inter_add_card_union (G.neighborFinset s₀) (G.neighborFinset t₀)
        have hs : G.minDegree ≤ #(G.neighborFinset s₀) := by
          rw [card_neighborFinset_eq_degree]; exact G.minDegree_le_degree s₀
        have ht : G.minDegree ≤ #(G.neighborFinset t₀) := by
          rw [card_neighborFinset_eq_degree]; exact G.minDegree_le_degree t₀
        change 3 * k ≤ #(G.neighborFinset s₀ ∩ G.neighborFinset t₀)
        omega
      have hused_lt : #used < #C := by omega
      have hbuild : ∃ Q : G.Walk s₀ t₀, Q.IsPath ∧ Q.length ≤ 2 ∧
          (∀ x ∈ Q.support, x ∈ used → x = s₀ ∨ x = t₀) := by
        by_cases hadj : G.Adj s₀ t₀
        · refine ⟨hadj.toWalk, hadj.isPath_toWalk, by simp, fun x hx _ ↦ ?_⟩
          simpa [Adj.toWalk] using hx
        · obtain ⟨w, hwC, hw_not⟩ := exists_mem_sdiff_of_card_lt hused_lt
          have hsw : G.Adj s₀ w := (mem_neighborFinset G s₀ w).mp (mem_inter.mp hwC).1
          have hwt : G.Adj w t₀ := ((mem_neighborFinset G t₀ w).mp (mem_inter.mp hwC).2).symm
          have hws : w ≠ s₀ := hsw.ne.symm
          have hwt_ne : w ≠ t₀ := hwt.ne
          refine ⟨Walk.cons hsw (Walk.cons hwt Walk.nil), ?_, by simp, fun x hx hx_used ↦ ?_⟩
          · refine Walk.IsPath.mk' ?_
            simp [hst, hws.symm, hwt_ne]
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (hw_not hx_used).elim
            · exact Or.inr rfl
      obtain ⟨Q, hQ, hQlen, hQavoid⟩ := hbuild
      obtain ⟨P', hP', hdisj', havoid', hPcast, hPlast⟩ :=
        extend_prefix_paths hm f P hP hdisj havoid Q hQ hQavoid
      refine ⟨P', hP', hdisj', fun i ↦ ?_, havoid'⟩
      induction i using Fin.lastCases with
      | last => simpa [hPlast] using hQlen
      | cast i => simpa [hPcast i] using hlen i
  obtain ⟨P, hP, hdisj, -, -⟩ := hprefix k le_rfl
  exact ⟨fun i ↦ P i, hP, hdisj⟩

private lemma walk_isPath_eq_minLength {G : SimpleGraph V} {s t : V} (hr : G.Reachable s t) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.length = G.dist s t := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  refine ⟨p.bypass, p.bypass_isPath, ?_⟩
  have hle1 : G.dist s t ≤ p.bypass.length := dist_le _
  have hle2 : p.bypass.length ≤ p.length := Walk.length_bypass_le_length p
  omega

private lemma walk_split_at_getVert {G : SimpleGraph V} :
    ∀ {s t : V} (p : G.Walk s t) (i : ℕ), i ≤ p.length →
      ∃ (p1 : G.Walk s (p.getVert i)) (p3 : G.Walk (p.getVert i) t),
        p1.length = i ∧ p3.length = p.length - i
  | _, _, .nil, 0, _ => ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .nil, i + 1, hi => by simp at hi
  | _, _, .cons _ q, 0, _ => ⟨.nil, .cons ‹_› q, rfl, rfl⟩
  | _, _, .cons h q, i + 1, hi => by
    obtain ⟨p1, p3, h1, h3⟩ := walk_split_at_getVert q i (by simpa using hi)
    exact ⟨Walk.cons h p1, p3, by simp [h1], by simp [h3]⟩

/-- **Independent-ball bound on a shortest walk**: if $p$ is a length-minimizing $s$--$t$ walk
in a finite simple graph $H$ with $3(b - 1) \le \mathrm{length}(p)$, then the closed neighborhoods
of the $b$ vertices at distances $0, 3, \dots, 3(b - 1)$ along $p$ are pairwise disjoint, giving
$b(\delta(H) + 1) \le |V|$. -/
theorem mul_minDegree_add_one_le_card_of_min_length [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {s t : V} (p : H.Walk s t)
    (hmin : ∀ q : H.Walk s t, p.length ≤ q.length) {b : ℕ}
    (hlen : 3 * (b - 1) ≤ p.length) :
    b * (H.minDegree + 1) ≤ Fintype.card V := by
  classical
  have hball_disj : ∀ i j : ℕ, i + 3 ≤ j → j ≤ p.length →
      Disjoint (insert (p.getVert i) (H.neighborFinset (p.getVert i)))
        (insert (p.getVert j) (H.neighborFinset (p.getVert j))) := by
    intro i j hij hjlen
    rw [Finset.disjoint_left]
    intro z hzi hzj
    obtain ⟨p1, -, hp1_len, -⟩ := walk_split_at_getVert p i (by omega)
    obtain ⟨-, p3, -, hp3_len⟩ := walk_split_at_getVert p j hjlen
    have h1 : z = p.getVert i ∨ H.Adj (p.getVert i) z := by
      simpa [mem_insert, mem_neighborFinset] using hzi
    have h2 : z = p.getVert j ∨ H.Adj z (p.getVert j) := by
      simpa [mem_insert, mem_neighborFinset, adj_comm] using hzj
    have hmid : ∃ qmid : H.Walk (p.getVert i) (p.getVert j), qmid.length ≤ 2 := by
      rcases h1 with rfl | h1a <;> rcases h2 with h2eq | h2a
      · exact ⟨Walk.copy Walk.nil rfl h2eq, by simp⟩
      · exact ⟨h2a.toWalk, by simp⟩
      · exact ⟨Walk.copy h1a.toWalk rfl h2eq, by simp⟩
      · exact ⟨Walk.cons h1a (Walk.cons h2a Walk.nil), by simp⟩
    obtain ⟨qmid, hqmid_len⟩ := hmid
    have hlt := hmin ((p1.append qmid).append p3)
    rw [Walk.length_append, Walk.length_append, hp1_len, hp3_len] at hlt
    omega
  let B : Fin b → Finset V := fun a ↦
    insert (p.getVert (3 * a.val)) (H.neighborFinset (p.getVert (3 * a.val)))
  have hB_disj : Pairwise fun a c : Fin b ↦ Disjoint (B a) (B c) := by
    intro a c hac
    rcases lt_or_gt_of_ne hac with hlt | hgt
    · exact hball_disj (3 * a.val) (3 * c.val) (by omega) (by have := c.isLt; omega)
    · exact (hball_disj (3 * c.val) (3 * a.val) (by omega) (by have := a.isLt; omega)).symm
  have hB_card : ∀ a : Fin b, H.minDegree + 1 ≤ #(B a) := fun a ↦ by
    have hnot : p.getVert (3 * a.val) ∉ H.neighborFinset (p.getVert (3 * a.val)) := by simp
    rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (H.minDegree_le_degree _) 1
  calc b * (H.minDegree + 1) = ∑ _a : Fin b, (H.minDegree + 1) := by simp
    _ ≤ ∑ a : Fin b, #(B a) := Finset.sum_le_sum fun a _ ↦ hB_card a
    _ = #(Finset.univ.biUnion B) := (Finset.card_biUnion fun a _ c _ hac ↦ hB_disj hac).symm
    _ ≤ Fintype.card V := card_le_univ _

/-- **Connected-density greedy-shortest-path linkage criterion**: for any ball count $b \ge 2$
and $k \ge 1$, if $G$ is a finite $(3(b - 1)(k - 1) + 1)$-vertex-connected simple graph with
$2k \le |V|$ and $|V| + b \cdot 3(b - 1)(k - 1) < b(\delta(G) + 1)$, then $G$ is $k$-linked
(via greedy shortest paths of length at most $3b - 4$). -/
theorem isLinked_of_isVertexConnected_of_minDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (b : ℕ) (hk1 : 1 ≤ k) (hb : 2 ≤ b)
    (hkV : 2 * k ≤ Fintype.card V)
    (hconn : G.IsVertexConnected (3 * (b - 1) * (k - 1) + 1))
    (hdeg : Fintype.card V + b * (3 * (b - 1) * (k - 1)) < b * (G.minDegree + 1)) :
    IsLinked k G := by
  classical
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hkV, fun f ↦ ?_⟩
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ P : ∀ i : Fin m, G.Walk (f (.inl (Fin.castLE hm i))) (f (.inr (Fin.castLE hm i))),
        (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).support.Disjoint (P j).support) ∧
        (∀ i, (P i).length ≤ 3 * b - 4) ∧
        (∀ i, ∀ x ∈ (P i).support, x ∈ Set.range f →
          x = f (.inl (Fin.castLE hm i)) ∨ x = f (.inr (Fin.castLE hm i))) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, hP, hdisj, hlen, havoid⟩ := ih (Nat.le_of_succ_le hm)
      set i₀ : Fin k := ⟨m, hm⟩
      set s₀ : V := f (.inl i₀)
      set t₀ : V := f (.inr i₀)
      let used : Finset V :=
        (Finset.univ.image f) ∪ Finset.univ.biUnion (fun i : Fin m ↦ (P i).support.toFinset)
      have hcard_used : #used ≤ 2 * k + (3 * b - 5) * m := by
        simpa [used] using card_internal_le_of_prefix (Nat.le_of_succ_le hm) f P
          (r := 3 * b - 5) (fun i ↦ by have := hlen i; omega)
      let Z : Finset V := (used.erase s₀).erase t₀
      have hs₀_used : s₀ ∈ used := mem_union_left _ (mem_image_of_mem f (mem_univ _))
      have ht₀_used : t₀ ∈ used := mem_union_left _ (mem_image_of_mem f (mem_univ _))
      have hst : s₀ ≠ t₀ := fun h ↦ by cases f.injective h
      have hZ_card : #Z ≤ 3 * (b - 1) * (k - 1) := by
        have ht_in : t₀ ∈ used.erase s₀ := mem_erase.mpr ⟨hst.symm, ht₀_used⟩
        rw [card_erase_of_mem ht_in, card_erase_of_mem hs₀_used]
        have hm_le : m ≤ k - 1 := by omega
        have hmul : (3 * b - 5) * m ≤ (3 * b - 5) * (k - 1) := Nat.mul_le_mul_left _ hm_le
        have h3b : 3 * (b - 1) = 2 + (3 * b - 5) := by omega
        calc #used - 2 ≤ 2 * k + (3 * b - 5) * m - 2 := Nat.sub_le_sub_right hcard_used 2
          _ = 2 * (k - 1) + (3 * b - 5) * m := by omega
          _ ≤ 2 * (k - 1) + (3 * b - 5) * (k - 1) := Nat.add_le_add_left hmul _
          _ = (2 + (3 * b - 5)) * (k - 1) := (Nat.add_mul 2 (3 * b - 5) (k - 1)).symm
          _ = 3 * (b - 1) * (k - 1) := by rw [← h3b]
      have hs₀_not : s₀ ∉ (Z : Set V) := by simp [Z]
      have ht₀_not : t₀ ∉ (Z : Set V) := by simp [Z]
      have hZ_encard : (Z : Set V).encard < (↑(3 * (b - 1) * (k - 1) + 1) : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (by omega : #Z < 3 * (b - 1) * (k - 1) + 1)
      have hreach_ind : (G.induce (Z : Set V)ᶜ).Reachable ⟨s₀, hs₀_not⟩ ⟨t₀, ht₀_not⟩ :=
        (isVertexConnected_iff.mp hconn).2 hZ_encard ⟨s₀, hs₀_not⟩ ⟨t₀, ht₀_not⟩
      obtain ⟨p_ind, hp_ind_path, hp_ind_len⟩ := walk_isPath_eq_minLength hreach_ind
      have hlen_ind : p_ind.length ≤ 3 * b - 4 := by
        by_contra hgt
        push Not at hgt
        have h3b_len : 3 * (b - 1) ≤ p_ind.length := by omega
        have hmin_p : ∀ q : (G.induce (Z : Set V)ᶜ).Walk ⟨s₀, hs₀_not⟩ ⟨t₀, ht₀_not⟩,
            p_ind.length ≤ q.length := fun q ↦ by
          rw [hp_ind_len]
          exact dist_le q
        have hballs := mul_minDegree_add_one_le_card_of_min_length p_ind hmin_p h3b_len
        have hmin_ind : G.minDegree ≤ (G.induce (Z : Set V)ᶜ).minDegree + #Z := by
          have : Nonempty ↑((Z : Set V)ᶜ) := ⟨⟨s₀, hs₀_not⟩⟩
          refine le_trans ?_ (Nat.add_le_add_right
            ((G.induce (Z : Set V)ᶜ).le_minDegree_of_forall_le_degree (G.minDegree - #Z)
              fun ⟨v, hv⟩ ↦ ?_) #Z)
          · omega
          have hcov : G.neighborFinset v ⊆
              ((G.induce (Z : Set V)ᶜ).neighborFinset ⟨v, hv⟩).map
                ⟨Subtype.val, Subtype.val_injective⟩ ∪ Z := by
            intro u hu
            by_cases huZ : u ∈ Z
            · exact mem_union_right _ huZ
            · refine mem_union_left _ (mem_map.mpr ⟨⟨u, huZ⟩, ?_, rfl⟩)
              exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G v u).mp hu)
          have hc := card_le_card hcov
          rw [card_neighborFinset_eq_degree] at hc
          have hc2 : #(((G.induce (Z : Set V)ᶜ).neighborFinset ⟨v, hv⟩).map
                ⟨Subtype.val, Subtype.val_injective⟩ ∪ Z) ≤
              (G.induce (Z : Set V)ᶜ).degree ⟨v, hv⟩ + #Z := by
            refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
            rw [card_map, card_neighborFinset_eq_degree]
          have := G.minDegree_le_degree v
          omega
        have hcard_ind : Fintype.card ↑((Z : Set V)ᶜ) ≤ Fintype.card V :=
          Fintype.card_subtype_le (fun x ↦ x ∉ Z)
        have hmul_le :
            b * (G.minDegree + 1) ≤ b * ((G.induce (Z : Set V)ᶜ).minDegree + 1 + #Z) :=
          Nat.mul_le_mul_left b (by omega)
        rw [Nat.mul_add b ((G.induce (Z : Set V)ᶜ).minDegree + 1) #Z] at hmul_le
        have hZ_mul : b * #Z ≤ b * (3 * (b - 1) * (k - 1)) := Nat.mul_le_mul_left b hZ_card
        omega
      let Q : G.Walk s₀ t₀ :=
        (p_ind.map (Embedding.induce (Z : Set V)ᶜ).toHom).copy
          (show (Embedding.induce (Z : Set V)ᶜ).toHom ⟨s₀, hs₀_not⟩ = s₀ from rfl)
          (show (Embedding.induce (Z : Set V)ᶜ).toHom ⟨t₀, ht₀_not⟩ = t₀ from rfl)
      have hQ_path : Q.IsPath := by
        dsimp only [Q]
        rw [Walk.isPath_copy]
        exact hp_ind_path.map Subtype.val_injective
      have hQ_len : Q.length ≤ 3 * b - 4 := by
        dsimp only [Q]; rw [Walk.length_copy, Walk.length_map]; exact hlen_ind
      have hQ_avoid : ∀ x ∈ Q.support, x ∈ used → x = s₀ ∨ x = t₀ := by
        intro x hx hx_used
        dsimp only [Q] at hx
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hx
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
        by_contra hneither
        push Not at hneither
        exact hy (mem_erase.mpr ⟨hneither.2, mem_erase.mpr ⟨hneither.1, hx_used⟩⟩)
      obtain ⟨P', hP', hdisj', havoid', hPcast, hPlast⟩ :=
        extend_prefix_paths hm f P hP hdisj havoid Q hQ_path hQ_avoid
      refine ⟨P', hP', hdisj', fun i ↦ ?_, havoid'⟩
      induction i using Fin.lastCases with
      | last => simpa [hPlast] using hQ_len
      | cast i => simpa [hPcast i] using hlen i
  obtain ⟨P, hP, hdisj, -, -⟩ := hprefix k le_rfl
  exact ⟨fun i ↦ P i, hP, hdisj⟩

end DegreeCriteria

section MengerLift

variable {V : Type*}

/-- **Menger lifting for $k$-linkedness**: if a finite graph $G$ is $2k$-vertex-connected and
contains a vertex subset $S$ with $2k \le S.\mathrm{ncard}$ such that $G[S]$ is $k$-linked, then
$G$ is $k$-linked. -/
theorem isLinked_of_isVertexConnected_of_induce [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hconn : G.IsVertexConnected (2 * k)) {S : Set V} (hScard : 2 * k ≤ S.ncard)
    (hS : IsLinked k (G.induce S)) : IsLinked k G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hVcard : (2 * k : ℕ∞) ≤ ENat.card V := by
    have h1 : (2 * k : ℕ∞) ≤ S.encard := by
      have hto : 2 * k ≤ S.encard.toNat := by simpa [Set.ncard_def] using hScard
      calc (2 * k : ℕ∞) ≤ (S.encard.toNat : ℕ∞) := by exact_mod_cast hto
        _ ≤ S.encard := ENat.natCast_toNat_le_self _
    exact h1.trans (by simpa [ENat.card_coe_set_eq] using S.encard_le_encard (Set.subset_univ S))
  refine ⟨hVcard, fun f ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  let A : Finset V := Finset.univ.image f
  let B : Finset V := S.toFinset
  have hA_card : #A = 2 * k := by
    rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_sum, Fintype.card_fin,
      two_mul]
  have hB_card : 2 * k ≤ #B := by
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hwalk : ∀ X : Finset V, #X < 2 * k →
      ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ X := by
    intro X hX
    obtain ⟨a, haA, haX⟩ := exists_mem_sdiff_of_card_lt (S := A) (A := X) (by omega)
    obtain ⟨b, hbB, hbX⟩ := exists_mem_sdiff_of_card_lt (S := B) (A := X) (by omega)
    have hX_enc : (X : Set V).encard < (2 * k : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hX
    obtain ⟨q⟩ := (isVertexConnected_iff.mp hconn).2 hX_enc ⟨a, haX⟩ ⟨b, hbX⟩
    let q' : G.Walk a b := (q.map (Embedding.induce (X : Set V)ᶜ).toHom).copy
      (show (Embedding.induce (X : Set V)ᶜ).toHom ⟨a, haX⟩ = a from rfl)
      (show (Embedding.induce (X : Set V)ᶜ).toHom ⟨b, hbX⟩ = b from rfl)
    refine ⟨a, haA, b, hbB, q', fun v hv ↦ ?_⟩
    dsimp only [q'] at hv
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hv
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := hv
    exact hz
  obtain ⟨a, b, Q, haQ, hbQ, hQpath, hQint, hQdisj⟩ :=
    (forall_exists_walk_iff_exists_paths (G := G) A B (2 * k)).1 hwalk
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hmem : a i ∈ (Q i).support := (Q i).start_mem_support
    have hmem2 : a i ∈ (Q j).support := by rw [hij]; exact (Q j).start_mem_support
    exact List.disjoint_left.mp (hQdisj hne) hmem hmem2
  have ha_bij : ∀ x : Fin k ⊕ Fin k, ∃ i : Fin (2 * k), a i = f x := by
    have ha_surj : Set.SurjOn a Set.univ (A : Set V) := by
      have hcard_eq : #(Finset.univ.image a) = #A := by
        rw [card_image_of_injective _ ha_inj, card_univ, Fintype.card_fin, hA_card]
      have himg_eq : Finset.univ.image a = A :=
        eq_of_subset_of_card_le (fun y hy ↦ by
          obtain ⟨i, -, rfl⟩ := mem_image.mp hy; exact haQ i) hcard_eq.ge
      intro y hy
      have hy' : y ∈ Finset.univ.image a := himg_eq ▸ hy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy'
      exact ⟨i, Set.mem_univ i, rfl⟩
    intro x
    obtain ⟨i, -, hi⟩ := ha_surj (mem_coe.mpr (mem_image_of_mem f (mem_univ x)))
    exact ⟨i, hi⟩
  choose idx hidx using ha_bij
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    exact f.injective ((hidx x).symm.trans (by rw [hxy, hidx y]))
  let b' : Fin (2 * k) → V := fun j ↦ if a j ∈ B then a j else b j
  have hQ'_end : ∀ j, (if a j ∈ B then a j else b j) = b' j := fun _ ↦ rfl
  let Q' : ∀ j : Fin (2 * k), G.Walk (a j) (b' j) := fun j ↦
    if h : a j ∈ B then Walk.nil.copy rfl (by simp [b', h])
    else (Q j).copy rfl (by simp [b', h])
  have hQ'_supp : ∀ j v, v ∈ (Q' j).support → v ∈ (Q j).support := by
    intro j v hv
    dsimp only [Q'] at hv
    split_ifs at hv with h
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ (Q j).start_mem_support
    · rw [Walk.support_copy] at hv
      exact hv
  have hQ'_path : ∀ j, (Q' j).IsPath := by
    intro j
    dsimp only [Q']
    split_ifs with h
    · rw [Walk.isPath_copy]; exact Walk.IsPath.nil
    · rw [Walk.isPath_copy]; exact hQpath j
  have hQ'_disj : Pairwise fun i j ↦ (Q' i).support.Disjoint (Q' j).support := by
    intro i j hij
    rw [List.disjoint_left]
    intro v hvi hvj
    exact List.disjoint_left.mp (hQdisj hij) (hQ'_supp i v hvi) (hQ'_supp j v hvj)
  have hb'_mem : ∀ j, b' j ∈ S := by
    intro j
    dsimp only [b']
    split_ifs with h
    · exact Set.mem_toFinset.mp h
    · exact Set.mem_toFinset.mp (hbQ j)
  have hb'_inj : Function.Injective b' := by
    intro i j hij
    by_contra hne
    have h1 : b' i ∈ (Q' i).support := (Q' i).end_mem_support
    have h2 : b' i ∈ (Q' j).support := by rw [hij]; exact (Q' j).end_mem_support
    exact List.disjoint_left.mp (hQ'_disj hne) h1 h2
  have hQ'_supp_S : ∀ j v, v ∈ (Q' j).support → v ∈ S → v = b' j := by
    intro j v hv hvS
    have hvB : v ∈ B := Set.mem_toFinset.mpr hvS
    dsimp only [Q', b'] at hv ⊢
    split_ifs at hv ⊢ with h
    · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hv
      exact hv
    · rw [Walk.support_copy] at hv
      by_contra hvb
      have hva : v ≠ a j := fun heq ↦ h (heq ▸ hvB)
      exact (hQint j v hv hva hvb).2 hvB
  let g : Fin k ⊕ Fin k → S := fun x ↦ ⟨b' (idx x), hb'_mem (idx x)⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    exact hidx_inj (hb'_inj (congrArg Subtype.val hxy))
  obtain ⟨R, hRpath, hRdisj⟩ := hS.2 ⟨g, hg_inj⟩
  let R' : ∀ i : Fin k, G.Walk (b' (idx (.inl i))) (b' (idx (.inr i))) := fun i ↦
    ((R i).map (Embedding.induce S).toHom).copy
      (show (Embedding.induce S).toHom (g (.inl i)) = b' (idx (.inl i)) from rfl)
      (show (Embedding.induce S).toHom (g (.inr i)) = b' (idx (.inr i)) from rfl)
  have hR'_path : ∀ i, (R' i).IsPath := fun i ↦ by
    dsimp only [R']
    rw [Walk.isPath_copy]
    exact (hRpath i).map Subtype.val_injective
  have hR'_supp : ∀ i v, v ∈ (R' i).support → v ∈ S := fun i v hv ↦ by
    dsimp only [R'] at hv
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hv
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := hv
    exact hz
  let P : ∀ i : Fin k, G.Walk (f (.inl i)) (f (.inr i)) := fun i ↦
    ((Q' (idx (.inl i))).append ((R' i).append (Q' (idx (.inr i))).reverse)).copy
      (hidx (.inl i)) (hidx (.inr i))
  have hP_path : ∀ i, (P i).IsPath := by
    intro i
    rw [Walk.isPath_copy]
    have hdisj_left : ((Q' (idx (.inl i))).support.dropLast).Disjoint
        ((R' i).append (Q' (idx (.inr i))).reverse).support := by
      rw [List.disjoint_left]
      intro v hv1 hv2
      have hv1_supp : v ∈ (Q' (idx (.inl i))).support := List.mem_of_mem_dropLast hv1
      have hv1_ne : v ≠ b' (idx (.inl i)) := by
        intro heq
        have hnd := (hQ'_path (idx (.inl i))).support_nodup
        have hcat : (Q' (idx (.inl i))).support.dropLast ++ [b' (idx (.inl i))] =
            (Q' (idx (.inl i))).support := by
          have hlast := Walk.getLast_support (Q' (idx (.inl i)))
          have happ := List.dropLast_append_getLast
            (Walk.support_ne_nil (Q' (idx (.inl i))))
          rwa [hlast] at happ
        rw [← hcat, List.nodup_append'] at hnd
        exact hnd.2.2 hv1 (heq ▸ List.mem_singleton.mpr rfl)
      rw [Walk.mem_support_append_iff] at hv2
      rcases hv2 with hvR | hvQ
      · exact hv1_ne (hQ'_supp_S _ v hv1_supp (hR'_supp i v hvR))
      · rw [Walk.support_reverse, List.mem_reverse] at hvQ
        exact List.disjoint_left.mp (hQ'_disj (hidx_inj.ne (by simp))) hv1_supp hvQ
    have hdisj_right : ((R' i).support.dropLast).Disjoint
        (Q' (idx (.inr i))).reverse.support := by
      rw [List.disjoint_left]
      intro v hv1 hv2
      have hv1_supp : v ∈ (R' i).support := List.mem_of_mem_dropLast hv1
      have hv1_ne : v ≠ b' (idx (.inr i)) := by
        intro heq
        have hnd := (hR'_path i).support_nodup
        have hcat : (R' i).support.dropLast ++ [b' (idx (.inr i))] = (R' i).support := by
          have hlast := Walk.getLast_support (R' i)
          have happ := List.dropLast_append_getLast (Walk.support_ne_nil (R' i))
          rwa [hlast] at happ
        rw [← hcat, List.nodup_append'] at hnd
        exact hnd.2.2 hv1 (heq ▸ List.mem_singleton.mpr rfl)
      rw [Walk.support_reverse, List.mem_reverse] at hv2
      exact hv1_ne (hQ'_supp_S _ v hv2 (hR'_supp i v hv1_supp))
    refine (Walk.isPath_append' _ _).mpr ⟨(hQ'_path _).dropLast, ?_, hdisj_left⟩
    exact (Walk.isPath_append' _ _).mpr ⟨(hR'_path i).dropLast,
      (Walk.isPath_reverse_iff _).mpr (hQ'_path _), hdisj_right⟩
  have hP_disj : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
    intro i j hij
    rw [Walk.support_copy, Walk.support_copy, List.disjoint_left]
    intro v hvi hvj
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hvi hvj
    have hneq_ll : idx (.inl i) ≠ idx (.inl j) := hidx_inj.ne (by simp [hij])
    have hneq_lr : idx (.inl i) ≠ idx (.inr j) := hidx_inj.ne (by simp)
    have hneq_rl : idx (.inr i) ≠ idx (.inl j) := hidx_inj.ne (by simp)
    have hneq_rr : idx (.inr i) ≠ idx (.inr j) := hidx_inj.ne (by simp [hij])
    have hQR_disj : ∀ (x : Fin k ⊕ Fin k) (j : Fin k),
        (match x with | .inl i => i ≠ j | .inr i => i ≠ j) →
        ∀ v, v ∈ (Q' (idx x)).support → v ∈ (R' j).support → False := by
      intro x j hne v hvQ hvR
      have hvS : v ∈ S := hR'_supp j v hvR
      have hvb : v = b' (idx x) := hQ'_supp_S (idx x) v hvQ hvS
      dsimp only [R'] at hvR
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hvR
      obtain ⟨⟨vS, hvS'⟩, hvRj, rfl⟩ := hvR
      have hgx : g x = ⟨vS, hvS'⟩ := Subtype.ext hvb.symm
      cases x with
      | inl i =>
        have hmem_i : g (.inl i) ∈ (R i).support := (R i).start_mem_support
        rw [hgx] at hmem_i
        exact List.disjoint_left.mp (hRdisj hne) hmem_i hvRj
      | inr i =>
        have hmem_i : g (.inr i) ∈ (R i).support := (R i).end_mem_support
        rw [hgx] at hmem_i
        exact List.disjoint_left.mp (hRdisj hne) hmem_i hvRj
    rcases hvi with h1 | h1 | h1 <;> rcases hvj with h2 | h2 | h2
    · exact List.disjoint_left.mp (hQ'_disj hneq_ll) h1 h2
    · exact hQR_disj (.inl i) j hij v h1 h2
    · exact List.disjoint_left.mp (hQ'_disj hneq_lr) h1 h2
    · exact hQR_disj (.inl j) i hij.symm v h2 h1
    · dsimp only [R'] at h1 h2
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at h1 h2
      obtain ⟨⟨v1, hv1S⟩, hv1R, rfl⟩ := h1
      obtain ⟨⟨v2, hv2S⟩, hv2R, heq⟩ := h2
      have hv_eq : (⟨v1, hv1S⟩ : S) = ⟨v2, hv2S⟩ := Subtype.ext heq.symm
      exact List.disjoint_left.mp (hRdisj hij) hv1R (hv_eq ▸ hv2R)
    · exact hQR_disj (.inr j) i hij.symm v h2 h1
    · exact List.disjoint_left.mp (hQ'_disj hneq_rl) h1 h2
    · exact hQR_disj (.inr i) j hij v h1 h2
    · exact List.disjoint_left.mp (hQ'_disj hneq_rr) h1 h2
  exact ⟨P, hP_path, hP_disj⟩

end MengerLift

end PaperLib.SimpleGraph
