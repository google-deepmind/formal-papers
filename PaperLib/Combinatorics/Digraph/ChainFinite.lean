module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Order.Preorder.Chain

import Mathlib.Data.Set.Finite.Lattice

/-!
# Chain-Finite Digraphs, Well-Founded Reachability, and Cone Finiteness

This module develops the theory of chain-finite directed graphs (`Digraph.IsChainFinite`) on
arbitrary universe-polymorphic vertex types `V : Type*`, proving bilateral well-foundedness and
extremal-vertex existence on acyclic chain-finite digraphs together with forward and backward
reachable-cone finiteness under local degree finiteness, building on
`PaperLib.Combinatorics.Digraph.Basic` and `PaperLib.Combinatorics.Digraph.Acyclic`:

1. **Reachability chains and `Digraph.IsChainFinite`**:
   finiteness of all `Relation.ReflTransGen D.Adj`-chains in `V`, with downward monotonicity under
   spanning subdigraph inclusion, unconditional chain-finiteness on `⊥ : Digraph V` and on finite
   or subsingleton vertex types, converse invariance (`D.reverse.IsChainFinite ↔ D.IsChainFinite`
   from symmetry of `IsChain`), pullback along injective digraph homomorphisms (`Digraph.Hom`) and
   embeddings (`Digraph.Embedding`), inheritance on induced subdigraphs (`D.induce S`), and
   invariance under `Digraph.Iso`.
2. **Bilateral well-foundedness and extremal vertices under `IsAcyclic` + `IsChainFinite`**:
   absence of infinite forward walks `∀ n, D.Adj (f n) (f (n + 1))` and infinite backward walks
   `∀ n, D.Adj (f (n + 1)) (f n)`, well-foundedness of both `D.Adj` and `flip D.Adj`, and
   existence of sources (`Digraph.IsSource`) and sinks (`Digraph.IsSink`) on arbitrary nonempty
   vertex types without global finiteness of `V`.
3. **One-step cone decompositions and cone finiteness**:
   exact one-step set decompositions for `{v | Relation.ReflTransGen D.Adj u v}` and
   `{v | Relation.ReflTransGen D.Adj v u}` on arbitrary digraphs, and well-founded-induction
   proofs of `Digraph.IsAcyclic.reachable_finite` (under finite out-neighborhoods) and
   `Digraph.IsAcyclic.ancestors_finite` (under finite in-neighborhoods) on acyclic chain-finite
   digraphs.
4. **Sharpness counterexamples under standard Lean axioms**:
   explicit witnesses on `Fin 2` (bidirected edge: chain-finite and locally finite, not acyclic,
   neither `D.Adj` nor `flip D.Adj` well-founded), on `ℕ` (infinite forward ray: acyclic and
   locally out-finite, not chain-finite, `flip D.Adj` not well-founded, infinite forward cone),
   and on `Option ℕ` (countably infinite out-star: acyclic and chain-finite with all chains of
   size `≤ 2`, infinite out-neighborhood and infinite forward cone at `none`).

## Main declarations

- `Digraph.IsChainFinite`, `Digraph.isChainFinite_def`, `Digraph.isChainFinite_iff`,
  `Digraph.IsChainFinite.finite_of_isChain`, `Digraph.IsChainFinite.anti`,
  `Digraph.isChainFinite_bot`, `Digraph.isChainFinite_of_finite`,
  `Digraph.isChainFinite_of_subsingleton`, `Digraph.isChain_reflTransGen_reverse_iff`,
  `Digraph.IsChainFinite.reverse`, `Digraph.isChainFinite_reverse_iff`,
  `Digraph.Hom.isChainFinite_of_codomain`, `Digraph.Embedding.isChainFinite_of_codomain`,
  `Digraph.IsChainFinite.induce`, `Digraph.Iso.isChainFinite_iff`
- `Digraph.IsAcyclic.not_exists_infinite_forward_walk`,
  `Digraph.IsAcyclic.not_exists_infinite_backward_walk`,
  `Digraph.IsAcyclic.wellFounded_adj_of_isChainFinite`,
  `Digraph.IsAcyclic.wellFounded_flip_adj_of_isChainFinite`,
  `Digraph.IsAcyclic.exists_isSource_of_isChainFinite`,
  `Digraph.IsAcyclic.exists_isSink_of_isChainFinite`
- `Digraph.reachable_eq_insert_biUnion_outNeighborSet`,
  `Digraph.ancestors_eq_insert_biUnion_inNeighborSet`,
  `Digraph.reachable_finite_of_wellFounded_flip_adj`,
  `Digraph.ancestors_finite_of_wellFounded_adj`,
  `Digraph.IsAcyclic.reachable_finite`, `Digraph.IsAcyclic.ancestors_finite`
- `Digraph.exists_fin_two_isChainFinite_not_isAcyclic_not_wellFounded`,
  `Digraph.exists_nat_isAcyclic_locallyFinite_not_isChainFinite`,
  `Digraph.exists_option_nat_isAcyclic_isChainFinite_infinite_cone`

## References

* Pablo Arrighi, Marin Costes, Luidnel Maignan, *Causal graph rewriting*, arXiv:2609.25188
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Digraph

/-! ### 1. Reachability Chains and Chain-Finite Digraphs -/

section ChainFinite
variable {V W : Type*}

/-- A digraph `D` on `V` is chain-finite if every subset `C : Set V` that is pairwise comparable
under reflexive-transitive reachability `Relation.ReflTransGen D.Adj` is finite. -/
def IsChainFinite (D : Digraph V) : Prop :=
  ∀ C : Set V, IsChain (ReflTransGen D.Adj) C → C.Finite

/-- Definitional unfolding of `Digraph.IsChainFinite`. -/
lemma isChainFinite_def (D : Digraph V) :
    D.IsChainFinite = ∀ C : Set V, IsChain (ReflTransGen D.Adj) C → C.Finite := by rfl

/-- Characterization of `Digraph.IsChainFinite` via finiteness of `ReflTransGen D.Adj`-chains. -/
theorem isChainFinite_iff {D : Digraph V} :
    D.IsChainFinite ↔ ∀ C : Set V, IsChain (ReflTransGen D.Adj) C → C.Finite := by rfl

/-- Every reachability chain in a chain-finite digraph is a finite set. -/
theorem IsChainFinite.finite_of_isChain {D : Digraph V} (h : D.IsChainFinite) {C : Set V}
    (hC : IsChain (ReflTransGen D.Adj) C) : C.Finite := h C hC

/-- Chain-finiteness is downward closed under spanning subdigraph inclusion. -/
theorem IsChainFinite.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₂.IsChainFinite) :
    D₁.IsChainFinite := fun C hC ↦
  h C fun _ hx _ hy hne ↦
    (hC hx hy hne).imp (ReflTransGen.mono hle _ _) (ReflTransGen.mono hle _ _)

private lemma reflTransGen_bot_eq {u v : V} (h : ReflTransGen (⊥ : Digraph V).Adj u v) :
    u = v := by
  induction h with
  | refl => rfl
  | tail _ hadj => exact False.elim hadj

/-- The empty digraph `⊥ : Digraph V` is chain-finite on every (possibly infinite) vertex type
`V`, since every reachability chain in `⊥` has at most one vertex. -/
@[simp] theorem isChainFinite_bot : (⊥ : Digraph V).IsChainFinite := by
  intro C hC
  refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
  by_contra hne
  rcases hC hx hy hne with hxy | hyx
  · exact hne (reflTransGen_bot_eq hxy)
  · exact hne (reflTransGen_bot_eq hyx).symm

/-- Every digraph on a finite vertex type is chain-finite. -/
theorem isChainFinite_of_finite [Finite V] (D : Digraph V) : D.IsChainFinite :=
  fun C _ ↦ Set.toFinite C

/-- Every digraph on a subsingleton vertex type is chain-finite. -/
theorem isChainFinite_of_subsingleton [Subsingleton V] (D : Digraph V) : D.IsChainFinite :=
  isChainFinite_of_finite D

/-- A subset `C : Set V` is a reachability chain in `D.reverse` if and only if it is a
reachability chain in `D`. -/
@[simp] theorem isChain_reflTransGen_reverse_iff {D : Digraph V} {C : Set V} :
    IsChain (ReflTransGen D.reverse.Adj) C ↔ IsChain (ReflTransGen D.Adj) C :=
  ⟨fun h _ hx _ hy hne ↦
    (h hx hy hne).symm.imp reflTransGen_reverse_iff.mp reflTransGen_reverse_iff.mp,
   fun h _ hx _ hy hne ↦
    (h hx hy hne).symm.imp reflTransGen_reverse_iff.mpr reflTransGen_reverse_iff.mpr⟩

/-- Reversing all arcs of a chain-finite digraph preserves chain-finiteness. -/
theorem IsChainFinite.reverse {D : Digraph V} (h : D.IsChainFinite) : D.reverse.IsChainFinite :=
  fun C hC ↦ h C (isChain_reflTransGen_reverse_iff.mp hC)

/-- A digraph's converse `D.reverse` is chain-finite if and only if `D` is chain-finite. -/
@[simp] theorem isChainFinite_reverse_iff {D : Digraph V} :
    D.reverse.IsChainFinite ↔ D.IsChainFinite :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsChainFinite.reverse⟩

/-- Pulling back along an injective digraph homomorphism `φ : D.Hom E` reflects
chain-finiteness from `E` to `D`. -/
theorem Hom.isChainFinite_of_codomain {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hinj : Injective φ) (hE : E.IsChainFinite) : D.IsChainFinite := by
  intro C hC
  have himg : IsChain (ReflTransGen E.Adj) (φ '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (hC hx hy fun h ↦ hne (congrArg φ h)).imp
      (fun h ↦ h.lift φ fun _ _ hab ↦ φ.map_rel hab)
      (fun h ↦ h.lift φ fun _ _ hab ↦ φ.map_rel hab)
  exact (hE (φ '' C) himg).of_finite_image hinj.injOn

/-- Pulling back along an injective digraph embedding `φ : D.Embedding E` reflects
chain-finiteness from `E` to `D`. -/
theorem Embedding.isChainFinite_of_codomain {D : Digraph V} {E : Digraph W} (φ : D.Embedding E)
    (hE : E.IsChainFinite) : D.IsChainFinite :=
  Hom.isChainFinite_of_codomain φ.toRelHom φ.injective hE

/-- Every induced subdigraph `D.induce S` of a chain-finite digraph `D` is chain-finite. -/
theorem IsChainFinite.induce {D : Digraph V} (h : D.IsChainFinite) (S : Set V) :
    (D.induce S).IsChainFinite :=
  Embedding.isChainFinite_of_codomain ⟨Embedding.subtype (· ∈ S), induce_adj.symm⟩ h

/-- Digraph isomorphisms preserve and reflect chain-finiteness. -/
theorem Iso.isChainFinite_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsChainFinite ↔ E.IsChainFinite :=
  ⟨fun h ↦ Embedding.isChainFinite_of_codomain φ.symm.toRelEmbedding h,
    fun h ↦ Embedding.isChainFinite_of_codomain φ.toRelEmbedding h⟩

end ChainFinite

/-! ### 2. Bilateral Well-Foundedness and Extremal Vertices -/

section WellFoundedness
variable {V : Type*}

private lemma transGen_of_forall_adj_succ {D : Digraph V} {f : ℕ → V}
    (hf : ∀ n : ℕ, D.Adj (f n) (f (n + 1))) {m n : ℕ} (hmn : m < n) :
    TransGen D.Adj (f m) (f n) := by
  induction hmn with
  | refl => exact .single (hf m)
  | @step k _ ih => exact ih.tail (hf k)

private lemma reflTransGen_of_forall_adj_succ {D : Digraph V} {f : ℕ → V}
    (hf : ∀ n : ℕ, D.Adj (f n) (f (n + 1))) {m n : ℕ} (hmn : m ≤ n) :
    ReflTransGen D.Adj (f m) (f n) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact .refl
  · exact (transGen_of_forall_adj_succ hf hlt).to_reflTransGen

/-- An acyclic chain-finite digraph admits no infinite forward walk `f 0 → f 1 → f 2 → ⋯`. -/
theorem IsAcyclic.not_exists_infinite_forward_walk {D : Digraph V} (hacyc : D.IsAcyclic)
    (hcf : D.IsChainFinite) : ¬ ∃ f : ℕ → V, ∀ n : ℕ, D.Adj (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have hchain : IsChain (ReflTransGen D.Adj) (Set.range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hle | hle
    · exact Or.inl (reflTransGen_of_forall_adj_succ hf hle)
    · exact Or.inr (reflTransGen_of_forall_adj_succ hf hle)
  have hinj : Injective f := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have ht := transGen_of_forall_adj_succ hf hlt
      rw [hmn] at ht
      exact False.elim (hacyc (f n) ht)
    · rfl
    · have ht := transGen_of_forall_adj_succ hf hgt
      rw [hmn] at ht
      exact False.elim (hacyc (f n) ht)
  exact Set.infinite_range_of_injective hinj (hcf (Set.range f) hchain)

/-- An acyclic chain-finite digraph admits no infinite backward walk `⋯ → f 2 → f 1 → f 0`. -/
theorem IsAcyclic.not_exists_infinite_backward_walk {D : Digraph V} (hacyc : D.IsAcyclic)
    (hcf : D.IsChainFinite) : ¬ ∃ f : ℕ → V, ∀ n : ℕ, D.Adj (f (n + 1)) (f n) :=
  hacyc.reverse.not_exists_infinite_forward_walk hcf.reverse

private lemma wellFounded_of_not_exists_descending {r : V → V → Prop}
    (hno : ¬ ∃ f : ℕ → V, ∀ n : ℕ, r (f (n + 1)) (f n)) : WellFounded r := by
  refine ⟨fun a ↦ by_contra fun ha ↦ hno ?_⟩
  have hstep : ∀ x : {v : V // ¬ Acc r v}, ∃ y : {v : V // ¬ Acc r v}, r y.val x.val := by
    rintro ⟨x, hx⟩
    by_contra! hall
    exact hx (Acc.intro x fun y hyx ↦ by_contra fun hy ↦ hall ⟨y, hy⟩ hyx)
  choose next hnext using hstep
  let g : ℕ → {v : V // ¬ Acc r v} := fun n ↦ Nat.rec ⟨a, ha⟩ (fun _ cur ↦ next cur) n
  exact ⟨fun n ↦ (g n).val, fun n ↦ hnext (g n)⟩

/-- On an acyclic chain-finite digraph `D`, the adjacency relation `D.Adj` is well-founded. -/
theorem IsAcyclic.wellFounded_adj_of_isChainFinite {D : Digraph V} (hacyc : D.IsAcyclic)
    (hcf : D.IsChainFinite) : WellFounded D.Adj :=
  wellFounded_of_not_exists_descending (hacyc.not_exists_infinite_backward_walk hcf)

/-- On an acyclic chain-finite digraph `D`, the transposed adjacency relation `flip D.Adj` is
well-founded. -/
theorem IsAcyclic.wellFounded_flip_adj_of_isChainFinite {D : Digraph V} (hacyc : D.IsAcyclic)
    (hcf : D.IsChainFinite) : WellFounded (flip D.Adj) :=
  wellFounded_of_not_exists_descending (hacyc.not_exists_infinite_forward_walk hcf)

/-- Every nonempty acyclic chain-finite digraph possesses at least one source vertex. -/
theorem IsAcyclic.exists_isSource_of_isChainFinite [Nonempty V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (hcf : D.IsChainFinite) : ∃ v : V, D.IsSource v := by
  obtain ⟨v, -, hv⟩ :=
    (hacyc.wellFounded_adj_of_isChainFinite hcf).has_min Set.univ Set.univ_nonempty
  exact ⟨v, isSource_iff.mpr fun u huv ↦ hv u trivial huv⟩

/-- Every nonempty acyclic chain-finite digraph possesses at least one sink vertex. -/
theorem IsAcyclic.exists_isSink_of_isChainFinite [Nonempty V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (hcf : D.IsChainFinite) : ∃ v : V, D.IsSink v := by
  obtain ⟨v, -, hv⟩ :=
    (hacyc.wellFounded_flip_adj_of_isChainFinite hcf).has_min Set.univ Set.univ_nonempty
  exact ⟨v, isSink_iff.mpr fun w hvw ↦ hv w trivial hvw⟩

end WellFoundedness

/-! ### 3. One-Step Cone Decompositions and Finiteness of Reachable and Ancestor Cones -/

section ConeFiniteness
variable {V : Type*}

/-- Exact one-step unfolding of the forward reachable cone `{v | Relation.ReflTransGen D.Adj u v}`
along the out-neighborhood `D.outNeighborSet u`. -/
theorem reachable_eq_insert_biUnion_outNeighborSet (D : Digraph V) (u : V) :
    {v : V | ReflTransGen D.Adj u v} =
      insert u (⋃ y ∈ D.outNeighborSet u, {v : V | ReflTransGen D.Adj y v}) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_iUnion, mem_outNeighborSet_iff,
    exists_prop]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h.cases_head with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr h'
  · rintro (rfl | ⟨y, huy, hyv⟩)
    · exact .refl
    · exact .head huy hyv

/-- Exact one-step unfolding of the backward ancestor cone `{v | Relation.ReflTransGen D.Adj v u}`
along the in-neighborhood `D.inNeighborSet u`. -/
theorem ancestors_eq_insert_biUnion_inNeighborSet (D : Digraph V) (u : V) :
    {v : V | ReflTransGen D.Adj v u} =
      insert u (⋃ y ∈ D.inNeighborSet u, {v : V | ReflTransGen D.Adj v y}) := by
  simpa only [reflTransGen_reverse_iff, outNeighborSet_reverse] using
    reachable_eq_insert_biUnion_outNeighborSet D.reverse u

/-- If `flip D.Adj` is well-founded and all out-neighborhoods of `D` are finite, then the forward
reachable cone `{v | Relation.ReflTransGen D.Adj u v}` of every vertex `u` is finite. -/
theorem reachable_finite_of_wellFounded_flip_adj {D : Digraph V} (hwf : WellFounded (flip D.Adj))
    (hout : ∀ u : V, (D.outNeighborSet u).Finite) (u : V) :
    {v : V | ReflTransGen D.Adj u v}.Finite := by
  refine WellFounded.induction (C := fun x ↦ {w : V | ReflTransGen D.Adj x w}.Finite)
    hwf u fun x ih ↦ ?_
  rw [reachable_eq_insert_biUnion_outNeighborSet]
  exact ((hout x).biUnion fun y hy ↦ ih y (mem_outNeighborSet_iff.mp hy)).insert x

/-- If `D.Adj` is well-founded and all in-neighborhoods of `D` are finite, then the backward
ancestor cone `{v | Relation.ReflTransGen D.Adj v u}` of every vertex `u` is finite. -/
theorem ancestors_finite_of_wellFounded_adj {D : Digraph V} (hwf : WellFounded D.Adj)
    (hin : ∀ u : V, (D.inNeighborSet u).Finite) (u : V) :
    {v : V | ReflTransGen D.Adj v u}.Finite := by
  have hout_rev : ∀ x : V, (D.reverse.outNeighborSet x).Finite := fun x ↦ by
    rw [outNeighborSet_reverse]; exact hin x
  simpa only [reflTransGen_reverse_iff] using
    reachable_finite_of_wellFounded_flip_adj (D := D.reverse) hwf hout_rev u

/-- On an acyclic chain-finite digraph whose out-neighborhoods are all finite, the forward
reachable cone `{v | Relation.ReflTransGen D.Adj u v}` of every vertex `u` is finite. -/
theorem IsAcyclic.reachable_finite {D : Digraph V} (hacyc : D.IsAcyclic) (hcf : D.IsChainFinite)
    (hout : ∀ u : V, (D.outNeighborSet u).Finite) (u : V) :
    {v : V | ReflTransGen D.Adj u v}.Finite :=
  reachable_finite_of_wellFounded_flip_adj
    (hacyc.wellFounded_flip_adj_of_isChainFinite hcf) hout u

/-- On an acyclic chain-finite digraph whose in-neighborhoods are all finite, the backward
ancestor cone `{v | Relation.ReflTransGen D.Adj v u}` of every vertex `u` is finite. -/
theorem IsAcyclic.ancestors_finite {D : Digraph V} (hacyc : D.IsAcyclic) (hcf : D.IsChainFinite)
    (hin : ∀ u : V, (D.inNeighborSet u).Finite) (u : V) :
    {v : V | ReflTransGen D.Adj v u}.Finite :=
  ancestors_finite_of_wellFounded_adj (hacyc.wellFounded_adj_of_isChainFinite hcf) hin u

end ConeFiniteness

/-! ### 4. Sharpness Counterexamples -/

section Sharpness

/-- Sharpness of `IsAcyclic` for bilateral well-foundedness: on `Fin 2`, the symmetric loopless
digraph `D = (⊤ : SimpleGraph (Fin 2)).toDigraph` is loopless, chain-finite, and locally finite,
yet `¬ D.IsAcyclic`, `¬ WellFounded D.Adj`, and `¬ WellFounded (flip D.Adj)`. -/
theorem exists_fin_two_isChainFinite_not_isAcyclic_not_wellFounded :
    ∃ D : Digraph (Fin 2),
      D.IsLoopless ∧ D.IsChainFinite ∧ (∀ u : Fin 2, (D.outNeighborSet u).Finite) ∧
        ¬ D.IsAcyclic ∧ ¬ WellFounded D.Adj ∧ ¬ WellFounded (flip D.Adj) := by
  let D : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
  have h01 : D.Adj 0 1 := by simp [D]
  have h10 : D.Adj 1 0 := by simp [D]
  refine ⟨D, SimpleGraph.isLoopless_toDigraph _, isChainFinite_of_finite D,
    fun u ↦ Set.toFinite _, ?_, ?_, ?_⟩
  · exact fun hacyc ↦ hacyc 0 ((TransGen.single h01).tail h10)
  · intro hwf
    obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨0, trivial⟩
    fin_cases m
    · exact hm 1 trivial h10
    · exact hm 0 trivial h01
  · intro hwf
    obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨0, trivial⟩
    fin_cases m
    · exact hm 1 trivial h01
    · exact hm 0 trivial h10

private lemma natRay_transGen_lt {m n : ℕ}
    (h : TransGen (fun a b : ℕ ↦ b = a + 1) m n) : m < n := by
  induction h with
  | single hadj => omega
  | tail _ hadj ih => omega

private lemma natRay_reflTransGen_of_le {m n : ℕ} (hle : m ≤ n) :
    ReflTransGen (fun a b : ℕ ↦ b = a + 1) m n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hle
    exact .refl
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact .refl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).tail rfl

/-- Sharpness of `IsChainFinite` for well-foundedness and forward-cone finiteness: on `ℕ`, the
infinite forward ray `D = ⟨fun m n ↦ n = m + 1⟩` satisfies `D.IsAcyclic` and finite
out-neighborhoods at every vertex, yet `¬ D.IsChainFinite`, `¬ WellFounded (flip D.Adj)`, and the
forward reachable cone from `0` is infinite. -/
theorem exists_nat_isAcyclic_locallyFinite_not_isChainFinite :
    ∃ D : Digraph ℕ,
      D.IsAcyclic ∧ (∀ u : ℕ, (D.outNeighborSet u).Finite) ∧
        ¬ D.IsChainFinite ∧ ¬ WellFounded (flip D.Adj) ∧
        ¬ {v : ℕ | ReflTransGen D.Adj 0 v}.Finite := by
  let D : Digraph ℕ := ⟨fun m n ↦ n = m + 1⟩
  refine ⟨D, fun m hm ↦ Nat.lt_irrefl m (natRay_transGen_lt hm),
    fun u ↦ (Set.finite_singleton (u + 1)).subset fun _ hw ↦ mem_outNeighborSet_iff.mp hw,
    ?_, ?_, fun hfin ↦ Set.infinite_univ (hfin.subset fun n _ ↦
      natRay_reflTransGen_of_le (Nat.zero_le n))⟩
  · intro hcf
    refine Set.infinite_univ (hcf Set.univ fun m _ n _ _ ↦ ?_)
    exact (le_total m n).imp natRay_reflTransGen_of_le natRay_reflTransGen_of_le
  · intro hwf
    obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨0, trivial⟩
    exact hm (m + 1) trivial rfl

private lemma optionStar_transGen {u v : Option ℕ}
    (h : TransGen (fun a b : Option ℕ ↦ a = none ∧ ∃ n : ℕ, b = some n) u v) :
    u = none ∧ ∃ n : ℕ, v = some n := by
  induction h with
  | single hadj => exact hadj
  | tail _ hadj ih => rcases ih with ⟨_, _, rfl⟩; exact absurd hadj.1 (by simp)

/-- Sharpness of local degree finiteness for `IsAcyclic.reachable_finite`: on `Option ℕ`, the
countably infinite out-star `D = ⟨fun u v ↦ u = none ∧ ∃ n : ℕ, v = some n⟩` satisfies
`D.IsAcyclic` and `D.IsChainFinite` (every reachability chain has size at most `2`), yet
`D.outNeighborSet none` and `{v | Relation.ReflTransGen D.Adj none v}` are both infinite. -/
theorem exists_option_nat_isAcyclic_isChainFinite_infinite_cone :
    ∃ D : Digraph (Option ℕ),
      D.IsAcyclic ∧ D.IsChainFinite ∧
        ¬ (D.outNeighborSet none).Finite ∧
        ¬ {v : Option ℕ | ReflTransGen D.Adj none v}.Finite := by
  let D : Digraph (Option ℕ) := ⟨fun u v ↦ u = none ∧ ∃ n : ℕ, v = some n⟩
  have hacyc : D.IsAcyclic := fun _ hu ↦ by
    rcases optionStar_transGen hu with ⟨rfl, _, hn⟩; exact absurd hn (by simp)
  have hcf : D.IsChainFinite := by
    intro C hC
    have hsub : (some ⁻¹' C).Subsingleton := fun m hm n hn ↦ by
      by_contra hne
      have hsome_ne : (some m : Option ℕ) ≠ some n := fun h ↦ hne (Option.some.inj h)
      rcases hC hm hn hsome_ne with hmn | hnm
      · rcases reflTransGen_iff_eq_or_transGen.mp hmn with heq | ht
        · exact hsome_ne heq.symm
        · exact absurd (optionStar_transGen ht).1 (by simp)
      · rcases reflTransGen_iff_eq_or_transGen.mp hnm with heq | ht
        · exact hsome_ne heq
        · exact absurd (optionStar_transGen ht).1 (by simp)
    refine ((hsub.finite.image some).insert none).subset fun x hx ↦ ?_
    cases x with
    | none => exact Set.mem_insert none _
    | some n => exact Set.mem_insert_of_mem none ⟨n, hx, rfl⟩
  have hout_inf : ¬ (D.outNeighborSet none).Finite := fun hfin ↦
    Set.infinite_range_of_injective (Option.some_injective ℕ)
      (hfin.subset fun _ ⟨n, hn⟩ ↦ mem_outNeighborSet_iff.mpr ⟨rfl, n, hn.symm⟩)
  refine ⟨D, hacyc, hcf, hout_inf, fun hcone ↦ hout_inf ?_⟩
  exact hcone.subset fun _ hv ↦ .single (mem_outNeighborSet_iff.mp hv)

end Sharpness

end Digraph
