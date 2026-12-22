module

public import PaperLib.Combinatorics.MixedGraph.Morphisms

/-!
# Mixed-Graph Blowups, Canonical Extremal Families, and Bipartite Colorability

This module develops balanced vertex blowups, weak-homomorphism lifting, canonical extremal mixed
graphs, and the monochromatic-head `2`-coloring characterization of bipartite directed containment
for mixed graphs (`MixedGraph V` from `PaperLib.Combinatorics.MixedGraph.Basic`), building on
`PaperLib.Combinatorics.MixedGraph.Morphisms`:

1. **Balanced blowups and weak-homomorphism lifting**:
   balanced `t`-blowups `MixedGraph.blowup` with functoriality
   (`MixedGraph.isContained_blowup_self`, `MixedGraph.blowup_isContained_blowup_of_le`,
   `MixedGraph.IsContained.blowup`, `MixedGraph.Iso.blowup`), degree and quadratic edge-count
   scaling (`MixedGraph.digonDegree_blowup`, `MixedGraph.outArcDegree_blowup`,
   `MixedGraph.inArcDegree_blowup`, `MixedGraph.degree_blowup`,
   `MixedGraph.digonCount_blowup`, `MixedGraph.arcCount_blowup`, `MixedGraph.edgeCount_blowup`),
   and the bridge between containment in a balanced blowup and weak homomorphisms
   (`MixedGraph.IsWeakHom.isContained_blowup`,
   `MixedGraph.exists_isWeakHom_of_isContained_blowup`,
   `MixedGraph.exists_isContained_blowup_iff_exists_isWeakHom`).
2. **Canonical extremal mixed graphs**:
   the directed complete bipartite mixed graph `MixedGraph.dirCompleteBipartite`
   ($K_{\overrightarrow{a, b}}$) with blowup isomorphism
   `MixedGraph.blowupDirCompleteBipartiteOneOneIso` and the single-arc complete mixed graph
   `MixedGraph.singleArcClique` ($\overrightarrow{K_r}$), together with their underlying simple
   graphs, chromatic numbers, and exact digon/arc edge counts.
3. **Bipartite monochromatic-head `2`-coloring criterion and `Fin 3` witnesses**:
   equivalence between `∃ t ≥ 1, F ⊑ₘ dirCompleteBipartite t t` and proper `2`-colorings of
   `F.underlyingGraph` in which all head vertices of `F` share a color
   (`MixedGraph.exists_isContained_dirCompleteBipartite_iff_coloring_eq_one`,
   `MixedGraph.exists_isContained_dirCompleteBipartite_iff_coloring`), together with concrete
   positive and negative `Fin 3` witnesses (`MixedGraph.mixedStarFinThree`,
   `MixedGraph.dirPathTwoFinThree`).

## Main declarations

- `MixedGraph.blowup`, `MixedGraph.IsWeakHom.isContained_blowup`,
  `MixedGraph.exists_isWeakHom_of_isContained_blowup`,
  `MixedGraph.exists_isContained_blowup_iff_exists_isWeakHom`
- `MixedGraph.digonCount_blowup`, `MixedGraph.arcCount_blowup`, `MixedGraph.edgeCount_blowup`
- `MixedGraph.dirCompleteBipartite`, `MixedGraph.blowupDirCompleteBipartiteOneOneIso`,
  `MixedGraph.singleArcClique`
- `MixedGraph.exists_isContained_dirCompleteBipartite_iff_coloring_eq_one`,
  `MixedGraph.exists_isContained_dirCompleteBipartite_iff_coloring`,
  `MixedGraph.coloring_ne_of_forall_isHead_eq`,
  `MixedGraph.coloring_eq_zero_of_forall_isHead_eq_one`
- `MixedGraph.ofSimpleGraph_top_isContained_singleArcClique`,
  `MixedGraph.not_singleArcClique_isContained_ofSimpleGraph_top`,
  `MixedGraph.ofSimpleGraph_top_isContained_singleArcClique_three`,
  `MixedGraph.not_singleArcClique_three_isContained_ofSimpleGraph_top`,
  `MixedGraph.mixedStarFinThree`, `MixedGraph.dirPathTwoFinThree`,
  `MixedGraph.not_isContained_dirCompleteBipartite_dirPathTwoFinThree`

## References

* Nitya Mani, Edward Yu, *Tur\'an Problems for Mixed Graphs*, arXiv:2210.12888 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped SimpleGraph

namespace MixedGraph

section Blowup
variable {U V : Type*}

/-- The balanced `t`-blowup `F.blowup t` of a mixed graph `F` on `U × Fin t`, replacing each vertex
of `F` by an independent cloud of `t` vertices and lifting every digon and oriented arc between
distinct clouds. -/
@[expose] def blowup (F : MixedGraph U) (t : ℕ) : MixedGraph (U × Fin t) where
  digon := F.digon.comap Prod.fst
  arc p q := F.arc p.1 q.1
  arc_asymm _ _ hpq hqp := F.arc_asymm hpq hqp
  disjoint_digon_arc _ _ hpq ha := F.disjoint_digon_arc hpq ha

lemma blowup_def (F : MixedGraph U) (t : ℕ) :
    F.blowup t =
      ⟨F.digon.comap Prod.fst, fun p q ↦ F.arc p.1 q.1,
        fun _ _ hpq hqp ↦ F.arc_asymm hpq hqp,
        fun _ _ hpq ha ↦ F.disjoint_digon_arc hpq ha⟩ := rfl

@[simp, grind =] theorem blowup_digon_adj (F : MixedGraph U) (t : ℕ) (p q : U × Fin t) :
    (F.blowup t).digon.Adj p q ↔ F.digon.Adj p.1 q.1 := .rfl

@[simp, grind =] theorem blowup_arc (F : MixedGraph U) (t : ℕ) (p q : U × Fin t) :
    (F.blowup t).arc p q ↔ F.arc p.1 q.1 := .rfl

@[simp, grind =] theorem blowup_adj (F : MixedGraph U) (t : ℕ) (p q : U × Fin t) :
    (F.blowup t).Adj p q ↔ F.Adj p.1 q.1 := by simp [adj_iff]

/-- Decidability of digon adjacency in `F.blowup t` from decidability of `F.digon.Adj`. -/
instance instDecidableRelBlowupDigonAdj (F : MixedGraph U) (t : ℕ)
    [DecidableRel F.digon.Adj] : DecidableRel (F.blowup t).digon.Adj :=
  fun p q ↦ ‹DecidableRel F.digon.Adj› p.1 q.1

/-- Decidability of the arc relation in `F.blowup t` from decidability of `F.arc`. -/
instance instDecidableRelBlowupArc (F : MixedGraph U) (t : ℕ)
    [DecidableRel F.arc] : DecidableRel (F.blowup t).arc :=
  fun p q ↦ ‹DecidableRel F.arc› p.1 q.1

/-- The underlying simple graph of `F.blowup t` is `F.underlyingGraph.comap Prod.fst`. -/
theorem underlyingGraph_blowup (F : MixedGraph U) (t : ℕ) :
    (F.blowup t).underlyingGraph = F.underlyingGraph.comap Prod.fst := by
  ext p q; simp [underlyingGraph_adj]

/-- Arc reversal commutes with taking balanced blowups. -/
@[simp, grind =] theorem reverse_blowup (F : MixedGraph U) (t : ℕ) :
    (F.blowup t).reverse = F.reverse.blowup t := rfl

@[simp] theorem isHead_blowup (F : MixedGraph U) (t : ℕ) (p : U × Fin t) :
    (F.blowup t).IsHead p ↔ F.IsHead p.1 :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, hq⟩, fun ⟨u, hu⟩ ↦ ⟨(u, p.2), hu⟩⟩

@[simp] theorem isTail_blowup (F : MixedGraph U) (t : ℕ) (p : U × Fin t) :
    (F.blowup t).IsTail p ↔ F.IsTail p.1 :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, hq⟩, fun ⟨w, hw⟩ ↦ ⟨(w, p.2), hw⟩⟩

/-- First-coordinate projection `Prod.fst` is a weak homomorphism from `G.blowup t` to `G`. -/
theorem isWeakHom_blowup_fst (G : MixedGraph V) (t : ℕ) : (G.blowup t).IsWeakHom G Prod.fst :=
  ⟨fun _ _ h ↦ .of_digon h, fun _ _ h ↦ h⟩

/-- Every weak homomorphism from a finite mixed graph `F` to `G` lifts to a subgraph embedding
`F ⊑ₘ G.blowup t` whenever `Fintype.card U ≤ t`. -/
theorem IsWeakHom.isContained_blowup [Fintype U] {F : MixedGraph U} {G : MixedGraph V}
    {f : U → V} (hf : F.IsWeakHom G f) {t : ℕ} (ht : Fintype.card U ≤ t) :
    F ⊑ₘ G.blowup t := by
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let φ : U → V × Fin t := fun u ↦ (f u, Fin.castLE ht (eU u))
  have hφ_inj : Injective φ := fun _ _ h ↦
    eU.injective ((Fin.castLE_injective ht) (congrArg Prod.snd h))
  exact isContained_iff_exists_injective.mpr
    ⟨φ, hφ_inj, fun _ _ h ↦ by simpa [φ] using hf.map_digon h,
      fun _ _ h ↦ by simpa [φ] using hf.map_arc h⟩

/-- Any subgraph embedding `F ⊑ₘ G.blowup t` projects via `Prod.fst` to a weak homomorphism from
`F` to `G`. -/
theorem exists_isWeakHom_of_isContained_blowup {F : MixedGraph U} {G : MixedGraph V} {t : ℕ}
    (h : F ⊑ₘ G.blowup t) : ∃ f : U → V, F.IsWeakHom G f :=
  let ⟨φ⟩ := h; ⟨Prod.fst ∘ φ, (isWeakHom_blowup_fst G t).comp φ.isWeakHom⟩

/-- **Weak-homomorphism / blowup bridge**: a mixed graph `F` on a finite vertex type `U` embeds as
a subgraph into some positive balanced blowup `G.blowup t` (`t ≥ 1`) if and only if there exists a
weak homomorphism from `F` to `G`. -/
theorem exists_isContained_blowup_iff_exists_isWeakHom [Finite U] {F : MixedGraph U}
    {G : MixedGraph V} :
    (∃ t ≥ 1, F ⊑ₘ G.blowup t) ↔ ∃ f : U → V, F.IsWeakHom G f := by
  cases nonempty_fintype U
  exact ⟨fun ⟨_, _, h⟩ ↦ exists_isWeakHom_of_isContained_blowup h,
    fun ⟨_, hf⟩ ↦ ⟨max (Fintype.card U) 1, le_max_right _ _,
      hf.isContained_blowup (le_max_left _ _)⟩⟩

/-- For `1 ≤ s`, every mixed graph `F` is contained in its `s`-blowup `F.blowup s`. -/
theorem isContained_blowup_self {F : MixedGraph U} {s : ℕ} (hs : 1 ≤ s) : F ⊑ₘ F.blowup s :=
  isContained_iff_exists_injective.mpr
    ⟨fun u ↦ (u, ⟨0, hs⟩), fun _ _ h ↦ congrArg Prod.fst h,
      fun _ _ h ↦ by simpa using Adj.of_digon h, fun _ _ h ↦ h⟩

/-- Balanced blowups are monotone in the blowup multiplicity: `s ≤ t` implies
`F.blowup s ⊑ₘ F.blowup t`. -/
theorem blowup_isContained_blowup_of_le (F : MixedGraph U) {s t : ℕ} (hst : s ≤ t) :
    F.blowup s ⊑ₘ F.blowup t :=
  isContained_iff_exists_injective.mpr
    ⟨Prod.map _root_.id (Fin.castLE hst), injective_id.prodMap (Fin.castLE_injective hst),
      fun _ _ h ↦ by simpa using Adj.of_digon h, fun _ _ h ↦ h⟩

/-- Every subgraph copy `f : F.Copy G` lifts coordinatewise to `(F.blowup t).Copy (G.blowup t)`. -/
@[expose] def Copy.blowup {F : MixedGraph U} {G : MixedGraph V} (f : F.Copy G) (t : ℕ) :
    (F.blowup t).Copy (G.blowup t) where
  toWeakHom := ⟨Prod.map f _root_.id, fun _ _ h ↦ by simpa using f.map_digon h,
    fun _ _ h ↦ f.map_arc h⟩
  injective' := f.injective.prodMap injective_id

@[simp] theorem Copy.blowup_apply {F : MixedGraph U} {G : MixedGraph V} (f : F.Copy G) (t : ℕ)
    (p : U × Fin t) : f.blowup t p = (f p.1, p.2) := rfl

/-- Balanced blowup is functorial with respect to subgraph containment. -/
theorem IsContained.blowup {F : MixedGraph U} {G : MixedGraph V} (h : F ⊑ₘ G) (t : ℕ) :
    F.blowup t ⊑ₘ G.blowup t := h.elim fun f ↦ ⟨f.blowup t⟩

/-- Every mixed-graph isomorphism `e : F ≃ₘ G` lifts to `F.blowup t ≃ₘ G.blowup t`. -/
@[expose] def Iso.blowup {F : MixedGraph U} {G : MixedGraph V} (e : F ≃ₘ G) (t : ℕ) :
    F.blowup t ≃ₘ G.blowup t :=
  ⟨e.toEquiv.prodCongr (Equiv.refl (Fin t)), e.map_digon_iff, e.map_arc_iff⟩

@[simp] theorem Iso.blowup_apply {F : MixedGraph U} {G : MixedGraph V} (e : F ≃ₘ G) (t : ℕ)
    (p : U × Fin t) : e.blowup t p = (e p.1, p.2) := rfl

section BlowupCounts
variable [Fintype U]

/-- In `F.blowup t`, the digon degree of `(u, i)` is `t * F.digonDegree u`. -/
@[simp] theorem digonDegree_blowup (F : MixedGraph U) [DecidableRel F.digon.Adj]
    (t : ℕ) (u : U) (i : Fin t) :
    (F.blowup t).digonDegree (u, i) = t * F.digonDegree u := by
  classical
  rw [digonDegree_def, digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnbhd : (F.blowup t).digon.neighborFinset (u, i) =
      F.digon.neighborFinset u ×ˢ (univ : Finset (Fin t)) := by ext ⟨w, j⟩; simp
  rw [hnbhd, card_product, card_fin, mul_comm]

/-- In `F.blowup t`, the outgoing arc degree of `(u, i)` is `t * F.outArcDegree u`. -/
@[simp] theorem outArcDegree_blowup (F : MixedGraph U) [DecidableRel F.arc]
    (t : ℕ) (u : U) (i : Fin t) :
    (F.blowup t).outArcDegree (u, i) = t * F.outArcDegree u := by
  rw [outArcDegree_def, outArcDegree_def]
  have hfilt : (Finset.univ.filter ((F.blowup t).arc (u, i))) =
      (Finset.univ.filter (F.arc u)) ×ˢ (univ : Finset (Fin t)) := by ext ⟨w, j⟩; simp
  rw [hfilt, card_product, card_fin, mul_comm]

/-- In `F.blowup t`, the incoming arc degree of `(u, i)` is `t * F.inArcDegree u`. -/
@[simp] theorem inArcDegree_blowup (F : MixedGraph U) [DecidableRel F.arc]
    (t : ℕ) (u : U) (i : Fin t) :
    (F.blowup t).inArcDegree (u, i) = t * F.inArcDegree u := by
  rw [inArcDegree_def, inArcDegree_def]
  have hfilt : (Finset.univ.filter fun q ↦ (F.blowup t).arc q (u, i)) =
      (Finset.univ.filter fun w ↦ F.arc w u) ×ˢ (univ : Finset (Fin t)) := by ext ⟨w, j⟩; simp
  rw [hfilt, card_product, card_fin, mul_comm]

/-- In `F.blowup t`, the total degree of `(u, i)` is `t * F.degree u`. -/
@[simp] theorem degree_blowup (F : MixedGraph U) [DecidableRel F.digon.Adj] [DecidableRel F.arc]
    (t : ℕ) (u : U) (i : Fin t) :
    (F.blowup t).degree (u, i) = t * F.degree u := by
  rw [degree_eq_digonDegree_add_outArcDegree_add_inArcDegree,
    degree_eq_digonDegree_add_outArcDegree_add_inArcDegree,
    digonDegree_blowup, outArcDegree_blowup, inArcDegree_blowup, mul_add, mul_add]

/-- The digon count scales by `t ^ 2` under `t`-blowup. -/
@[simp] theorem digonCount_blowup (F : MixedGraph U) [DecidableRel F.digon.Adj] (t : ℕ) :
    (F.blowup t).digonCount = t ^ 2 * F.digonCount := by
  have hsum : ∑ p : U × Fin t, (F.blowup t).digonDegree p =
      2 * (t ^ 2 * F.digonCount) := by
    calc
      ∑ p : U × Fin t, (F.blowup t).digonDegree p
          = ∑ u : U, ∑ i : Fin t, (F.blowup t).digonDegree (u, i) := Fintype.sum_prod_type _
      _ = ∑ u : U, t * (t * F.digonDegree u) := by simp
      _ = t ^ 2 * ∑ u : U, F.digonDegree u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = 2 * (t ^ 2 * F.digonCount) := by rw [F.sum_digonDegree_eq_two_mul_digonCount]; ring
  have hhand := (F.blowup t).sum_digonDegree_eq_two_mul_digonCount
  omega

/-- The oriented arc count scales by `t ^ 2` under `t`-blowup. -/
@[simp] theorem arcCount_blowup (F : MixedGraph U) [DecidableRel F.arc] (t : ℕ) :
    (F.blowup t).arcCount = t ^ 2 * F.arcCount := by
  calc
    (F.blowup t).arcCount
        = ∑ p : U × Fin t, (F.blowup t).outArcDegree p :=
          (F.blowup t).sum_outArcDegree_eq_arcCount.symm
    _ = ∑ u : U, ∑ i : Fin t, (F.blowup t).outArcDegree (u, i) := Fintype.sum_prod_type _
    _ = ∑ u : U, t * (t * F.outArcDegree u) := by simp
    _ = t ^ 2 * ∑ u : U, F.outArcDegree u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = t ^ 2 * F.arcCount := by rw [F.sum_outArcDegree_eq_arcCount]

/-- The total edge count scales by `t ^ 2` under `t`-blowup. -/
@[simp] theorem edgeCount_blowup (F : MixedGraph U)
    [DecidableRel F.digon.Adj] [DecidableRel F.arc] (t : ℕ) :
    (F.blowup t).edgeCount = t ^ 2 * F.edgeCount := by
  rw [← (F.blowup t).digonCount_add_arcCount_eq_edgeCount, digonCount_blowup, arcCount_blowup,
    ← mul_add, F.digonCount_add_arcCount_eq_edgeCount]

end BlowupCounts
end Blowup

section CanonicalFamilies

/-- The directed complete bipartite mixed graph `dirCompleteBipartite a b`
($K_{\overrightarrow{a, b}}$) on `Fin a ⊕ Fin b`, having no digons and an oriented arc from
`.inl i` to `.inr j` for all `i : Fin a` and `j : Fin b`. -/
@[expose] def dirCompleteBipartite (a b : ℕ) : MixedGraph (Fin a ⊕ Fin b) where
  digon := ⊥
  arc x y := ∃ i j, x = .inl i ∧ y = .inr j
  arc_asymm := by rintro _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, h, _⟩; cases h
  disjoint_digon_arc _ _ h := h.elim

lemma dirCompleteBipartite_def (a b : ℕ) :
    dirCompleteBipartite a b =
      ⟨⊥, fun x y ↦ ∃ i j, x = .inl i ∧ y = .inr j,
        (by rintro _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, h, _⟩; cases h), fun _ _ h ↦ h.elim⟩ := rfl

@[simp, grind =] theorem dirCompleteBipartite_digon (a b : ℕ) :
    (dirCompleteBipartite a b).digon = ⊥ := rfl

theorem dirCompleteBipartite_arc (a b : ℕ) (x y : Fin a ⊕ Fin b) :
    (dirCompleteBipartite a b).arc x y ↔ ∃ i j, x = .inl i ∧ y = .inr j := .rfl

/-- Boolean `isLeft`/`isRight` characterization of oriented arcs in `dirCompleteBipartite a b`. -/
@[simp, grind =] theorem dirCompleteBipartite_arc_iff_isLeft_isRight (a b : ℕ)
    (x y : Fin a ⊕ Fin b) :
    (dirCompleteBipartite a b).arc x y ↔ x.isLeft ∧ y.isRight := by
  cases x <;> cases y <;> simp [dirCompleteBipartite_arc]

/-- Decidability of digon adjacency on `dirCompleteBipartite a b`. -/
instance instDecidableRelDirCompleteBipartiteDigonAdj (a b : ℕ) :
    DecidableRel (dirCompleteBipartite a b).digon.Adj := fun _ _ ↦ isFalse id

/-- Decidability of the arc relation on `dirCompleteBipartite a b`. -/
instance instDecidableRelDirCompleteBipartiteArc (a b : ℕ) :
    DecidableRel (dirCompleteBipartite a b).arc :=
  fun x y ↦ decidable_of_iff (x.isLeft = true ∧ y.isRight = true)
    (dirCompleteBipartite_arc_iff_isLeft_isRight a b x y).symm

/-- The underlying simple graph of `dirCompleteBipartite a b` is
`completeBipartiteGraph (Fin a) (Fin b)`. -/
@[simp] theorem underlyingGraph_dirCompleteBipartite (a b : ℕ) :
    (dirCompleteBipartite a b).underlyingGraph = completeBipartiteGraph (Fin a) (Fin b) := by
  ext x y; cases x <;> cases y <;> simp [underlyingGraph_adj]

@[simp, grind =] theorem dirCompleteBipartite_adj (a b : ℕ) (x y : Fin a ⊕ Fin b) :
    (dirCompleteBipartite a b).Adj x y ↔ x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft := by
  rw [adj_iff_underlyingGraph_adj, underlyingGraph_dirCompleteBipartite, completeBipartiteGraph_adj]

/-- Outgoing arc degree of a left-part vertex `.inl i` in `dirCompleteBipartite a b` is `b`. -/
@[simp] theorem outArcDegree_dirCompleteBipartite_inl (a b : ℕ) (i : Fin a) :
    (dirCompleteBipartite a b).outArcDegree (.inl i) = b := by
  rw [outArcDegree_def]
  have hfilt : (Finset.univ.filter ((dirCompleteBipartite a b).arc (.inl i))) =
      univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext y; cases y <;> simp
  rw [hfilt, card_map, card_fin]

/-- Outgoing arc degree of a right-part vertex `.inr j` in `dirCompleteBipartite a b` is `0`. -/
@[simp] theorem outArcDegree_dirCompleteBipartite_inr (a b : ℕ) (j : Fin b) :
    (dirCompleteBipartite a b).outArcDegree (.inr j) = 0 := by
  rw [outArcDegree_def, card_eq_zero, filter_eq_empty_iff]; intro y _; simp

/-- `dirCompleteBipartite a b` has `0` digons. -/
@[simp] theorem digonCount_dirCompleteBipartite (a b : ℕ) :
    (dirCompleteBipartite a b).digonCount = 0 :=
  digonCount_eq_zero_iff.mpr rfl

/-- `dirCompleteBipartite a b` has `a * b` oriented arcs. -/
@[simp] theorem arcCount_dirCompleteBipartite (a b : ℕ) :
    (dirCompleteBipartite a b).arcCount = a * b := by
  rw [← (dirCompleteBipartite a b).sum_outArcDegree_eq_arcCount, Fintype.sum_sum_type]; simp

/-- `dirCompleteBipartite a b` has `a * b` total edges. -/
@[simp] theorem edgeCount_dirCompleteBipartite (a b : ℕ) :
    (dirCompleteBipartite a b).edgeCount = a * b := by
  rw [← (dirCompleteBipartite a b).digonCount_add_arcCount_eq_edgeCount,
    digonCount_dirCompleteBipartite, arcCount_dirCompleteBipartite, zero_add]

/-- A vertex `x` of `dirCompleteBipartite a b` is a head vertex iff `0 < a ∧ x.isRight`. -/
@[simp, grind =] theorem isHead_dirCompleteBipartite_iff (a b : ℕ) (x : Fin a ⊕ Fin b) :
    (dirCompleteBipartite a b).IsHead x ↔ 0 < a ∧ x.isRight := by
  rw [isHead_iff]
  cases x with
  | inl _ => simp
  | inr j =>
    simp only [dirCompleteBipartite_arc, Sum.isRight_inr, and_true]
    exact ⟨fun ⟨_, i, _, _, _⟩ ↦ i.pos, fun ha ↦ ⟨.inl ⟨0, ha⟩, ⟨0, ha⟩, j, rfl, rfl⟩⟩

/-- A vertex `x` of `dirCompleteBipartite a b` is a tail vertex iff `0 < b ∧ x.isLeft`. -/
@[simp, grind =] theorem isTail_dirCompleteBipartite_iff (a b : ℕ) (x : Fin a ⊕ Fin b) :
    (dirCompleteBipartite a b).IsTail x ↔ 0 < b ∧ x.isLeft := by
  rw [isTail_iff]
  cases x with
  | inl i =>
    simp only [dirCompleteBipartite_arc, Sum.isLeft_inl, and_true]
    exact ⟨fun ⟨_, _, j, _, _⟩ ↦ j.pos, fun hb ↦ ⟨.inr ⟨0, hb⟩, i, ⟨0, hb⟩, rfl, rfl⟩⟩
  | inr _ => simp

/-- Canonical isomorphism `(dirCompleteBipartite 1 1).blowup t ≃ₘ dirCompleteBipartite t t`
identifying the `t`-blowup of a single oriented arc with $K_{\overrightarrow{t, t}}$. -/
@[expose] def blowupDirCompleteBipartiteOneOneIso (t : ℕ) :
    (dirCompleteBipartite 1 1).blowup t ≃ₘ dirCompleteBipartite t t where
  toEquiv :=
    { toFun := fun p ↦ p.1.elim (fun _ ↦ .inl p.2) (fun _ ↦ .inr p.2)
      invFun := fun s ↦ s.elim (fun i ↦ (.inl 0, i)) (fun j ↦ (.inr 0, j))
      left_inv := by rintro ⟨x | x, k⟩ <;> simp [Subsingleton.elim 0 x]
      right_inv := by rintro (i | j) <;> rfl }
  map_digon_iff' := by simp
  map_arc_iff' {p q} := by
    rcases p with ⟨x | x, i⟩ <;> rcases q with ⟨y | y, j⟩ <;> simp

@[simp] theorem blowupDirCompleteBipartiteOneOneIso_inl (t : ℕ) (u : Fin 1) (i : Fin t) :
    blowupDirCompleteBipartiteOneOneIso t (.inl u, i) = .inl i := rfl

@[simp] theorem blowupDirCompleteBipartiteOneOneIso_inr (t : ℕ) (v : Fin 1) (j : Fin t) :
    blowupDirCompleteBipartiteOneOneIso t (.inr v, j) = .inr j := rfl

/-- The single-arc complete mixed graph `singleArcClique r` ($\overrightarrow{K_r}$) on `Fin r`,
carrying a single oriented arc `0 → 1` (when `2 ≤ r`) and digons between all other pairs of
distinct vertices. -/
@[expose] def singleArcClique (r : ℕ) : MixedGraph (Fin r) where
  digon :=
    { Adj := fun u v ↦ u ≠ v ∧ ¬(u.val = 0 ∧ v.val = 1) ∧ ¬(v.val = 0 ∧ u.val = 1)
      symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  arc u v := u.val = 0 ∧ v.val = 1
  arc_asymm := fun _ _ ⟨h0, _⟩ ⟨_, h1⟩ ↦ Nat.zero_ne_one (h0.symm.trans h1)
  disjoint_digon_arc := fun _ _ hd ha ↦ hd.2.1 ha

lemma singleArcClique_def (r : ℕ) :
    singleArcClique r =
      { digon :=
          { Adj := fun u v ↦ u ≠ v ∧ ¬(u.val = 0 ∧ v.val = 1) ∧ ¬(v.val = 0 ∧ u.val = 1)
            symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
            loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
        arc := fun u v ↦ u.val = 0 ∧ v.val = 1
        arc_asymm := fun _ _ ⟨h0, _⟩ ⟨_, h1⟩ ↦ Nat.zero_ne_one (h0.symm.trans h1)
        disjoint_digon_arc := fun _ _ hd ha ↦ hd.2.1 ha } := rfl

@[simp, grind =] theorem singleArcClique_arc (r : ℕ) (u v : Fin r) :
    (singleArcClique r).arc u v ↔ u.val = 0 ∧ v.val = 1 := .rfl

@[simp, grind =] theorem singleArcClique_digon_adj (r : ℕ) (u v : Fin r) :
    (singleArcClique r).digon.Adj u v ↔
      u ≠ v ∧ ¬(u.val = 0 ∧ v.val = 1) ∧ ¬(v.val = 0 ∧ u.val = 1) := .rfl

/-- Decidability of digon adjacency on `singleArcClique r`. -/
instance instDecidableRelSingleArcCliqueDigonAdj (r : ℕ) :
    DecidableRel (singleArcClique r).digon.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ¬(u.val = 0 ∧ v.val = 1) ∧ ¬(v.val = 0 ∧ u.val = 1))
    (singleArcClique_digon_adj r u v).symm

/-- Decidability of the arc relation on `singleArcClique r`. -/
instance instDecidableRelSingleArcCliqueArc (r : ℕ) :
    DecidableRel (singleArcClique r).arc :=
  fun u v ↦ decidable_of_iff (u.val = 0 ∧ v.val = 1) (singleArcClique_arc r u v).symm

/-- The underlying simple graph of `singleArcClique r` is the complete graph `⊤` on `Fin r`. -/
@[simp] theorem underlyingGraph_singleArcClique (r : ℕ) :
    (singleArcClique r).underlyingGraph = ⊤ := by
  ext u v
  rw [underlyingGraph_adj, SimpleGraph.top_adj, singleArcClique_digon_adj, singleArcClique_arc,
    singleArcClique_arc]
  refine ⟨?_, fun hne ↦ ?_⟩
  · rintro (⟨hne, -⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact hne
    · intro heq; subst heq; omega
    · intro heq; subst heq; omega
  · by_cases h01 : u.val = 0 ∧ v.val = 1
    · exact .inr (.inl h01)
    · by_cases h10 : v.val = 0 ∧ u.val = 1
      · exact .inr (.inr h10)
      · exact .inl ⟨hne, h01, h10⟩

@[simp, grind =] theorem singleArcClique_adj (r : ℕ) (u v : Fin r) :
    (singleArcClique r).Adj u v ↔ u ≠ v := by
  rw [adj_iff_underlyingGraph_adj, underlyingGraph_singleArcClique, SimpleGraph.top_adj]

/-- The chromatic number of `singleArcClique r` is `r`. -/
@[simp] theorem chromaticNumber_singleArcClique (r : ℕ) :
    (singleArcClique r).chromaticNumber = r := by
  rw [chromaticNumber_def, underlyingGraph_singleArcClique, SimpleGraph.chromaticNumber_top,
    Fintype.card_fin]

/-- The total edge count of `singleArcClique r` is `r.choose 2`. -/
@[simp] theorem edgeCount_singleArcClique (r : ℕ) :
    (singleArcClique r).edgeCount = r.choose 2 := by
  rw [edgeCount_def]
  have htop : #(singleArcClique r).underlyingGraph.edgeFinset =
      #(⊤ : SimpleGraph (Fin r)).edgeFinset := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, underlyingGraph_singleArcClique,
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [htop, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- For `2 ≤ r`, `singleArcClique r` has exactly `1` oriented arc. -/
theorem arcCount_singleArcClique {r : ℕ} (hr : 2 ≤ r) :
    (singleArcClique r).arcCount = 1 := by
  rw [arcCount_def, arcFinset_def]
  have hsingleton : (Finset.univ.filter fun p : Fin r × Fin r ↦ (singleArcClique r).arc p.1 p.2) =
      {((⟨0, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin r))} := by
    ext ⟨u, v⟩; simp [Prod.ext_iff, Fin.ext_iff]
  rw [hsingleton, card_singleton]

/-- For `2 ≤ r`, `singleArcClique r` has `r.choose 2 - 1` digons. -/
theorem digonCount_singleArcClique {r : ℕ} (hr : 2 ≤ r) :
    (singleArcClique r).digonCount = r.choose 2 - 1 := by
  have htot := edgeCount_singleArcClique r
  rw [← (singleArcClique r).digonCount_add_arcCount_eq_edgeCount,
    arcCount_singleArcClique hr] at htot
  omega

end CanonicalFamilies

section BipartiteColorability
variable {U : Type*}

private lemma fin_two_eq_cases_of_ne {a b : Fin 2} (h : a ≠ b) :
    a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by fin_cases a <;> fin_cases b <;> simp_all

/-- If `c` is a proper coloring of `F.underlyingGraph` assigning the same color `col` to all head
vertices of `F`, then every tail vertex of `F` receives a color distinct from `col`. -/
theorem coloring_ne_of_forall_isHead_eq {α : Type*} {F : MixedGraph U}
    (c : F.underlyingGraph.Coloring α) {col : α} (hc : ∀ v, F.IsHead v → c v = col)
    {u : U} (hu : F.IsTail u) : c u ≠ col := by
  obtain ⟨v, huv⟩ := F.isTail_iff.mp hu
  exact hc v (.of_arc huv) ▸ c.valid ((F.underlyingGraph_adj u v).mpr (.inr (.inl huv)))

/-- If `c : F.underlyingGraph.Coloring (Fin 2)` assigns color `1` to every head vertex of `F`,
then every tail vertex of `F` receives color `0`. -/
theorem coloring_eq_zero_of_forall_isHead_eq_one {F : MixedGraph U}
    (c : F.underlyingGraph.Coloring (Fin 2)) (hc : ∀ v, F.IsHead v → c v = 1)
    {u : U} (hu : F.IsTail u) : c u = 0 := by
  have hne : (c u).val ≠ 1 := fun h1 ↦ coloring_ne_of_forall_isHead_eq c hc hu (Fin.ext h1)
  have hlt := (c u).isLt; exact Fin.ext (by omega)

/-- Equivalence between weak homomorphisms `F → dirCompleteBipartite 1 1` and proper `2`-colorings
of `F.underlyingGraph` assigning color `1` to all head vertices of `F`. -/
theorem exists_isWeakHom_dirCompleteBipartite_one_iff {F : MixedGraph U} :
    (∃ f : U → Fin 1 ⊕ Fin 1, F.IsWeakHom (dirCompleteBipartite 1 1) f) ↔
      ∃ c : F.underlyingGraph.Coloring (Fin 2), ∀ v, F.IsHead v → c v = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    let toCol : Fin 1 ⊕ Fin 1 → Fin 2 := fun s ↦ s.elim (fun _ ↦ 0) (fun _ ↦ 1)
    refine ⟨SimpleGraph.Coloring.mk (toCol ∘ f) fun {u w} huw ↦ ?_, fun v hv ↦ ?_⟩
    · have hadj := hf.map_adj ((F.adj_iff_underlyingGraph_adj u w).mpr huw)
      dsimp only [Function.comp_apply, toCol]
      rcases hfu : f u with a | a <;> rcases hfw : f w with b | b <;> simp [hfu, hfw] at hadj ⊢
    · obtain ⟨_, huv⟩ := F.isHead_iff.mp hv
      obtain ⟨_, _, _, hfv⟩ := hf.map_arc huv
      change toCol (f v) = 1; rw [hfv]; rfl
  · rintro ⟨c, hc⟩
    let fromCol : Fin 2 → Fin 1 ⊕ Fin 1 := fun k ↦ if k = 0 then .inl 0 else .inr 0
    refine ⟨fromCol ∘ c, fun u w huw ↦ ?_, fun u v huv ↦ ?_⟩
    · rcases fin_two_eq_cases_of_ne (c.valid ((F.underlyingGraph_adj u w).mpr (.inl huw))) with
        ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> simp [fromCol, hu, hw]
    · have hcv : c v = 1 := hc v (.of_arc huv)
      have hcu : c u = 0 := coloring_eq_zero_of_forall_isHead_eq_one c hc (.of_arc huv)
      dsimp only [Function.comp_apply, fromCol]; rw [hcu, hcv]; exact ⟨0, 0, rfl, rfl⟩

/-- Swapping colors `0 ↔ 1` shows that a proper `2`-coloring making all heads monochromatic of some
color `col : Fin 2` exists if and only if one exists with all heads colored `1`. -/
theorem exists_coloring_forall_isHead_eq_iff {F : MixedGraph U} :
    (∃ (c : F.underlyingGraph.Coloring (Fin 2)) (col : Fin 2), ∀ v, F.IsHead v → c v = col) ↔
      ∃ c : F.underlyingGraph.Coloring (Fin 2), ∀ v, F.IsHead v → c v = 1 := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨c, 1, hc⟩⟩
  rintro ⟨c, col, hc⟩
  fin_cases col
  · let flip : Fin 2 → Fin 2 := fun k ↦ if k = 0 then 1 else 0
    refine ⟨SimpleGraph.Coloring.mk (flip ∘ c) fun {u w} huw ↦ ?_, fun v hv ↦ ?_⟩
    · rcases fin_two_eq_cases_of_ne (c.valid huw) with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;>
        simp [flip, hu, hw]
    · change flip (c v) = 1; rw [hc v hv]; rfl
  · exact ⟨c, hc⟩

/-- **Bipartite colorability criterion (normalized color `1` form)**: a finite mixed graph `F`
embeds into `dirCompleteBipartite t t` for some `t ≥ 1` if and only if `F.underlyingGraph` admits a
proper `2`-coloring in which every head vertex of `F` receives color `1`. -/
theorem exists_isContained_dirCompleteBipartite_iff_coloring_eq_one [Finite U]
    {F : MixedGraph U} :
    (∃ t ≥ 1, F ⊑ₘ dirCompleteBipartite t t) ↔
      ∃ c : F.underlyingGraph.Coloring (Fin 2), ∀ v, F.IsHead v → c v = 1 := by
  have hcongr : (∃ t ≥ 1, F ⊑ₘ dirCompleteBipartite t t) ↔
      ∃ t ≥ 1, F ⊑ₘ (dirCompleteBipartite 1 1).blowup t :=
    exists_congr fun t ↦ and_congr_right fun _ ↦
      (isContained_congr_right (blowupDirCompleteBipartiteOneOneIso t)).symm
  rw [hcongr, exists_isContained_blowup_iff_exists_isWeakHom,
    exists_isWeakHom_dirCompleteBipartite_one_iff]

/-- **Bipartite colorability criterion (monochromatic-head form)**: a finite mixed graph `F` embeds
into `dirCompleteBipartite t t` for some `t ≥ 1` if and only if `F.underlyingGraph` admits a proper
`2`-coloring in which all head vertices of `F` receive the same color. -/
theorem exists_isContained_dirCompleteBipartite_iff_coloring [Finite U] {F : MixedGraph U} :
    (∃ t ≥ 1, F ⊑ₘ dirCompleteBipartite t t) ↔
      ∃ (c : F.underlyingGraph.Coloring (Fin 2)) (col : Fin 2), ∀ v, F.IsHead v → c v = col := by
  rw [exists_isContained_dirCompleteBipartite_iff_coloring_eq_one,
    exists_coloring_forall_isHead_eq_iff]

end BipartiteColorability

section Witnesses

/-- Orientation-forgetting containment: for every `r : ℕ`, the unoriented complete graph
`ofSimpleGraph (⊤ : SimpleGraph (Fin r))` is contained in `singleArcClique r`. -/
theorem ofSimpleGraph_top_isContained_singleArcClique (r : ℕ) :
    ofSimpleGraph (⊤ : SimpleGraph (Fin r)) ⊑ₘ singleArcClique r := by
  simpa using ofSimpleGraph_underlyingGraph_isContained (singleArcClique r)

/-- Orientation-forgetting asymmetry: for `2 ≤ r`, `singleArcClique r` is NOT contained in
`ofSimpleGraph (⊤ : SimpleGraph (Fin r))`. -/
theorem not_singleArcClique_isContained_ofSimpleGraph_top {r : ℕ} (hr : 2 ≤ r) :
    ¬ (singleArcClique r ⊑ₘ ofSimpleGraph (⊤ : SimpleGraph (Fin r))) := by
  rintro ⟨f⟩; exact f.map_arc (u := ⟨0, by omega⟩) (u' := ⟨1, by omega⟩) ⟨rfl, rfl⟩

/-- Orientation-forgetting positive witness on `Fin 3`: the unoriented triangle
`ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` is contained in `singleArcClique 3`. -/
theorem ofSimpleGraph_top_isContained_singleArcClique_three :
    ofSimpleGraph (⊤ : SimpleGraph (Fin 3)) ⊑ₘ singleArcClique 3 :=
  ofSimpleGraph_top_isContained_singleArcClique 3

/-- Orientation-forgetting asymmetry witness on `Fin 3`: `singleArcClique 3` is NOT contained in
`ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`. -/
theorem not_singleArcClique_three_isContained_ofSimpleGraph_top :
    ¬ (singleArcClique 3 ⊑ₘ ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) :=
  not_singleArcClique_isContained_ofSimpleGraph_top (Nat.le_succ 2)

/-- Explicit genuinely mixed `3`-vertex graph on `Fin 3` with oriented arc `0 → 2` and digon
`{1, 2}`. -/
@[expose] def mixedStarFinThree : MixedGraph (Fin 3) where
  digon := SimpleGraph.edge 1 2
  arc u v := u = 0 ∧ v = 2
  arc_asymm := by rintro _ _ ⟨rfl, rfl⟩ ⟨h20, _⟩; simp at h20
  disjoint_digon_arc := by rintro u v huv ⟨rfl, rfl⟩; simp [SimpleGraph.edge_adj] at huv

/-- `mixedStarFinThree` embeds into `dirCompleteBipartite t t` for some `t ≥ 1`. -/
theorem exists_isContained_dirCompleteBipartite_mixedStarFinThree :
    ∃ t ≥ 1, mixedStarFinThree ⊑ₘ dirCompleteBipartite t t := by
  rw [exists_isContained_dirCompleteBipartite_iff_coloring_eq_one]
  let colFun : Fin 3 → Fin 2 := ![0, 0, 1]
  refine ⟨SimpleGraph.Coloring.mk colFun fun {u w} huw ↦ ?_, fun v hv ↦ ?_⟩
  · fin_cases u <;> fin_cases w <;>
      simp [mixedStarFinThree, underlyingGraph_adj, SimpleGraph.edge_adj, colFun] at huw ⊢
  · obtain ⟨_, rfl, rfl⟩ := hv; rfl

/-- The directed `2`-path `0 → 1 → 2` on `Fin 3`, whose middle vertex `1` is simultaneously a head
and a tail vertex. -/
@[expose] def dirPathTwoFinThree : MixedGraph (Fin 3) where
  digon := ⊥
  arc u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  arc_asymm := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2
  disjoint_digon_arc _ _ h := h.elim

/-- Vertex `1` is a head vertex of `dirPathTwoFinThree`. -/
theorem isHead_one_dirPathTwoFinThree : dirPathTwoFinThree.IsHead 1 := ⟨0, .inl ⟨rfl, rfl⟩⟩

/-- Vertex `1` is also a tail vertex of `dirPathTwoFinThree`. -/
theorem isTail_one_dirPathTwoFinThree : dirPathTwoFinThree.IsTail 1 := ⟨2, .inr ⟨rfl, rfl⟩⟩

/-- `dirPathTwoFinThree` is bipartite with chromatic number `2`. -/
theorem chromaticNumber_dirPathTwoFinThree : dirPathTwoFinThree.chromaticNumber = 2 := by
  apply le_antisymm
  · rw [chromaticNumber_def]
    let c : dirPathTwoFinThree.underlyingGraph.Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk ![0, 1, 0] fun {u w} huw ↦ by
        fin_cases u <;> fin_cases w <;> simp [dirPathTwoFinThree, underlyingGraph_adj] at huw ⊢
    exact c.colorable.chromaticNumber_le
  · rw [chromaticNumber_def]
    have hadj : dirPathTwoFinThree.underlyingGraph.Adj 0 1 :=
      (dirPathTwoFinThree.underlyingGraph_adj 0 1).mpr (.inr (.inl (.inl ⟨rfl, rfl⟩)))
    exact SimpleGraph.two_le_chromaticNumber_of_adj hadj

/-- **Non-tautology and sharpness witness**: although `dirPathTwoFinThree` has chromatic number
`2`, it is NOT contained in `dirCompleteBipartite t t` for any `t : ℕ`, because vertex `1` is both
a head and a tail vertex. -/
theorem not_isContained_dirCompleteBipartite_dirPathTwoFinThree (t : ℕ) :
    ¬ (dirPathTwoFinThree ⊑ₘ dirCompleteBipartite t t) := by
  rintro ⟨f⟩
  obtain ⟨_, _, _, hf1⟩ := f.map_arc (u := 0) (u' := 1) (.inl ⟨rfl, rfl⟩)
  obtain ⟨_, _, hf1', _⟩ := f.map_arc (u := 1) (u' := 2) (.inr ⟨rfl, rfl⟩)
  cases hf1.symm.trans hf1'

end Witnesses

end MixedGraph
