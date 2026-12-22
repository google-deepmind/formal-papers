module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Line Graphs, Edge Stars, and Whitney's Strong Isomorphism Theorem

Structural and isomorphism theory for `SimpleGraph.lineGraph`, building on
`PaperLib.SimpleGraph.starEdges` from `PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz`:

1. **Incident edge stars and line-graph degrees**: the canonical equivalence
   `SimpleGraph.neighborSetEquivStarEdges` between the neighbor set and the incident edge star
   `PaperLib.SimpleGraph.starEdges G v`, pairwise star intersections, and exact neighbor-set
   cardinality and degree formulas in `G.lineGraph`.
2. **Line-graph clique dichotomy**: every clique in `G.lineGraph` on a nonempty vertex type is
   either contained in an edge star `PaperLib.SimpleGraph.starEdges G v` or equal to the
   three-edge set of a triangle; in particular, every clique of cardinality at least `4` lies in a
   unique edge star.
3. **Whitney's strong isomorphism theorem**: `Iso.lineGraph` is injective on connected graphs of
   order at least `3`, and for finite connected graphs `G, H` with `5 ≤ Nat.card V`, every
   line-graph isomorphism `ψ : G.lineGraph ≃g H.lineGraph` is induced by a unique graph isomorphism
   `σ : G ≃g H`, yielding the reconstruction inverse `SimpleGraph.Iso.ofLineGraphIso` and the
   automorphism-group isomorphism `SimpleGraph.lineGraphAutMulEquiv`.
4. **Benchmark and sharpness witnesses**: positive witness on `pathGraph 5`, failure of
   line-graph injectivity on `⊤ : SimpleGraph (Fin 2)`, and the classic non-isomorphic graphs
   `⊤ : SimpleGraph (Fin 3)` and `completeBipartiteGraph (Fin 1) (Fin 3)` with isomorphic line
   graphs.

## Main declarations

- **Edge stars & degrees**: `SimpleGraph.starEdges_inter_starEdges_subsingleton`,
  `SimpleGraph.starEdges_inter_starEdges_of_adj`, `SimpleGraph.neighborSetEquivStarEdges`,
  `SimpleGraph.neighborSetEquivStarEdges_apply`,
  `SimpleGraph.neighborSetEquivStarEdges_symm_apply`, `SimpleGraph.neighborSet_lineGraph`,
  `SimpleGraph.ncard_neighborSet_lineGraph`, `SimpleGraph.degree_lineGraph_mk`.
- **Clique dichotomy**: `SimpleGraph.exists_subset_starEdges_or_eq_triangle_of_isClique`,
  `SimpleGraph.exists_subset_starEdges_or_eq_triangle_of_isClique_of_nonempty`,
  `SimpleGraph.eq_of_subset_starEdges_of_nontrivial`,
  `SimpleGraph.existsUnique_subset_starEdges_of_isClique`.
- **Whitney's strong isomorphism theorem**: `SimpleGraph.Iso.lineGraph_apply`,
  `SimpleGraph.Iso.lineGraph_one`, `SimpleGraph.Iso.lineGraph_trans`,
  `SimpleGraph.Iso.lineGraph_mul`, `SimpleGraph.Iso.lineGraph_inv`,
  `SimpleGraph.lineGraph_injective_of_connected`, `SimpleGraph.existsUnique_iso_of_lineGraph_iso`,
  `SimpleGraph.Iso.ofLineGraphIso`, `SimpleGraph.Iso.lineGraph_ofLineGraphIso`,
  `SimpleGraph.Iso.ofLineGraphIso_lineGraph`, `SimpleGraph.Iso.eq_ofLineGraphIso_iff`,
  `SimpleGraph.lineGraphAutMulEquiv`, `SimpleGraph.lineGraphAutMulEquiv_apply`,
  `SimpleGraph.lineGraphAutMulEquiv_symm_apply`.
- **Witnesses**: `SimpleGraph.existsUnique_iso_of_lineGraph_iso_pathGraph_five`,
  `SimpleGraph.degree_lineGraph_pathGraph_five`,
  `SimpleGraph.not_injective_lineGraph_top_fin_two`,
  `SimpleGraph.nonempty_iso_lineGraph_top_fin_three_completeBipartiteGraph`,
  `SimpleGraph.isEmpty_iso_top_fin_three_completeBipartiteGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Incident Edge Stars & Line-Graph Degrees -/

section StarEdges

variable {V : Type*}

/-- Distinct vertices `u ≠ v` share at most one incident edge in `G`. -/
theorem starEdges_inter_starEdges_subsingleton (G : SimpleGraph V) {u v : V} (hne : u ≠ v) :
    (PaperLib.SimpleGraph.starEdges G u ∩ PaperLib.SimpleGraph.starEdges G v).Subsingleton :=
  fun _ he₁ _ he₂ ↦ Subtype.ext (Sym2.eq_of_ne_mem hne he₁.1 he₁.2 he₂.1 he₂.2)

/-- If `u` and `v` are adjacent in `G`, the intersection of their edge stars is the singleton
`{⟨s(u, v), h⟩}`. -/
theorem starEdges_inter_starEdges_of_adj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    PaperLib.SimpleGraph.starEdges G u ∩ PaperLib.SimpleGraph.starEdges G v = {⟨s(u, v), h⟩} :=
  (G.starEdges_inter_starEdges_subsingleton h.ne).eq_singleton_of_mem
    ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩

/-- Canonical equivalence between the neighbor set `G.neighborSet v` and the incident edge star
`PaperLib.SimpleGraph.starEdges G v`. -/
@[expose] noncomputable def neighborSetEquivStarEdges (G : SimpleGraph V) (v : V) :
    G.neighborSet v ≃ PaperLib.SimpleGraph.starEdges G v where
  toFun w := ⟨⟨s(v, w.val), w.property⟩, Sym2.mem_mk_left v w.val⟩
  invFun e :=
    ⟨Sym2.Mem.other e.property, by
      have he : s(v, Sym2.Mem.other e.property) ∈ G.edgeSet := by
          rw [Sym2.other_spec e.property]; exact e.val.property
      exact he⟩
  left_inv w := Subtype.ext (Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left v w.val)))
  right_inv e := Subtype.ext (Subtype.ext (Sym2.other_spec e.property))

/-- Evaluation of `SimpleGraph.neighborSetEquivStarEdges` on a neighbor. -/
@[simp]
theorem neighborSetEquivStarEdges_apply (G : SimpleGraph V) (v : V) (w : G.neighborSet v) :
    (G.neighborSetEquivStarEdges v w : G.edgeSet) = ⟨s(v, w.val), w.property⟩ := rfl

/-- Evaluation of the inverse of `SimpleGraph.neighborSetEquivStarEdges` on an incident edge. -/
@[simp]
theorem neighborSetEquivStarEdges_symm_apply (G : SimpleGraph V) (v : V)
    (e : PaperLib.SimpleGraph.starEdges G v) :
    ((G.neighborSetEquivStarEdges v).symm e : V) = Sym2.Mem.other e.property := rfl

/-- The neighbors of an edge `s(u, v)` in `G.lineGraph` are precisely the other edges in
`PaperLib.SimpleGraph.starEdges G u ∪ PaperLib.SimpleGraph.starEdges G v`. -/
theorem neighborSet_lineGraph (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    G.lineGraph.neighborSet ⟨s(u, v), h⟩ =
      (PaperLib.SimpleGraph.starEdges G u ∪ PaperLib.SimpleGraph.starEdges G v) \
        {⟨s(u, v), h⟩} := by
  ext e
  simp only [mem_neighborSet, lineGraph_adj_iff_exists, Set.mem_sdiff, Set.mem_union,
    PaperLib.SimpleGraph.mem_starEdges_iff, Set.mem_singleton_iff, Sym2.mem_iff, exists_eq_or_imp,
    exists_eq_left]
  tauto

/-- On a finite vertex type, the neighbor set of an edge `s(u, v)` in `G.lineGraph` has
cardinality `(G.neighborSet u).ncard + (G.neighborSet v).ncard - 2`. -/
theorem ncard_neighborSet_lineGraph [Finite V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (G.lineGraph.neighborSet ⟨s(u, v), h⟩).ncard =
      (G.neighborSet u).ncard + (G.neighborSet v).ncard - 2 := by
  rw [neighborSet_lineGraph G h]
  have hmem : (⟨s(u, v), h⟩ : G.edgeSet) ∈
      PaperLib.SimpleGraph.starEdges G u ∪ PaperLib.SimpleGraph.starEdges G v :=
    Or.inl (Sym2.mem_mk_left u v)
  have hsum := Set.ncard_union_add_ncard_inter
    (PaperLib.SimpleGraph.starEdges G u) (PaperLib.SimpleGraph.starEdges G v)
  rw [G.starEdges_inter_starEdges_of_adj h, Set.ncard_singleton,
    PaperLib.SimpleGraph.ncard_starEdges G u, PaperLib.SimpleGraph.ncard_starEdges G v] at hsum
  rw [Set.ncard_sdiff_singleton_of_mem hmem]
  omega

/-- On a finite vertex type with decidable adjacency on `G` and `G.lineGraph`, the degree of an
edge `s(u, v)` in `G.lineGraph` equals `G.degree u + G.degree v - 2`. -/
theorem degree_lineGraph_mk [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {u v : V} (h : G.Adj u v) :
    G.lineGraph.degree ⟨s(u, v), h⟩ = G.degree u + G.degree v - 2 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, ← ncard_neighborSet,
    ncard_neighborSet_lineGraph G h]

end StarEdges

/-! ### 2. Line-Graph Clique Dichotomy -/

section LineGraphCliques

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_subset_starEdges_or_eq_triangle_aux {S : Set G.edgeSet}
    (hS : G.lineGraph.IsClique S) (e₁ : G.edgeSet) (he₁ : e₁ ∈ S) :
    (∃ v : V, S ⊆ PaperLib.SimpleGraph.starEdges G v) ∨
      ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ S = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} := by
  rcases e₁ with ⟨e₁, he₁_edge⟩
  induction e₁ using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := he₁_edge
    have hane : a ≠ b := hab.ne
    by_cases ha : S ⊆ PaperLib.SimpleGraph.starEdges G a; · exact Or.inl ⟨a, ha⟩
    by_cases hb : S ⊆ PaperLib.SimpleGraph.starEdges G b; · exact Or.inl ⟨b, hb⟩
    rw [Set.not_subset] at ha hb
    obtain ⟨e₂, he₂S, he₂a⟩ := ha
    obtain ⟨e₃, he₃S, he₃b⟩ := hb
    have he₂_ne : e₂ ≠ ⟨s(a, b), hab⟩ := fun h ↦ he₂a (h ▸ Sym2.mem_mk_left a b)
    obtain ⟨-, x, hx₁, hx₂⟩ := lineGraph_adj_iff_exists.mp (hS he₁ he₂S he₂_ne.symm)
    have hb₂ : b ∈ (e₂ : Sym2 V) :=
      ((Sym2.mem_iff.mp hx₁).resolve_left fun h ↦ he₂a (h ▸ hx₂)) ▸ hx₂
    let c : V := Sym2.Mem.other hb₂
    have he₂_eq : (e₂ : Sym2 V) = s(b, c) := (Sym2.other_spec hb₂).symm
    have hbc : G.Adj b c := by have : s(b, c) ∈ G.edgeSet := he₂_eq ▸ e₂.property; exact this
    have hbc_ne : b ≠ c := hbc.ne
    have hac_ne : a ≠ c := fun h ↦
      he₂a (by rw [PaperLib.SimpleGraph.mem_starEdges_iff, he₂_eq, h]; simp)
    have he₃_ne₁ : e₃ ≠ ⟨s(a, b), hab⟩ := fun h ↦ he₃b (h ▸ Sym2.mem_mk_right a b)
    obtain ⟨-, y, hy₁, hy₃⟩ := lineGraph_adj_iff_exists.mp (hS he₁ he₃S he₃_ne₁.symm)
    have ha₃ : a ∈ (e₃ : Sym2 V) :=
      ((Sym2.mem_iff.mp hy₁).resolve_right fun h ↦ he₃b (h ▸ hy₃)) ▸ hy₃
    obtain ⟨-, z, hz₂, hz₃⟩ := lineGraph_adj_iff_exists.mp
      (hS he₂S he₃S fun h ↦ he₃b (h.symm ▸ hb₂))
    have hzc : z = c := by
      rw [he₂_eq, Sym2.mem_iff] at hz₂; exact hz₂.resolve_left (fun h ↦ he₃b (h ▸ hz₃))
    have he₃_eq : (e₃ : Sym2 V) = s(a, c) :=
      (Sym2.mem_and_mem_iff hac_ne).mp ⟨ha₃, hzc ▸ hz₃⟩
    have hac : G.Adj a c := by have : s(a, c) ∈ G.edgeSet := he₃_eq ▸ e₃.property; exact this
    refine Or.inr ⟨a, b, c, hab, hbc, hac, hane, hbc_ne, hac_ne, Set.Subset.antisymm ?_ ?_⟩
    · intro e heS
      by_cases h1 : e = ⟨s(a, b), hab⟩; · exact Or.inl h1
      by_cases h2 : e = ⟨s(b, c), hbc⟩; · exact Or.inr (Or.inl h2)
      by_cases h3 : e = ⟨s(a, c), hac⟩; · exact Or.inr (Or.inr h3)
      exfalso
      obtain ⟨-, w, hw₁, hw⟩ := lineGraph_adj_iff_exists.mp (hS he₁ heS (Ne.symm h1))
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
      · have hnb : b ∉ (e : Sym2 V) :=
          fun hbe ↦ h1 (Subtype.ext ((Sym2.mem_and_mem_iff hane).mp ⟨hw, hbe⟩))
        obtain ⟨-, u, hu₂, hu⟩ := lineGraph_adj_iff_exists.mp
          (hS he₂S heS (Ne.symm ((Subtype.ext he₂_eq : e₂ = ⟨s(b, c), hbc⟩) ▸ h2)))
        have huc : u = c := by
          rw [he₂_eq, Sym2.mem_iff] at hu₂; exact hu₂.resolve_left (fun h ↦ hnb (h ▸ hu))
        exact h3 (Subtype.ext ((Sym2.mem_and_mem_iff hac_ne).mp ⟨hw, huc ▸ hu⟩))
      · have hna : a ∉ (e : Sym2 V) :=
          fun hae ↦ h1 (Subtype.ext ((Sym2.mem_and_mem_iff hane).mp ⟨hae, hw⟩))
        obtain ⟨-, u, hu₃, hu⟩ := lineGraph_adj_iff_exists.mp
          (hS he₃S heS (Ne.symm ((Subtype.ext he₃_eq : e₃ = ⟨s(a, c), hac⟩) ▸ h3)))
        have huc : u = c := by
          rw [he₃_eq, Sym2.mem_iff] at hu₃; exact hu₃.resolve_left (fun h ↦ hna (h ▸ hu))
        exact h2 (Subtype.ext ((Sym2.mem_and_mem_iff hbc_ne).mp ⟨hw, huc ▸ hu⟩))
    · rintro e (rfl | rfl | rfl)
      · exact he₁
      · exact (Subtype.ext he₂_eq : e₂ = ⟨s(b, c), hbc⟩) ▸ he₂S
      · exact (Subtype.ext he₃_eq : e₃ = ⟨s(a, c), hac⟩) ▸ he₃S

/-- **Line-graph clique dichotomy** (nonempty clique form): every nonempty clique in
`G.lineGraph` is either contained in an edge star `PaperLib.SimpleGraph.starEdges G v` or equals
the edge set of a triangle in `G`. -/
theorem exists_subset_starEdges_or_eq_triangle_of_isClique_of_nonempty {S : Set G.edgeSet}
    (hS : G.lineGraph.IsClique S) (hSne : S.Nonempty) :
    (∃ v : V, S ⊆ PaperLib.SimpleGraph.starEdges G v) ∨
      ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ S = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} :=
  exists_subset_starEdges_or_eq_triangle_aux hS hSne.choose hSne.choose_spec

/-- **Line-graph clique dichotomy**: on a nonempty vertex type, every clique in `G.lineGraph` is
either contained in an edge star `PaperLib.SimpleGraph.starEdges G v` or equals the three-edge set
of a triangle in `G`. -/
theorem exists_subset_starEdges_or_eq_triangle_of_isClique [Nonempty V] {S : Set G.edgeSet}
    (hS : G.lineGraph.IsClique S) :
    (∃ v : V, S ⊆ PaperLib.SimpleGraph.starEdges G v) ∨
      ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ S = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} := by
  by_cases hSne : S.Nonempty
  · exact exists_subset_starEdges_or_eq_triangle_of_isClique_of_nonempty hS hSne
  · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne
    exact Or.inl ⟨Classical.arbitrary V, Set.empty_subset _⟩

/-- A nontrivial edge set cannot be contained in two distinct edge stars
`PaperLib.SimpleGraph.starEdges G u` and `PaperLib.SimpleGraph.starEdges G v`. -/
theorem eq_of_subset_starEdges_of_nontrivial {S : Set G.edgeSet} (hS : S.Nontrivial) {u v : V}
    (hu : S ⊆ PaperLib.SimpleGraph.starEdges G u) (hv : S ⊆ PaperLib.SimpleGraph.starEdges G v) :
    u = v := by
  by_contra hne
  exact (G.starEdges_inter_starEdges_subsingleton hne).not_nontrivial
    (hS.mono (Set.subset_inter hu hv))

/-- Every clique in `G.lineGraph` of cardinality at least `4` is contained in a unique edge star
`PaperLib.SimpleGraph.starEdges G v`. -/
theorem existsUnique_subset_starEdges_of_isClique {S : Set G.edgeSet}
    (hS : G.lineGraph.IsClique S) (hcard : 4 ≤ S.ncard) :
    ∃! v : V, S ⊆ PaperLib.SimpleGraph.starEdges G v := by
  have hSfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hSnontriv : S.Nontrivial :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
  have hencard : (4 : ℕ∞) ≤ S.encard := by
    rw [← hSfin.cast_ncard_eq]
    exact_mod_cast hcard
  obtain ⟨v, hv⟩ := PaperLib.SimpleGraph.clique_lineGraph_subset_starEdges_of_four_le hS hencard
  exact ⟨v, hv, fun w hw ↦ eq_of_subset_starEdges_of_nontrivial hSnontriv hw hv⟩

end LineGraphCliques

/-! ### 3. Whitney's Strong Line-Graph Isomorphism Theorem -/

section Whitney

section IsoLineGraphLemmas

variable {V W X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

/-- Underlying `Sym2` action of `SimpleGraph.Iso.lineGraph`. -/
theorem Iso.lineGraph_apply (f : G ≃g H) (e : G.edgeSet) :
    ((f.lineGraph e : H.edgeSet) : Sym2 W) = (e : Sym2 V).map f := rfl

private theorem Iso.lineGraph_refl (G : SimpleGraph V) :
    (Iso.refl : G ≃g G).lineGraph = Iso.refl := by
  ext e
  simp [Iso.lineGraph_apply]

/-- `SimpleGraph.Iso.lineGraph` sends `1` in `G ≃g G` to `1` in `G.lineGraph ≃g G.lineGraph`. -/
theorem Iso.lineGraph_one (G : SimpleGraph V) : (1 : G ≃g G).lineGraph = 1 :=
  Iso.lineGraph_refl G

/-- `SimpleGraph.Iso.lineGraph` preserves composition (`RelIso.trans`). -/
theorem Iso.lineGraph_trans (f : G ≃g H) (g : H ≃g K) :
    Iso.lineGraph (f.trans g) = f.lineGraph.trans g.lineGraph := by
  ext e
  simp [Iso.lineGraph_apply, Sym2.map_map]

/-- `SimpleGraph.Iso.lineGraph` preserves multiplication in the automorphism group. -/
theorem Iso.lineGraph_mul (f g : G ≃g G) :
    (f * g).lineGraph = f.lineGraph * g.lineGraph := Iso.lineGraph_trans g f

private theorem Iso.lineGraph_symm (f : G ≃g H) : f.symm.lineGraph = f.lineGraph.symm := rfl

/-- `SimpleGraph.Iso.lineGraph` preserves group inverses in `G ≃g G`. -/
theorem Iso.lineGraph_inv (f : G ≃g G) : (f⁻¹).lineGraph = f.lineGraph⁻¹ := rfl

end IsoLineGraphLemmas

private lemma exists_adj_mem_notMem_of_ncard_lt {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {S : Set V} (hSne : S.Nonempty) (hcard : S.ncard < Nat.card V) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  have hSnu : S ≠ Set.univ := fun huniv ↦ by
    rw [huniv, Set.ncard_univ] at hcard; exact lt_irrefl _ hcard
  obtain ⟨a, ha⟩ := hSne
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem S).mp hSnu
  obtain ⟨p⟩ := hG a b
  obtain ⟨d, -, hda, hdb⟩ := p.exists_boundary_dart S ha hb
  exact ⟨d.fst, hda, d.snd, hdb, d.adj⟩

private lemma nonempty_neighborSet_of_connected_of_nontrivial {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) [Nontrivial V] (v : V) : (G.neighborSet v).Nonempty :=
  let ⟨_, hw⟩ := exists_ne v
  (hG v _).nonempty_neighborSet_left hw.symm

/-- Injectivity of `Iso.lineGraph` for connected graphs on at least `3` vertices. -/
theorem lineGraph_injective_of_connected {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    Function.Injective (Iso.lineGraph : (G ≃g H) → (G.lineGraph ≃g H.lineGraph)) := by
  intro σ₁ σ₂ heq
  have hedge : ∀ {x y : V}, G.Adj x y → s(σ₁ x, σ₁ y) = s(σ₂ x, σ₂ y) := fun {x y} hxy ↦ by
    simpa [Iso.lineGraph_apply] using congrArg
      (fun φ : G.lineGraph ≃g H.lineGraph ↦ ((φ ⟨s(x, y), hxy⟩ : H.edgeSet) : Sym2 W)) heq
  have htwo : ∀ v x y : V, x ≠ y → G.Adj v x → G.Adj v y → σ₁ v = σ₂ v := by
    intro v x y hxy hvx hvy
    rcases Sym2.mem_iff.mp (hedge hvx ▸ Sym2.mem_mk_left (σ₁ v) (σ₁ x)) with h | hx'
    · exact h
    rcases Sym2.mem_iff.mp (hedge hvy ▸ Sym2.mem_mk_left (σ₁ v) (σ₁ y)) with h | hy'
    · exact h
    exact absurd (σ₂.injective (hx'.symm.trans hy')) hxy
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  ext v
  obtain ⟨u, hvu⟩ := nonempty_neighborSet_of_connected_of_nontrivial hG v
  by_cases hdeg : ∃ y : V, y ≠ u ∧ G.Adj v y
  · obtain ⟨y, hyu, hvy⟩ := hdeg; exact htwo v u y hyu.symm hvu hvy
  · push Not at hdeg
    have hScard : ({v, u} : Set V).ncard < Nat.card V := by
      have hle : ({v, u} : Set V).ncard ≤ 2 := (Set.ncard_insert_le v {u}).trans (by simp)
      omega
    obtain ⟨a, ha, y, hy, hay⟩ :=
      exists_adj_mem_notMem_of_ncard_lt hG ⟨v, Set.mem_insert v {u}⟩ hScard
    have hyu : y ≠ u := fun h ↦ hy (by simp [h])
    have hyv : y ≠ v := fun h ↦ hy (by simp [h])
    have hau : a = u := ha.resolve_left fun h ↦ hdeg y hyu (h ▸ hay)
    have hu_eq : σ₁ u = σ₂ u := htwo u v y hyv.symm hvu.symm (hau ▸ hay)
    have he := hedge hvu
    rw [hu_eq, Sym2.eq_swap (a := σ₁ v), Sym2.eq_swap (a := σ₂ v)] at he
    exact Sym2.congr_right.mp he

private lemma adj_other_of_triangle_corner {W : Type*} {H : SimpleGraph W}
    {u v w : W} (huv : H.Adj u v) (hvw : H.Adj v w) (huw : H.Adj u w) {g : H.edgeSet}
    (hg1 : g ≠ ⟨s(u, w), huw⟩) (hg2 : g ≠ ⟨s(v, w), hvw⟩)
    (hadj : H.lineGraph.Adj ⟨s(u, v), huv⟩ g) :
    (⟨s(u, w), huw⟩ ≠ (⟨s(u, v), huv⟩ : H.edgeSet) ∧ H.lineGraph.Adj ⟨s(u, w), huw⟩ g) ∨
      (⟨s(v, w), hvw⟩ ≠ (⟨s(u, v), huv⟩ : H.edgeSet) ∧ H.lineGraph.Adj ⟨s(v, w), hvw⟩ g) := by
  obtain ⟨-, z, hze, hzg⟩ := lineGraph_adj_iff_exists.mp hadj
  rcases Sym2.mem_iff.mp hze with hzu | hzv
  · refine Or.inl ⟨fun h ↦ hvw.ne' (Sym2.congr_right.mp (congrArg Subtype.val h)), ?_⟩
    exact lineGraph_adj_iff_exists.mpr ⟨hg1.symm, u, Sym2.mem_mk_left u w, hzu ▸ hzg⟩
  · refine Or.inr ⟨fun h ↦ ?_, ?_⟩
    · have h' : s(v, w) = s(u, v) := congrArg Subtype.val h
      rw [Sym2.eq_swap (a := u) (b := v)] at h'; exact huw.ne' (Sym2.congr_right.mp h')
    · exact lineGraph_adj_iff_exists.mpr ⟨hg2.symm, v, Sym2.mem_mk_left v w, hzv ▸ hzg⟩

private lemma adj_other_of_triangle_of_adj {W : Type*} {H : SimpleGraph W}
    {a b c : W} {hab : H.Adj a b} {hbc : H.Adj b c} {hac : H.Adj a c} {e g : H.edgeSet}
    (he : e ∈ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet))
    (hg : g ∉ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet))
    (hadj : H.lineGraph.Adj e g) :
    ∃ e' ∈ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet),
      e' ≠ e ∧ H.lineGraph.Adj e' g := by
  have hne_g : ∀ x ∈ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet),
      g ≠ x := fun x hx hxg ↦ hg (hxg ▸ hx)
  have hba : (⟨s(b, a), hab.symm⟩ : H.edgeSet) = ⟨s(a, b), hab⟩ := Subtype.ext Sym2.eq_swap
  have hcb : (⟨s(c, b), hbc.symm⟩ : H.edgeSet) = ⟨s(b, c), hbc⟩ := Subtype.ext Sym2.eq_swap
  have hca : (⟨s(c, a), hac.symm⟩ : H.edgeSet) = ⟨s(a, c), hac⟩ := Subtype.ext Sym2.eq_swap
  rcases he with rfl | rfl | rfl
  · rcases adj_other_of_triangle_corner hab hbc hac
        (hne_g _ (by simp)) (hne_g _ (by simp)) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨s(a, c), hac⟩, by simp, h1, h2⟩
    · exact ⟨⟨s(b, c), hbc⟩, by simp, h1, h2⟩
  · rcases adj_other_of_triangle_corner hbc hac.symm hab.symm
        (hne_g _ (hba ▸ by simp)) (hne_g _ (hca ▸ by simp)) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨s(a, b), hab⟩, by simp, hba ▸ h1, hba ▸ h2⟩
    · exact ⟨⟨s(a, c), hac⟩, by simp, hca ▸ h1, hca ▸ h2⟩
  · rcases adj_other_of_triangle_corner hac hbc.symm hab
        (hne_g _ (by simp)) (hne_g _ (hcb ▸ by simp)) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨s(a, b), hab⟩, by simp, h1, h2⟩
    · exact ⟨⟨s(b, c), hbc⟩, by simp, hcb ▸ h1, hcb ▸ h2⟩

private lemma existsUnique_starCenter_of_two_le {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hv : 2 ≤ (G.neighborSet v).ncard) :
    ∃! w : W, ψ '' PaperLib.SimpleGraph.starEdges G v ⊆ PaperLib.SimpleGraph.starEdges H w := by
  have himg_card : (ψ '' PaperLib.SimpleGraph.starEdges G v).ncard = (G.neighborSet v).ncard := by
    rw [Set.ncard_image_of_injective _ ψ.injective, PaperLib.SimpleGraph.ncard_starEdges G v]
  have himg_nontriv : (ψ '' PaperLib.SimpleGraph.starEdges G v).Nontrivial :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
  have hclq : H.lineGraph.IsClique (ψ '' PaperLib.SimpleGraph.starEdges G v) := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    exact ψ.map_rel_iff.mpr
      (PaperLib.SimpleGraph.isClique_starEdges G v he₁ he₂ fun h ↦ hne (congrArg ψ h))
  have : Nonempty W := hH.nonempty
  rcases exists_subset_starEdges_or_eq_triangle_of_isClique hclq with
    ⟨w, hw⟩ | ⟨a, b, c, hab, hbc, hac, hab_ne, hbc_ne, hac_ne, htri⟩
  · exact ⟨w, hw, fun w' hw' ↦ eq_of_subset_starEdges_of_nontrivial himg_nontriv hw' hw⟩
  · exfalso
    have htri_card :
        ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet).ncard = 3 := by
      have hne₁₂ : (⟨s(a, b), hab⟩ : H.edgeSet) ≠ ⟨s(b, c), hbc⟩ := fun h ↦ by
        have h' : s(a, b) = s(b, c) := congrArg Subtype.val h
        rw [Sym2.eq_swap (a := a) (b := b)] at h'; exact hac_ne (Sym2.congr_right.mp h')
      have hne₁₃ : (⟨s(a, b), hab⟩ : H.edgeSet) ≠ ⟨s(a, c), hac⟩ := fun h ↦
        hbc_ne (Sym2.congr_right.mp (congrArg Subtype.val h))
      have hne₂₃ : (⟨s(b, c), hbc⟩ : H.edgeSet) ≠ ⟨s(a, c), hac⟩ := fun h ↦ by
        have h' : s(b, c) = s(a, c) := congrArg Subtype.val h
        rw [Sym2.eq_swap (a := b), Sym2.eq_swap (a := a)] at h'
        exact hab_ne.symm (Sym2.congr_right.mp h')
      rw [Set.ncard_insert_of_notMem (by simp [hne₁₂, hne₁₃]),
        Set.ncard_insert_of_notMem (by simp [hne₂₃]), Set.ncard_singleton]
    have hScard : (insert v (G.neighborSet v)).ncard < Nat.card V := by
      rw [Set.ncard_insert_of_notMem G.notMem_neighborSet_self, ← himg_card, htri, htri_card]
      omega
    obtain ⟨x, hxS, u, huS, hxu⟩ :=
      exists_adj_mem_notMem_of_ncard_lt hG ⟨v, Set.mem_insert v _⟩ hScard
    have hx_mem : x ∈ G.neighborSet v :=
      hxS.resolve_left fun hxv ↦ huS (Set.mem_insert_of_mem v (hxv ▸ hxu))
    have huv : u ≠ v := fun h ↦ huS (h ▸ Set.mem_insert v (G.neighborSet v))
    have hnu : ¬ G.Adj v u := fun h ↦ huS (Set.mem_insert_of_mem v h)
    let e_vx : G.edgeSet := ⟨s(v, x), hx_mem⟩
    let f : G.edgeSet := ⟨s(u, x), hxu.symm⟩
    have hf_notMem : f ∉ PaperLib.SimpleGraph.starEdges G v := by
      rw [PaperLib.SimpleGraph.mem_starEdges_iff, Sym2.mem_iff]; rintro (rfl | rfl)
      · exact huv rfl
      · exact G.ne_of_adj hx_mem rfl
    have hadj_ef : G.lineGraph.Adj e_vx f := lineGraph_adj_iff_exists.mpr
      ⟨fun h ↦ hf_notMem (h ▸ Sym2.mem_mk_left v x),
        x, Sym2.mem_mk_right v x, Sym2.mem_mk_right u x⟩
    have hψe : ψ e_vx ∈ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet) :=
      htri ▸ ⟨e_vx, Sym2.mem_mk_left v x, rfl⟩
    have hψf : ψ f ∉ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet) := by
      rw [← htri]; rintro ⟨g, hg, hgf⟩; exact hf_notMem ((ψ.injective hgf) ▸ hg)
    obtain ⟨e', he', he'_ne, he'_adj⟩ :=
      adj_other_of_triangle_of_adj hψe hψf (ψ.map_rel_iff.mpr hadj_ef)
    rw [← htri] at he'
    obtain ⟨e₀, he₀_mem, he₀_eq⟩ := he'
    have he₀_ne : e₀ ≠ e_vx := fun h ↦ he'_ne (by rw [← he₀_eq, h])
    obtain ⟨-, z, hz₀, hzf⟩ :=
      lineGraph_adj_iff_exists.mp (ψ.map_rel_iff.mp (he₀_eq.symm ▸ he'_adj))
    have he₀_sym : (e₀ : Sym2 V) = s(v, Sym2.Mem.other he₀_mem) :=
      (Sym2.other_spec he₀_mem).symm
    have hz_mem : z = v ∨ z = Sym2.Mem.other he₀_mem := by
      rw [← Sym2.mem_iff, ← he₀_sym]; exact hz₀
    rcases Sym2.mem_iff.mp hzf with hzu | hzx
    · rcases hz_mem with hzv | hz_other
      · exact huv (hzu.symm.trans hzv)
      · exact hnu (by rw [← hzu, hz_other, ← G.mem_edgeSet, ← he₀_sym]; exact e₀.property)
    · exact he₀_ne (Subtype.ext
        ((Sym2.mem_and_mem_iff (hx_mem : G.Adj v x).ne).mp ⟨he₀_mem, hzx ▸ hz₀⟩))

private lemma triangle_third_vertex {V : Type*} {a b c v₁ v₂ : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hv₁ : v₁ ∈ ({a, b, c} : Set V)) (hv₂ : v₂ ∈ ({a, b, c} : Set V)) (hv₁₂ : v₁ ≠ v₂) :
    ∃ x ∈ ({a, b, c} : Set V),
      x ≠ v₁ ∧ x ≠ v₂ ∧
        ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 V)) = {s(v₁, v₂), s(v₁, x), s(v₂, x)} := by
  have h3 : ∀ x ∈ ({a, b, c} : Set V), x ≠ v₁ → x ≠ v₂ →
      ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 V)) = {s(v₁, v₂), s(v₁, x), s(v₂, x)} := by
    intro x hx hxv₁ hxv₂
    rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl <;>
      first | exact absurd rfl hv₁₂ | exact absurd rfl hxv₁ | exact absurd rfl hxv₂ |
      (ext e; induction e using Sym2.inductionOn with
        | _ p q => simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; tauto)
  rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl
  · exact absurd rfl hv₁₂
  · exact ⟨c, by simp, hac.symm, hbc.symm, h3 c (by simp) hac.symm hbc.symm⟩
  · exact ⟨b, by simp, hab.symm, hbc, h3 b (by simp) hab.symm hbc⟩
  · exact ⟨c, by simp, hbc.symm, hac.symm, h3 c (by simp) hbc.symm hac.symm⟩
  · exact absurd rfl hv₁₂
  · exact ⟨a, by simp, hab, hac, h3 a (by simp) hab hac⟩
  · exact ⟨b, by simp, hbc, hab.symm, h3 b (by simp) hbc hab.symm⟩
  · exact ⟨a, by simp, hac, hab, h3 a (by simp) hac hab⟩
  · exact absurd rfl hv₁₂

private lemma starCenter_injective {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) {v₁ v₂ : V}
    (hv₁ : 2 ≤ (G.neighborSet v₁).ncard) (hv₂ : 2 ≤ (G.neighborSet v₂).ncard) {w : W}
    (hw₁ : ψ '' PaperLib.SimpleGraph.starEdges G v₁ ⊆ PaperLib.SimpleGraph.starEdges H w)
    (hw₂ : ψ '' PaperLib.SimpleGraph.starEdges G v₂ ⊆ PaperLib.SimpleGraph.starEdges H w) :
    v₁ = v₂ := by
  by_contra hne
  have hclq_img :
      H.lineGraph.IsClique
        (ψ '' (PaperLib.SimpleGraph.starEdges G v₁ ∪ PaperLib.SimpleGraph.starEdges G v₂)) :=
    (PaperLib.SimpleGraph.isClique_starEdges H w).subset
      (by rw [Set.image_union]; exact Set.union_subset hw₁ hw₂)
  have hclq :
      G.lineGraph.IsClique
        (PaperLib.SimpleGraph.starEdges G v₁ ∪ PaperLib.SimpleGraph.starEdges G v₂) :=
    fun _ he₁ _ he₂ hene ↦
      ψ.map_rel_iff.mp (hclq_img (Set.mem_image_of_mem ψ he₁) (Set.mem_image_of_mem ψ he₂)
        (ψ.injective.ne hene))
  have : Nonempty V := hG.nonempty
  rcases exists_subset_starEdges_or_eq_triangle_of_isClique hclq with
    ⟨z, hz⟩ | ⟨a, b, c, hab, hbc, hac, hab_ne, hbc_ne, hac_ne, htri⟩
  · have hn₁ : (PaperLib.SimpleGraph.starEdges G v₁).Nontrivial :=
      (Set.one_lt_ncard_iff_nontrivial_and_finite.mp
        (by rw [PaperLib.SimpleGraph.ncard_starEdges]; omega)).1
    have hn₂ : (PaperLib.SimpleGraph.starEdges G v₂).Nontrivial :=
      (Set.one_lt_ncard_iff_nontrivial_and_finite.mp
        (by rw [PaperLib.SimpleGraph.ncard_starEdges]; omega)).1
    exact hne ((eq_of_subset_starEdges_of_nontrivial hn₁
      (Set.subset_union_left.trans hz) Set.Subset.rfl).symm.trans
      (eq_of_subset_starEdges_of_nontrivial hn₂ (Set.subset_union_right.trans hz) Set.Subset.rfl))
  · have hmem_tri : ∀ v : V, 2 ≤ (G.neighborSet v).ncard →
        PaperLib.SimpleGraph.starEdges G v ⊆
          PaperLib.SimpleGraph.starEdges G v₁ ∪ PaperLib.SimpleGraph.starEdges G v₂ →
        v ∈ ({a, b, c} : Set V) := by
      intro v hv hsub
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := G.neighborSet v) (by omega)
      have he_tri : (⟨s(v, y), hy⟩ : G.edgeSet) ∈
          ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set G.edgeSet) :=
        htri ▸ hsub (Sym2.mem_mk_left v y)
      have hv_sym : v ∈ s(v, y) := Sym2.mem_mk_left v y
      rcases he_tri with h | h | h
      · have hval : s(v, y) = s(a, b) := congrArg Subtype.val h
        rcases Sym2.mem_iff.mp (hval ▸ hv_sym) with rfl | rfl <;> simp
      · have hval : s(v, y) = s(b, c) := congrArg Subtype.val h
        rcases Sym2.mem_iff.mp (hval ▸ hv_sym) with rfl | rfl <;> simp
      · have hval : s(v, y) = s(a, c) := congrArg Subtype.val h
        rcases Sym2.mem_iff.mp (hval ▸ hv_sym) with rfl | rfl <;> simp
    obtain ⟨x, -, hxv₁, hxv₂, hedge_eq⟩ :=
      triangle_third_vertex hab_ne hbc_ne hac_ne
        (hmem_tri v₁ hv₁ Set.subset_union_left)
        (hmem_tri v₂ hv₂ Set.subset_union_right) hne
    have hedge_adj : ∀ s ∈ ({s(v₁, v₂), s(v₁, x), s(v₂, x)} : Set (Sym2 V)), s ∈ G.edgeSet := by
      intro s hs; rw [← hedge_eq] at hs; rcases hs with rfl | rfl | rfl <;> assumption
    have hv₁₂ : G.Adj v₁ v₂ := hedge_adj s(v₁, v₂) (by simp)
    have hv₁x : G.Adj v₁ x := hedge_adj s(v₁, x) (by simp)
    have hv₂x : G.Adj v₂ x := hedge_adj s(v₂, x) (by simp)
    have hnb_sub : ∀ {v y : V}, v ∈ ({v₁, v₂} : Set V) → G.Adj v y →
        y ∈ ({v₁, v₂, x} : Set V) := by
      intro v y hv hy
      have he_sub : (⟨s(v, y), hy⟩ : G.edgeSet) ∈
          PaperLib.SimpleGraph.starEdges G v₁ ∪ PaperLib.SimpleGraph.starEdges G v₂ :=
        hv.elim (fun h ↦ Or.inl (h ▸ Sym2.mem_mk_left v y))
          (fun h ↦ Or.inr (h ▸ Sym2.mem_mk_left v y))
      rw [htri] at he_sub
      have hsym_mem : s(v, y) ∈ ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 V)) := by
        rcases he_sub with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h))
      rw [hedge_eq] at hsym_mem
      have hy_mem : y ∈ s(v₁, v₂) ∨ y ∈ s(v₁, x) ∨ y ∈ s(v₂, x) := by
        rcases hsym_mem with h | h | h
        · exact Or.inl (h ▸ Sym2.mem_mk_right v y)
        · exact Or.inr (Or.inl (h ▸ Sym2.mem_mk_right v y))
        · exact Or.inr (Or.inr (h ▸ Sym2.mem_mk_right v y))
      rcases hy_mem with h | h | h <;> rcases Sym2.mem_iff.mp h with rfl | rfl <;> simp
    have hTcard : ({v₁, v₂, x} : Set V).ncard < Nat.card V := by
      have h1 := Set.ncard_insert_le v₁ {v₂, x}
      have h2 := Set.ncard_insert_le v₂ {x}; simp only [Set.ncard_singleton] at h2; omega
    obtain ⟨z, hzT, u, huT, hzu⟩ :=
      exists_adj_mem_notMem_of_ncard_lt hG ⟨v₁, Set.mem_insert v₁ _⟩ hTcard
    have hzx : z = x := by
      rcases hzT with rfl | rfl | rfl
      · exact absurd (hnb_sub (Or.inl rfl) hzu) huT
      · exact absurd (hnb_sub (Or.inr rfl) hzu) huT
      · rfl
    have hux : G.Adj u x := (hzx ▸ hzu).symm
    have hx_deg : 2 ≤ (G.neighborSet x).ncard := by
      have hsub : ({v₁, v₂} : Set V) ⊆ G.neighborSet x := fun y hy ↦
        hy.elim (fun h ↦ h ▸ hv₁x.symm) (fun h ↦ h ▸ hv₂x.symm)
      simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub
    obtain ⟨w', hw', -⟩ := existsUnique_starCenter_of_two_le hG hH hV ψ hx_deg
    have hpair : ({ψ ⟨s(v₁, x), hv₁x⟩, ψ ⟨s(v₂, x), hv₂x⟩} : Set H.edgeSet).Nontrivial := by
      refine ⟨ψ ⟨s(v₁, x), hv₁x⟩, by simp, ψ ⟨s(v₂, x), hv₂x⟩, by simp, fun h ↦ hne ?_⟩
      have h' : s(v₁, x) = s(v₂, x) := congrArg Subtype.val (ψ.injective h)
      rw [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)] at h'
      exact Sym2.congr_right.mp h'
    have hww' : w' = w := eq_of_subset_starEdges_of_nontrivial hpair
      (by rintro e (rfl | rfl) <;> exact hw' ⟨_, Sym2.mem_mk_right _ x, rfl⟩)
      (by rintro e (rfl | rfl)
          · exact hw₁ ⟨_, Sym2.mem_mk_left _ x, rfl⟩
          · exact hw₂ ⟨_, Sym2.mem_mk_left _ x, rfl⟩)
    have hne_edges : (⟨s(u, x), hux⟩ : G.edgeSet) ≠ ⟨s(v₁, v₂), hv₁₂⟩ := fun h ↦ by
      have hval : s(u, x) = s(v₁, v₂) := congrArg Subtype.val h
      have hu_mem : u ∈ s(v₁, v₂) := hval ▸ Sym2.mem_mk_left u x
      rcases Sym2.mem_iff.mp hu_mem with rfl | rfl <;> exact huT (by simp)
    have hadj_G : G.lineGraph.Adj ⟨s(u, x), hux⟩ ⟨s(v₁, v₂), hv₁₂⟩ :=
      ψ.map_rel_iff.mp (PaperLib.SimpleGraph.isClique_starEdges H w
        (hww' ▸ hw' ⟨_, Sym2.mem_mk_right u x, rfl⟩)
        (hw₁ ⟨_, Sym2.mem_mk_left v₁ v₂, rfl⟩) (ψ.injective.ne hne_edges))
    obtain ⟨-, t, htu, htv⟩ := lineGraph_adj_iff_exists.mp hadj_G
    rw [Sym2.mem_iff] at htu htv
    rcases htu with rfl | rfl <;> rcases htv with h1 | h2
    · exact huT (by simp [h1])
    · exact huT (by simp [h2])
    · exact hxv₁ h1
    · exact hxv₂ h2

private lemma exists_neighbor_two_le_of_ncard_lt_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (v : V) (hv : (G.neighborSet v).ncard < 2) :
    ∃ u : V, G.Adj v u ∧ (∀ y, G.Adj v y → y = u) ∧ 2 ≤ (G.neighborSet u).ncard := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hvu⟩ := nonempty_neighborSet_of_connected_of_nontrivial hG v
  have hpos : 0 < (G.neighborSet v).ncard := (Set.ncard_pos (s := G.neighborSet v)).mpr ⟨u, hvu⟩
  obtain ⟨u', hu'⟩ := Set.ncard_eq_one.mp (by omega : (G.neighborSet v).ncard = 1)
  have hu_eq : u = u' := by change u ∈ G.neighborSet v at hvu; rwa [hu'] at hvu
  subst hu_eq
  have huniq : ∀ y, G.Adj v y → y = u := fun y hy ↦ by
    change y ∈ G.neighborSet v at hy; rwa [hu'] at hy
  have hScard : ({v, u} : Set V).ncard < Nat.card V := by
    have hle : ({v, u} : Set V).ncard ≤ 2 := (Set.ncard_insert_le v {u}).trans (by simp)
    omega
  obtain ⟨a, ha, y, hy, hay⟩ :=
    exists_adj_mem_notMem_of_ncard_lt hG ⟨v, Set.mem_insert v {u}⟩ hScard
  have hyu : y ≠ u := fun h ↦ hy (by simp [h])
  have hyv : y ≠ v := fun h ↦ hy (by simp [h])
  have hau : a = u := ha.resolve_left fun h ↦ hyu (huniq y (h ▸ hay))
  have hsub : ({v, y} : Set V) ⊆ G.neighborSet u := fun z hz ↦
    hz.elim (fun h ↦ h ▸ hvu.symm) (fun h ↦ h ▸ hau ▸ hay)
  exact ⟨u, hvu, huniq, by simpa [Set.ncard_pair hyv.symm] using Set.ncard_le_ncard hsub⟩

private noncomputable def whitneyMap {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) (v : V) : W := by
  classical
  exact if hv : 2 ≤ (G.neighborSet v).ncard then
    (existsUnique_starCenter_of_two_le hG hH hV ψ hv).choose
  else
    let hu := exists_neighbor_two_le_of_ncard_lt_two hG hV v (Nat.lt_of_not_ge hv)
    have hw : (existsUnique_starCenter_of_two_le hG hH hV ψ hu.choose_spec.2.2).choose ∈
        (ψ ⟨s(v, hu.choose), hu.choose_spec.1⟩ : Sym2 W) :=
      (existsUnique_starCenter_of_two_le hG hH hV ψ hu.choose_spec.2.2).choose_spec.1
        ⟨⟨s(v, hu.choose), hu.choose_spec.1⟩, Sym2.mem_mk_right v hu.choose, rfl⟩
    Sym2.Mem.other hw

private lemma whitneyMap_eq_choose_of_two_le {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hv : 2 ≤ (G.neighborSet v).ncard) :
    ψ '' PaperLib.SimpleGraph.starEdges G v ⊆
      PaperLib.SimpleGraph.starEdges H (whitneyMap hG hH hV ψ v) := by
  classical
  have hdef : whitneyMap hG hH hV ψ v =
      (existsUnique_starCenter_of_two_le hG hH hV ψ hv).choose := by simp [whitneyMap, hv]
  rw [hdef]
  exact (existsUnique_starCenter_of_two_le hG hH hV ψ hv).choose_spec.1

private lemma whitneyMap_edge_eq_mk_of_lt_two {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) {v y : V}
    (hv : (G.neighborSet v).ncard < 2) (hvy : G.Adj v y) :
    (ψ ⟨s(v, y), hvy⟩ : Sym2 W) = s(whitneyMap hG hH hV ψ v, whitneyMap hG hH hV ψ y) := by
  classical
  have hv_not : ¬ 2 ≤ (G.neighborSet v).ncard := Nat.not_le.mpr hv
  let hu := exists_neighbor_two_le_of_ncard_lt_two hG hV v (Nat.lt_of_not_ge hv_not)
  let u := hu.choose
  have hvu : G.Adj v u := hu.choose_spec.1
  have hyu : y = u := hu.choose_spec.2.1 y hvy
  have hu2 : 2 ≤ (G.neighborSet u).ncard := hu.choose_spec.2.2
  have hw : (existsUnique_starCenter_of_two_le hG hH hV ψ hu2).choose ∈
      (ψ ⟨s(v, u), hvu⟩ : Sym2 W) :=
    (existsUnique_starCenter_of_two_le hG hH hV ψ hu2).choose_spec.1
      ⟨⟨s(v, u), hvu⟩, Sym2.mem_mk_right v u, rfl⟩
  have hv_def : whitneyMap hG hH hV ψ v = Sym2.Mem.other hw := by simp [whitneyMap, hv_not]
  have hu_def : whitneyMap hG hH hV ψ u =
      (existsUnique_starCenter_of_two_le hG hH hV ψ hu2).choose := by simp [whitneyMap, hu2]
  have hedge : (⟨s(v, y), hvy⟩ : G.edgeSet) = ⟨s(v, u), hvu⟩ := Subtype.ext (congrArg (s(v, ·)) hyu)
  rw [hedge, hyu, hv_def, hu_def]
  exact (Sym2.eq_swap.trans (Sym2.other_spec hw)).symm

private lemma whitneyMap_edge_eq_mk {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) {x y : V} (hxy : G.Adj x y) :
    (ψ ⟨s(x, y), hxy⟩ : Sym2 W) = s(whitneyMap hG hH hV ψ x, whitneyMap hG hH hV ψ y) := by
  by_cases hx : 2 ≤ (G.neighborSet x).ncard
  · by_cases hy : 2 ≤ (G.neighborSet y).ncard
    · have hmemx : whitneyMap hG hH hV ψ x ∈ (ψ ⟨s(x, y), hxy⟩ : Sym2 W) :=
        whitneyMap_eq_choose_of_two_le hG hH hV ψ hx ⟨⟨s(x, y), hxy⟩, Sym2.mem_mk_left x y, rfl⟩
      have hmemy : whitneyMap hG hH hV ψ y ∈ (ψ ⟨s(x, y), hxy⟩ : Sym2 W) :=
        whitneyMap_eq_choose_of_two_le hG hH hV ψ hy ⟨⟨s(x, y), hxy⟩, Sym2.mem_mk_right x y, rfl⟩
      have hne : whitneyMap hG hH hV ψ x ≠ whitneyMap hG hH hV ψ y := fun h ↦ hxy.ne <|
        starCenter_injective hG hH hV ψ hx hy
          (whitneyMap_eq_choose_of_two_le hG hH hV ψ hx)
          (h ▸ whitneyMap_eq_choose_of_two_le hG hH hV ψ hy)
      exact (Sym2.mem_and_mem_iff hne).mp ⟨hmemx, hmemy⟩
    · have hswap : (⟨s(x, y), hxy⟩ : G.edgeSet) = ⟨s(y, x), hxy.symm⟩ := Subtype.ext Sym2.eq_swap
      rw [hswap, whitneyMap_edge_eq_mk_of_lt_two hG hH hV ψ (Nat.lt_of_not_ge hy) hxy.symm,
        Sym2.eq_swap]
  · exact whitneyMap_edge_eq_mk_of_lt_two hG hH hV ψ (Nat.lt_of_not_ge hx) hxy

private lemma whitneyMap_ne_of_two_le_of_lt_two {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) {x y : V}
    (hx : 2 ≤ (G.neighborSet x).ncard) (hy : (G.neighborSet y).ncard < 2) :
    whitneyMap hG hH hV ψ x ≠ whitneyMap hG hH hV ψ y := by
  intro heq
  have hxy_ne : x ≠ y := fun h ↦ by subst h; omega
  obtain ⟨u, hyu, huniq, -⟩ := exists_neighbor_two_le_of_ncard_lt_two hG hV y hy
  have hx_ne : (PaperLib.SimpleGraph.starEdges G x).Nontrivial :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp
      (by rw [PaperLib.SimpleGraph.ncard_starEdges]; omega)).1
  obtain ⟨e, he_mem, he_ne⟩ := hx_ne.exists_ne ⟨s(y, u), hyu⟩
  have he_H : ψ e ∈ PaperLib.SimpleGraph.starEdges H (whitneyMap hG hH hV ψ x) :=
    whitneyMap_eq_choose_of_two_le hG hH hV ψ hx ⟨e, he_mem, rfl⟩
  have hyu_H : ψ ⟨s(y, u), hyu⟩ ∈ PaperLib.SimpleGraph.starEdges H (whitneyMap hG hH hV ψ x) := by
    rw [PaperLib.SimpleGraph.mem_starEdges_iff, whitneyMap_edge_eq_mk hG hH hV ψ hyu, heq]
    exact Sym2.mem_mk_left _ _
  have hadj_H : H.lineGraph.Adj (ψ ⟨s(y, u), hyu⟩) (ψ e) :=
    PaperLib.SimpleGraph.isClique_starEdges H (whitneyMap hG hH hV ψ x) hyu_H he_H
      (ψ.injective.ne he_ne.symm)
  obtain ⟨-, t, hty, hte⟩ := lineGraph_adj_iff_exists.mp (ψ.map_rel_iff.mp hadj_H)
  rcases Sym2.mem_iff.mp hty with rfl | rfl
  · have he_val : (e : Sym2 V) = s(t, x) :=
      (Sym2.mem_and_mem_iff hxy_ne.symm).mp ⟨hte, he_mem⟩
    have htx_adj : G.Adj t x := by rw [← G.mem_edgeSet, ← he_val]; exact e.property
    exact he_ne (Subtype.ext (by rw [he_val, huniq x htx_adj]))
  · have hxu_ne : x ≠ t := fun hxt ↦ by
      have hHedge : s(whitneyMap hG hH hV ψ y, whitneyMap hG hH hV ψ t) ∈ H.edgeSet := by
        rw [← whitneyMap_edge_eq_mk hG hH hV ψ hyu]; exact (ψ ⟨s(y, t), hyu⟩).property
      exact H.ne_of_adj hHedge (heq.symm.trans (congrArg (whitneyMap hG hH hV ψ) hxt))
    have he_val : (e : Sym2 V) = s(x, t) := (Sym2.mem_and_mem_iff hxu_ne).mp ⟨he_mem, hte⟩
    have hxt_adj : G.Adj x t := by rw [← G.mem_edgeSet, ← he_val]; exact e.property
    have he_eq_sym : (ψ ⟨s(x, t), hxt_adj⟩ : Sym2 W) = (ψ ⟨s(y, t), hyu⟩ : Sym2 W) := by
      rw [whitneyMap_edge_eq_mk hG hH hV ψ hxt_adj, whitneyMap_edge_eq_mk hG hH hV ψ hyu, heq]
    have hsym_eq : s(x, t) = s(y, t) := congrArg Subtype.val (ψ.injective (Subtype.ext he_eq_sym))
    rw [Sym2.eq_swap (a := x), Sym2.eq_swap (a := y)] at hsym_eq
    exact hxy_ne (Sym2.congr_right.mp hsym_eq)

private lemma whitneyMap_injective {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) :
    Function.Injective (whitneyMap hG hH hV ψ) := by
  intro x y heq
  by_contra hxy_ne
  by_cases hx : 2 ≤ (G.neighborSet x).ncard
  · by_cases hy : 2 ≤ (G.neighborSet y).ncard
    · exact hxy_ne (starCenter_injective hG hH hV ψ hx hy
        (whitneyMap_eq_choose_of_two_le hG hH hV ψ hx)
        (heq ▸ whitneyMap_eq_choose_of_two_le hG hH hV ψ hy))
    · exact whitneyMap_ne_of_two_le_of_lt_two hG hH hV ψ hx (Nat.lt_of_not_ge hy) heq
  · by_cases hy : 2 ≤ (G.neighborSet y).ncard
    · exact whitneyMap_ne_of_two_le_of_lt_two hG hH hV ψ hy (Nat.lt_of_not_ge hx) heq.symm
    · obtain ⟨u, hxu, -, hu2⟩ :=
        exists_neighbor_two_le_of_ncard_lt_two hG hV x (Nat.lt_of_not_ge hx)
      obtain ⟨v, hyv, -, hv2⟩ :=
        exists_neighbor_two_le_of_ncard_lt_two hG hV y (Nat.lt_of_not_ge hy)
      have hne_edges : (⟨s(x, u), hxu⟩ : G.edgeSet) ≠ ⟨s(y, v), hyv⟩ := fun h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hxy, _⟩ | ⟨_, huy⟩
        · exact hxy_ne hxy
        · exact hy (huy ▸ hu2)
      have hψx : ψ ⟨s(x, u), hxu⟩ ∈
          PaperLib.SimpleGraph.starEdges H (whitneyMap hG hH hV ψ x) := by
        rw [PaperLib.SimpleGraph.mem_starEdges_iff, whitneyMap_edge_eq_mk hG hH hV ψ hxu]
        exact Sym2.mem_mk_left _ _
      have hψy : ψ ⟨s(y, v), hyv⟩ ∈
          PaperLib.SimpleGraph.starEdges H (whitneyMap hG hH hV ψ x) := by
        rw [PaperLib.SimpleGraph.mem_starEdges_iff, whitneyMap_edge_eq_mk hG hH hV ψ hyv, heq]
        exact Sym2.mem_mk_left _ _
      obtain ⟨-, t, htx, hty⟩ := lineGraph_adj_iff_exists.mp (ψ.map_rel_iff.mp
        (PaperLib.SimpleGraph.isClique_starEdges H (whitneyMap hG hH hV ψ x) hψx hψy
          (ψ.injective.ne hne_edges)))
      have huv_eq : u = v := by
        rcases Sym2.mem_iff.mp htx with rfl | rfl <;> rcases Sym2.mem_iff.mp hty with h1 | h2
        · exact absurd h1 hxy_ne
        · exact absurd (h2 ▸ hv2) hx
        · exact absurd (h1 ▸ hu2) hy
        · exact h2
      subst huv_eq
      have he_eq_sym : (ψ ⟨s(x, u), hxu⟩ : Sym2 W) = (ψ ⟨s(y, u), hyv⟩ : Sym2 W) := by
        rw [whitneyMap_edge_eq_mk hG hH hV ψ hxu, whitneyMap_edge_eq_mk hG hH hV ψ hyv, heq]
      have hsym_eq : s(x, u) = s(y, u) := congrArg Subtype.val (ψ.injective (Subtype.ext he_eq_sym))
      rw [Sym2.eq_swap (a := x), Sym2.eq_swap (a := y)] at hsym_eq
      exact hxy_ne (Sym2.congr_right.mp hsym_eq)

/-- **Whitney's strong line-graph isomorphism theorem**: for a finite connected graph `G` with
`5 ≤ Nat.card V` and a connected graph `H`, every line-graph isomorphism
`ψ : G.lineGraph ≃g H.lineGraph` is induced by a unique graph isomorphism `σ : G ≃g H`. -/
theorem existsUnique_iso_of_lineGraph_iso {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) :
    ∃! σ : G ≃g H, σ.lineGraph = ψ := by
  let f : V → W := whitneyMap hG hH hV ψ
  have hinj : Function.Injective f := whitneyMap_injective hG hH hV ψ
  have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨v₁, hv₀₁⟩ := nonempty_neighborSet_of_connected_of_nontrivial hG v₀
  have hntW : Nontrivial W := by
    rcases ψ ⟨s(v₀, v₁), hv₀₁⟩ with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ w₁ w₂ => exact ⟨⟨w₁, w₂, H.ne_of_adj he⟩⟩
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨w', hww'⟩ := nonempty_neighborSet_of_connected_of_nontrivial hH w
    let e := ψ.symm ⟨s(w, w'), hww'⟩
    have he_val : ψ e = ⟨s(w, w'), hww'⟩ := ψ.apply_symm_apply _
    rcases e with ⟨e_val, he_edge⟩
    induction e_val using Sym2.inductionOn with
    | _ x y =>
      have h1 : s(f x, f y) = s(w, w') :=
        (whitneyMap_edge_eq_mk hG hH hV ψ he_edge).symm.trans (congrArg Subtype.val he_val)
      rcases Sym2.mem_iff.mp (h1.symm ▸ Sym2.mem_mk_left w w') with rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
  let e_vert : V ≃ W := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hmap_rel : ∀ {x y : V}, H.Adj (e_vert x) (e_vert y) ↔ G.Adj x y := by
    intro x y
    constructor
    · intro hadj
      let e := ψ.symm ⟨s(f x, f y), hadj⟩
      have he_val : ψ e = ⟨s(f x, f y), hadj⟩ := ψ.apply_symm_apply _
      rcases e with ⟨e_val, he_edge⟩
      induction e_val using Sym2.inductionOn with
      | _ a b =>
        have h1 : s(f a, f b) = s(f x, f y) :=
          (whitneyMap_edge_eq_mk hG hH hV ψ he_edge).symm.trans (congrArg Subtype.val he_val)
        rcases Sym2.eq_iff.mp h1 with ⟨hax, hby⟩ | ⟨hay, hbx⟩
        · rw [← hinj hax, ← hinj hby]; exact he_edge
        · rw [← hinj hay, ← hinj hbx]; exact he_edge.symm
    · intro hadj
      have hmem : s(f x, f y) ∈ H.edgeSet := by
        rw [← whitneyMap_edge_eq_mk hG hH hV ψ hadj]; exact (ψ ⟨s(x, y), hadj⟩).property
      exact hmem
  let σ : G ≃g H := ⟨e_vert, fun {x y} ↦ hmap_rel⟩
  have hσ_eq : σ.lineGraph = ψ := by
    refine RelIso.ext fun e ↦ Subtype.ext ?_
    rcases e with ⟨e_val, he_edge⟩
    induction e_val using Sym2.inductionOn with
    | _ x y =>
      change s(f x, f y) = (ψ ⟨s(x, y), he_edge⟩ : Sym2 W)
      exact (whitneyMap_edge_eq_mk hG hH hV ψ he_edge).symm
  exact ⟨σ, hσ_eq, fun σ' hσ' ↦
    lineGraph_injective_of_connected hG (by omega) (hσ'.trans hσ_eq.symm)⟩

/-- The unique graph isomorphism `G ≃g H` inducing a line-graph isomorphism
`ψ : G.lineGraph ≃g H.lineGraph`, for a finite connected graph `G` with `5 ≤ Nat.card V` and a
connected graph `H`. -/
@[expose] noncomputable def Iso.ofLineGraphIso {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) : G ≃g H :=
  (existsUnique_iso_of_lineGraph_iso hG hH hV ψ).choose

/-- Applying `Iso.lineGraph` to `Iso.ofLineGraphIso hG hH hV ψ` recovers `ψ`. -/
@[simp]
theorem Iso.lineGraph_ofLineGraphIso {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g H.lineGraph) :
    (Iso.ofLineGraphIso hG hH hV ψ).lineGraph = ψ :=
  (existsUnique_iso_of_lineGraph_iso hG hH hV ψ).choose_spec.1

/-- Applying `Iso.ofLineGraphIso` to `σ.lineGraph` recovers `σ`. -/
@[simp]
theorem Iso.ofLineGraphIso_lineGraph {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (σ : G ≃g H) :
    Iso.ofLineGraphIso hG hH hV σ.lineGraph = σ :=
  ((existsUnique_iso_of_lineGraph_iso hG hH hV σ.lineGraph).choose_spec.2 σ rfl).symm

/-- Characterization of equality with `Iso.ofLineGraphIso`. -/
theorem Iso.eq_ofLineGraphIso_iff {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 5 ≤ Nat.card V) (σ : G ≃g H) (ψ : G.lineGraph ≃g H.lineGraph) :
    σ = Iso.ofLineGraphIso hG hH hV ψ ↔ σ.lineGraph = ψ :=
  ⟨by rintro rfl; exact Iso.lineGraph_ofLineGraphIso hG hH hV ψ,
   fun h ↦ by rw [← h, Iso.ofLineGraphIso_lineGraph]⟩

/-- For a finite connected graph `G` of order at least `5`, `Iso.lineGraph` defines a group
isomorphism between `G ≃g G` and `G.lineGraph ≃g G.lineGraph`. -/
@[expose] noncomputable def lineGraphAutMulEquiv {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) :
    (G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph) where
  toFun := Iso.lineGraph
  invFun := Iso.ofLineGraphIso hG hG hV
  left_inv := Iso.ofLineGraphIso_lineGraph hG hG hV
  right_inv := Iso.lineGraph_ofLineGraphIso hG hG hV
  map_mul' := Iso.lineGraph_mul

/-- `SimpleGraph.lineGraphAutMulEquiv` acts by `SimpleGraph.Iso.lineGraph`. -/
@[simp]
theorem lineGraphAutMulEquiv_apply {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (σ : G ≃g G) :
    lineGraphAutMulEquiv hG hV σ = σ.lineGraph := rfl

/-- The inverse of `SimpleGraph.lineGraphAutMulEquiv` acts by `SimpleGraph.Iso.ofLineGraphIso`. -/
@[simp]
theorem lineGraphAutMulEquiv_symm_apply {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (ψ : G.lineGraph ≃g G.lineGraph) :
    (lineGraphAutMulEquiv hG hV).symm ψ = Iso.ofLineGraphIso hG hG hV ψ := rfl

end Whitney

/-! ### 4. Benchmark & Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `pathGraph 5`: every line-graph automorphism of `pathGraph 5` is induced
by a unique automorphism of `pathGraph 5`. -/
theorem existsUnique_iso_of_lineGraph_iso_pathGraph_five
    (ψ : (pathGraph 5).lineGraph ≃g (pathGraph 5).lineGraph) :
    ∃! σ : pathGraph 5 ≃g pathGraph 5, σ.lineGraph = ψ :=
  existsUnique_iso_of_lineGraph_iso (connected_pathGraph_add_one 4) (connected_pathGraph_add_one 4)
    (by simp) ψ

/-- Line-graph degree witness on `pathGraph 5`: the interior edge `s(1, 2)` has degree `2` in
`(pathGraph 5).lineGraph`. -/
theorem degree_lineGraph_pathGraph_five :
    ((pathGraph 5).lineGraph.neighborSet ⟨s(1, 2), by simp [pathGraph_adj]⟩).ncard = 2 := by
  have h12 : (pathGraph 5).Adj 1 2 := by simp [pathGraph_adj]
  rw [ncard_neighborSet_lineGraph (pathGraph 5) h12, ncard_neighborSet, ncard_neighborSet]
  have d1 : (pathGraph 5).degree 1 = 2 := by decide
  have d2 : (pathGraph 5).degree 2 = 2 := by decide
  rw [d1, d2]

/-- Sharpness witness for injectivity of `Iso.lineGraph`: on `⊤ : SimpleGraph (Fin 2)`,
`Iso.lineGraph` is not injective because both automorphisms induce the identity on the single-edge
line graph. -/
theorem not_injective_lineGraph_top_fin_two :
    ¬ Function.Injective (Iso.lineGraph :
      ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) →
        ((⊤ : SimpleGraph (Fin 2)).lineGraph ≃g (⊤ : SimpleGraph (Fin 2)).lineGraph)) := by
  intro hinj
  let sw : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.swap (0 : Fin 2) 1, map_rel_iff' := by simp }
  have hline : sw.lineGraph = (Iso.refl : (⊤ : SimpleGraph (Fin 2)) ≃g _).lineGraph := by
    refine RelIso.ext fun ⟨e, he⟩ ↦ Subtype.ext ?_
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [mem_edgeSet, top_adj] at he
      fin_cases a <;> fin_cases b <;> simp_all [Iso.lineGraph_apply, sw, Sym2.eq_swap]
  have h0 : sw 0 = 0 := congrArg (fun f ↦ f 0) (hinj hline)
  simp [sw] at h0

private def k13EdgeInr : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → Fin 3
  | Sum.inl _, Sum.inr k => k
  | Sum.inr k, Sum.inl _ => k
  | _, _ => 0

private lemma k13EdgeInr_symm (x y : Fin 1 ⊕ Fin 3) : k13EdgeInr x y = k13EdgeInr y x := by
  rcases x with x | x <;> rcases y with y | y <;> rfl

/-- Sharpness counterexample for Whitney's theorem below order `5`: the complete graph `K_3` and
the star `K_{1,3}` have isomorphic line graphs (both are `K_3`). -/
theorem nonempty_iso_lineGraph_top_fin_three_completeBipartiteGraph :
    Nonempty ((⊤ : SimpleGraph (Fin 3)).lineGraph ≃g
      (completeBipartiteGraph (Fin 1) (Fin 3)).lineGraph) := by
  have htop₃ : (⊤ : SimpleGraph (Fin 3)).lineGraph = ⊤ := by
    ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    simp only [lineGraph_adj_iff_exists, top_adj, ne_eq, and_iff_left_iff_imp]
    intro _
    induction e₁ using Sym2.inductionOn with
    | _ a b =>
      induction e₂ using Sym2.inductionOn with
      | _ c d =>
        simp only [mem_edgeSet, top_adj] at he₁ he₂
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  have hk₁₃ : (completeBipartiteGraph (Fin 1) (Fin 3)).lineGraph = ⊤ := by
    ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    simp only [lineGraph_adj_iff_exists, top_adj, ne_eq, and_iff_left_iff_imp]
    intro _
    refine ⟨Sum.inl 0, ?_, ?_⟩
    · induction e₁ using Sym2.inductionOn with
      | _ a b =>
        rcases a with a | a <;> rcases b with b | b <;>
          simp [mem_edgeSet, completeBipartiteGraph_adj] at he₁ <;> simp [Fin.eq_zero]
    · induction e₂ using Sym2.inductionOn with
      | _ a b =>
        rcases a with a | a <;> rcases b with b | b <;>
          simp [mem_edgeSet, completeBipartiteGraph_adj] at he₂ <;> simp [Fin.eq_zero]
  rw [htop₃, hk₁₃]
  let f : (⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 3 := fun e ↦
    Sym2.lift ⟨fun a b ↦ -(a + b), fun a b ↦ by dsimp; rw [add_comm]⟩ e.val
  let g : Fin 3 → (⊤ : SimpleGraph (Fin 3)).edgeSet := fun k ↦
    ⟨s(k + 1, k + 2), by fin_cases k <;> decide⟩
  have e₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet ≃ Fin 3 :=
    { toFun := f, invFun := g
      left_inv := fun ⟨e, he⟩ ↦ by
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [mem_edgeSet, top_adj] at he
          fin_cases a <;> fin_cases b <;>
            first
            | exact absurd rfl he
            | exact Subtype.ext (by simp only [f, g, Sym2.lift_mk]; decide)
      right_inv := fun k ↦ by fin_cases k <;> decide }
  let e₂ : Fin 3 ≃ (completeBipartiteGraph (Fin 1) (Fin 3)).edgeSet :=
    { toFun := fun k ↦ ⟨s(Sum.inl 0, Sum.inr k), by simp⟩
      invFun := fun e ↦ Sym2.lift ⟨k13EdgeInr, k13EdgeInr_symm⟩ e.val
      left_inv := fun k ↦ by simp [k13EdgeInr]
      right_inv := fun ⟨e, he⟩ ↦ by
        induction e using Sym2.inductionOn with
        | _ a b =>
          rcases a with a | a <;> rcases b with b | b
          · simp at he
          · simp [k13EdgeInr, Fin.eq_zero a]
          · simp [k13EdgeInr, Fin.eq_zero b]
          · simp at he }
  exact ⟨Iso.completeGraph (e₁.trans e₂)⟩

/-- Sharpness counterexample (non-isomorphism half): `⊤ : SimpleGraph (Fin 3)` and
`completeBipartiteGraph (Fin 1) (Fin 3)` are not isomorphic (they have `3` and `4` vertices). -/
theorem isEmpty_iso_top_fin_three_completeBipartiteGraph :
    IsEmpty ((⊤ : SimpleGraph (Fin 3)) ≃g completeBipartiteGraph (Fin 1) (Fin 3)) := by
  refine ⟨fun σ ↦ ?_⟩
  have hcard := Fintype.card_congr σ.toEquiv
  simp at hcard

end Witnesses

end SimpleGraph
