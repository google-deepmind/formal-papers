module

public import PaperLib.Combinatorics.Digraph.CliqueCover
public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.Digraph.QuasiKernel

import Mathlib.Data.Finset.Max

/-!
# Break Digraphs, Independent Blow-Ups, and Weighted Half-Neighborhoods

This module develops the structural and extremal theory of break digraphs, independent-set
blow-ups, and the weighted half-neighborhood property for `2`-kernels under standard Lean axioms,
building on `PaperLib.Combinatorics.Digraph.CliqueCover`, `Kernel`, and `QuasiKernel`:

1. **Break partitions and break digraphs (`Digraph.IsBreak`, `Digraph.IsBreakDigraph`)**:
   an oriented digraph `D` on `V` admits a break `S ⊆ V` if `D.induce S` is acyclic and
   `D.induce Sᶜ` is a tournament. Acyclic digraphs (`S = Set.univ`) and tournaments (`S = ∅`) are
   canonical examples, and break digraphs are closed under arc reversal, induced subdigraphs, and
   digraph isomorphisms, forming a hereditary digraph class
   (`Digraph.isHereditaryDigraphClass_isBreakDigraph`).
2. **Independent-set blow-ups (`Digraph.indepBlowup`, `Digraph.IsBlowupOf`)**:
   the constructive dependent-sum blow-up `H.indepBlowup B` on `Σ v : V, B v` with stable fibers
   and the relational predicate `G.IsBlowupOf H` via nonempty pairwise-disjoint vertex parts
   covering `W`, together with looplessness, orientation preservation, isomorphism functoriality,
   the constructive isomorphism equivalence `Digraph.isBlowupOf_iff_exists_iso_indepBlowup`,
   transversal embeddings, and induced-subdigraph restriction.
3. **Weighted half-neighborhood property (`Digraph.HasWeightedHalfNeighborhood`)**:
   for every weight `f : V → ℕ`, existence of a `2`-kernel `Q` whose closed out-image
   `D.closedOutImage Q` captures at least half of `∑ᶠ v, f v`, with empty-type and isomorphism
   invariance, unweighted `2`-kernel (`f = 0`) and half-cardinality (`f = 1`) specializations, and
   equivalence with `Digraph.WeightedLargeQuasiKernelConjecture` over finite loopless digraphs.
4. **Nguyen–Scott–Seymour theorem (`Digraph.IsBreakDigraph.hasWeightedHalfNeighborhood`)**:
   every finite break digraph satisfies `HasWeightedHalfNeighborhood` (Nguyen, Scott, and Seymour,
   *Electronic Journal of Combinatorics* 33 (2026), #P1.32), proved unconditionally by combining
   von Neumann–Morgenstern `1`-kernels inside the acyclic part, tournament dichotomy on the
   complement, strict set-monotonicity along uncovered transitions, sink chasing in the resulting
   acyclic auxiliary digraph, and double-sum weight averaging.
5. **Preservation under blow-ups (`Digraph.HasWeightedHalfNeighborhood.of_isBlowupOf`)**:
   nonempty independent-set blow-ups preserve `HasWeightedHalfNeighborhood` on finite vertex types,
   yielding `Digraph.IsBreakDigraph.hasWeightedHalfNeighborhood_of_isBlowupOf` for all finite
   nonempty blow-ups of finite break digraphs.
6. **Break Small Quasi-Kernel Conjecture and sharpness witnesses**:
   `Digraph.BreakSmallQuasiKernelConjecture`, its universe-polymorphic `[Finite V]` equivalence,
   its implication from `Digraph.SmallQuasiKernelConjecture`, the `3`-vertex source-bearing witness
   `Digraph.inStarBreakFinThree` demonstrating sharpness of `IsSourceFree`, and the `4`-vertex
   source-free break digraph `Digraph.breakWitnessFinFour` separating break digraphs simultaneously
   from acyclic digraphs and from tournaments.

## Main declarations

- `Digraph.IsBreak`, `Digraph.IsBreakDigraph`, `Digraph.IsAcyclic.isBreak_univ`,
  `Digraph.IsTournament.isBreak_empty`, `Digraph.IsBreak.induce`, `Digraph.Iso.isBreak_image_iff`,
  `Digraph.isHereditaryDigraphClass_isBreakDigraph`
- `Digraph.indepBlowup`, `Digraph.isStableSet_fiber_indepBlowup`, `Digraph.IsBlowupOf`,
  `Digraph.isBlowupOf_indepBlowup`, `Digraph.isBlowupOf_iff_exists_iso_indepBlowup`,
  `Digraph.IsBlowupOf.nonempty_embedding`, `Digraph.IsBlowupOf.exists_induce`
- `Digraph.HasWeightedHalfNeighborhood`, `Digraph.Iso.hasWeightedHalfNeighborhood_iff`,
  `Digraph.HasWeightedHalfNeighborhood.exists_half_card_le_closedOutImage`,
  `Digraph.weightedLargeQuasiKernelConjecture_iff_hasWeightedHalfNeighborhood`
- `Digraph.IsBreak.hasWeightedHalfNeighborhood`,
  `Digraph.IsBreakDigraph.hasWeightedHalfNeighborhood`
- `Digraph.HasWeightedHalfNeighborhood.of_isBlowupOf`,
  `Digraph.HasWeightedHalfNeighborhood.indepBlowup`,
  `Digraph.IsBreakDigraph.hasWeightedHalfNeighborhood_of_isBlowupOf`
- `Digraph.BreakSmallQuasiKernelConjecture`, `Digraph.breakSmallQuasiKernelConjecture_iff_finite`,
  `Digraph.SmallQuasiKernelConjecture.breakSmallQuasiKernelConjecture`,
  `Digraph.inStarBreakFinThree`, `Digraph.not_forall_breakDigraph_ncard_le_half`,
  `Digraph.breakWitnessFinFour`

## References

* Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, Zongqun Xu, *Quasi-kernels in
  Hereditary Classes and Applications to Break Digraphs*, arXiv:2606.16571 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Break Partitions and Break Digraphs -/

section BreakDigraphs
variable {V W : Type*}

/-- A subset `S : Set V` is a **break** of a digraph `D` if `D` is oriented (asymmetric), the
induced subdigraph `D.induce S` is acyclic, and the complementary induced subdigraph `D.induce Sᶜ`
is a tournament. -/
def IsBreak (D : Digraph V) (S : Set V) : Prop :=
  D.IsOriented ∧ (D.induce S).IsAcyclic ∧ (D.induce Sᶜ).IsTournament

/-- Definitional unfolding of `Digraph.IsBreak`. -/
lemma isBreak_def (D : Digraph V) (S : Set V) :
    D.IsBreak S = (D.IsOriented ∧ (D.induce S).IsAcyclic ∧ (D.induce Sᶜ).IsTournament) := rfl

/-- Characterization of `Digraph.IsBreak`. -/
@[grind =] theorem isBreak_iff {D : Digraph V} {S : Set V} :
    D.IsBreak S ↔ D.IsOriented ∧ (D.induce S).IsAcyclic ∧ (D.induce Sᶜ).IsTournament := .rfl

/-- Every digraph admitting a break `S` is oriented (asymmetric). -/
theorem IsBreak.isOriented {D : Digraph V} {S : Set V} (h : D.IsBreak S) : D.IsOriented := h.1

/-- Every digraph admitting a break `S` is loopless. -/
theorem IsBreak.isLoopless {D : Digraph V} {S : Set V} (h : D.IsBreak S) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- If `S` is a break of `D`, then `D.induce S` is acyclic. -/
theorem IsBreak.isAcyclic {D : Digraph V} {S : Set V} (h : D.IsBreak S) :
    (D.induce S).IsAcyclic := h.2.1

/-- If `S` is a break of `D`, then `D.induce Sᶜ` is a tournament. -/
theorem IsBreak.isTournament {D : Digraph V} {S : Set V} (h : D.IsBreak S) :
    (D.induce Sᶜ).IsTournament := h.2.2

/-- A digraph `D` is a **break digraph** if it admits at least one break `S : Set V`. -/
def IsBreakDigraph (D : Digraph V) : Prop := ∃ S : Set V, D.IsBreak S

/-- Definitional unfolding of `Digraph.IsBreakDigraph`. -/
lemma isBreakDigraph_def (D : Digraph V) : D.IsBreakDigraph = ∃ S : Set V, D.IsBreak S := rfl

/-- Characterization of `Digraph.IsBreakDigraph`. -/
@[grind =] theorem isBreakDigraph_iff {D : Digraph V} :
    D.IsBreakDigraph ↔ ∃ S : Set V, D.IsBreak S := .rfl

/-- Any break `S` of `D` witnesses that `D` is a break digraph. -/
theorem IsBreak.isBreakDigraph {D : Digraph V} {S : Set V} (h : D.IsBreak S) :
    D.IsBreakDigraph := ⟨S, h⟩

/-- Every break digraph is oriented (asymmetric). -/
theorem IsBreakDigraph.isOriented {D : Digraph V} (h : D.IsBreakDigraph) : D.IsOriented :=
  let ⟨_, hS⟩ := h; hS.isOriented

/-- Every break digraph is loopless. -/
theorem IsBreakDigraph.isLoopless {D : Digraph V} (h : D.IsBreakDigraph) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- For every acyclic digraph `D`, `Set.univ` is a break of `D`. -/
theorem IsAcyclic.isBreak_univ {D : Digraph V} (hD : D.IsAcyclic) : D.IsBreak Set.univ := by
  refine ⟨hD.isOriented, hD.induce Set.univ, ?_⟩
  rw [isTournament_iff_isLoopless_and_forall_ne]
  exact ⟨fun x ↦ (x.property trivial).elim, fun x ↦ (x.property trivial).elim⟩

/-- Every acyclic digraph is a break digraph. -/
theorem IsAcyclic.isBreakDigraph {D : Digraph V} (hD : D.IsAcyclic) : D.IsBreakDigraph :=
  hD.isBreak_univ.isBreakDigraph

/-- For every tournament `D`, the empty set `∅` is a break of `D`. -/
theorem IsTournament.isBreak_empty {D : Digraph V} (hD : D.IsTournament) : D.IsBreak ∅ :=
  ⟨hD.isOriented, fun x ↦ x.property.elim, hD.induce ∅ᶜ⟩

/-- Every tournament is a break digraph. -/
theorem IsTournament.isBreakDigraph {D : Digraph V} (hD : D.IsTournament) : D.IsBreakDigraph :=
  hD.isBreak_empty.isBreakDigraph

/-- The empty digraph `⊥` on any vertex type is a break digraph. -/
@[simp] theorem isBreakDigraph_bot (V : Type*) : (⊥ : Digraph V).IsBreakDigraph :=
  isAcyclic_bot.isBreakDigraph

/-- Every digraph on an empty vertex type is a break digraph. -/
theorem isBreakDigraph_of_isEmpty [IsEmpty V] (D : Digraph V) : D.IsBreakDigraph :=
  (isAcyclic_of_isEmpty D).isBreakDigraph

/-- Arc reversal preserves and reflects breaks. -/
@[simp] theorem isBreak_reverse_iff {D : Digraph V} {S : Set V} :
    D.reverse.IsBreak S ↔ D.IsBreak S := by
  rw [isBreak_iff, isBreak_iff, isOriented_reverse_iff, ← reverse_induce, isAcyclic_reverse_iff,
    ← reverse_induce, isTournament_reverse_iff]

/-- Arc reversal preserves and reflects break digraphs. -/
@[simp] theorem isBreakDigraph_reverse_iff {D : Digraph V} :
    D.reverse.IsBreakDigraph ↔ D.IsBreakDigraph :=
  exists_congr fun _ ↦ isBreak_reverse_iff

/-- Restricting a break `S` of `D` to a vertex subset `X` yields the break `Subtype.val ⁻¹' S` of
the induced subdigraph `D.induce X`. -/
theorem IsBreak.induce {D : Digraph V} {S : Set V} (h : D.IsBreak S) (X : Set V) :
    (D.induce X).IsBreak (Subtype.val ⁻¹' S) := by
  refine ⟨h.isOriented.induce X, ?_, ?_⟩
  · let ι : ((D.induce X).induce (Subtype.val ⁻¹' S)).Hom (D.induce S) :=
      ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun {a b} hadj ↦ by simpa only [induce_adj] using hadj⟩
    exact ι.isAcyclic_of_codomain h.isAcyclic
  · rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨(h.isLoopless.induce X).induce _, fun a b hab ↦ ?_⟩
    have hab' : (⟨a.val.val, a.property⟩ : (Sᶜ : Set V)) ≠ ⟨b.val.val, b.property⟩ := fun heq ↦ by
      have hv : a.val.val = b.val.val := congrArg (Subtype.val : (Sᶜ : Set V) → V) heq
      exact hab (Subtype.ext (Subtype.ext hv))
    simpa only [induce_adj] using h.isTournament.adj_iff_not_adj hab'

/-- Every induced subdigraph of a break digraph is a break digraph. -/
theorem IsBreakDigraph.induce {D : Digraph V} (h : D.IsBreakDigraph) (X : Set V) :
    (D.induce X).IsBreakDigraph :=
  let ⟨_, hS⟩ := h; (hS.induce X).isBreakDigraph

/-- Digraph isomorphisms preserve and reflect breaks under set image. -/
theorem Iso.isBreak_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    E.IsBreak (φ '' S) ↔ D.IsBreak S := by
  have hcompl : φ '' Sᶜ = (φ '' S)ᶜ := Set.image_compl_eq φ.bijective
  rw [isBreak_iff, isBreak_iff, φ.isOriented_iff,
    (φ.induce (rfl : φ '' S = φ '' S)).isAcyclic_iff, (φ.induce hcompl).isTournament_iff]

/-- Digraph isomorphisms preserve and reflect the break digraph property. -/
theorem Iso.isBreakDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsBreakDigraph ↔ E.IsBreakDigraph :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨φ '' S, φ.isBreak_image_iff.mpr hS⟩,
    fun ⟨T, hT⟩ ↦ ⟨φ.symm '' T, (Iso.isBreak_image_iff φ.symm).mpr hT⟩⟩

/-- Break digraphs form an isomorphism-closed digraph class. -/
theorem isDigraphClass_isBreakDigraph : IsDigraphClass (fun ⦃_⦄ D ↦ D.IsBreakDigraph) :=
  fun _ _ _ _ φ hD ↦ φ.isBreakDigraph_iff.mp hD

/-- Break digraphs form a hereditary digraph class (closed under isomorphism and induced
subdigraphs). -/
theorem isHereditaryDigraphClass_isBreakDigraph :
    IsHereditaryDigraphClass (fun ⦃_⦄ D ↦ D.IsBreakDigraph) :=
  ⟨isDigraphClass_isBreakDigraph, fun _ _ X hD ↦ hD.induce X⟩
end BreakDigraphs

/-! ### 2. Independent-Set Blow-Ups -/

section IndependentBlowups
variable {V V₁ V₂ W W₁ W₂ : Type*}

/-- The **constructive independent-set blow-up** of a base digraph `H` on `V` by a family of vertex
fibers `B : V → Type*`, placing arcs from `(u, x)` to `(v, y)` whenever `u ≠ v` and `H.Adj u v`. -/
def indepBlowup (H : Digraph V) (B : V → Type*) : Digraph (Σ v : V, B v) where
  Adj x y := x.1 ≠ y.1 ∧ H.Adj x.1 y.1

/-- Definitional unfolding of `Digraph.indepBlowup`. -/
lemma indepBlowup_def (H : Digraph V) (B : V → Type*) :
    H.indepBlowup B = ⟨fun x y ↦ x.1 ≠ y.1 ∧ H.Adj x.1 y.1⟩ := rfl

/-- Adjacency characterization in `H.indepBlowup B`. -/
@[simp, grind =] theorem indepBlowup_adj (H : Digraph V) (B : V → Type*) (x y : Σ v : V, B v) :
    (H.indepBlowup B).Adj x y ↔ x.1 ≠ y.1 ∧ H.Adj x.1 y.1 := .rfl

/-- When `H` is loopless, adjacency in `H.indepBlowup B` reduces directly to `H.Adj x.1 y.1`. -/
theorem IsLoopless.indepBlowup_adj_iff {H : Digraph V} (hH : H.IsLoopless) {B : V → Type*}
    {x y : Σ v : V, B v} : (H.indepBlowup B).Adj x y ↔ H.Adj x.1 y.1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hH.ne_of_adj h, h⟩⟩

/-- Every constructive independent blow-up `H.indepBlowup B` is loopless. -/
@[simp] theorem isLoopless_indepBlowup (H : Digraph V) (B : V → Type*) :
    (H.indepBlowup B).IsLoopless := fun _ hx ↦ hx.1 rfl

/-- If `H` is oriented (asymmetric), then `H.indepBlowup B` is oriented. -/
theorem IsOriented.indepBlowup {H : Digraph V} (hH : H.IsOriented) (B : V → Type*) :
    (H.indepBlowup B).IsOriented := fun _ _ hxy hyx ↦ hH hxy.2 hyx.2

/-- Every vertex fiber `Sigma.mk v '' Set.univ` is a stable set in `H.indepBlowup B`. -/
theorem isStableSet_fiber_indepBlowup (H : Digraph V) (B : V → Type*) (v : V) :
    (H.indepBlowup B).IsStableSet (Sigma.mk v '' Set.univ) := by
  rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩ h; exact h.1 rfl

/-- A digraph `G` on `W` is an **independent-set blow-up** of `H` on `V` if `W` is partitioned into
nonempty pairwise-disjoint subsets `B v` (`v : V`) whose cross-part arcs mirror distinct arcs of
`H` and whose internal fibers are stable. -/
def IsBlowupOf (G : Digraph W) (H : Digraph V) : Prop :=
  ∃ B : V → Set W, (∀ v : V, (B v).Nonempty) ∧ Pairwise (Disjoint on B) ∧
    (⋃ v : V, B v) = Set.univ ∧
    ∀ ⦃u v : V⦄ ⦃x y : W⦄, x ∈ B u → y ∈ B v → (G.Adj x y ↔ u ≠ v ∧ H.Adj u v)

/-- Definitional unfolding of `Digraph.IsBlowupOf`. -/
lemma isBlowupOf_def (G : Digraph W) (H : Digraph V) :
    G.IsBlowupOf H =
      (∃ B : V → Set W, (∀ v : V, (B v).Nonempty) ∧ Pairwise (Disjoint on B) ∧
        (⋃ v : V, B v) = Set.univ ∧
        ∀ ⦃u v : V⦄ ⦃x y : W⦄, x ∈ B u → y ∈ B v → (G.Adj x y ↔ u ≠ v ∧ H.Adj u v)) := rfl

/-- Characterization of `Digraph.IsBlowupOf`. -/
@[grind =] theorem isBlowupOf_iff {G : Digraph W} {H : Digraph V} :
    G.IsBlowupOf H ↔
      ∃ B : V → Set W, (∀ v : V, (B v).Nonempty) ∧ Pairwise (Disjoint on B) ∧
        (⋃ v : V, B v) = Set.univ ∧
        ∀ ⦃u v : V⦄ ⦃x y : W⦄, x ∈ B u → y ∈ B v → (G.Adj x y ↔ u ≠ v ∧ H.Adj u v) := .rfl

/-- Every loopless digraph is an independent blow-up of itself via singleton parts. -/
theorem isBlowupOf_refl {D : Digraph V} (hD : D.IsLoopless) : D.IsBlowupOf D := by
  refine ⟨fun v ↦ {v}, fun v ↦ Set.singleton_nonempty v,
    fun _ _ huv ↦ Set.disjoint_singleton.mpr huv, by ext v; simp, ?_⟩
  rintro u v x y rfl rfl
  exact ⟨fun h ↦ ⟨hD.ne_of_adj h, h⟩, fun h ↦ h.2⟩

/-- Whenever every fiber `B v` is nonempty, `H.indepBlowup B` is a blow-up of `H`. -/
theorem isBlowupOf_indepBlowup {H : Digraph V} {B : V → Type*} (hB : ∀ v : V, Nonempty (B v)) :
    (H.indepBlowup B).IsBlowupOf H := by
  refine ⟨fun v ↦ Sigma.mk v '' Set.univ, fun v ↦ (hB v).elim fun x ↦ ⟨⟨v, x⟩, x, trivial, rfl⟩,
    fun u v huv ↦ Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦
      huv (congrArg Sigma.fst (h1.trans h2.symm)),
    Set.eq_univ_iff_forall.mpr fun ⟨v, x⟩ ↦ Set.mem_iUnion.mpr ⟨v, x, trivial, rfl⟩, ?_⟩
  rintro u v _ _ ⟨x, -, rfl⟩ ⟨y, -, rfl⟩
  rfl

/-- Every blow-up `G` of any digraph `H` is loopless. -/
theorem IsBlowupOf.isLoopless {G : Digraph W} {H : Digraph V} (h : G.IsBlowupOf H) :
    G.IsLoopless := by
  obtain ⟨B, -, -, huniv, hadj⟩ := h; intro w hw
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ w); exact ((hadj hv hv).mp hw).1 rfl

/-- Any blow-up of an oriented digraph is oriented. -/
theorem IsBlowupOf.isOriented {G : Digraph W} {H : Digraph V} (h : G.IsBlowupOf H)
    (hH : H.IsOriented) : G.IsOriented := by
  obtain ⟨B, -, -, huniv, hadj⟩ := h; intro x y hxy hyx
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ x)
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ y)
  exact hH ((hadj hu hv).mp hxy).2 ((hadj hv hu).mp hyx).2

private lemma Iso.isBlowupOf_left_mp {G₁ : Digraph W₁} {G₂ : Digraph W₂} {H : Digraph V}
    (φ : G₁.Iso G₂) (h : G₁.IsBlowupOf H) : G₂.IsBlowupOf H := by
  obtain ⟨B, hne, hdisj, huniv, hadj⟩ := h
  refine ⟨fun v ↦ φ '' B v, fun v ↦ (hne v).image φ,
    fun _ _ huv ↦ Set.disjoint_image_of_injective φ.injective (hdisj huv), ?_, ?_⟩
  · rw [← Set.image_iUnion, huniv, Set.image_univ_of_surjective φ.surjective]
  · rintro u v _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; rw [φ.map_rel_iff, hadj hx hy]

/-- Digraph isomorphisms on the left factor preserve and reflect `Digraph.IsBlowupOf`. -/
theorem Iso.isBlowupOf_left {G₁ : Digraph W₁} {G₂ : Digraph W₂} {H : Digraph V} (φ : G₁.Iso G₂) :
    G₁.IsBlowupOf H ↔ G₂.IsBlowupOf H :=
  ⟨Iso.isBlowupOf_left_mp φ, Iso.isBlowupOf_left_mp φ.symm⟩

private lemma Iso.isBlowupOf_right_mp {G : Digraph W} {H₁ : Digraph V₁} {H₂ : Digraph V₂}
    (ψ : H₁.Iso H₂) (h : G.IsBlowupOf H₁) : G.IsBlowupOf H₂ := by
  obtain ⟨B, hne, hdisj, huniv, hadj⟩ := h
  refine ⟨fun v₂ ↦ B (ψ.symm v₂), fun v₂ ↦ hne (ψ.symm v₂),
    fun _ _ huv ↦ hdisj (ψ.symm.injective.ne huv), ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
    obtain ⟨v₁, hv₁⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ w)
    exact Set.mem_iUnion.mpr ⟨ψ v₁, by simpa using hv₁⟩
  · intro u₂ v₂ x y hx hy; rw [hadj hx hy, ψ.symm.injective.ne_iff, ψ.symm.map_rel_iff]

/-- Digraph isomorphisms on the right factor preserve and reflect `Digraph.IsBlowupOf`. -/
theorem Iso.isBlowupOf_right {G : Digraph W} {H₁ : Digraph V₁} {H₂ : Digraph V₂} (ψ : H₁.Iso H₂) :
    G.IsBlowupOf H₁ ↔ G.IsBlowupOf H₂ :=
  ⟨Iso.isBlowupOf_right_mp ψ, Iso.isBlowupOf_right_mp ψ.symm⟩

/-- Structural equivalence between relational and constructive independent blow-ups:
`G.IsBlowupOf H` holds if and only if `G` is isomorphic to `H.indepBlowup (fun v ↦ B v)` for some
family `B` of nonempty subsets of `W`. -/
theorem isBlowupOf_iff_exists_iso_indepBlowup {G : Digraph W} {H : Digraph V} :
    G.IsBlowupOf H ↔
      ∃ B : V → Set W, (∀ v, (B v).Nonempty) ∧ Nonempty (G.Iso (H.indepBlowup (fun v ↦ B v))) := by
  constructor
  · rintro ⟨B, hne, hdisj, huniv, hadj⟩
    have hinj : Injective (fun p : Σ v : V, B v ↦ p.2.val) := by
      intro p q hpq; change p.2.val = q.2.val at hpq
      have hveq : p.1 = q.1 := by_contra fun hne_v ↦
        Set.disjoint_left.mp (hdisj hne_v) p.2.property (by simpa only [hpq] using q.2.property)
      rcases p with ⟨u, x, hx⟩; rcases q with ⟨v, y, hy⟩; subst hveq
      exact congrArg (Sigma.mk u) (Subtype.ext hpq)
    have hsurj : Surjective (fun p : Σ v : V, B v ↦ p.2.val) := fun w ↦
      let ⟨v, hv⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ w); ⟨⟨v, ⟨w, hv⟩⟩, rfl⟩
    let ψ : (H.indepBlowup (fun v ↦ B v)).Iso G :=
      { toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
        map_rel_iff' := fun {p q} ↦ hadj p.2.property q.2.property }
    exact ⟨B, hne, ⟨ψ.symm⟩⟩
  · rintro ⟨B, hne, ⟨φ⟩⟩
    exact φ.isBlowupOf_left.mpr (isBlowupOf_indepBlowup fun v ↦ (hne v).to_subtype)

/-- If `G` is a blow-up of a loopless digraph `H`, choosing one representative in each fiber yields
a digraph embedding `H.Embedding G`. -/
theorem IsBlowupOf.nonempty_embedding {G : Digraph W} {H : Digraph V} (h : G.IsBlowupOf H)
    (hH : H.IsLoopless) : Nonempty (H.Embedding G) := by
  obtain ⟨B, hne, hdisj, -, hadj⟩ := h; choose s hs using hne
  have hinj : Injective s := fun u v huv ↦ by_contra fun hne_uv ↦
    Set.disjoint_left.mp (hdisj hne_uv) (hs u) (huv ▸ hs v)
  refine ⟨⟨⟨s, hinj⟩, fun {u v} ↦ ?_⟩⟩
  rw [Function.Embedding.coeFn_mk, hadj (hs u) (hs v)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hH.ne_of_adj h, h⟩⟩

/-- Every induced subdigraph `G.induce X` of a blow-up `G` of `H` is a blow-up of an induced
subdigraph `H.induce U` of `H`. -/
theorem IsBlowupOf.exists_induce {G : Digraph W} {H : Digraph V} (h : G.IsBlowupOf H) (X : Set W) :
    ∃ U : Set V, (G.induce X).IsBlowupOf (H.induce U) := by
  obtain ⟨B, -, hdisj, huniv, hadj⟩ := h
  let U : Set V := {v : V | (B v ∩ X).Nonempty}
  refine ⟨U, fun v ↦ Subtype.val ⁻¹' B v.val, fun v ↦ let ⟨w, hwB, hwX⟩ :=
      v.property; ⟨⟨w, hwX⟩, hwB⟩,
    fun _ _ huv ↦ Set.disjoint_left.mpr fun _ hxu hxv ↦
      Set.disjoint_left.mp (hdisj (Subtype.coe_ne_coe.mpr huv)) hxu hxv, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ x.val)
    exact Set.mem_iUnion.mpr ⟨⟨v, ⟨x.val, hv, x.property⟩⟩, hv⟩
  · intro u v x y hx hy; rw [induce_adj, hadj hx hy, Subtype.coe_ne_coe.symm, induce_adj]
end IndependentBlowups

/-! ### 3. The Weighted Half-Neighborhood Property -/

section WeightedHalfNeighborhood
variable {V W : Type*}

/-- A digraph `D` on `V` satisfies the **weighted half-neighborhood property** if for every
nonnegative integer weight `f : V → ℕ`, there exists a `2`-kernel `Q` of `D` whose closed out-image
`D.closedOutImage Q` has weight at least half the total weight of `V`. -/
def HasWeightedHalfNeighborhood (D : Digraph V) : Prop :=
  ∀ f : V → ℕ, ∃ Q : Set V, D.IsStepKernel 2 Q ∧
    ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage Q, f v : ℕ) : ℝ)

/-- Definitional unfolding of `Digraph.HasWeightedHalfNeighborhood`. -/
lemma hasWeightedHalfNeighborhood_def (D : Digraph V) :
    D.HasWeightedHalfNeighborhood =
      (∀ f : V → ℕ, ∃ Q : Set V, D.IsStepKernel 2 Q ∧
        ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage Q, f v : ℕ) : ℝ)) := rfl

/-- Characterization of `Digraph.HasWeightedHalfNeighborhood`. -/
@[grind =] theorem hasWeightedHalfNeighborhood_iff {D : Digraph V} :
    D.HasWeightedHalfNeighborhood ↔
      ∀ f : V → ℕ, ∃ Q : Set V, D.IsStepKernel 2 Q ∧
        ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage Q, f v : ℕ) : ℝ) := .rfl

/-- Every digraph on an empty vertex type satisfies the weighted half-neighborhood property. -/
@[simp] theorem hasWeightedHalfNeighborhood_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.HasWeightedHalfNeighborhood := fun f ↦ by
  have h0 : (∑ᶠ v : V, f v) = 0 := finsum_eq_zero_of_forall_eq_zero fun v ↦ isEmptyElim v
  exact ⟨∅, ⟨isStableSet_empty D, fun v ↦ isEmptyElim v⟩, by simp [h0]⟩

private lemma Iso.hasWeightedHalfNeighborhood_mp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (h : D.HasWeightedHalfNeighborhood) : E.HasWeightedHalfNeighborhood := fun g ↦ by
  obtain ⟨Q, hQ, hw⟩ := h (fun v ↦ g (φ v))
  refine ⟨φ '' Q, φ.isStepKernel_image_iff.mpr hQ, ?_⟩
  have htot : (∑ᶠ w : W, g w) = ∑ᶠ v : V, g (φ v) := (finsum_comp_equiv φ.toEquiv).symm
  have hsub : (∑ᶠ w ∈ E.closedOutImage (φ '' Q), g w) = ∑ᶠ v ∈ D.closedOutImage Q, g (φ v) := by
    rw [← φ.image_closedOutImage Q, finsum_mem_image φ.injective.injOn]
  rwa [htot, hsub]

/-- Digraph isomorphisms preserve and reflect `Digraph.HasWeightedHalfNeighborhood`. -/
theorem Iso.hasWeightedHalfNeighborhood_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.HasWeightedHalfNeighborhood ↔ E.HasWeightedHalfNeighborhood :=
  ⟨Iso.hasWeightedHalfNeighborhood_mp φ, Iso.hasWeightedHalfNeighborhood_mp φ.symm⟩

/-- Any digraph satisfying `HasWeightedHalfNeighborhood` possesses at least one `2`-kernel. -/
theorem HasWeightedHalfNeighborhood.exists_isStepKernel_two {D : Digraph V}
    (h : D.HasWeightedHalfNeighborhood) : ∃ Q : Set V, D.IsStepKernel 2 Q :=
  let ⟨Q, hQ, _⟩ := h (fun _ ↦ 0); ⟨Q, hQ⟩

/-- Unweighted specialization (`f ≡ 1`): on a finite vertex type `V`, `HasWeightedHalfNeighborhood`
yields a `2`-kernel `Q` satisfying `(Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage Q).ncard : ℝ)`. -/
theorem HasWeightedHalfNeighborhood.exists_half_card_le_closedOutImage [Finite V] {D : Digraph V}
    (h : D.HasWeightedHalfNeighborhood) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V; obtain ⟨Q, hQ, hw⟩ := h (fun _ ↦ 1)
  have htot : (∑ᶠ _ : V, (1 : ℕ)) = Nat.card V := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  have hfin := Set.toFinite (D.closedOutImage Q)
  have hsub : (∑ᶠ _ ∈ D.closedOutImage Q, (1 : ℕ)) = (D.closedOutImage Q).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin,
      Finset.sum_const, smul_eq_mul, mul_one]
  rw [htot, hsub] at hw; exact ⟨Q, hQ, hw⟩

/-- `WeightedLargeQuasiKernelConjecture` holds if and only if every loopless digraph on `Fin n`
satisfies `HasWeightedHalfNeighborhood`. -/
theorem weightedLargeQuasiKernelConjecture_iff_hasWeightedHalfNeighborhood :
    WeightedLargeQuasiKernelConjecture ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasWeightedHalfNeighborhood :=
  ⟨fun h n D hl f ↦ h n D f hl, fun h n D f hl ↦ h n D hl f⟩

/-- Universe-polymorphic `[Finite V]` equivalence between `WeightedLargeQuasiKernelConjecture` and
`HasWeightedHalfNeighborhood` on all finite loopless digraphs. -/
theorem weightedLargeQuasiKernelConjecture_iff_finite_hasWeightedHalfNeighborhood.{u} :
    WeightedLargeQuasiKernelConjecture ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → D.HasWeightedHalfNeighborhood := by
  rw [weightedLargeQuasiKernelConjecture_iff_finite.{u}]
  exact ⟨fun h V _ D hl f ↦ h V D f hl, fun h V _ D f hl ↦ h V D hl f⟩
end WeightedHalfNeighborhood

/-! ### 4. The Nguyen–Scott–Seymour Theorem for Finite Break Digraphs -/

section NguyenScottSeymour
variable {V : Type*}

private def nonadjBreakPart (D : Digraph V) (S : Set V) (u : V) : Set V :=
  {s ∈ S | s ≠ u ∧ ¬ D.Adj u s ∧ ¬ D.Adj s u}

private lemma isAcyclic_induce_nonadjBreakPart {D : Digraph V} {S : Set V} (hB : D.IsBreak S)
    (u : V) : (D.induce (nonadjBreakPart D S u)).IsAcyclic := by
  let ι : (D.induce (nonadjBreakPart D S u)).Hom (D.induce S) :=
    ⟨fun x ↦ ⟨x.val, x.property.1⟩, fun {a b} hadj ↦ by simpa only [induce_adj] using hadj⟩
  exact ι.isAcyclic_of_codomain hB.isAcyclic

private noncomputable def breakCandidate [Finite V] (D : Digraph V) (S : Set V) (u : V) : Set V :=
  insert u (Subtype.val '' (D.induce (nonadjBreakPart D S u)).acyclicKernel)

private noncomputable def breakCandidateCover [Finite V] (D : Digraph V) (S : Set V) (u : V) :
    Set V := D.closedOutImage (breakCandidate D S u)

private lemma breakCandidate_isStableSet [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) (u : V) : D.IsStableSet (breakCandidate D S u) := by
  have hker := (isAcyclic_induce_nonadjBreakPart hB u).isStepKernel_one_acyclicKernel
  obtain ⟨hJ_st, -⟩ := hker.image_val_of_induce; intro a ha b hb hab
  rcases ha with rfl | ⟨⟨x, hx⟩, hxK, rfl⟩ <;> rcases hb with rfl | ⟨⟨y, hy⟩, hyK, rfl⟩
  exacts [hB.isLoopless _ hab, hy.2.2.1 hab, hx.2.2.2 hab,
    hJ_st ⟨⟨x, hx⟩, hxK, rfl⟩ ⟨⟨y, hy⟩, hyK, rfl⟩ hab]

private lemma nonadjBreakPart_subset_breakCandidateCover [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) (u : V) :
    nonadjBreakPart D S u ⊆ breakCandidateCover D S u := by
  have hker := (isAcyclic_induce_nonadjBreakPart hB u).isStepKernel_one_acyclicKernel
  have hcov : nonadjBreakPart D S u ⊆
      D.closedOutImage (Subtype.val '' (D.induce (nonadjBreakPart D S u)).acyclicKernel) :=
    stepCovers_one_iff.mp hker.image_val_of_induce.2
  exact hcov.trans (D.closedOutImage_mono_right (Set.subset_insert u _))

private lemma self_mem_breakCandidateCover [Finite V] (D : Digraph V) (S : Set V) (u : V) :
    u ∈ breakCandidateCover D S u := D.subset_closedOutImage _ (.inl rfl)

private lemma mem_breakCandidateCover_or_symm [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) (u v : V) :
    v ∈ breakCandidateCover D S u ∨ u ∈ breakCandidateCover D S v := by
  by_cases huv_eq : u = v; · exact .inl (huv_eq ▸ self_mem_breakCandidateCover D S u)
  by_cases huv : D.Adj u v; · exact .inl (.inr ⟨u, .inl rfl, huv⟩)
  by_cases hvu : D.Adj v u; · exact .inr (.inr ⟨v, .inl rfl, hvu⟩)
  by_cases hvS : v ∈ S
  · exact .inl (nonadjBreakPart_subset_breakCandidateCover hB u ⟨hvS, Ne.symm huv_eq, huv, hvu⟩)
  by_cases huS : u ∈ S
  · exact .inr (nonadjBreakPart_subset_breakCandidateCover hB v ⟨huS, huv_eq, hvu, huv⟩)
  have hne : (⟨u, huS⟩ : (Sᶜ : Set V)) ≠ ⟨v, hvS⟩ := Subtype.coe_ne_coe.mp huv_eq
  rcases hB.isTournament.adj_or_adj hne with h1 | h2
  exacts [(huv (induce_adj.mp h1)).elim, (hvu (induce_adj.mp h2)).elim]

private def breakUncoveredDigraph [Finite V] (D : Digraph V) (S : Set V) : Digraph V where
  Adj x y := y ∉ D.closedOutImage (breakCandidateCover D S x)

private noncomputable def breakUncoveredBy [Finite V] (D : Digraph V) (S : Set V) (u : V) : Set V :=
  {v : V | u ∉ breakCandidateCover D S v}

private lemma isStepKernel_two_of_isSink_breakUncoveredDigraph [Finite V] {D : Digraph V}
    {S : Set V} (hB : D.IsBreak S) {x : V} (hsink : (breakUncoveredDigraph D S).IsSink x) :
    D.IsStepKernel 2 (breakCandidate D S x) := by
  refine ⟨breakCandidate_isStableSet hB x, ?_⟩
  have h1 : D.StepCovers 1 (breakCandidate D S x) (breakCandidateCover D S x) :=
    stepCovers_one_iff.mpr subset_rfl
  have h2 : D.StepCovers 1 (breakCandidateCover D S x) Set.univ :=
    stepCovers_one_iff.mpr fun y _ ↦ by_contra fun hy ↦ hsink y hy
  exact h1.trans h2

private lemma insert_subset_breakUncoveredBy_of_adj [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) {x y : V} (hxy : (breakUncoveredDigraph D S).Adj x y) :
    insert x (breakUncoveredBy D S x) ⊆ breakUncoveredBy D S y := by
  rintro w (rfl | hxw)
  · exact fun hyx ↦ hxy (D.subset_closedOutImage _ hyx)
  · intro hyw
    have hwx : w ∈ breakCandidateCover D S x :=
      (mem_breakCandidateCover_or_symm hB x w).resolve_right hxw
    have hex : ∃ z ∈ breakCandidate D S w, z = y ∨ D.Adj z y := by
      rcases hyw with hyK | ⟨z, hzK, hzy⟩; exacts [⟨y, hyK, .inl rfl⟩, ⟨z, hzK, .inr hzy⟩]
    obtain ⟨z, hzK, hzy⟩ := hex
    have hz_cov : z ∈ breakCandidateCover D S x := by
      rcases hzK with rfl | ⟨⟨s, hs⟩, hsK, rfl⟩
      · exact hwx
      · have hs_mem_Kw : s ∈ breakCandidate D S w := .inr ⟨⟨s, hs⟩, hsK, rfl⟩
        have hsx_ne : s ≠ x := fun heq ↦ hxw (D.subset_closedOutImage _ (heq ▸ hs_mem_Kw))
        have hnsx : ¬ D.Adj s x := fun hadj ↦ hxw (.inr ⟨s, hs_mem_Kw, hadj⟩)
        by_cases hxs : D.Adj x s
        · exact .inr ⟨x, .inl rfl, hxs⟩
        · exact nonadjBreakPart_subset_breakCandidateCover hB x ⟨hs.1, hsx_ne, hxs, hnsx⟩
    rcases hzy with rfl | hzy
    exacts [hxy (D.subset_closedOutImage _ hz_cov), hxy (.inr ⟨z, hz_cov, hzy⟩)]

private lemma ncard_breakUncoveredBy_lt_of_adj [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) {x y : V} (hxy : (breakUncoveredDigraph D S).Adj x y) :
    (breakUncoveredBy D S x).ncard < (breakUncoveredBy D S y).ncard := by
  have hsub := insert_subset_breakUncoveredBy_of_adj hB hxy
  have hx_not : x ∉ breakUncoveredBy D S x := fun hx ↦ hx (self_mem_breakCandidateCover D S x)
  have hssub : breakUncoveredBy D S x ⊂ breakUncoveredBy D S y :=
    ⟨(Set.subset_insert x _).trans hsub, fun hyx ↦ hx_not (hyx (hsub (.inl rfl)))⟩
  exact Set.ncard_lt_ncard hssub (Set.toFinite _)

private lemma isAcyclic_breakUncoveredDigraph [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) : (breakUncoveredDigraph D S).IsAcyclic := by
  have hlt : ∀ {x y : V}, TransGen (breakUncoveredDigraph D S).Adj x y →
      (breakUncoveredBy D S x).ncard < (breakUncoveredBy D S y).ncard := by
    intro x y hxy; induction hxy with
    | single hadj => exact ncard_breakUncoveredBy_lt_of_adj hB hadj
    | tail _ hadj ih => exact ih.trans (ncard_breakUncoveredBy_lt_of_adj hB hadj)
  exact fun v hvv ↦ Nat.lt_irrefl _ (hlt hvv)

private lemma breakUncoveredBy_subset_of_reflTransGen [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) {x y : V} (hxy : ReflTransGen (breakUncoveredDigraph D S).Adj x y) :
    breakUncoveredBy D S x ⊆ breakUncoveredBy D S y := by
  induction hxy with
  | refl => exact subset_rfl
  | tail _ hadj ih =>
    exact ih.trans ((Set.subset_insert _ _).trans (insert_subset_breakUncoveredBy_of_adj hB hadj))

/-- **Nguyen–Scott–Seymour theorem** (break form): every finite digraph `D` admitting a break `S`
satisfies `HasWeightedHalfNeighborhood`. -/
theorem IsBreak.hasWeightedHalfNeighborhood [Finite V] {D : Digraph V} {S : Set V}
    (hB : D.IsBreak S) : D.HasWeightedHalfNeighborhood := by
  by_cases hne : Nonempty V
  · let _ : Fintype V := Fintype.ofFinite V
    classical
    let U := breakUncoveredDigraph D S
    have hU_acyc : U.IsAcyclic := isAcyclic_breakUncoveredDigraph hB
    have hex_sink : ∀ x : V, ∃ w : V, U.IsSink w ∧ ReflTransGen U.Adj x w := fun x ↦ by
      let R : Set V := {w : V | ReflTransGen U.Adj x w}
      have hR_ne : Nonempty R := ⟨⟨x, .refl⟩⟩
      obtain ⟨w₀, hw₀⟩ := (hU_acyc.induce R).exists_isSink
      refine ⟨w₀.val, fun z hgz ↦ hw₀ ⟨z, w₀.property.tail hgz⟩ (induce_adj.mpr hgz), w₀.property⟩
    choose g hg_sink hg_reach using hex_sink
    have hdom : ∀ x z : V,
        z ∈ breakCandidateCover D S (g x) ∨ x ∈ breakCandidateCover D S (g z) := fun x z ↦ by
      by_contra hnot
      push Not at hnot
      obtain ⟨hzx, hxz⟩ := hnot
      have h1 : g x ∈ breakUncoveredBy D S (g z) :=
        breakUncoveredBy_subset_of_reflTransGen hB (hg_reach z) hzx
      have h2 : g z ∈ breakUncoveredBy D S (g x) :=
        breakUncoveredBy_subset_of_reflTransGen hB (hg_reach x) hxz
      exact (mem_breakCandidateCover_or_symm hB (g x) (g z)).elim h1 h2
    intro f
    let W : V → ℕ := fun u ↦ ∑ z ∈ Finset.univ.filter (· ∈ breakCandidateCover D S (g u)), f z
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
    let M : ℕ := ∑ x : V, f x
    have hsq : M * M ≤ 2 * (M * W x₀) := by
      calc
        M * M = ∑ x : V, ∑ z : V, f x * f z := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
        _ ≤ ∑ x : V, ∑ z : V,
              ((if z ∈ breakCandidateCover D S (g x) then f x * f z else 0) +
                (if x ∈ breakCandidateCover D S (g z) then f x * f z else 0)) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
          rcases hdom x z with hzx | hxz
          · simp [hzx]
          · simp [hxz]
        _ = (∑ x : V, ∑ z : V, if z ∈ breakCandidateCover D S (g x) then f x * f z else 0) +
              (∑ x : V, ∑ z : V, if x ∈ breakCandidateCover D S (g z) then f x * f z else 0) := by
          simp_rw [Finset.sum_add_distrib]
        _ = (∑ x : V, f x * W x) + (∑ z : V, f z * W z) := by
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_filter]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            simp_rw [Nat.mul_comm (f _) (f z)]
            rw [Finset.mul_sum, Finset.sum_filter]
        _ = 2 * ∑ x : V, f x * W x := (Nat.two_mul _).symm
        _ ≤ 2 * ∑ x : V, f x * W x₀ :=
          Nat.mul_le_mul_left 2
            (Finset.sum_le_sum fun x hx ↦ Nat.mul_le_mul_left (f x) (hx₀ x hx))
        _ = 2 * (M * W x₀) := by rw [← Finset.sum_mul]
    have hM_le : M ≤ 2 * W x₀ := by
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · rw [hM0]; exact Nat.zero_le _
      · exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_left_comm] using hsq) hMpos
    have htot_eq : (∑ᶠ v : V, f v) = M := finsum_eq_sum_of_fintype f
    have hfin := Set.toFinite (breakCandidateCover D S (g x₀))
    have hsub_eq : (∑ᶠ v ∈ breakCandidateCover D S (g x₀), f v) = W x₀ := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp
    have hreal : ((∑ᶠ v : V, f v : ℕ) : ℝ) ≤
        2 * ((∑ᶠ v ∈ D.closedOutImage (breakCandidate D S (g x₀)), f v : ℕ) : ℝ) := by
      change ((∑ᶠ v : V, f v : ℕ) : ℝ) ≤
        2 * ((∑ᶠ v ∈ breakCandidateCover D S (g x₀), f v : ℕ) : ℝ)
      rw [htot_eq, hsub_eq]
      exact_mod_cast hM_le
    exact ⟨breakCandidate D S (g x₀),
      isStepKernel_two_of_isSink_breakUncoveredDigraph hB (hg_sink x₀), by linarith⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    exact hasWeightedHalfNeighborhood_of_isEmpty D

/-- **Nguyen–Scott–Seymour theorem**: every finite break digraph satisfies the weighted
half-neighborhood property. -/
theorem IsBreakDigraph.hasWeightedHalfNeighborhood [Finite V] {D : Digraph V}
    (hD : D.IsBreakDigraph) : D.HasWeightedHalfNeighborhood :=
  let ⟨_, hS⟩ := hD; hS.hasWeightedHalfNeighborhood

/-- Every finite break digraph admits a `2`-kernel whose closed out-image contains at least half
the vertices of `D`. -/
theorem IsBreakDigraph.exists_half_card_le_closedOutImage [Finite V] {D : Digraph V}
    (hD : D.IsBreakDigraph) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage Q).ncard : ℝ) :=
  hD.hasWeightedHalfNeighborhood.exists_half_card_le_closedOutImage

end NguyenScottSeymour

/-! ### 5. Preservation of Weighted Half-Neighborhoods Under Blow-Ups -/

section BlowupPreservation
variable {V W : Type*}

private lemma finsum_biUnion_parts [Fintype V] [Fintype W]
    {B : V → Set W} [∀ v, DecidablePred (· ∈ B v)] (hdisj : Pairwise (Disjoint on B))
    (f : W → ℕ) (A : Set V) [DecidablePred (· ∈ A)] :
    (∑ v ∈ Finset.univ.filter (· ∈ A), ∑ w ∈ Finset.univ.filter (· ∈ B v), f w) =
      ∑ w ∈ Finset.univ.filter (fun w ↦ ∃ v ∈ A, w ∈ B v), f w := by
  classical
  let SA : Finset V := Finset.univ.filter (· ∈ A)
  let P : V → Finset W := fun v ↦ Finset.univ.filter (· ∈ B v)
  have hpdisj : (SA : Set V).PairwiseDisjoint P := fun u _ v _ huv ↦
    Finset.disjoint_filter.mpr fun w _ hwu hwv ↦ Set.disjoint_left.mp (hdisj huv) hwu hwv
  rw [← Finset.sum_biUnion hpdisj]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp [SA, P]

/-- Nonempty independent-set blow-ups preserve `HasWeightedHalfNeighborhood` across finite vertex
types. -/
theorem HasWeightedHalfNeighborhood.of_isBlowupOf [Finite V] [Finite W] {H : Digraph V}
    {G : Digraph W} (hGH : G.IsBlowupOf H) (hH : H.HasWeightedHalfNeighborhood) :
    G.HasWeightedHalfNeighborhood := by
  obtain ⟨B, hB_ne, hB_disj, hB_univ, hB_adj⟩ := hGH
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  classical
  intro f
  let F : V → ℕ := fun v ↦ ∑ w ∈ Finset.univ.filter (· ∈ B v), f w
  obtain ⟨QH, hQH, hwH⟩ := hH F
  let QG : Set W := ⋃ v ∈ QH, B v
  have hQG_st : G.IsStableSet QG := by
    intro x hx y hy hxy
    obtain ⟨u, huQ, hxB⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hvQ, hyB⟩ := Set.mem_iUnion₂.mp hy
    exact hQH.isStableSet huQ hvQ ((hB_adj hxB hyB).mp hxy).2
  have hQG_cov : G.StepCovers 2 QG Set.univ := by
    rw [stepCovers_two_iff]
    intro y _
    obtain ⟨w, hyB⟩ := Set.mem_iUnion.mp (hB_univ ▸ Set.mem_univ y)
    rcases (stepCovers_two_iff.mp hQH.stepCovers) w (Set.mem_univ w) with
      hwQ | ⟨v, hvQ, hvw⟩ | ⟨v, hvQ, u, hvu, huw⟩
    · exact .inl (Set.mem_iUnion₂.mpr ⟨w, hwQ, hyB⟩)
    · by_cases hvw_eq : v = w
      · exact .inl (Set.mem_iUnion₂.mpr ⟨w, hvw_eq ▸ hvQ, hyB⟩)
      · obtain ⟨x, hxB⟩ := hB_ne v
        exact .inr (.inl ⟨x, Set.mem_iUnion₂.mpr ⟨v, hvQ, hxB⟩, (hB_adj hxB hyB).mpr ⟨hvw_eq, hvw⟩⟩)
    · have hvu_ne : v ≠ u := fun heq ↦ hQH.isStableSet hvQ hvQ (heq ▸ hvu)
      by_cases huw_eq : u = w
      · subst huw_eq
        obtain ⟨x, hxB⟩ := hB_ne v
        exact .inr (.inl ⟨x, Set.mem_iUnion₂.mpr ⟨v, hvQ, hxB⟩, (hB_adj hxB hyB).mpr ⟨hvu_ne, hvu⟩⟩)
      · obtain ⟨x, hxB⟩ := hB_ne v
        obtain ⟨z, hzB⟩ := hB_ne u
        exact .inr (.inr ⟨x, Set.mem_iUnion₂.mpr ⟨v, hvQ, hxB⟩, z,
          (hB_adj hxB hzB).mpr ⟨hvu_ne, hvu⟩, (hB_adj hzB hyB).mpr ⟨huw_eq, huw⟩⟩)
  have hclosed_eq : G.closedOutImage QG = ⋃ w ∈ H.closedOutImage QH, B w := by
    ext y
    obtain ⟨w, hyB⟩ := Set.mem_iUnion.mp (hB_univ ▸ Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro (hyQ | ⟨x, hxQ, hxy⟩)
      · obtain ⟨v, hvQ, hyv⟩ := Set.mem_iUnion₂.mp hyQ
        have hvw : v = w := by_contra fun hne ↦ Set.disjoint_left.mp (hB_disj hne) hyv hyB
        exact ⟨w, .inl (hvw ▸ hvQ), hyB⟩
      · obtain ⟨v, hvQ, hxv⟩ := Set.mem_iUnion₂.mp hxQ
        exact ⟨w, .inr ⟨v, hvQ, ((hB_adj hxv hyB).mp hxy).2⟩, hyB⟩
    · rintro ⟨w', hw'C, hyw'⟩
      have hww' : w' = w := by_contra fun hne ↦ Set.disjoint_left.mp (hB_disj hne) hyw' hyB
      subst hww'
      rcases hw'C with hw'Q | ⟨v, hvQ, hvw'⟩
      · exact .inl (Set.mem_iUnion₂.mpr ⟨w', hw'Q, hyB⟩)
      · by_cases hvw_eq : v = w'
        · exact .inl (Set.mem_iUnion₂.mpr ⟨w', hvw_eq ▸ hvQ, hyB⟩)
        · obtain ⟨x, hxB⟩ := hB_ne v
          exact .inr ⟨x, Set.mem_iUnion₂.mpr ⟨v, hvQ, hxB⟩, (hB_adj hxB hyB).mpr ⟨hvw_eq, hvw'⟩⟩
  have htot_eq : (∑ᶠ v : V, F v) = ∑ᶠ w : W, f w := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hb := finsum_biUnion_parts hB_disj f Set.univ
    simp only [Set.mem_univ, Finset.filter_true_of_mem, implies_true, true_and] at hb
    rw [hb]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w
    simpa using Set.mem_iUnion.mp (hB_univ ▸ Set.mem_univ w)
  have hsub_eq : (∑ᶠ v ∈ H.closedOutImage QH, F v) = ∑ᶠ w ∈ G.closedOutImage QG, f w := by
    have hfinH := Set.toFinite (H.closedOutImage QH)
    have hfinG := Set.toFinite (G.closedOutImage QG)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfinH, finsum_mem_eq_finite_toFinset_sum _ hfinG]
    have htoH : hfinH.toFinset = Finset.univ.filter (· ∈ H.closedOutImage QH) := by ext; simp
    have htoG : hfinG.toFinset =
        Finset.univ.filter (fun w ↦ ∃ v ∈ H.closedOutImage QH, w ∈ B v) := by
      ext w
      simp [hclosed_eq]
    rw [htoH, htoG]
    exact finsum_biUnion_parts hB_disj f (H.closedOutImage QH)
  rw [htot_eq, hsub_eq] at hwH
  exact ⟨QG, ⟨hQG_st, hQG_cov⟩, hwH⟩

/-- Constructive independent blow-ups by finite nonempty fibers preserve
`HasWeightedHalfNeighborhood`. -/
theorem HasWeightedHalfNeighborhood.indepBlowup [Finite V] {H : Digraph V} (B : V → Type*)
    [∀ v, Finite (B v)] [∀ v, Nonempty (B v)] (hH : H.HasWeightedHalfNeighborhood) :
    (H.indepBlowup B).HasWeightedHalfNeighborhood :=
  hH.of_isBlowupOf (isBlowupOf_indepBlowup inferInstance)

/-- Every finite nonempty independent blow-up of a finite break digraph satisfies the weighted
half-neighborhood property. -/
theorem IsBreakDigraph.hasWeightedHalfNeighborhood_of_isBlowupOf [Finite V] [Finite W]
    {H : Digraph V} {G : Digraph W} (hH : H.IsBreakDigraph) (hGH : G.IsBlowupOf H) :
    G.HasWeightedHalfNeighborhood :=
  hH.hasWeightedHalfNeighborhood.of_isBlowupOf hGH

end BlowupPreservation

/-! ### 6. Break Small Quasi-Kernel Conjecture and Sharpness Witnesses -/

section BreakConjectureAndWitnesses

/-- Digraph isomorphisms preserve and reflect source-freeness. -/
theorem Iso.isSourceFree_iff {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsSourceFree ↔ E.IsSourceFree := by
  rw [← isSinkFree_reverse_iff, ← isSinkFree_reverse_iff]
  exact φ.reverse.isSinkFree_iff

/-- **Break Small Quasi-Kernel Conjecture**: every source-free break digraph `D` on `Fin n`
admits a `2`-kernel `K` of cardinality at most `n / 2`. -/
def BreakSmallQuasiKernelConjecture : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsBreakDigraph → D.IsSourceFree →
    ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2

/-- Definitional unfolding of `Digraph.BreakSmallQuasiKernelConjecture`. -/
lemma breakSmallQuasiKernelConjecture_def :
    BreakSmallQuasiKernelConjecture =
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsBreakDigraph → D.IsSourceFree →
        ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2 := rfl

/-- Characterization of `Digraph.BreakSmallQuasiKernelConjecture`. -/
@[grind =] theorem breakSmallQuasiKernelConjecture_iff :
    BreakSmallQuasiKernelConjecture ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsBreakDigraph → D.IsSourceFree →
        ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2 := .rfl

private noncomputable def equivFinNatCardLocal (V : Type*) [Finite V] : V ≃ Fin (Nat.card V) :=
  let _ : Fintype V := Fintype.ofFinite V
  Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

/-- Universe-polymorphic `[Finite V]` equivalence for `BreakSmallQuasiKernelConjecture`. -/
theorem breakSmallQuasiKernelConjecture_iff_finite.{u} :
    BreakSmallQuasiKernelConjecture ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsBreakDigraph → D.IsSourceFree →
        ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  refine ⟨fun h V _ D hB hsf ↦ ?_, fun h n D hB hsf ↦ ?_⟩
  · let e := equivFinNatCardLocal V
    let φ := D.isoMapEquiv e
    obtain ⟨K', hK', hc⟩ := h (Nat.card V) (D.mapEquiv e) (φ.isBreakDigraph_iff.mp hB)
      (φ.isSourceFree_iff.mp hsf)
    refine ⟨φ.symm '' K', (Iso.isStepKernel_image_iff φ.symm).mpr hK', ?_⟩
    rwa [Set.ncard_image_of_injective _ φ.symm.injective]
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let φ := D.isoMapEquiv e
    obtain ⟨K', hK', hc⟩ := h (ULift.{u} (Fin n)) (D.mapEquiv e) (φ.isBreakDigraph_iff.mp hB)
      (φ.isSourceFree_iff.mp hsf)
    refine ⟨φ.symm '' K', (Iso.isStepKernel_image_iff φ.symm).mpr hK', ?_⟩
    simpa [Set.ncard_image_of_injective _ φ.symm.injective] using hc

/-- `SmallQuasiKernelConjecture` implies `BreakSmallQuasiKernelConjecture`. -/
theorem SmallQuasiKernelConjecture.breakSmallQuasiKernelConjecture
    (h : SmallQuasiKernelConjecture) : BreakSmallQuasiKernelConjecture :=
  fun n D hB hsf ↦ h n D hB.isLoopless hsf

/-- The `3`-vertex inward star on `Fin 3` with arcs `0 → 2` and `1 → 2`, serving as a source-bearing
break digraph witness whose every `2`-kernel has cardinality at least `2 > 3 / 2`. -/
def inStarBreakFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∨ u = 1) ∧ v = 2

/-- Definitional unfolding of `Digraph.inStarBreakFinThree`. -/
lemma inStarBreakFinThree_def :
    inStarBreakFinThree = ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩ := rfl

/-- Adjacency characterization in `Digraph.inStarBreakFinThree`. -/
@[simp, grind =] theorem inStarBreakFinThree_adj (u v : Fin 3) :
    inStarBreakFinThree.Adj u v ↔ (u = 0 ∨ u = 1) ∧ v = 2 := .rfl

/-- `{0, 1}` is a break of `inStarBreakFinThree` (with singleton tournament complement `{2}`). -/
theorem isBreak_inStarBreakFinThree :
    inStarBreakFinThree.IsBreak ({0, 1} : Set (Fin 3)) := by
  have hor : inStarBreakFinThree.IsOriented := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨hor, ?_, ?_⟩
  · have hbot : inStarBreakFinThree.induce ({0, 1} : Set (Fin 3)) = ⊥ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      fin_cases a <;> fin_cases b <;> simp_all
    rw [hbot]
    exact isAcyclic_bot
  · rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hor.isLoopless.induce _, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
    have hne : a ≠ b := Subtype.coe_ne_coe.mpr hab
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    fin_cases a <;> fin_cases b <;> simp_all

/-- `inStarBreakFinThree` is a break digraph. -/
theorem isBreakDigraph_inStarBreakFinThree : inStarBreakFinThree.IsBreakDigraph :=
  isBreak_inStarBreakFinThree.isBreakDigraph

/-- Every `2`-kernel `K` of `inStarBreakFinThree` contains both sources `0` and `1` and therefore
satisfies `(3 : ℝ) / 2 < (K.ncard : ℝ)`. -/
theorem half_lt_ncard_of_isStepKernel_two_inStarBreakFinThree {K : Set (Fin 3)}
    (hK : inStarBreakFinThree.IsStepKernel 2 K) :
    (3 : ℝ) / 2 < (K.ncard : ℝ) := by
  have hsrc0 : inStarBreakFinThree.IsSource 0 := fun u hu ↦ absurd hu.2 (by decide)
  have hsrc1 : inStarBreakFinThree.IsSource 1 := fun u hu ↦ absurd hu.2 (by decide)
  have hsub : ({0, 1} : Set (Fin 3)) ⊆ K := by
    rintro x (rfl | rfl)
    exacts [hK.mem_of_isSource hsrc0, hK.mem_of_isSource hsrc1]
  have hle : 2 ≤ K.ncard := by
    have hp : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
    exact hp ▸ Set.ncard_le_ncard hsub (Set.toFinite K)
  have hcast : (2 : ℝ) ≤ (K.ncard : ℝ) := by exact_mod_cast hle
  linarith

/-- **Sharpness of `IsSourceFree` in `BreakSmallQuasiKernelConjecture`**: omitting the source-free
hypothesis refutes the `n / 2` quasi-kernel bound on finite break digraphs. -/
theorem not_forall_breakDigraph_ncard_le_half :
    ¬ ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsBreakDigraph →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  intro hall
  obtain ⟨K, hK, hle⟩ := hall 3 inStarBreakFinThree isBreakDigraph_inStarBreakFinThree
  have hlt := half_lt_ncard_of_isStepKernel_two_inStarBreakFinThree hK
  norm_num at hle
  linarith

/-- Concrete `4`-vertex source-free break digraph with cyclic `3`-tournament `{0, 1, 2}`, singleton
acyclic break `{3}`, and cross-arcs `0 → 3` and `3 → 1`, which is neither acyclic nor a tournament.
-/
def breakWitnessFinFour : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1)

/-- Definitional unfolding of `Digraph.breakWitnessFinFour`. -/
lemma breakWitnessFinFour_def :
    breakWitnessFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization in `Digraph.breakWitnessFinFour`. -/
@[simp, grind =] theorem breakWitnessFinFour_adj (u v : Fin 4) :
    breakWitnessFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := .rfl

/-- `{3}` is a break of `breakWitnessFinFour` (with cyclic `3`-tournament complement `{0, 1, 2}`).
-/
theorem isBreak_breakWitnessFinFour :
    breakWitnessFinFour.IsBreak ({3} : Set (Fin 4)) := by
  have hor : breakWitnessFinFour.IsOriented := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨hor, ?_, ?_⟩
  · have : Subsingleton (({3} : Set (Fin 4)) : Type) :=
      ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
    exact isAcyclic_of_subsingleton_of_isLoopless (hor.isLoopless.induce _)
  · rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hor.isLoopless.induce _, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
    have hne : a ≠ b := Subtype.coe_ne_coe.mpr hab
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha hb
    simp only [induce_adj]
    fin_cases a <;> fin_cases b <;> simp_all

/-- `breakWitnessFinFour` is a break digraph. -/
theorem isBreakDigraph_breakWitnessFinFour : breakWitnessFinFour.IsBreakDigraph :=
  isBreak_breakWitnessFinFour.isBreakDigraph

/-- `breakWitnessFinFour` is source-free (every vertex has positive indegree). -/
theorem isSourceFree_breakWitnessFinFour : breakWitnessFinFour.IsSourceFree := by
  rw [isSourceFree_iff]
  intro v
  fin_cases v
  exacts [⟨2, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]

/-- `breakWitnessFinFour` is not acyclic (witnessed by `0 → 1 → 2 → 0`). -/
theorem not_isAcyclic_breakWitnessFinFour : ¬ breakWitnessFinFour.IsAcyclic := by
  intro hacyc
  have h01 : breakWitnessFinFour.Adj 0 1 := by simp
  have h12 : breakWitnessFinFour.Adj 1 2 := by simp
  have h20 : breakWitnessFinFour.Adj 2 0 := by simp
  exact hacyc 0 (((TransGen.single h01).tail h12).tail h20)

/-- `breakWitnessFinFour` is not a tournament (`2` and `3` are nonadjacent in both directions). -/
theorem not_isTournament_breakWitnessFinFour : ¬ breakWitnessFinFour.IsTournament := by
  intro hT
  rcases hT.adj_or_adj (by decide : (2 : Fin 4) ≠ 3) with h23 | h32
  · simp at h23
  · simp at h32

/-- `breakWitnessFinFour` satisfies the weighted half-neighborhood property. -/
theorem hasWeightedHalfNeighborhood_breakWitnessFinFour :
    breakWitnessFinFour.HasWeightedHalfNeighborhood :=
  isBreakDigraph_breakWitnessFinFour.hasWeightedHalfNeighborhood

/-- On `breakWitnessFinFour`, `{0}` is a `2`-kernel of cardinality `1 ≤ 4 / 2` whose closed
out-image `{0, 1, 3}` has cardinality `3 ≥ 4 / 2`. -/
theorem isStepKernel_two_breakWitnessFinFour_singleton_zero :
    breakWitnessFinFour.IsStepKernel 2 ({0} : Set (Fin 4)) ∧
      ({0} : Set (Fin 4)).ncard = 1 ∧
      (breakWitnessFinFour.closedOutImage ({0} : Set (Fin 4))).ncard = 3 := by
  refine ⟨⟨isBreakDigraph_breakWitnessFinFour.isLoopless.isStableSet_singleton 0,
    stepCovers_two_iff.mpr fun y _ ↦ ?_⟩, Set.ncard_singleton 0, ?_⟩
  · fin_cases y
    exacts [.inl rfl, .inr (.inl ⟨0, rfl, by simp⟩),
      .inr (.inr ⟨0, rfl, 1, by simp, by simp⟩), .inr (.inl ⟨0, rfl, by simp⟩)]
  · have heq : breakWitnessFinFour.closedOutImage ({0} : Set (Fin 4)) =
        ((({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))) := by
      ext v
      fin_cases v <;> simp
    rw [heq, Set.ncard_coe_finset]
    decide

end BreakConjectureAndWitnesses

end Digraph
