module

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Hypergraph.Defs

/-!
# Generalized Quadrangles, Ovoids, Spreads, and the Godsil–Royle Dichotomy

Finite generalized quadrangles $\mathrm{GQ}(s, t)$ modeled directly on indexed block families
`blocks : L → Finset P`, collinearity graphs (via `Hypergraph.primalGraph`), canonical
`Configuration` line carriers (`BlockIncidence.Line`), partial-linear and tactical configuration
bridges, clique and degree characterizations, point and line counting formulas, the Godsil–Royle
endomorphism dichotomy, ovoids, spreads, point–line dualities (via `Configuration.Iso`), Butler's
odd ovoid-intersection coloring obstruction, and the Glynn–Butler bound.

## Main declarations

- `BlockIncidence.pointPencil`, `BlockIncidence.Collinear`, `BlockIncidence.toHypergraph`,
  `BlockIncidence.collinearityGraph`, `BlockIncidence.Line`, `BlockIncidence.IsOvoid`,
  `BlockIncidence.IsSpread`, `BlockIncidence.ButlerOddOvoidInter`,
  `BlockIncidence.GlynnButlerOvoidBound`, `BlockIncidence.Duality`: incidence pencils, hypergraphs,
  primal collinearity graphs, canonical `Configuration` line carriers, ovoids, spreads,
  intersection predicates, and `Configuration.Iso` point–line dualities on `blocks : L → Finset P`.
- `IsGeneralizedQuadrangle`, `BlockIncidence.gridTwoGQLines`, `BlockIncidence.gridTwoGQDuality`:
  `Prop`-valued mixin class for generalized quadrangles of order $(s, t)$ and the
  $(2 \times 2)$-grid witness on `Bool × Bool` with both diagonal ovoids and horizontal row spread.
- `IsGeneralizedQuadrangle.partialLinear_of_isGeneralizedQuadrangle`,
  `IsGeneralizedQuadrangle.isTactical`, `IsGeneralizedQuadrangle.cliqueNum_collinearityGraph_eq`,
  `IsGeneralizedQuadrangle.isNClique_collinearityGraph_iff`,
  `IsGeneralizedQuadrangle.isRegularOfDegree_collinearityGraph`,
  `IsGeneralizedQuadrangle.natCard_points_eq`, `IsGeneralizedQuadrangle.card_points_eq`,
  `IsGeneralizedQuadrangle.card_lines_eq`,
  `IsGeneralizedQuadrangle.bijective_or_exists_image_eq_lines`: partial-linear and tactical
  bridges, clique number, degree regularity, point/line cardinalities, and the Godsil–Royle
  endomorphism dichotomy.
- `BlockIncidence.Duality.isOvoid_map_iff_isSpread`,
  `BlockIncidence.Duality.isSpread_map_iff_isOvoid`, `BlockIncidence.Duality.ovoidEquivSpread`,
  `BlockIncidence.Duality.spreadEquivOvoid`, `BlockIncidence.Duality.ncard_image_inter_eq`,
  `BlockIncidence.Duality.forall_ncard_ovoid_inter_le_iff_spread`,
  `BlockIncidence.not_exists_ovoid_partition_of_butlerOddOvoidInter`: bundled duality bijections
  between ovoids and spreads, pairwise intersection transfer, and Butler's odd ovoid-intersection
  obstruction to ovoid partitions.
-/

@[expose] public section

private lemma hom_injOn_of_isClique {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ →g Δ) {s : Set V} (hs : Γ.IsClique s) : Set.InjOn f s := by
  intro _ hx _ hy hxy; by_contra hne; exact (f.map_adj (hs hx hy hne)).ne hxy

private lemma hom_isNClique_image {V W : Type*} [DecidableEq W]
    {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ →g Δ) {n : ℕ} {s : Finset V}
    (hs : Γ.IsNClique n s) : Δ.IsNClique n (s.image f) := by
  refine ⟨?_, by rw [Finset.card_image_of_injOn (hom_injOn_of_isClique f hs.isClique), hs.card_eq]⟩
  rw [Finset.coe_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact f.map_adj (hs.isClique hx hy (ne_of_apply_ne f hne))

namespace BlockIncidence
variable {P L : Type*}

/-- Point-pencil of `blocks : L → Finset P` at `x ∈ P`: all lines `l ∈ L` containing `x`. -/
noncomputable def pointPencil [Fintype L] (blocks : L → Finset P) (x : P) : Finset L :=
  @Finset.filter L (fun l ↦ x ∈ blocks l) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `BlockIncidence.pointPencil`. -/
lemma pointPencil_def [Fintype L] (blocks : L → Finset P) (x : P) :
    pointPencil blocks x =
      @Finset.filter L (fun l ↦ x ∈ blocks l) (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

/-- A line index `l` lies in `BlockIncidence.pointPencil blocks x` iff `x ∈ blocks l`. -/
@[simp, grind =] lemma mem_pointPencil [Fintype L] (blocks : L → Finset P) {x : P} {l : L} :
    l ∈ pointPencil blocks x ↔ x ∈ blocks l := by simp [pointPencil_def]

/-- Indicator-sum formula for `(pointPencil blocks x).card`. -/
lemma card_pointPencil_eq_sum_ite [Fintype L] (blocks : L → Finset P) (x : P)
    [DecidablePred (fun l ↦ x ∈ blocks l)] :
    (pointPencil blocks x).card = ∑ l : L, if x ∈ blocks l then 1 else 0 := by
  rw [← Finset.card_filter]; congr 1; ext l; simp

/-- Two points `x, y ∈ P` are collinear under `blocks : L → Finset P` if they share a block. -/
def Collinear (blocks : L → Finset P) (x y : P) : Prop := ∃ l : L, x ∈ blocks l ∧ y ∈ blocks l

/-- Characterization of `BlockIncidence.Collinear` as existence of a common block. -/
@[simp, grind =] lemma collinear_iff (blocks : L → Finset P) (x y : P) :
    Collinear blocks x y ↔ ∃ l : L, x ∈ blocks l ∧ y ∈ blocks l := Iff.rfl

/-- Symmetry of `Collinear blocks`. -/
lemma Collinear.symm {blocks : L → Finset P} {x y : P} (h : Collinear blocks x y) :
    Collinear blocks y x := let ⟨l, hx, hy⟩ := h; ⟨l, hy, hx⟩

/-- Commutativity equivalence for `Collinear blocks`. -/
lemma collinear_comm (blocks : L → Finset P) (x y : P) :
    Collinear blocks x y ↔ Collinear blocks y x := ⟨Collinear.symm, Collinear.symm⟩

/-- Undirected `Hypergraph P` on `Set.univ` whose hyperedges are the blocks `blocks l`. -/
def toHypergraph (blocks : L → Finset P) : Hypergraph P where
  vertexSet := Set.univ
  edgeSet := Set.range (fun l : L ↦ (blocks l : Set P))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `BlockIncidence.toHypergraph blocks` is `Set.univ`. -/
@[simp] lemma toHypergraph_vertexSet (blocks : L → Finset P) :
    (toHypergraph blocks).vertexSet = Set.univ := rfl

/-- The edge set of `BlockIncidence.toHypergraph blocks` is the range of coerced blocks. -/
@[simp] lemma toHypergraph_edgeSet (blocks : L → Finset P) :
    (toHypergraph blocks).edgeSet = Set.range (fun l : L ↦ (blocks l : Set P)) := rfl

/-- Definitional unfolding of `BlockIncidence.toHypergraph`. -/
lemma toHypergraph_def (blocks : L → Finset P) :
    toHypergraph blocks = { vertexSet := Set.univ
                            edgeSet := Set.range (fun l : L ↦ (blocks l : Set P))
                            subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- Two points are adjacent in `BlockIncidence.toHypergraph blocks` iff they are distinct and
collinear. -/
@[simp, grind =] lemma toHypergraph_adj (blocks : L → Finset P) (x y : P) :
    (toHypergraph blocks).Adj x y ↔ x ≠ y ∧ Collinear blocks x y := by simp [Hypergraph.Adj]

/-- Collinearity graph on `P`, realized as the primal graph of `toHypergraph blocks`. -/
def collinearityGraph (blocks : L → Finset P) : SimpleGraph P :=
  (toHypergraph blocks).primalGraph

/-- Definitional unfolding of `BlockIncidence.collinearityGraph`. -/
lemma collinearityGraph_def (blocks : L → Finset P) :
    collinearityGraph blocks = (toHypergraph blocks).primalGraph := rfl

/-- Two points are adjacent in `BlockIncidence.collinearityGraph blocks` iff they are distinct and
collinear. -/
@[simp, grind =] lemma collinearityGraph_adj (blocks : L → Finset P) (x y : P) :
    (collinearityGraph blocks).Adj x y ↔ x ≠ y ∧ Collinear blocks x y := by
  simp [collinearityGraph_def]

/-- Every block `blocks l` forms a clique in `collinearityGraph blocks`. -/
lemma isClique_blocks (blocks : L → Finset P) (l : L) :
    (collinearityGraph blocks).IsClique (blocks l : Set P) :=
  fun _ hx _ hy hne ↦ (collinearityGraph_adj blocks _ _).mpr ⟨hne, l, hx, hy⟩

/-- Canonical `Configuration` line carrier for an indexed block family `blocks : L → Finset P`:
a line `l` with index `l.index : L` contains `x : P` iff `x ∈ blocks l.index`. -/
structure Line {P L : Type*} (blocks : L → Finset P) where
  /-- Underlying block index in `L`. -/
  index : L

namespace Line

/-- Two lines in `BlockIncidence.Line blocks` are equal if their underlying indices agree. -/
@[ext (iff := false)]
theorem ext {blocks : L → Finset P} {x y : Line blocks} (h : x.index = y.index) : x = y := by
  cases x; cases y; cases h; rfl

/-- Two lines in `BlockIncidence.Line blocks` are equal iff their underlying indices agree. -/
theorem ext_iff {blocks : L → Finset P} {x y : Line blocks} : x = y ↔ x.index = y.index :=
  ⟨congrArg Line.index, Line.ext⟩

/-- Canonical equivalence between `Line blocks` and its index type `L`. -/
def equiv (blocks : L → Finset P) : Line blocks ≃ L :=
  ⟨Line.index, fun l ↦ ⟨l⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `BlockIncidence.Line.equiv`. -/
lemma equiv_def (blocks : L → Finset P) :
    Line.equiv blocks = ⟨Line.index, fun l ↦ ⟨l⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward evaluation of `BlockIncidence.Line.equiv` extracts `Line.index`. -/
@[simp, grind =] lemma equiv_apply {blocks : L → Finset P} (l : Line blocks) :
    Line.equiv blocks l = l.index := rfl

/-- Inverse evaluation of `BlockIncidence.Line.equiv` wraps an index in `Line.mk`. -/
@[simp, grind =] lemma equiv_symm_apply (blocks : L → Finset P) (l : L) :
    (Line.equiv blocks).symm l = ⟨l⟩ := rfl

/-- `DecidableEq` structure on `Line blocks` induced by `[DecidableEq L]`. -/
instance instDecidableEq [DecidableEq L] {blocks : L → Finset P} :
    DecidableEq (Line blocks) :=
  fun a b ↦ decidable_of_iff (a.index = b.index) Line.ext_iff.symm

/-- `Fintype` structure on `Line blocks` induced by `[Fintype L]`. -/
instance instFintype [Fintype L] {blocks : L → Finset P} : Fintype (Line blocks) :=
  Fintype.ofEquiv L (Line.equiv blocks).symm

/-- `Finite` structure on `Line blocks` induced by `[Finite L]`. -/
instance instFinite [Finite L] {blocks : L → Finset P} : Finite (Line blocks) :=
  Finite.of_equiv L (Line.equiv blocks).symm

/-- `Nontrivial` structure on `Line blocks` induced by `[Nontrivial L]`. -/
instance instNontrivial [Nontrivial L] {blocks : L → Finset P} : Nontrivial (Line blocks) :=
  (Line.equiv blocks).nontrivial

/-- Canonical point–line incidence on `Line blocks`: `x ∈ l` iff `x ∈ blocks l.index`. -/
instance instMembership {blocks : L → Finset P} : Membership P (Line blocks) :=
  ⟨fun l x ↦ x ∈ blocks l.index⟩

/-- Point-line membership `x ∈ l` on `BlockIncidence.Line blocks` unfolds to
`x ∈ blocks l.index`. -/
@[simp, grind =] lemma mem_iff {blocks : L → Finset P} {x : P} {l : Line blocks} :
    x ∈ l ↔ x ∈ blocks l.index := Iff.rfl

/-- Decidable point–line incidence on `Line blocks` under `[DecidableEq P]`. -/
instance instDecidableMem [DecidableEq P] {blocks : L → Finset P} (x : P) (l : Line blocks) :
    Decidable (x ∈ l) :=
  inferInstanceAs (Decidable (x ∈ blocks l.index))

/-- `Nat.card (BlockIncidence.Line blocks)` equals `Nat.card L`. -/
@[simp, grind =] lemma card_eq (blocks : L → Finset P) :
    Nat.card (Line blocks) = Nat.card L :=
  Nat.card_congr (Line.equiv blocks)

/-- `Fintype.card (BlockIncidence.Line blocks)` equals `Fintype.card L`. -/
@[simp, grind =] lemma fintypeCard_eq [Fintype L] (blocks : L → Finset P) :
    Fintype.card (Line blocks) = Fintype.card L :=
  Fintype.card_congr (Line.equiv blocks)

/-- Point degree in `(P, Line blocks)` equals `(pointPencil blocks x).card`. -/
@[simp, grind =] lemma lineCount_eq [Fintype L] (blocks : L → Finset P) (x : P) :
    Configuration.lineCount (Line blocks) x = (pointPencil blocks x).card := by
  classical
  rw [Configuration.lineCount, Nat.card_eq_fintype_card]
  let e : {l : Line blocks // x ∈ l} ≃ {l : L // l ∈ pointPencil blocks x} :=
    ⟨fun l ↦ ⟨l.val.index, (mem_pointPencil blocks).mpr l.property⟩,
      fun l ↦ ⟨⟨l.val⟩, (mem_pointPencil blocks).mp l.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- Line degree in `(P, Line blocks)` equals `(blocks l.index).card`. -/
@[simp, grind =] lemma pointCount_eq {blocks : L → Finset P} (l : Line blocks) :
    Configuration.pointCount P l = (blocks l.index).card := by
  rw [Configuration.pointCount]
  have e : {x : P // x ∈ l} ≃ {x : P // x ∈ blocks l.index} := Equiv.refl _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Line

/-- An ovoid of `blocks : L → Finset P` is a finite point set meeting every block in a unique
point. -/
def IsOvoid (blocks : L → Finset P) (O : Finset P) : Prop := ∀ l : L, ∃! x : P, x ∈ O ∧ x ∈ blocks l

/-- Characterization of `BlockIncidence.IsOvoid` as meeting every block in a unique point. -/
@[simp, grind =] lemma isOvoid_iff (blocks : L → Finset P) (O : Finset P) :
    IsOvoid blocks O ↔ ∀ l : L, ∃! x : P, x ∈ O ∧ x ∈ blocks l := Iff.rfl

/-- Under `[DecidableEq P]`, `IsOvoid blocks O` is equivalent to `∀ l, (O ∩ blocks l).card = 1`. -/
lemma isOvoid_iff_card [DecidableEq P] (blocks : L → Finset P) (O : Finset P) :
    IsOvoid blocks O ↔ ∀ l : L, (O ∩ blocks l).card = 1 := by
  refine forall_congr' fun l ↦ ?_
  rw [Finset.card_eq_one]
  exact ⟨fun ⟨x, hx, huniq⟩ ↦ ⟨x, Finset.ext fun y ↦
      ⟨fun hy ↦ Finset.mem_singleton.mpr (huniq y (Finset.mem_inter.mp hy)),
        fun hy ↦ Finset.mem_inter.mpr ((Finset.mem_singleton.mp hy) ▸ hx)⟩⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x),
      fun y hy ↦ Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr hy)⟩⟩

/-- Decidability of `IsOvoid blocks` when `[Fintype L]` and `[DecidableEq P]`. -/
instance instDecidablePredIsOvoid [Fintype L] [DecidableEq P] (blocks : L → Finset P) :
    DecidablePred (IsOvoid blocks) :=
  fun O ↦ decidable_of_iff (∀ l : L, (O ∩ blocks l).card = 1) (isOvoid_iff_card blocks O).symm

/-- A spread of `blocks : L → Finset P` is a finite set of lines whose blocks partition `P`. -/
def IsSpread (blocks : L → Finset P) (S : Finset L) : Prop :=
  ∀ x : P, ∃! l : L, l ∈ S ∧ x ∈ blocks l

/-- Characterization of `BlockIncidence.IsSpread` as covering every point by a unique line in
`S`. -/
@[simp, grind =] lemma isSpread_iff (blocks : L → Finset P) (S : Finset L) :
    IsSpread blocks S ↔ ∀ x : P, ∃! l : L, l ∈ S ∧ x ∈ blocks l := Iff.rfl

/-- Butler's odd ovoid-intersection property: any two ovoids intersect in an odd number of
points. -/
def ButlerOddOvoidInter (blocks : L → Finset P) : Prop :=
  ∀ ⦃O₁ O₂ : Finset P⦄, IsOvoid blocks O₁ → IsOvoid blocks O₂ →
    Odd ((O₁ : Set P) ∩ (O₂ : Set P)).ncard

/-- Characterization of `BlockIncidence.ButlerOddOvoidInter` via `Set.ncard`. -/
@[simp, grind =] lemma butlerOddOvoidInter_iff (blocks : L → Finset P) :
    ButlerOddOvoidInter blocks ↔ ∀ ⦃O₁ O₂ : Finset P⦄, IsOvoid blocks O₁ → IsOvoid blocks O₂ →
      Odd ((O₁ : Set P) ∩ (O₂ : Set P)).ncard := Iff.rfl

/-- Under `[DecidableEq P]`, `ButlerOddOvoidInter blocks` is equivalent to odd `(O₁ ∩ O₂).card`. -/
lemma butlerOddOvoidInter_iff_card [DecidableEq P] (blocks : L → Finset P) :
    ButlerOddOvoidInter blocks ↔
      ∀ ⦃O₁ O₂ : Finset P⦄, IsOvoid blocks O₁ → IsOvoid blocks O₂ → Odd (O₁ ∩ O₂).card := by
  refine forall₄_congr fun O₁ O₂ _ _ ↦ ?_; rw [← Finset.coe_inter, Set.ncard_coe_finset]

/-- Glynn–Butler ovoid-intersection bound at `q`: distinct ovoids share at most `q(q - 1)/2`
points. -/
def GlynnButlerOvoidBound (blocks : L → Finset P) (q : ℕ) : Prop :=
  ∀ ⦃O₁ O₂ : Finset P⦄, IsOvoid blocks O₁ → IsOvoid blocks O₂ → O₁ ≠ O₂ →
    ((O₁ : Set P) ∩ (O₂ : Set P)).ncard ≤ q * (q - 1) / 2

/-- Characterization of `BlockIncidence.GlynnButlerOvoidBound` via `Set.ncard`. -/
@[simp, grind =] lemma glynnButlerOvoidBound_iff (blocks : L → Finset P) (q : ℕ) :
    GlynnButlerOvoidBound blocks q ↔ ∀ ⦃O₁ O₂ : Finset P⦄, IsOvoid blocks O₁ → IsOvoid blocks O₂ →
      O₁ ≠ O₂ → ((O₁ : Set P) ∩ (O₂ : Set P)).ncard ≤ q * (q - 1) / 2 := Iff.rfl

/-- `Finset.card` characterization of `GlynnButlerOvoidBound blocks q` under `[DecidableEq P]`. -/
lemma glynnButlerOvoidBound_iff_card [DecidableEq P] (blocks : L → Finset P) (q : ℕ) :
    GlynnButlerOvoidBound blocks q ↔ ∀ ⦃O₁ O₂ : Finset P⦄, IsOvoid blocks O₁ → IsOvoid blocks O₂ →
      O₁ ≠ O₂ → (O₁ ∩ O₂).card ≤ q * (q - 1) / 2 := by
  refine forall₄_congr fun O₁ O₂ _ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← Finset.coe_inter, Set.ncard_coe_finset]

/-- Bundled incidence-preserving point–line duality of `blocks : L → Finset P`, realized as a
`Configuration.Iso` correlation between `(P, Line blocks)` and its dual configuration. -/
abbrev Duality (blocks : L → Finset P) : Type _ :=
  @Configuration.Iso P (Line blocks) (Configuration.Dual (Line blocks)) (Configuration.Dual P)
    Line.instMembership (Configuration.instMembershipDual P (Line blocks))

/-- Construct a `Duality blocks` from explicit bijections `P ≃ L` and `L ≃ P` preserving and
reflecting block incidence. -/
def Duality.mkOfEquivs {blocks : L → Finset P} (pointToLine : P ≃ L) (lineToPoint : L ≃ P)
    (mem_iff : ∀ (x : P) (l : L), x ∈ blocks l ↔ lineToPoint l ∈ blocks (pointToLine x)) :
    Duality blocks :=
  @Configuration.Iso.mk P (Line blocks) (Configuration.Dual (Line blocks)) (Configuration.Dual P)
    Line.instMembership (Configuration.instMembershipDual P (Line blocks))
    (pointToLine.trans ((Line.equiv blocks).symm.trans Configuration.Dual.toDual))
    ((Line.equiv blocks).trans (lineToPoint.trans Configuration.Dual.toDual))
    (fun {p l} ↦ (mem_iff p l.index).symm)

/-- Definitional unfolding of `BlockIncidence.Duality.mkOfEquivs`. -/
lemma Duality.mkOfEquivs_def {blocks : L → Finset P} (pointToLine : P ≃ L) (lineToPoint : L ≃ P)
    (mem_iff : ∀ (x : P) (l : L), x ∈ blocks l ↔ lineToPoint l ∈ blocks (pointToLine x)) :
    Duality.mkOfEquivs pointToLine lineToPoint mem_iff =
      @Configuration.Iso.mk P (Line blocks) (Configuration.Dual (Line blocks))
        (Configuration.Dual P) Line.instMembership
        (Configuration.instMembershipDual P (Line blocks))
        (pointToLine.trans ((Line.equiv blocks).symm.trans Configuration.Dual.toDual))
        ((Line.equiv blocks).trans (lineToPoint.trans Configuration.Dual.toDual))
        (fun {p l} ↦ (mem_iff p l.index).symm) := rfl

/-- Underlying bijection `P ≃ L` mapping points to line indices under `δ : Duality blocks`. -/
def Duality.pointToLine {blocks : L → Finset P} (δ : Duality blocks) : P ≃ L :=
  (@Configuration.Iso.pointEquiv _ _ _ _ _ (Configuration.instMembershipDual P (Line blocks))
    δ).trans (Configuration.Dual.ofDual.trans (Line.equiv blocks))

/-- Definitional unfolding of `BlockIncidence.Duality.pointToLine`. -/
lemma Duality.pointToLine_def {blocks : L → Finset P} (δ : Duality blocks) :
    Duality.pointToLine δ =
      (@Configuration.Iso.pointEquiv _ _ _ _ _ (Configuration.instMembershipDual P (Line blocks))
        δ).trans (Configuration.Dual.ofDual.trans (Line.equiv blocks)) := rfl

/-- Underlying bijection `L ≃ P` mapping line indices to points under `δ : Duality blocks`. -/
def Duality.lineToPoint {blocks : L → Finset P} (δ : Duality blocks) : L ≃ P :=
  (Line.equiv blocks).symm.trans
    ((@Configuration.Iso.lineEquiv _ _ _ _ _ (Configuration.instMembershipDual P (Line blocks))
      δ).trans Configuration.Dual.ofDual)

/-- Definitional unfolding of `BlockIncidence.Duality.lineToPoint`. -/
lemma Duality.lineToPoint_def {blocks : L → Finset P} (δ : Duality blocks) :
    Duality.lineToPoint δ =
      (Line.equiv blocks).symm.trans
        ((@Configuration.Iso.lineEquiv _ _ _ _ _ (Configuration.instMembershipDual P (Line blocks))
          δ).trans Configuration.Dual.ofDual) := rfl

/-- Incidence preservation and reflection of `δ : Duality blocks` in terms of `blocks`. -/
lemma Duality.mem_blocks_iff {blocks : L → Finset P} (δ : Duality blocks) (x : P) (l : L) :
    x ∈ blocks l ↔ Duality.lineToPoint δ l ∈ blocks (Duality.pointToLine δ x) :=
  (@Configuration.Iso.mem_iff _ _ _ _ _ (Configuration.instMembershipDual P (Line blocks))
    δ x ⟨l⟩).symm

/-- The point-to-line bijection of `BlockIncidence.Duality.mkOfEquivs` is the supplied
`pointToLine`. -/
@[simp, grind =] lemma Duality.pointToLine_mkOfEquivs {blocks : L → Finset P}
    (pointToLine : P ≃ L) (lineToPoint : L ≃ P)
    (mem_iff : ∀ (x : P) (l : L), x ∈ blocks l ↔ lineToPoint l ∈ blocks (pointToLine x)) :
    Duality.pointToLine (Duality.mkOfEquivs pointToLine lineToPoint mem_iff) = pointToLine := by
  ext; rfl

/-- The line-to-point bijection of `BlockIncidence.Duality.mkOfEquivs` is the supplied
`lineToPoint`. -/
@[simp, grind =] lemma Duality.lineToPoint_mkOfEquivs {blocks : L → Finset P}
    (pointToLine : P ≃ L) (lineToPoint : L ≃ P)
    (mem_iff : ∀ (x : P) (l : L), x ∈ blocks l ↔ lineToPoint l ∈ blocks (pointToLine x)) :
    Duality.lineToPoint (Duality.mkOfEquivs pointToLine lineToPoint mem_iff) = lineToPoint := by
  ext; rfl

/-- Inverse duality obtained by inverting and swapping `pointToLine` and `lineToPoint`. -/
def Duality.inv {blocks : L → Finset P} (δ : Duality blocks) : Duality blocks :=
  Duality.mkOfEquivs (Duality.lineToPoint δ).symm (Duality.pointToLine δ).symm fun x l ↦ by
    simpa using
      (Duality.mem_blocks_iff δ ((Duality.pointToLine δ).symm l)
        ((Duality.lineToPoint δ).symm x)).symm

/-- Definitional unfolding of `BlockIncidence.Duality.inv`. -/
lemma Duality.inv_def {blocks : L → Finset P} (δ : Duality blocks) :
    Duality.inv δ =
      Duality.mkOfEquivs (Duality.lineToPoint δ).symm (Duality.pointToLine δ).symm (fun x l ↦ by
        simpa using (Duality.mem_blocks_iff δ ((Duality.pointToLine δ).symm l)
          ((Duality.lineToPoint δ).symm x)).symm) := rfl

/-- The point-to-line bijection of `BlockIncidence.Duality.inv δ` is
`(Duality.lineToPoint δ).symm`. -/
@[simp, grind =] lemma Duality.pointToLine_inv {blocks : L → Finset P} (δ : Duality blocks) :
    Duality.pointToLine (Duality.inv δ) = (Duality.lineToPoint δ).symm :=
  Duality.pointToLine_mkOfEquivs _ _ _

/-- The line-to-point bijection of `BlockIncidence.Duality.inv δ` is
`(Duality.pointToLine δ).symm`. -/
@[simp, grind =] lemma Duality.lineToPoint_inv {blocks : L → Finset P} (δ : Duality blocks) :
    Duality.lineToPoint (Duality.inv δ) = (Duality.pointToLine δ).symm :=
  Duality.lineToPoint_mkOfEquivs _ _ _

/-- `BlockIncidence.Duality.inv` is involutive. -/
@[simp, grind =] lemma Duality.inv_inv {blocks : L → Finset P} (δ : Duality blocks) :
    Duality.inv (Duality.inv δ) = δ := by
  let _ : Membership (Configuration.Dual (Line blocks)) (Configuration.Dual P) :=
    Configuration.instMembershipDual P (Line blocks)
  ext x
  · change Configuration.Dual.toDual (⟨Duality.pointToLine (Duality.inv (Duality.inv δ)) x⟩ :
        Line blocks) = δ.pointEquiv x
    rw [Duality.pointToLine_inv, Duality.lineToPoint_inv, Equiv.symm_symm]
    rfl
  · change Configuration.Dual.toDual (Duality.lineToPoint (Duality.inv (Duality.inv δ)) x.index) =
      δ.lineEquiv x
    rw [Duality.lineToPoint_inv, Duality.pointToLine_inv, Equiv.symm_symm]
    rfl

/-- Off-line star of `y` outside `blocks l₀`: points `x ≠ y` on lines `l ≠ l₀` through `y`. -/
noncomputable def offLineStar [Fintype L] (blocks : L → Finset P) (l₀ : L) (y : P) : Finset P :=
  by classical exact ((pointPencil blocks y).erase l₀).biUnion (fun l ↦ (blocks l).erase y)

/-- Membership characterization for `BlockIncidence.offLineStar`. -/
@[simp, grind =] lemma mem_offLineStar [Fintype L] (blocks : L → Finset P) (l₀ : L) (y x : P) :
    x ∈ offLineStar blocks l₀ y ↔ ∃ l : L, (l ≠ l₀ ∧ y ∈ blocks l) ∧ x ≠ y ∧ x ∈ blocks l := by
  classical simp [offLineStar]

private lemma not_collinear_of_ne_of_apply_eq {blocks : L → Finset P}
    (f : collinearityGraph blocks →g collinearityGraph blocks) {x y : P} (hxy : x ≠ y)
    (hfxy : f x = f y) : ¬ Collinear blocks x y := fun hcol ↦ by
  have hadj := f.map_adj ((collinearityGraph_adj blocks _ _).mpr ⟨hxy, hcol⟩)
  rw [hfxy] at hadj; exact (collinearityGraph blocks).loopless.irrefl (f y) hadj

/-- Every independent set of `collinearityGraph blocks` meets each block in at most one point. -/
lemma card_inter_line_le_one_of_isIndepSet [DecidableEq P] {blocks : L → Finset P} {I : Finset P}
    (hI : (collinearityGraph blocks).IsIndepSet (I : Set P)) (l : L) :
    (I ∩ blocks l).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro x y hx hy; by_contra hxy
  rw [Finset.mem_inter] at hx hy
  exact hI hx.1 hy.1 hxy ((collinearityGraph_adj blocks _ _).mpr ⟨hxy, l, hx.2, hy.2⟩)

/-- Every ovoid of `blocks` is an independent set in `collinearityGraph blocks`. -/
lemma isIndepSet_of_isOvoid {blocks : L → Finset P} {O : Finset P} (hO : IsOvoid blocks O) :
    (collinearityGraph blocks).IsIndepSet (O : Set P) := fun _ hx _ hy hxy hadj ↦
  let ⟨_, l, hxl, hyl⟩ := (collinearityGraph_adj blocks _ _).mp hadj
  hxy ((hO l).unique ⟨hx, hxl⟩ ⟨hy, hyl⟩)

/-- Under a point–line duality `δ`, `S` is a spread iff its `Duality.lineToPoint`-image is an
ovoid. -/
theorem Duality.isOvoid_map_iff_isSpread {blocks : L → Finset P} (δ : Duality blocks)
    (S : Finset L) :
    IsOvoid blocks (S.map (Duality.lineToPoint δ).toEmbedding) ↔ IsSpread blocks S := by
  classical
  rw [isOvoid_iff_card, isSpread_iff]
  have hcard_eq (x : P) :
      ((S.map (Duality.lineToPoint δ).toEmbedding) ∩ blocks (Duality.pointToLine δ x)).card =
      (S.filter (fun l ↦ x ∈ blocks l)).card := by
    have him : (S.map (Duality.lineToPoint δ).toEmbedding) ∩ blocks (Duality.pointToLine δ x) =
        (S.filter (fun l ↦ x ∈ blocks l)).map (Duality.lineToPoint δ).toEmbedding := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter]
      constructor
      · rintro ⟨⟨l, hlS, rfl⟩, hy⟩
        exact ⟨l, ⟨hlS, (Duality.mem_blocks_iff δ x l).mpr hy⟩, rfl⟩
      · rintro ⟨l, ⟨hlS, hxl⟩, rfl⟩
        exact ⟨⟨l, hlS, rfl⟩, (Duality.mem_blocks_iff δ x l).mp hxl⟩
    rw [him, Finset.card_map]
  constructor
  · intro hov x
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp
      ((hcard_eq x).symm.trans (hov (Duality.pointToLine δ x)))
    have hmem : l ∈ S.filter (fun m ↦ x ∈ blocks m) := hl ▸ Finset.mem_singleton_self l
    rw [Finset.mem_filter] at hmem
    exact ⟨l, hmem, fun m hm ↦ Finset.mem_singleton.mp (hl ▸ Finset.mem_filter.mpr hm)⟩
  · intro hS l'
    rw [← (Duality.pointToLine δ).apply_symm_apply l', hcard_eq, Finset.card_eq_one]
    obtain ⟨l, hl, huniq⟩ := hS ((Duality.pointToLine δ).symm l')
    exact ⟨l, Finset.ext fun m ↦ by
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hm ↦ huniq m hm, fun hm ↦ hm ▸ hl⟩⟩

/-- Under a point–line duality `δ`, `O` is an ovoid iff its `Duality.pointToLine`-image is a
spread. -/
theorem Duality.isSpread_map_iff_isOvoid {blocks : L → Finset P} (δ : Duality blocks)
    (O : Finset P) :
    IsSpread blocks (O.map (Duality.pointToLine δ).toEmbedding) ↔ IsOvoid blocks O := by
  have h := Duality.isOvoid_map_iff_isSpread (Duality.inv δ)
    (O.map (Duality.pointToLine δ).toEmbedding)
  have hmap :
      (O.map (Duality.pointToLine δ).toEmbedding).map
        (Duality.lineToPoint (Duality.inv δ)).toEmbedding = O := by
    ext x; simp
  rwa [hmap, iff_comm] at h

/-- Set-level ovoid predicate: `O : Set P` is coerced from an ovoid `F : Finset P` of `blocks`. -/
def IsOvoid.set (blocks : L → Finset P) (O : Set P) : Prop :=
  ∃ F : Finset P, IsOvoid blocks F ∧ (F : Set P) = O

/-- Propositional equality unfolding `BlockIncidence.IsOvoid.set`. -/
lemma isOvoid_set_def (blocks : L → Finset P) (O : Set P) :
    IsOvoid.set blocks O = ∃ F : Finset P, IsOvoid blocks F ∧ (F : Set P) = O := rfl

/-- Characterization of `BlockIncidence.IsOvoid.set` as coercion of a finite ovoid. -/
@[simp, grind =] lemma isOvoid_set_iff (blocks : L → Finset P) (O : Set P) :
    IsOvoid.set blocks O ↔ ∃ F : Finset P, IsOvoid blocks F ∧ (F : Set P) = O := Iff.rfl

/-- Set-level spread predicate: `S : Set L` is coerced from a spread `F : Finset L` of `blocks`. -/
def IsSpread.set (blocks : L → Finset P) (S : Set L) : Prop :=
  ∃ F : Finset L, IsSpread blocks F ∧ (F : Set L) = S

/-- Propositional equality unfolding `BlockIncidence.IsSpread.set`. -/
lemma isSpread_set_def (blocks : L → Finset P) (S : Set L) :
    IsSpread.set blocks S = ∃ F : Finset L, IsSpread blocks F ∧ (F : Set L) = S := rfl

/-- Characterization of `BlockIncidence.IsSpread.set` as coercion of a finite spread. -/
@[simp, grind =] lemma isSpread_set_iff (blocks : L → Finset P) (S : Set L) :
    IsSpread.set blocks S ↔ ∃ F : Finset L, IsSpread blocks F ∧ (F : Set L) = S := Iff.rfl

/-- Bundled `Finset`-level bijection mapping ovoids of `blocks` to spreads via
`Duality.pointToLine δ`. -/
def Duality.finsetOvoidEquivSpread {blocks : L → Finset P} (δ : Duality blocks) :
    {O : Finset P // IsOvoid blocks O} ≃ {S : Finset L // IsSpread blocks S} where
  toFun O := ⟨O.val.map (Duality.pointToLine δ).toEmbedding,
    (Duality.isSpread_map_iff_isOvoid δ O.val).mpr O.property⟩
  invFun S := ⟨S.val.map (Duality.pointToLine δ).symm.toEmbedding, by
    simpa only [← Duality.lineToPoint_inv δ] using
      (Duality.isOvoid_map_iff_isSpread (Duality.inv δ) S.val).mpr S.property⟩
  left_inv _ := Subtype.ext (by ext; simp)
  right_inv _ := Subtype.ext (by ext; simp)

/-- Forward evaluation of `BlockIncidence.Duality.finsetOvoidEquivSpread` on underlying finsets. -/
@[simp, grind =] lemma Duality.coe_finsetOvoidEquivSpread_apply {blocks : L → Finset P}
    (δ : Duality blocks) (O : {O : Finset P // IsOvoid blocks O}) :
    (Duality.finsetOvoidEquivSpread δ O : Finset L) =
      O.val.map (Duality.pointToLine δ).toEmbedding := rfl

/-- Inverse evaluation of `BlockIncidence.Duality.finsetOvoidEquivSpread` on underlying finsets. -/
@[simp, grind =] lemma Duality.coe_finsetOvoidEquivSpread_symm_apply {blocks : L → Finset P}
    (δ : Duality blocks) (S : {S : Finset L // IsSpread blocks S}) :
    ((Duality.finsetOvoidEquivSpread δ).symm S : Finset P) =
      S.val.map (Duality.pointToLine δ).symm.toEmbedding := rfl

/-- Bundled `Finset`-level bijection mapping spreads of `blocks` to ovoids via
`Duality.lineToPoint δ`. -/
def Duality.finsetSpreadEquivOvoid {blocks : L → Finset P} (δ : Duality blocks) :
    {S : Finset L // IsSpread blocks S} ≃ {O : Finset P // IsOvoid blocks O} :=
  (Duality.finsetOvoidEquivSpread (Duality.inv δ)).symm

/-- Forward evaluation of `BlockIncidence.Duality.finsetSpreadEquivOvoid` on underlying finsets. -/
@[simp, grind =] lemma Duality.coe_finsetSpreadEquivOvoid_apply {blocks : L → Finset P}
    (δ : Duality blocks) (S : {S : Finset L // IsSpread blocks S}) :
    (Duality.finsetSpreadEquivOvoid δ S : Finset P) =
      S.val.map (Duality.lineToPoint δ).toEmbedding := by
  simp [Duality.finsetSpreadEquivOvoid]

/-- Inverse evaluation of `BlockIncidence.Duality.finsetSpreadEquivOvoid` on underlying finsets. -/
@[simp, grind =] lemma Duality.coe_finsetSpreadEquivOvoid_symm_apply {blocks : L → Finset P}
    (δ : Duality blocks) (O : {O : Finset P // IsOvoid blocks O}) :
    ((Duality.finsetSpreadEquivOvoid δ).symm O : Finset L) =
      O.val.map (Duality.lineToPoint δ).symm.toEmbedding := by
  simp [Duality.finsetSpreadEquivOvoid]

/-- Bundled `Set`-level bijection mapping ovoids of `blocks` to spreads via
`Duality.pointToLine δ`. -/
def Duality.ovoidEquivSpread {blocks : L → Finset P} (δ : Duality blocks) :
    {O : Set P // IsOvoid.set blocks O} ≃ {S : Set L // IsSpread.set blocks S} where
  toFun O := ⟨Duality.pointToLine δ '' O.val, let ⟨F, hF, hEq⟩ := O.property
    ⟨F.map (Duality.pointToLine δ).toEmbedding, (Duality.isSpread_map_iff_isOvoid δ F).mpr hF,
      by simp [Finset.coe_map, hEq]⟩⟩
  invFun S := ⟨(Duality.pointToLine δ).symm '' S.val, let ⟨F, hF, hEq⟩ := S.property
    ⟨F.map (Duality.pointToLine δ).symm.toEmbedding, by
        simpa only [← Duality.lineToPoint_inv δ] using
          (Duality.isOvoid_map_iff_isSpread (Duality.inv δ) F).mpr hF,
      by simp [Finset.coe_map, hEq]⟩⟩
  left_inv _ := Subtype.ext (by ext; simp)
  right_inv _ := Subtype.ext (by ext; simp)

/-- Forward evaluation of `BlockIncidence.Duality.ovoidEquivSpread` on underlying sets. -/
@[simp, grind =] lemma Duality.ovoidEquivSpread_apply {blocks : L → Finset P} (δ : Duality blocks)
    (O : {O : Set P // IsOvoid.set blocks O}) :
    (Duality.ovoidEquivSpread δ O : Set L) = Duality.pointToLine δ '' O.val := rfl

/-- Inverse evaluation of `BlockIncidence.Duality.ovoidEquivSpread` on underlying sets. -/
@[simp, grind =] lemma Duality.ovoidEquivSpread_symm_apply {blocks : L → Finset P}
    (δ : Duality blocks) (S : {S : Set L // IsSpread.set blocks S}) :
    ((Duality.ovoidEquivSpread δ).symm S : Set P) = (Duality.pointToLine δ).symm '' S.val := rfl

/-- Bundled `Set`-level bijection mapping spreads of `blocks` to ovoids via
`Duality.lineToPoint δ`. -/
def Duality.spreadEquivOvoid {blocks : L → Finset P} (δ : Duality blocks) :
    {S : Set L // IsSpread.set blocks S} ≃ {O : Set P // IsOvoid.set blocks O} :=
  (Duality.ovoidEquivSpread (Duality.inv δ)).symm

/-- Forward evaluation of `BlockIncidence.Duality.spreadEquivOvoid` on underlying sets. -/
@[simp, grind =] lemma Duality.spreadEquivOvoid_apply {blocks : L → Finset P} (δ : Duality blocks)
    (S : {S : Set L // IsSpread.set blocks S}) :
    (Duality.spreadEquivOvoid δ S : Set P) = Duality.lineToPoint δ '' S.val := by
  simp [Duality.spreadEquivOvoid]

/-- Inverse evaluation of `BlockIncidence.Duality.spreadEquivOvoid` on underlying sets. -/
@[simp, grind =] lemma Duality.spreadEquivOvoid_symm_apply {blocks : L → Finset P}
    (δ : Duality blocks) (O : {O : Set P // IsOvoid.set blocks O}) :
    ((Duality.spreadEquivOvoid δ).symm O : Set L) = (Duality.lineToPoint δ).symm '' O.val := by
  simp [Duality.spreadEquivOvoid]

/-- A point–line duality `δ` preserves pairwise intersection `Set.ncard` of point sets under
`Duality.pointToLine δ`. -/
theorem Duality.ncard_image_inter_eq {blocks : L → Finset P} (δ : Duality blocks) (A B : Set P) :
    ((Duality.pointToLine δ '' A) ∩ (Duality.pointToLine δ '' B)).ncard = (A ∩ B).ncard := by
  rw [← Set.image_inter (Duality.pointToLine δ).injective,
    Set.ncard_image_of_injective _ (Duality.pointToLine δ).injective]

/-- A point–line duality `δ` preserves pairwise intersection `Set.ncard` of finite point sets
mapped along `Duality.pointToLine δ`. -/
theorem Duality.ncard_map_pointToLine_inter_eq {blocks : L → Finset P} (δ : Duality blocks)
    (O₁ O₂ : Finset P) :
    (((O₁.map (Duality.pointToLine δ).toEmbedding : Finset L) : Set L) ∩
      (O₂.map (Duality.pointToLine δ).toEmbedding : Set L)).ncard =
      ((O₁ : Set P) ∩ (O₂ : Set P)).ncard := by
  simpa [Finset.coe_map] using Duality.ncard_image_inter_eq δ (O₁ : Set P) (O₂ : Set P)

/-- A point–line duality `δ` transfers pairwise intersection upper bounds `m` between distinct
ovoids and distinct spreads of `blocks`. -/
theorem Duality.forall_ncard_ovoid_inter_le_iff_spread {blocks : L → Finset P}
    (δ : Duality blocks) (m : ℕ) :
    (∀ ⦃O₁ O₂ : Finset P⦄, IsOvoid blocks O₁ → IsOvoid blocks O₂ → O₁ ≠ O₂ →
      ((O₁ : Set P) ∩ (O₂ : Set P)).ncard ≤ m) ↔
    (∀ ⦃S₁ S₂ : Finset L⦄, IsSpread blocks S₁ → IsSpread blocks S₂ → S₁ ≠ S₂ →
      ((S₁ : Set L) ∩ (S₂ : Set L)).ncard ≤ m) := by
  constructor
  · intro hov S₁ S₂ hS₁ hS₂ hne
    let O₁ := (Duality.finsetOvoidEquivSpread δ).symm ⟨S₁, hS₁⟩
    let O₂ := (Duality.finsetOvoidEquivSpread δ).symm ⟨S₂, hS₂⟩
    have hneO : O₁.val ≠ O₂.val := fun h ↦ hne (congrArg Subtype.val
      ((Duality.finsetOvoidEquivSpread δ).symm.injective (Subtype.ext h)))
    have heq₁ : O₁.val.map (Duality.pointToLine δ).toEmbedding = S₁ :=
      congrArg Subtype.val ((Duality.finsetOvoidEquivSpread δ).apply_symm_apply ⟨S₁, hS₁⟩)
    have heq₂ : O₂.val.map (Duality.pointToLine δ).toEmbedding = S₂ :=
      congrArg Subtype.val ((Duality.finsetOvoidEquivSpread δ).apply_symm_apply ⟨S₂, hS₂⟩)
    rw [← heq₁, ← heq₂, Duality.ncard_map_pointToLine_inter_eq δ]
    exact hov O₁.property O₂.property hneO
  · intro hsp O₁ O₂ hO₁ hO₂ hne
    let S₁ := Duality.finsetOvoidEquivSpread δ ⟨O₁, hO₁⟩
    let S₂ := Duality.finsetOvoidEquivSpread δ ⟨O₂, hO₂⟩
    have hneS : S₁.val ≠ S₂.val := fun h ↦ hne (congrArg Subtype.val
      ((Duality.finsetOvoidEquivSpread δ).injective (Subtype.ext h)))
    rw [← Duality.ncard_map_pointToLine_inter_eq δ O₁ O₂]
    exact hsp S₁.property S₂.property hneS

/-- Set-level pairwise intersection transfer between `IsOvoid.set` and `IsSpread.set` under `δ`. -/
theorem Duality.forall_ncard_ovoid_set_inter_le_iff_spread {blocks : L → Finset P}
    (δ : Duality blocks) (m : ℕ) :
    (∀ ⦃O₁ O₂ : Set P⦄, IsOvoid.set blocks O₁ → IsOvoid.set blocks O₂ → O₁ ≠ O₂ →
      (O₁ ∩ O₂).ncard ≤ m) ↔
    (∀ ⦃S₁ S₂ : Set L⦄, IsSpread.set blocks S₁ → IsSpread.set blocks S₂ → S₁ ≠ S₂ →
      (S₁ ∩ S₂).ncard ≤ m) := by
  constructor
  · intro hov S₁ S₂ hS₁ hS₂ hne
    let O₁ := (Duality.ovoidEquivSpread δ).symm ⟨S₁, hS₁⟩
    let O₂ := (Duality.ovoidEquivSpread δ).symm ⟨S₂, hS₂⟩
    have hneO : O₁.val ≠ O₂.val := fun h ↦ hne (congrArg Subtype.val
      ((Duality.ovoidEquivSpread δ).symm.injective (Subtype.ext h)))
    have heq₁ : Duality.pointToLine δ '' O₁.val = S₁ :=
      congrArg Subtype.val ((Duality.ovoidEquivSpread δ).apply_symm_apply ⟨S₁, hS₁⟩)
    have heq₂ : Duality.pointToLine δ '' O₂.val = S₂ :=
      congrArg Subtype.val ((Duality.ovoidEquivSpread δ).apply_symm_apply ⟨S₂, hS₂⟩)
    rw [← heq₁, ← heq₂, Duality.ncard_image_inter_eq δ]
    exact hov O₁.property O₂.property hneO
  · intro hsp O₁ O₂ hO₁ hO₂ hne
    let S₁ := Duality.ovoidEquivSpread δ ⟨O₁, hO₁⟩
    let S₂ := Duality.ovoidEquivSpread δ ⟨O₂, hO₂⟩
    have hneS : S₁.val ≠ S₂.val := fun h ↦ hne (congrArg Subtype.val
      ((Duality.ovoidEquivSpread δ).injective (Subtype.ext h)))
    rw [← Duality.ncard_image_inter_eq δ O₁ O₂]
    exact hsp S₁.property S₂.property hneS

/-- Butler's obstruction to ovoid partitions: under `ButlerOddOvoidInter`, no nontrivial partition
of `P` consists solely of ovoids. -/
theorem not_exists_ovoid_partition_of_butlerOddOvoidInter {blocks : L → Finset P}
    (hodd : ButlerOddOvoidInter blocks) {P' : Set (Set P)} (hP' : Setoid.IsPartition P')
    (hP'_nt : P'.Nontrivial) (hov : ∀ B ∈ P', ∃ O : Finset P, IsOvoid blocks O ∧ B = (O : Set P)) :
    False := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := hP'_nt
  obtain ⟨O₁, hO₁, rfl⟩ := hov B₁ hB₁
  obtain ⟨O₂, hO₂, rfl⟩ := hov B₂ hB₂
  obtain ⟨k, hk⟩ := hodd hO₁ hO₂
  obtain ⟨x, hx₁, hx₂⟩ := Set.nonempty_of_ncard_ne_zero (s := (O₁ : Set P) ∩ O₂) (by omega)
  exact hne ((hP'.2 x).unique ⟨hB₁, hx₁⟩ ⟨hB₂, hx₂⟩)

end BlockIncidence

/-- Mixin class asserting that `blocks : L → Finset P` is a generalized quadrangle `GQ(s, t)`. -/
class IsGeneralizedQuadrangle {P L : Type*} [Fintype L]
    (blocks : L → Finset P) (s t : ℕ) : Prop where
  /-- The finite index set of lines is nonempty. -/
  lines_nonempty : (Finset.univ : Finset L).Nonempty
  /-- Every line contains `s + 1` points. -/
  card_lines : ∀ l : L, (blocks l).card = s + 1
  /-- Every point lies on `t + 1` lines. -/
  card_pointPencil : ∀ x : P, (BlockIncidence.pointPencil blocks x).card = t + 1
  /-- Any two distinct lines intersect in at most one point. -/
  inter_lines_subsingleton : ∀ ⦃l₁ l₂ : L⦄, l₁ ≠ l₂ →
    ((blocks l₁ : Set P) ∩ (blocks l₂ : Set P)).Subsingleton
  /-- Given `x ∉ blocks l`, a unique point `y ∈ blocks l` is collinear with `x`. -/
  existsUnique_collinear_on_line :
    ∀ (x : P) (l : L), x ∉ blocks l → ∃! y : P, y ∈ blocks l ∧ BlockIncidence.Collinear blocks x y

/-- Characterization of `IsGeneralizedQuadrangle blocks s t` by its five defining axioms. -/
@[simp, grind =]
lemma isGeneralizedQuadrangle_iff {P L : Type*} [Fintype L] (blocks : L → Finset P) (s t : ℕ) :
    IsGeneralizedQuadrangle blocks s t ↔
      (Finset.univ : Finset L).Nonempty ∧ (∀ l : L, (blocks l).card = s + 1) ∧
      (∀ x : P, (BlockIncidence.pointPencil blocks x).card = t + 1) ∧
      (∀ ⦃l₁ l₂ : L⦄, l₁ ≠ l₂ → ((blocks l₁ : Set P) ∩ (blocks l₂ : Set P)).Subsingleton) ∧
      ∀ (x : P) (l : L), x ∉ blocks l →
        ∃! y : P, y ∈ blocks l ∧ BlockIncidence.Collinear blocks x y :=
  ⟨fun h ↦ ⟨h.lines_nonempty, h.card_lines, h.card_pointPencil, h.inter_lines_subsingleton,
      h.existsUnique_collinear_on_line⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace BlockIncidence

/-- Concrete `(2 × 2)`-grid generalized quadrangle `GQ(1, 1)` on `Bool × Bool`. -/
def gridTwoGQLines (l : Bool × Bool) : Finset (Bool × Bool) :=
  if l.1 then Finset.univ.filter (·.1 = l.2) else Finset.univ.filter (·.2 = l.2)

/-- Definitional unfolding of `BlockIncidence.gridTwoGQLines`. -/
lemma gridTwoGQLines_def : gridTwoGQLines = fun l : Bool × Bool ↦
    if l.1 then Finset.univ.filter (·.1 = l.2) else Finset.univ.filter (·.2 = l.2) := rfl

/-- Evaluation of `BlockIncidence.gridTwoGQLines` on horizontal lines `(true, j)`. -/
@[simp, grind =] lemma gridTwoGQLines_true (j : Bool) :
    gridTwoGQLines (true, j) = Finset.univ.filter (·.1 = j) := rfl

/-- Evaluation of `BlockIncidence.gridTwoGQLines` on vertical lines `(false, j)`. -/
@[simp, grind =] lemma gridTwoGQLines_false (j : Bool) :
    gridTwoGQLines (false, j) = Finset.univ.filter (·.2 = j) := rfl

/-- The `(2 × 2)`-grid line family on `Bool × Bool` realizes `GQ(1, 1)`. -/
instance instIsGeneralizedQuadrangleGridTwo : IsGeneralizedQuadrangle gridTwoGQLines 1 1 where
  lines_nonempty := ⟨(true, true), Finset.mem_univ _⟩
  card_lines := by decide
  card_pointPencil x := by rw [card_pointPencil_eq_sum_ite]; revert x; decide
  inter_lines_subsingleton := by intro l₁ l₂ hne x hx y hy; revert l₁ l₂ x y hne hx hy; decide
  existsUnique_collinear_on_line x l hx :=
    ⟨if l.1 then (l.2, x.2) else (x.1, l.2),
      by simp only [collinear_iff] at *; revert x l hx; decide,
      fun y hy ↦ by simp only [collinear_iff] at *; revert x l y hx hy; decide⟩

/-- The main diagonal `{(false, false), (true, true)}` is an ovoid of `gridTwoGQLines`. -/
theorem isOvoid_gridTwoGQLines : IsOvoid gridTwoGQLines {(false, false), (true, true)} := by
  rw [isOvoid_iff_card]; decide

/-- The anti-diagonal `{(false, true), (true, false)}` is an ovoid of `gridTwoGQLines`. -/
theorem isOvoid_gridTwoGQLines_antiDiag :
    IsOvoid gridTwoGQLines {(false, true), (true, false)} := by
  rw [isOvoid_iff_card]; decide

/-- The two horizontal rows form a spread of `gridTwoGQLines`. -/
theorem isSpread_gridTwoGQLines : IsSpread gridTwoGQLines {(true, false), (true, true)} := by
  intro x; simp only [ExistsUnique]; revert x; decide

/-- Concrete incidence-preserving self-duality of `gridTwoGQLines`. -/
def gridTwoGQDuality : Duality gridTwoGQLines :=
  Duality.mkOfEquivs
    ⟨fun p ↦ (p.1 == p.2, p.1), fun l ↦ (l.2, if l.1 then l.2 else !l.2), by decide, by decide⟩
    ⟨fun l ↦ (l.2, if l.1 then l.2 else !l.2), fun p ↦ (p.1 == p.2, p.1), by decide, by decide⟩
    (by decide)

/-- Point-to-line evaluation of `BlockIncidence.gridTwoGQDuality`. -/
@[simp, grind =] lemma gridTwoGQDuality_pointToLine_apply (p : Bool × Bool) :
    Duality.pointToLine gridTwoGQDuality p = (p.1 == p.2, p.1) := rfl

/-- Line-to-point evaluation of `BlockIncidence.gridTwoGQDuality`. -/
@[simp, grind =] lemma gridTwoGQDuality_lineToPoint_apply (l : Bool × Bool) :
    Duality.lineToPoint gridTwoGQDuality l = (l.2, if l.1 then l.2 else !l.2) := rfl

/-- Joint `[Nontrivial]` non-vacuity witness for `GQ(1, 1)`, ovoid, spread, and `Duality`. -/
theorem exists_nontrivial_isGeneralizedQuadrangle :
    ∃ (P L : Type) (_ : Nontrivial P) (_ : Fintype P) (_ : Fintype L)
      (blocks : L → Finset P) (O : Finset P) (S : Finset L) (_ : Duality blocks)
      (_ : IsGeneralizedQuadrangle blocks 1 1) (_ : IsOvoid blocks O),
      IsSpread blocks S :=
  ⟨Bool × Bool, Bool × Bool, inferInstance, inferInstance, inferInstance, gridTwoGQLines,
    {(false, false), (true, true)}, {(true, false), (true, true)}, gridTwoGQDuality,
    inferInstance, isOvoid_gridTwoGQLines, isSpread_gridTwoGQLines⟩

/-- Non-tautology witness: empty lines on `Bool × Bool` fail `IsGeneralizedQuadrangle`. -/
theorem exists_not_isGeneralizedQuadrangle :
    ∃ blocks : Bool × Bool → Finset (Bool × Bool), ¬ IsGeneralizedQuadrangle blocks 1 1 :=
  ⟨fun _ ↦ ∅, fun h ↦ by have h0 := h.card_lines (true, true); simp at h0⟩

/-- Non-tautology witness: `∅` is not an ovoid of `gridTwoGQLines`. -/
theorem not_isOvoid_gridTwoGQLines_empty : ¬ IsOvoid gridTwoGQLines ∅ := by
  rw [isOvoid_iff_card]; intro h; have h0 := h (true, true); simp at h0

/-- Non-tautology witness: `∅` is not a spread of `gridTwoGQLines`. -/
theorem not_isSpread_gridTwoGQLines_empty : ¬ IsSpread gridTwoGQLines ∅ :=
  fun h ↦ let ⟨l, ⟨hl, _⟩, _⟩ := h (false, false); Finset.notMem_empty l hl

/-- Non-tautology witness: `gridTwoGQLines` fails `ButlerOddOvoidInter`. -/
theorem not_butlerOddOvoidInter_gridTwoGQLines : ¬ ButlerOddOvoidInter gridTwoGQLines := by
  rw [butlerOddOvoidInter_iff_card]; intro h
  exact absurd (h isOvoid_gridTwoGQLines isOvoid_gridTwoGQLines_antiDiag) (by decide)

end BlockIncidence

namespace IsGeneralizedQuadrangle
open BlockIncidence
variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

/-- Distinct lines in a generalized quadrangle intersect in at most one point (`Finset.card`). -/
lemma card_inter_lines_le_one [DecidableEq P] [hQ : IsGeneralizedQuadrangle blocks s t]
    {l₁ l₂ : L} (hne : l₁ ≠ l₂) : (blocks l₁ ∩ blocks l₂).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ hx _ hy ↦
    hQ.inter_lines_subsingleton hne (Finset.mem_inter.mp hx) (Finset.mem_inter.mp hy)

/-- Distinct points in a generalized quadrangle lie on at most one common line. -/
theorem line_eq_of_mem [hQ : IsGeneralizedQuadrangle blocks s t] {x y : P} (hxy : x ≠ y)
    {l₁ l₂ : L} (hx₁ : x ∈ blocks l₁) (hy₁ : y ∈ blocks l₁)
    (hx₂ : x ∈ blocks l₂) (hy₂ : y ∈ blocks l₂) : l₁ = l₂ := by
  by_contra hne; exact hxy (hQ.inter_lines_subsingleton hne ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩)

/-- Every edge of `collinearityGraph blocks` lies on a unique line. -/
theorem existsUnique_line_of_adj [IsGeneralizedQuadrangle blocks s t] {x y : P}
    (hadj : (collinearityGraph blocks).Adj x y) : ∃! l : L, x ∈ blocks l ∧ y ∈ blocks l :=
  let ⟨hxy, l, hx, hy⟩ := (collinearityGraph_adj blocks _ _).mp hadj
  ⟨l, ⟨hx, hy⟩, fun _ ⟨hx', hy'⟩ ↦
    line_eq_of_mem (blocks := blocks) (s := s) (t := t) hxy hx' hy' hx hy⟩

/-- The hypergraph `toHypergraph blocks` of any generalized quadrangle is linear. -/
theorem isLinear_toHypergraph [hQ : IsGeneralizedQuadrangle blocks s t] :
    (toHypergraph blocks).IsLinear := by
  rw [Hypergraph.isLinear_def]
  rintro e₁ ⟨l₁, rfl⟩ e₂ ⟨l₂, rfl⟩ hne x hx y hy
  exact hQ.inter_lines_subsingleton (fun h ↦ hne (congrArg (fun l ↦ (blocks l : Set P)) h)) hx hy

/-- Canonical `Configuration.PartialLinear` bridge for a generalized quadrangle. -/
theorem partialLinear_of_isGeneralizedQuadrangle [IsGeneralizedQuadrangle blocks s t] :
    Configuration.PartialLinear P (Line blocks) :=
  Configuration.partialLinear_iff.mpr fun {p₁ p₂ _ _} h₁₁ h₂₁ h₁₂ h₂₂ ↦
    (eq_or_ne p₁ p₂).imp_right fun hp ↦
      Line.ext (line_eq_of_mem (blocks := blocks) (s := s) (t := t) hp h₁₁ h₂₁ h₁₂ h₂₂)

/-- Canonical `Configuration.IsTactical` bridge: every `GQ(s, t)` is `(t + 1, s + 1)`-tactical
on `(P, Line blocks)`. -/
theorem isTactical [hQ : IsGeneralizedQuadrangle blocks s t] :
    Configuration.IsTactical P (Line blocks) (t + 1) (s + 1) where
  finite_linesThrough _ := inferInstance
  lineCount_eq x := (Line.lineCount_eq blocks x).trans (hQ.card_pointPencil x)
  finite_pointsOn l := Finite.of_equiv (blocks l.index) (Equiv.refl _)
  pointCount_eq l := (Line.pointCount_eq l).trans (hQ.card_lines l.index)

/-- Every line of `GQ(s, t)` is an `(s + 1)`-clique in `collinearityGraph blocks`. -/
theorem isNClique_lines [hQ : IsGeneralizedQuadrangle blocks s t] (l : L) :
    (collinearityGraph blocks).IsNClique (s + 1) (blocks l) :=
  ⟨isClique_blocks blocks l, hQ.card_lines l⟩

/-- Membership characterization for `offLineStar` when `y ∈ blocks l₀`. -/
theorem mem_offLineStar_iff [IsGeneralizedQuadrangle blocks s t] {l₀ : L} {y : P}
    (hy : y ∈ blocks l₀) (x : P) :
    x ∈ offLineStar blocks l₀ y ↔ x ∉ blocks l₀ ∧ Collinear blocks x y := by
  rw [mem_offLineStar]
  exact ⟨fun ⟨l, ⟨hl_ne, hyl⟩, hx_ne, hxl⟩ ↦
      ⟨fun hxl₀ ↦ hl_ne (line_eq_of_mem (blocks := blocks) (s := s) (t := t)
        hx_ne hxl hyl hxl₀ hy), l, hxl, hyl⟩,
    fun ⟨hx_not, l, hxl, hyl⟩ ↦ ⟨l, ⟨fun h ↦ hx_not (h ▸ hxl), hyl⟩, fun h ↦ hx_not (h ▸ hy), hxl⟩⟩

/-- For `y ∈ blocks l₀` in `GQ(s, t)`, `offLineStar blocks l₀ y` has cardinality `t * s`. -/
theorem card_offLineStar_eq [hQ : IsGeneralizedQuadrangle blocks s t] {l₀ : L} {y : P}
    (hy : y ∈ blocks l₀) : (offLineStar blocks l₀ y).card = t * s := by
  classical
  have hdef : offLineStar blocks l₀ y =
      ((pointPencil blocks y).erase l₀).biUnion (fun l ↦ (blocks l).erase y) := by ext; simp
  have hdisj : Set.PairwiseDisjoint (((pointPencil blocks y).erase l₀ : Finset L) : Set L)
      (fun l ↦ (blocks l).erase y) := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    rw [Finset.mem_coe, Finset.mem_erase, mem_pointPencil] at hl₁ hl₂
    rw [Finset.mem_erase] at hx₁ hx₂
    exact hne (line_eq_of_mem (blocks := blocks) (s := s) (t := t) hx₁.1 hx₁.2 hl₁.2 hx₂.2 hl₂.2)
  rw [hdef, Finset.card_biUnion hdisj,
    Finset.sum_const_nat (m := s) fun l hl ↦ by
      rw [Finset.mem_erase, mem_pointPencil] at hl
      rw [Finset.card_erase_of_mem hl.2, hQ.card_lines l, Nat.add_sub_cancel],
    Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr hy), hQ.card_pointPencil y,
    Nat.add_sub_cancel]

/-- Any point collinear with two distinct points on `blocks l` lies on `blocks l`. -/
lemma mem_line_of_collinear_of_collinear [hQ : IsGeneralizedQuadrangle blocks s t]
    {x y z : P} (hxy : x ≠ y) {l : L} (hx : x ∈ blocks l) (hy : y ∈ blocks l)
    (hzx : Collinear blocks z x) (hzy : Collinear blocks z y) : z ∈ blocks l := by
  by_contra hz
  exact hxy ((hQ.existsUnique_collinear_on_line z l hz).unique ⟨hx, hzx⟩ ⟨hy, hzy⟩)

/-- Closed-neighborhood intersection of distinct collinear points `x, y ∈ blocks l`. -/
theorem collinearityGraph_closedNhds_inter_eq_line [IsGeneralizedQuadrangle blocks s t]
    {l : L} {x y : P} (hx : x ∈ blocks l) (hy : y ∈ blocks l) (hxy : x ≠ y) :
    insert x ((collinearityGraph blocks).neighborSet x) ∩
      insert y ((collinearityGraph blocks).neighborSet y) = (blocks l : Set P) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    collinearityGraph_adj, Finset.mem_coe]
  constructor
  · rintro ⟨rfl | ⟨_, hcx⟩, rfl | ⟨_, hcy⟩⟩
    · exact hx
    · exact hx
    · exact hy
    · exact mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
        hxy hx hy hcx.symm hcy.symm
  · intro hz
    classical
    exact ⟨if h : z = x then Or.inl h else Or.inr ⟨Ne.symm h, l, hx, hz⟩,
      if h : z = y then Or.inl h else Or.inr ⟨Ne.symm h, l, hy, hz⟩⟩

/-- Common neighbors of distinct points `x, y ∈ blocks l` form `(blocks l : Set P) \ {x, y}`. -/
theorem collinearityGraph_commonNeighbors_eq_line_sdiff [IsGeneralizedQuadrangle blocks s t]
    {l : L} {x y : P} (hx : x ∈ blocks l) (hy : y ∈ blocks l) (hxy : x ≠ y) :
    (collinearityGraph blocks).commonNeighbors x y = (blocks l : Set P) \ {x, y} := by
  ext z
  simp only [SimpleGraph.mem_commonNeighbors, collinearityGraph_adj, Set.mem_sdiff,
    Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun ⟨⟨hxz, hcx⟩, ⟨hyz, hcy⟩⟩ ↦
    ⟨mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t) hxy hx hy
      hcx.symm hcy.symm, hxz.symm, hyz.symm⟩,
    fun ⟨hz, hzx, hzy⟩ ↦ ⟨⟨Ne.symm hzx, l, hx, hz⟩, ⟨Ne.symm hzy, l, hy, hz⟩⟩⟩

/-- Adjacent vertices in `collinearityGraph blocks` have `s - 1` common neighbors. -/
theorem ncard_commonNeighbors_collinearityGraph_eq [hQ : IsGeneralizedQuadrangle blocks s t]
    {x y : P} (hadj : (collinearityGraph blocks).Adj x y) :
    ((collinearityGraph blocks).commonNeighbors x y).ncard = s - 1 := by
  classical
  rcases (collinearityGraph_adj blocks _ _).mp hadj with ⟨hxy, l, hx, hy⟩
  rw [collinearityGraph_commonNeighbors_eq_line_sdiff (blocks := blocks) (s := s) (t := t)
    hx hy hxy]
  have hcoe : (blocks l : Set P) \ {x, y} = ↑(((blocks l).erase x).erase y) := by
    ext z; simp [and_left_comm, and_comm, and_assoc]
  rw [hcoe, Set.ncard_coe_finset,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
    Finset.card_erase_of_mem hx, hQ.card_lines l]; omega

/-- Every finite clique of `collinearityGraph blocks` lies inside some line `blocks l`. -/
theorem exists_subset_lines_of_isClique [hQ : IsGeneralizedQuadrangle blocks s t] {C : Finset P}
    (hC : (collinearityGraph blocks).IsClique (C : Set P)) : ∃ l : L, C ⊆ blocks l := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact let ⟨l₀, _⟩ := hQ.lines_nonempty; ⟨l₀, Finset.empty_subset _⟩
  · by_cases hcard : C.card ≤ 1
    · obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil x₀]; omega)
      have hsub : C ⊆ {x₀} := fun z hz ↦
        Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp hcard hz hx₀)
      exact ⟨l, hsub.trans (Finset.singleton_subset_iff.mpr ((mem_pointPencil blocks).mp hl))⟩
    · push Not at hcard
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
      obtain ⟨_, l, hxl, hyl⟩ := (collinearityGraph_adj blocks _ _).mp (hC hx hy hxy)
      refine ⟨l, fun z hz ↦ ?_⟩
      rcases eq_or_ne z x with rfl | hzx; · exact hxl
      rcases eq_or_ne z y with rfl | hzy; · exact hyl
      exact mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
        hxy hxl hyl ((collinearityGraph_adj blocks _ _).mp (hC hz hx hzx)).2
        ((collinearityGraph_adj blocks _ _).mp (hC hz hy hzy)).2

/-- The `(s + 1)`-cliques of `collinearityGraph blocks` are precisely the lines `blocks l`. -/
theorem isNClique_collinearityGraph_iff [hQ : IsGeneralizedQuadrangle blocks s t] (C : Finset P) :
    (collinearityGraph blocks).IsNClique (s + 1) C ↔ ∃ l : L, C = blocks l :=
  ⟨fun hC ↦ by
    rw [SimpleGraph.isNClique_iff] at hC
    obtain ⟨l, hsub⟩ := exists_subset_lines_of_isClique (blocks := blocks) (s := s) (t := t) hC.1
    exact ⟨l, Finset.eq_of_subset_of_card_le hsub (by rw [hQ.card_lines l, hC.2])⟩,
   fun ⟨l, h⟩ ↦ h ▸ isNClique_lines (blocks := blocks) (s := s) (t := t) l⟩

/-- When `0 < s`, the line-indexing map `blocks : L → Finset P` is injective. -/
lemma lines_injective_of_pos [hQ : IsGeneralizedQuadrangle blocks s t] (hs : 0 < s) :
    Function.Injective blocks := fun l₁ l₂ heq ↦ by
  classical
  by_contra hne
  have hle := card_inter_lines_le_one (blocks := blocks) (s := s) (t := t) hne
  rw [← heq, Finset.inter_self, hQ.card_lines l₁] at hle; omega

/-- Automatic finiteness: `P` is finite whenever `IsGeneralizedQuadrangle blocks s t` holds. -/
theorem finite_points [hQ : IsGeneralizedQuadrangle blocks s t] : Finite P := by
  classical
  have hmem : ∀ x : P, x ∈ Finset.univ.biUnion blocks := fun x ↦ by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil x]; omega)
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, (mem_pointPencil blocks).mp hl⟩
  exact Finite.of_injective (fun x : P ↦ (⟨x, hmem x⟩ : Finset.univ.biUnion blocks))
    fun _ _ h ↦ congrArg Subtype.val h

/-- Point cardinality (`Fintype.card`): `Fintype.card P = (s + 1) * (s * t + 1)`. -/
theorem card_points_eq [Fintype P] [hQ : IsGeneralizedQuadrangle blocks s t] :
    Fintype.card P = (s + 1) * (s * t + 1) := by
  classical
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  have hbi : (blocks l₀).biUnion (offLineStar blocks l₀) = Finset.univ \ blocks l₀ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, hx⟩ ↦
      ((mem_offLineStar_iff (blocks := blocks) (s := s) (t := t) hy x).mp hx).1,
      fun hx_not ↦ let ⟨y, ⟨hy, hcol⟩, _⟩ := hQ.existsUnique_collinear_on_line x l₀ hx_not
        ⟨y, hy, (mem_offLineStar_iff (blocks := blocks) (s := s) (t := t) hy x).mpr ⟨hx_not, hcol⟩⟩⟩
  have hdisj : Set.PairwiseDisjoint (blocks l₀ : Set P) (offLineStar blocks l₀) :=
    fun y₁ hy₁ y₂ hy₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have h₁ := (mem_offLineStar_iff (blocks := blocks) (s := s) (t := t) hy₁ x).mp hx₁
      have h₂ := (mem_offLineStar_iff (blocks := blocks) (s := s) (t := t) hy₂ x).mp hx₂
      exact hne ((hQ.existsUnique_collinear_on_line x l₀ h₁.1).unique ⟨hy₁, h₁.2⟩ ⟨hy₂, h₂.2⟩)
  have hcard_sdiff := congrArg Finset.card hbi
  rw [Finset.card_biUnion hdisj,
    Finset.sum_congr rfl (fun y hy ↦ card_offLineStar_eq (blocks := blocks) (s := s) (t := t) hy),
    Finset.sum_const, smul_eq_mul, hQ.card_lines l₀] at hcard_sdiff
  have hcard_univ : (Finset.univ \ blocks l₀).card + (blocks l₀).card = Fintype.card P := by
    rw [← Finset.card_univ]; exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hcard_l₀ := hQ.card_lines l₀; linarith

/-- Point cardinality (`Nat.card`): `Nat.card P = (s + 1) * (s * t + 1)`. -/
theorem natCard_points_eq [IsGeneralizedQuadrangle blocks s t] :
    Nat.card P = (s + 1) * (s * t + 1) := by
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  simpa [Nat.card_eq_fintype_card] using card_points_eq (blocks := blocks) (s := s) (t := t)

/-- Line cardinality: `Fintype.card L = (t + 1) * (s * t + 1)`. -/
theorem card_lines_eq [IsGeneralizedQuadrangle blocks s t] :
    Fintype.card L = (t + 1) * (s * t + 1) := by
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  have : Configuration.IsTactical P (Line blocks) (t + 1) (s + 1) :=
    isTactical (blocks := blocks) (s := s) (t := t)
  have hinc := Configuration.IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
    (P := P) (L := Line blocks) (r := t + 1) (k := s + 1)
  rw [Line.fintypeCard_eq, card_points_eq (blocks := blocks) (s := s) (t := t)] at hinc
  exact Nat.eq_of_mul_eq_mul_right (by omega)
    (by linarith : Fintype.card L * (s + 1) = ((t + 1) * (s * t + 1)) * (s + 1))

/-- Clique number of `collinearityGraph blocks` equals `s + 1`. -/
theorem cliqueNum_collinearityGraph_eq [hQ : IsGeneralizedQuadrangle blocks s t] :
    (collinearityGraph blocks).cliqueNum = s + 1 := by
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  have hs := isNClique_lines (blocks := blocks) (s := s) (t := t) l₀
  refine le_antisymm ?_ (hs.card_eq ▸ hs.isClique.card_le_cliqueNum)
  obtain ⟨C, hC⟩ := (collinearityGraph blocks).exists_isNClique_cliqueNum
  obtain ⟨l, hsub⟩ := exists_subset_lines_of_isClique (blocks := blocks) (s := s) (t := t)
    hC.isClique
  exact hC.card_eq ▸ (Finset.card_le_card hsub).trans (hQ.card_lines l).le

/-- Degree regularity: `collinearityGraph blocks` is regular of degree `s * (t + 1)`. -/
theorem isRegularOfDegree_collinearityGraph [(collinearityGraph blocks).LocallyFinite]
    [hQ : IsGeneralizedQuadrangle blocks s t] :
    (collinearityGraph blocks).IsRegularOfDegree (s * (t + 1)) := fun y ↦ by
  classical
  have hbi : (pointPencil blocks y).biUnion (fun l ↦ (blocks l).erase y) =
      (collinearityGraph blocks).neighborFinset y := by
    ext x; simp only [Finset.mem_biUnion, mem_pointPencil, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset, collinearityGraph_adj, collinear_iff]
    exact ⟨fun ⟨l, hyl, hx_ne, hxl⟩ ↦ ⟨hx_ne.symm, l, hyl, hxl⟩,
      fun ⟨hyx, l, hyl, hxl⟩ ↦ ⟨l, hyl, hyx.symm, hxl⟩⟩
  have hdisj : Set.PairwiseDisjoint (pointPencil blocks y : Set L) (fun l ↦ (blocks l).erase y) :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_coe, mem_pointPencil] at hl₁ hl₂; rw [Finset.mem_erase] at hx₁ hx₂
      exact hne (line_eq_of_mem (blocks := blocks) (s := s) (t := t) hx₁.1 hx₁.2 hl₁ hx₂.2 hl₂)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hbi, Finset.card_biUnion hdisj,
    Finset.sum_const_nat (m := s) fun l hl ↦ by
      rw [mem_pointPencil] at hl
      rw [Finset.card_erase_of_mem hl, hQ.card_lines l, Nat.add_sub_cancel],
    hQ.card_pointPencil y, mul_comm]

/-- When `0 < s`, any endomorphism of `collinearityGraph blocks` maps each line onto a unique
line. -/
lemma existsUnique_line_image_eq [DecidableEq P] [IsGeneralizedQuadrangle blocks s t] (hs : 0 < s)
    (f : collinearityGraph blocks →g collinearityGraph blocks) (l : L) :
    ∃! l' : L, (blocks l).image f = blocks l' :=
  let ⟨l', hl'⟩ := (isNClique_collinearityGraph_iff (blocks := blocks) (s := s) (t := t) _).mp
    (hom_isNClique_image f (isNClique_lines (blocks := blocks) (s := s) (t := t) l))
  ⟨l', hl', fun _ hm ↦
    lines_injective_of_pos (blocks := blocks) (s := s) (t := t) hs (hm.symm.trans hl')⟩

/-- Godsil–Royle pencil-equality lemma: if `1 < s` and `f(x) = f(y)` (`x ≠ y`), any two lines
through `y` have the same `f`-image. -/
theorem image_linesThrough_eq_of_apply_eq [DecidableEq P] [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 1 < s) (f : collinearityGraph blocks →g collinearityGraph blocks)
    {x y : P} (hxy : x ≠ y) (hfxy : f x = f y) {l₁ l₂ : L}
    (hl₁ : y ∈ blocks l₁) (hl₂ : y ∈ blocks l₂) :
    (blocks l₁).image f = (blocks l₂).image f := by
  choose π hπ using fun l : L ↦
    (existsUnique_line_image_eq (blocks := blocks) (s := s) (t := t) (by omega) f l).exists
  have hnot_col := not_collinear_of_ne_of_apply_eq f hxy hfxy
  obtain ⟨z₁, ⟨hz₁_l₁, m₁, hxm₁, hz₁m₁⟩, hz₁_uniq⟩ :=
    hQ.existsUnique_collinear_on_line x l₁ (fun hx₁ ↦ hnot_col ⟨l₁, hx₁, hl₁⟩)
  obtain ⟨z₂, ⟨hz₂_l₂, m₂, hxm₂, hz₂m₂⟩, _⟩ :=
    hQ.existsUnique_collinear_on_line x l₂ (fun hx₂ ↦ hnot_col ⟨l₂, hx₂, hl₂⟩)
  have hz₁_ne_y : z₁ ≠ y := fun h ↦ hnot_col ⟨m₁, hxm₁, h ▸ hz₁m₁⟩
  have hz₂_ne_y : z₂ ≠ y := fun h ↦ hnot_col ⟨m₂, hxm₂, h ▸ hz₂m₂⟩
  have hπ_m₂ : π l₂ = π m₂ := line_eq_of_mem (blocks := blocks) (s := s) (t := t)
    (fun h ↦ hz₂_ne_y.symm (hom_injOn_of_isClique f (isClique_blocks blocks l₂) hl₂ hz₂_l₂ h))
    (hπ l₂ ▸ Finset.mem_image_of_mem f hl₂) (hπ l₂ ▸ Finset.mem_image_of_mem f hz₂_l₂)
    (hfxy ▸ hπ m₂ ▸ Finset.mem_image_of_mem f hxm₂) (hπ m₂ ▸ Finset.mem_image_of_mem f hz₂m₂)
  have hcard_er : 0 < (((blocks l₁).erase y).erase z₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz₁_ne_y, hz₁_l₁⟩),
      Finset.card_erase_of_mem hl₁, hQ.card_lines l₁]; omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hcard_er
  rw [Finset.mem_erase, Finset.mem_erase] at hu_mem
  rcases hu_mem with ⟨hu_ne_z₁, hu_ne_y, hu_l₁⟩
  have hu_not_col_x : ¬ Collinear blocks x u := fun hcol ↦ hu_ne_z₁ (hz₁_uniq u ⟨hu_l₁, hcol⟩)
  have hu_not_m₂ : u ∉ blocks m₂ := fun hum₂ ↦ hu_not_col_x ⟨m₂, hxm₂, hum₂⟩
  obtain ⟨v, ⟨hvm₂, hcol_uv⟩, _⟩ := hQ.existsUnique_collinear_on_line u m₂ hu_not_m₂
  have hfu_ne_fy : f u ≠ f y :=
    fun h ↦ hu_ne_y (hom_injOn_of_isClique f (isClique_blocks blocks l₁) hu_l₁ hl₁ h)
  have hfv_ne_fy : f v ≠ f y := hfxy ▸ fun h ↦
    (fun hvx : v = x ↦ hu_not_col_x (hvx ▸ hcol_uv.symm))
      (hom_injOn_of_isClique f (isClique_blocks blocks m₂) hvm₂ hxm₂ h)
  have hfu_l₁ : f u ∈ blocks (π l₁) := hπ l₁ ▸ Finset.mem_image_of_mem f hu_l₁
  have hfy_l₁ : f y ∈ blocks (π l₁) := hπ l₁ ▸ Finset.mem_image_of_mem f hl₁
  have hfy_l₂ : f y ∈ blocks (π l₂) := hπ l₂ ▸ Finset.mem_image_of_mem f hl₂
  have hfv_l₂ : f v ∈ blocks (π l₂) := hπ_m₂ ▸ hπ m₂ ▸ Finset.mem_image_of_mem f hvm₂
  have hfu_l₂ : f u ∈ blocks (π l₂) :=
    mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t) hfv_ne_fy hfv_l₂ hfy_l₂
      ((collinearityGraph_adj blocks _ _).mp
        (f.map_adj ((collinearityGraph_adj blocks _ _).mpr
          ⟨fun h : u = v ↦ hu_not_m₂ (h.symm ▸ hvm₂), hcol_uv⟩))).2
      ⟨π l₁, hfu_l₁, hfy_l₁⟩
  rw [hπ l₁, hπ l₂,
    line_eq_of_mem (blocks := blocks) (s := s) (t := t) hfu_ne_fy hfu_l₁ hfy_l₁ hfu_l₂ hfy_l₂]

/-- If `1 < s` and `f(x) = f(y)` (`x ≠ y`), all lines in `pointPencil blocks y` map onto one
line. -/
theorem exists_line_forall_mem_pointPencil_image_eq [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] (hs : 1 < s)
    (f : collinearityGraph blocks →g collinearityGraph blocks) {x y : P} (hxy : x ≠ y)
    (hfxy : f x = f y) :
    ∃ l₀ : L, ∀ l ∈ pointPencil blocks y, (blocks l).image f = blocks l₀ := by
  obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil y]; omega)
  rw [mem_pointPencil] at hl₁
  obtain ⟨l₀, hl₀, _⟩ :=
    existsUnique_line_image_eq (blocks := blocks) (s := s) (t := t) (by omega) f l₁
  exact ⟨l₀, fun l hl ↦ (image_linesThrough_eq_of_apply_eq (blocks := blocks) (s := s) (t := t)
    hs f hxy hfxy ((mem_pointPencil blocks).mp hl) hl₁).trans hl₀⟩

/-- **Godsil–Royle Endomorphism Dichotomy**: for `1 < s` and `0 < t`, every endomorphism `f` of
`collinearityGraph blocks` is either bijective or maps `P` onto a single line `blocks l₀`. -/
theorem bijective_or_exists_image_eq_lines [Fintype P] [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] (hs : 1 < s) (ht : 0 < t)
    (f : collinearityGraph blocks →g collinearityGraph blocks) :
    Function.Bijective f ∨ ∃ l₀ : L, Finset.univ.image f = blocks l₀ := by
  classical
  by_cases hinj : Function.Injective f
  · exact Or.inl (Finite.injective_iff_bijective.mp hinj)
  · right
    obtain ⟨x, y, hfxy, hxy⟩ : ∃ x y : P, f x = f y ∧ x ≠ y := by
      simpa [Function.Injective] using hinj
    obtain ⟨l₁, hl₁, l₂, hl₂, hl₁₂⟩ :=
      Finset.one_lt_card.mp (by rw [hQ.card_pointPencil y]; omega)
    rw [mem_pointPencil] at hl₁ hl₂
    obtain ⟨l₀, hl₀, _⟩ :=
      existsUnique_line_image_eq (blocks := blocks) (s := s) (t := t) (by omega) f l₁
    have hπ_y : ∀ l : L, y ∈ blocks l → (blocks l).image f = blocks l₀ := fun l hl ↦
      (image_linesThrough_eq_of_apply_eq (blocks := blocks) (s := s) (t := t) hs f
        hxy hfxy hl hl₁).trans hl₀
    have hπ_col : ∀ b : P, Collinear blocks y b → ∀ m : L, b ∈ blocks m →
        (blocks m).image f = blocks l₀ := by
      intro b ⟨lb, hy_lb, hb_lb⟩ m hbm
      rcases eq_or_ne b y with rfl | hby; · exact hπ_y m hbm
      obtain ⟨l', hl'_y, hl'_ne⟩ : ∃ l' : L, y ∈ blocks l' ∧ l' ≠ lb :=
        if h1 : lb = l₁ then ⟨l₂, hl₂, h1 ▸ hl₁₂.symm⟩ else ⟨l₁, hl₁, Ne.symm h1⟩
      have hfb_mem : f b ∈ (blocks l').image f := by
        rw [hπ_y l' hl'_y, ← hπ_y lb hy_lb]; exact Finset.mem_image_of_mem f hb_lb
      rcases Finset.mem_image.mp hfb_mem with ⟨b', hb'_l', hfb'⟩
      have hb'_ne_b : b' ≠ b := fun h_eq ↦ hl'_ne (line_eq_of_mem (blocks := blocks) (s := s)
        (t := t) hby (h_eq ▸ hb'_l') hl'_y hb_lb hy_lb)
      exact (image_linesThrough_eq_of_apply_eq (blocks := blocks) (s := s) (t := t) hs f
        hb'_ne_b hfb' hbm hb_lb).trans (hπ_y lb hy_lb)
    have hπ_all : ∀ l : L, (blocks l).image f = blocks l₀ := fun l ↦
      if hyl : y ∈ blocks l then hπ_y l hyl else
        let ⟨b, ⟨hbl, hcol_yb⟩, _⟩ := hQ.existsUnique_collinear_on_line y l hyl
        hπ_col b hcol_yb l hbl
    refine ⟨l₀, Finset.Subset.antisymm (fun w hw ↦ ?_)
      (hl₀ ▸ Finset.image_subset_image (Finset.subset_univ _))⟩
    rcases Finset.mem_image.mp hw with ⟨z, _, rfl⟩
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil z]; omega)
    exact hπ_all l ▸ Finset.mem_image_of_mem f ((mem_pointPencil blocks).mp hl)

/-- Cardinality form of the Godsil–Royle endomorphism dichotomy. -/
theorem bijective_or_card_image_eq [Fintype P] [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] (hs : 1 < s) (ht : 0 < t)
    (f : collinearityGraph blocks →g collinearityGraph blocks) :
    Function.Bijective f ∨ (Finset.univ.image f).card = s + 1 :=
  (bijective_or_exists_image_eq_lines (blocks := blocks) (s := s) (t := t) hs ht f).imp id
    fun ⟨l₀, hl₀⟩ ↦ by rw [hl₀, hQ.card_lines l₀]

end IsGeneralizedQuadrangle
