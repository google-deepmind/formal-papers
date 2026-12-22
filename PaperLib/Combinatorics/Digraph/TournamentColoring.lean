module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Cyclic Triangles, Complete Pairs, Tournament Chromatic Number, and Backedge Graphs

This module develops cyclic triangles, complete vertex pairs, acyclic and tournament colorings,
extended (`ℕ∞`) and finite (`ℕ`) chromatic numbers of digraphs and tournaments, and the backedge
graph–tournament correspondence on arbitrary and finite vertex types, building on
`PaperLib.Combinatorics.Digraph.Acyclic` and `PaperLib.Combinatorics.Digraph.Tournament`:

1. **Cyclic triangles, complete pairs, and 4-way tournament transitivity equivalence**:
   `Digraph.IsCyclicTriangle` (`ncard = 3`, finiteness, `induce`, `Iso`, `reverse` invariance);
   `Digraph.IsTournament.tfae_isTrans` equating transitivity, `∃ l, D = ofLinearOrder l`,
   `D.IsAcyclic`, and absence of cyclic triangles; and `Digraph.IsCompletePair` with tournament
   simplification, monotonicity, converse swap, `induce` lift, and common out- and in-neighborhood
   characterizations.
2. **Acyclic colorings and chromatic numbers**: `Digraph.IsAcyclicColoring`,
   `Digraph.AcyclicColorable`, `Digraph.echromaticNumber: ℕ∞`, and `Digraph.chromaticNumber: ℕ`;
   threshold, finiteness, `induce`, `reverse`, and `Iso` APIs; the transitive-partition formula
   `Digraph.IsTournament.chromaticNumber_eq_sInf_partition`; and exact values on `IsEmpty V` (`0`),
   nonempty transitive tournaments (`1`), and `Digraph.cycTournamentFinThree` (`2`).
3. **Backedge tournaments, backedge graphs, and chromatic–clique bounds**: mutual inverses
   `SimpleGraph.backedgeTournament G l` and `Digraph.backedgeGraph D l`; transitivity of
   independent sets and non-independence of cyclic triangles;
   `D.echromaticNumber ≤ G.chromaticNumber`, `G.Colorable (m * k)` when `D.AcyclicColorable k` and
   `G.CliqueFree (m + 1)`, `G.chromaticNumber ≤ (G.cliqueNum: ℕ∞) * D.echromaticNumber`, and for
   triangle-free `G`, `G.chromaticNumber ≤ 2 * D.echromaticNumber` and
   `(G.chromaticNumber.toNat: ℝ) / 2 ≤ (D.chromaticNumber: ℝ)`.

### Boundary regimes
All cyclic-triangle, complete-pair, `echromaticNumber`, and backedge colorability theorems hold on
arbitrary `V: Type*`. Since `¬ D.IsLoopless` forces `D.echromaticNumber = ⊤` and
`ENat.toNat ⊤ = 0`, `ℕ`-valued `chromaticNumber` thresholds, induced monotonicity, and real bounds
carry explicit `[Finite V]` and loopless/tournament guards. On `IsEmpty V`, every digraph has
`echromaticNumber = 0` and `chromaticNumber = 0`, and `G.CliqueFree 1` (`m = 0`) forces `IsEmpty V`.

## Main declarations

- `Digraph.IsCyclicTriangle`, `Digraph.IsCyclicTriangle.ncard_eq_three`,
  `Digraph.isCyclicTriangle_induce_iff`, `Digraph.IsTournament.tfae_isTrans`,
  `Digraph.IsCompletePair`, `Digraph.IsTournament.isCompletePair_iff`,
  `Digraph.IsTournament.isCompletePair_iff_subset_biInter_outNeighborSet`,
  `Digraph.IsTournament.isCompletePair_swap_iff_subset_biInter_inNeighborSet`
- `Digraph.IsAcyclicColoring`, `Digraph.AcyclicColorable`, `Digraph.echromaticNumber`,
  `Digraph.chromaticNumber`, `Digraph.IsTournament.chromaticNumber_eq_sInf_partition`,
  `Digraph.echromaticNumber_cycTournamentFinThree`, `Digraph.chromaticNumber_cycTournamentFinThree`
- `SimpleGraph.backedgeTournament`, `Digraph.backedgeGraph`,
  `SimpleGraph.backedgeGraph_backedgeTournament`,
  `Digraph.IsTournament.backedgeTournament_backedgeGraph`,
  `SimpleGraph.IsIndepSet.isTrans_induce_backedgeTournament`,
  `SimpleGraph.exists_adj_of_isCyclicTriangle_backedgeTournament`,
  `Digraph.IsTournament.echromaticNumber_le_chromaticNumber_backedgeGraph`,
  `Digraph.IsTournament.colorable_backedgeGraph_of_acyclicColorable_of_cliqueFree`,
  `Digraph.IsTournament.chromaticNumber_backedgeGraph_le_cliqueNum_mul`,
  `Digraph.IsTournament.chromaticNumber_toNat_div_two_le_chromaticNumber`

## References

* Pierre Charbit, Stéphan Thomassé, *Dichromatic Number and Cycle Inversions*, arXiv:2401.15130
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation

namespace Digraph

/-! ### 1. Cyclic Triangles, Complete Pairs, and the 4-Way Tournament Transitivity Equivalence -/

section CyclicTrianglesAndTransitivity
variable {V W : Type*}

/-- A subset `C : Set V` is a cyclic triangle in a digraph `D` if `C = {u, v, w}` for three
pairwise distinct vertices `u, v, w` forming a directed `3`-cycle `u → v → w → u`. -/
def IsCyclicTriangle (D : Digraph V) (C : Set V) : Prop :=
  ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ C = {u, v, w} ∧ D.Adj u v ∧ D.Adj v w ∧ D.Adj w u

lemma isCyclicTriangle_def (D : Digraph V) (C : Set V) :
    D.IsCyclicTriangle C =
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ C = {u, v, w} ∧ D.Adj u v ∧ D.Adj v w ∧ D.Adj w u :=
  rfl

@[grind =] theorem isCyclicTriangle_iff {D : Digraph V} {C : Set V} :
    D.IsCyclicTriangle C ↔
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ C = {u, v, w} ∧ D.Adj u v ∧ D.Adj v w ∧ D.Adj w u :=
  .rfl

/-- Every cyclic triangle is a finite vertex set. -/
theorem IsCyclicTriangle.finite {D : Digraph V} {C : Set V} (hC : D.IsCyclicTriangle C) :
    C.Finite := by
  obtain ⟨u, v, w, -, -, -, rfl, -⟩ := hC; exact ((Set.finite_singleton w).insert v).insert u

/-- Every cyclic triangle has cardinality `3`. -/
theorem IsCyclicTriangle.ncard_eq_three {D : Digraph V} {C : Set V} (hC : D.IsCyclicTriangle C) :
    C.ncard = 3 := by
  obtain ⟨u, v, w, huv, hvw, huw, rfl, -⟩ := hC
  rw [Set.ncard_insert_of_notMem (by simp [huv, huw]) ((Set.finite_singleton w).insert v),
    Set.ncard_insert_of_notMem (by simp [hvw]) (Set.finite_singleton w), Set.ncard_singleton]

/-- `C'` is a cyclic triangle in `D.induce X` iff `Subtype.val '' C'` is one in `D`. -/
theorem isCyclicTriangle_induce_iff {D : Digraph V} {X : Set V} {C' : Set X} :
    (D.induce X).IsCyclicTriangle C' ↔ D.IsCyclicTriangle (Subtype.val '' C') := by
  constructor
  · rintro ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩
    exact ⟨u.val, v.val, w.val, Subtype.val_injective.ne huv, Subtype.val_injective.ne hvw,
      Subtype.val_injective.ne huw, by simp [Set.image_insert_eq],
      induce_adj.mp h1, induce_adj.mp h2, induce_adj.mp h3⟩
  · rintro ⟨u, v, w, huv, hvw, huw, hEq, h1, h2, h3⟩
    have hu : u ∈ Subtype.val '' C' := hEq ▸ Set.mem_insert u {v, w}
    have hv : v ∈ Subtype.val '' C' := hEq ▸ Set.mem_insert_of_mem u (Set.mem_insert v {w})
    have hw : w ∈ Subtype.val '' C' :=
      hEq ▸ Set.mem_insert_of_mem u (Set.mem_insert_of_mem v (Set.mem_singleton w))
    obtain ⟨u', -, rfl⟩ := hu; obtain ⟨v', -, rfl⟩ := hv; obtain ⟨w', -, rfl⟩ := hw
    refine ⟨u', v', w', fun h ↦ huv (congrArg Subtype.val h),
      fun h ↦ hvw (congrArg Subtype.val h), fun h ↦ huw (congrArg Subtype.val h), ?_,
      induce_adj.mpr h1, induce_adj.mpr h2, induce_adj.mpr h3⟩
    exact Set.image_injective.mpr Subtype.val_injective (by simpa [Set.image_insert_eq] using hEq)

/-- For `C ⊆ X`, `C` is a cyclic triangle in `D` iff `Subtype.val ⁻¹' C` is one in `D.induce X`. -/
theorem isCyclicTriangle_iff_induce_preimage {D : Digraph V} {X C : Set V} (hCX : C ⊆ X) :
    D.IsCyclicTriangle C ↔ (D.induce X).IsCyclicTriangle (Subtype.val ⁻¹' C) := by
  rw [isCyclicTriangle_induce_iff, Set.image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe])]

/-- Digraph isomorphisms preserve and reflect cyclic triangles. -/
theorem Iso.isCyclicTriangle_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {C : Set V} :
    E.IsCyclicTriangle (φ '' C) ↔ D.IsCyclicTriangle C := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, hEq, h1, h2, h3⟩
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z
    refine ⟨u, v, w, fun h ↦ hxy (congrArg φ h), fun h ↦ hyz (congrArg φ h),
      fun h ↦ hxz (congrArg φ h), ?_, φ.map_rel_iff.mp h1, φ.map_rel_iff.mp h2,
      φ.map_rel_iff.mp h3⟩
    exact Set.image_injective.mpr φ.injective (by simpa [Set.image_insert_eq] using hEq)
  · rintro ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩
    exact ⟨φ u, φ v, φ w, φ.injective.ne huv, φ.injective.ne hvw, φ.injective.ne huw,
      by simp [Set.image_insert_eq], φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2,
      φ.map_rel_iff.mpr h3⟩

/-- Arc reversal preserves and reflects cyclic triangles. -/
@[simp] theorem isCyclicTriangle_reverse_iff {D : Digraph V} {C : Set V} :
    D.reverse.IsCyclicTriangle C ↔ D.IsCyclicTriangle C := by
  have forward : ∀ E : Digraph V, E.IsCyclicTriangle C → E.reverse.IsCyclicTriangle C := by
    rintro E ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩
    exact ⟨u, w, v, huw, hvw.symm, huv, by ext x; simp; tauto, h3, h2, h1⟩
  exact ⟨fun h ↦ by simpa using forward D.reverse h, forward D⟩

/-- A tournament `D` is transitive iff `D = ofLinearOrder l` for some `l : LinearOrder V`. -/
theorem IsTournament.isTrans_iff_exists_ofLinearOrder {D : Digraph V} (hD : D.IsTournament) :
    IsTrans V D.Adj ↔ ∃ l : LinearOrder V, D = ofLinearOrder l :=
  ⟨fun htrans ↦ ⟨hD.toLinearOrder htrans, by ext u v; rfl⟩,
    fun ⟨l, hEq⟩ ↦ hEq ▸ isTrans_ofLinearOrder l⟩

/-- A tournament `D` on an arbitrary type `V` is transitive iff it is acyclic. -/
theorem IsTournament.isTrans_iff_isAcyclic {D : Digraph V} (hD : D.IsTournament) :
    IsTrans V D.Adj ↔ D.IsAcyclic := hD.isTrans_iff_irrefl_transGen

/-- A tournament `D` on an arbitrary type `V` is transitive iff it contains no cyclic triangle. -/
theorem IsTournament.isTrans_iff_not_exists_isCyclicTriangle {D : Digraph V} (hD : D.IsTournament) :
    IsTrans V D.Adj ↔ ¬ ∃ C : Set V, D.IsCyclicTriangle C := by
  constructor
  · rintro htrans ⟨-, u, v, w, -, -, -, -, huv, hvw, hwu⟩
    exact hD.isOriented.not_adj_symm (htrans.trans u v w huv hvw) hwu
  · intro hno; refine ⟨fun u v w huv hvw ↦ ?_⟩
    have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huv
    have hvw_ne : v ≠ w := hD.isLoopless.ne_of_adj hvw
    have huw_ne : u ≠ w := fun heq ↦ hD.isOriented.not_adj_symm huv (heq ▸ hvw)
    exact (hD.adj_or_adj huw_ne).resolve_right fun hwu ↦
      hno ⟨{u, v, w}, u, v, w, huv_ne, hvw_ne, huw_ne, rfl, huv, hvw, hwu⟩

/-- A tournament `D` on an arbitrary type `V` is acyclic iff it contains no cyclic triangle. -/
theorem IsTournament.isAcyclic_iff_not_exists_isCyclicTriangle {D : Digraph V}
    (hD : D.IsTournament) : D.IsAcyclic ↔ ¬ ∃ C : Set V, D.IsCyclicTriangle C :=
  hD.isTrans_iff_isAcyclic.symm.trans hD.isTrans_iff_not_exists_isCyclicTriangle

/-- **Four-way tournament transitivity equivalence**: for any tournament `D` on an arbitrary type
`V`, transitivity, linear-order realizability, acyclicity, and absence of cyclic triangles are
equivalent. -/
theorem IsTournament.tfae_isTrans {D : Digraph V} (hD : D.IsTournament) :
    List.TFAE [IsTrans V D.Adj, ∃ l : LinearOrder V, D = ofLinearOrder l,
      D.IsAcyclic, ¬ ∃ C : Set V, D.IsCyclicTriangle C] := by
  tfae_have 1 ↔ 2 := hD.isTrans_iff_exists_ofLinearOrder
  tfae_have 1 ↔ 3 := hD.isTrans_iff_isAcyclic
  tfae_have 1 ↔ 4 := hD.isTrans_iff_not_exists_isCyclicTriangle
  tfae_finish

/-- Two vertex subsets `X, Y : Set V` form a complete pair `(X, Y)` in `D` (written `X ⇒ Y`) if
`X` and `Y` are disjoint and every `(x, y) ∈ X × Y` has `D.Adj x y ∧ ¬ D.Adj y x`. -/
def IsCompletePair (D : Digraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y → D.Adj x y ∧ ¬ D.Adj y x

lemma isCompletePair_def (D : Digraph V) (X Y : Set V) :
    D.IsCompletePair X Y =
      (Disjoint X Y ∧ ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y → D.Adj x y ∧ ¬ D.Adj y x) := rfl

@[grind =] theorem isCompletePair_iff {D : Digraph V} {X Y : Set V} :
    D.IsCompletePair X Y ↔
      Disjoint X Y ∧ ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y → D.Adj x y ∧ ¬ D.Adj y x := .rfl

/-- In a tournament `D`, `(X, Y)` is a complete pair iff `X, Y` are disjoint and `X` beats `Y`. -/
theorem IsTournament.isCompletePair_iff {D : Digraph V} (hD : D.IsTournament) {X Y : Set V} :
    D.IsCompletePair X Y ↔ Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ Y, D.Adj x y :=
  and_congr_right fun _ ↦ ⟨fun h x hx y hy ↦ (@h x hx y hy).1,
    fun h x hx y hy ↦ ⟨h x hx y hy, hD.isOriented.not_adj_symm (h x hx y hy)⟩⟩

/-- Complete pairs are downward closed under passing to subsets of both sides. -/
theorem IsCompletePair.mono {D : Digraph V} {X X' Y Y' : Set V} (h : D.IsCompletePair X Y)
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) : D.IsCompletePair X' Y' :=
  ⟨h.1.mono hX hY, fun x hx y hy ↦ @h.2 x (hX hx) y (hY hy)⟩

/-- Arc reversal swaps the two sides of a complete pair. -/
@[simp] theorem isCompletePair_reverse_iff {D : Digraph V} {X Y : Set V} :
    D.reverse.IsCompletePair X Y ↔ D.IsCompletePair Y X :=
  ⟨fun ⟨hdisj, hadj⟩ ↦ ⟨hdisj.symm, fun y hy x hx ↦ @hadj x hx y hy⟩,
    fun ⟨hdisj, hadj⟩ ↦ ⟨hdisj.symm, fun x hx y hy ↦ @hadj y hy x hx⟩⟩

/-- A complete pair in `D.induce S` lifts to a complete pair of images in `D`. -/
theorem IsCompletePair.induce_image {D : Digraph V} {S : Set V} {X' Y' : Set S}
    (h : (D.induce S).IsCompletePair X' Y') :
    D.IsCompletePair (Subtype.val '' X') (Subtype.val '' Y') := by
  refine ⟨Set.disjoint_image_of_injective Subtype.val_injective h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨induce_adj.mp (@h.2 x hx y hy).1, fun hyx ↦ (@h.2 x hx y hy).2 (induce_adj.mpr hyx)⟩

/-- A complete pair `(X, Y)` in `D` restricts to a complete pair of preimages in `D.induce S`. -/
theorem IsCompletePair.induce {D : Digraph V} {X Y : Set V} (h : D.IsCompletePair X Y) (S : Set V) :
    (D.induce S).IsCompletePair (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y) :=
  ⟨h.1.preimage Subtype.val, fun x hx y hy ↦
    ⟨induce_adj.mpr (@h.2 x.val hx y.val hy).1, fun hyx ↦ (@h.2 x.val hx y.val hy).2
        (induce_adj.mp hyx)⟩⟩

/-- Digraph isomorphisms preserve and reflect complete pairs. -/
theorem Iso.isCompletePair_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {X Y : Set V} :
    E.IsCompletePair (φ '' X) (φ '' Y) ↔ D.IsCompletePair X Y := by
  constructor
  · rintro ⟨hdisj, hadj⟩
    refine ⟨Set.disjoint_left.mpr fun x hx hy ↦
        Set.disjoint_left.mp hdisj ⟨x, hx, rfl⟩ ⟨x, hy, rfl⟩, fun x hx y hy ↦ ?_⟩
    have hxy := @hadj (φ x) ⟨x, hx, rfl⟩ (φ y) ⟨y, hy, rfl⟩
    exact ⟨φ.map_rel_iff.mp hxy.1, fun hyx ↦ hxy.2 (φ.map_rel_iff.mpr hyx)⟩
  · rintro ⟨hdisj, hadj⟩
    refine ⟨Set.disjoint_image_of_injective φ.injective hdisj, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨φ.map_rel_iff.mpr (@hadj x hx y hy).1,
      fun hyx ↦ (@hadj x hx y hy).2 (φ.map_rel_iff.mp hyx)⟩

/-- In a tournament `D`, for disjoint `X, Y`, `(X, Y)` is a complete pair iff `Y` lies in the
common out-neighborhood `⋂ x ∈ X, D.outNeighborSet x`. -/
theorem IsTournament.isCompletePair_iff_subset_biInter_outNeighborSet {D : Digraph V}
    (hD : D.IsTournament) {X Y : Set V} (hdisj : Disjoint X Y) :
    D.IsCompletePair X Y ↔ Y ⊆ ⋂ x ∈ X, D.outNeighborSet x := by
  rw [hD.isCompletePair_iff, and_iff_right hdisj]
  exact ⟨fun h y hy ↦ Set.mem_iInter₂.mpr fun x hx ↦ mem_outNeighborSet_iff.mpr (h x hx y hy),
    fun h x hx y hy ↦ mem_outNeighborSet_iff.mp (Set.mem_iInter₂.mp (h hy) x hx)⟩

/-- In a tournament `D`, for disjoint `X, Y`, `(Y, X)` is a complete pair iff `Y` lies in the
common in-neighborhood `⋂ x ∈ X, D.inNeighborSet x`. -/
theorem IsTournament.isCompletePair_swap_iff_subset_biInter_inNeighborSet {D : Digraph V}
    (hD : D.IsTournament) {X Y : Set V} (hdisj : Disjoint X Y) :
    D.IsCompletePair Y X ↔ Y ⊆ ⋂ x ∈ X, D.inNeighborSet x := by
  rw [hD.isCompletePair_iff, and_iff_right hdisj.symm]
  exact ⟨fun h y hy ↦ Set.mem_iInter₂.mpr fun x hx ↦ mem_inNeighborSet_iff.mpr (h y hy x hx),
    fun h y hy x hx ↦ mem_inNeighborSet_iff.mp (Set.mem_iInter₂.mp (h hy) x hx)⟩

/-- Positive and negative witnesses on `Fin 3` for `IsCyclicTriangle` and `IsCompletePair`. -/
theorem exists_fin_three_isCyclicTriangle_and_isCompletePair :
    cycTournamentFinThree.IsCyclicTriangle Set.univ ∧
      ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsCyclicTriangle Set.univ ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsCompletePair {0} {1, 2} ∧
      ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsCompletePair {1, 2} {0} := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide, by ext x; fin_cases x <;> simp,
      by decide, by decide, by decide⟩,
    fun h ↦ (isTournament_ofLinearOrder _).isTrans_iff_not_exists_isCyclicTriangle.mp
      (isTrans_ofLinearOrder _) ⟨Set.univ, h⟩, ?_, fun h ↦ ?_⟩
  · rw [(isTournament_ofLinearOrder _).isCompletePair_iff]
    exact ⟨by simp, by rintro x rfl y (rfl | rfl) <;> simp [ofLinearOrder_adj]⟩
  · exact (@h.2 1 (by simp) 0 (Set.mem_singleton (0 : Fin 3))).2 (by simp [ofLinearOrder_adj])

end CyclicTrianglesAndTransitivity

/-! ### 2. Acyclic Colorings and Chromatic Number of Digraphs and Tournaments -/

section AcyclicColoring
variable {V W : Type*}

/-- A vertex coloring `c : V → α` of a digraph `D` is acyclic if every color class `c ⁻¹' {a}`
induces an acyclic subdigraph of `D`. -/
def IsAcyclicColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  ∀ a : α, (D.induce (c ⁻¹' {a})).IsAcyclic

lemma isAcyclicColoring_def (D : Digraph V) {α : Type*} (c : V → α) :
    D.IsAcyclicColoring c = ∀ a : α, (D.induce (c ⁻¹' {a})).IsAcyclic := rfl

@[grind =] theorem isAcyclicColoring_iff {D : Digraph V} {α : Type*} {c : V → α} :
    D.IsAcyclicColoring c ↔ ∀ a : α, (D.induce (c ⁻¹' {a})).IsAcyclic := .rfl

/-- Every digraph admitting an acyclic coloring is loopless. -/
theorem IsAcyclicColoring.isLoopless {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsAcyclicColoring c) : D.IsLoopless :=
  fun v hvv ↦ hc (c v) ⟨v, rfl⟩ (.single (induce_adj.mpr hvv))

/-- For a tournament `D`, a coloring `c : V → α` is acyclic if and only if every color class induces
a transitive subtournament. -/
theorem IsTournament.isAcyclicColoring_iff_forall_isTrans {D : Digraph V} (hD : D.IsTournament)
    {α : Type*} {c : V → α} :
    D.IsAcyclicColoring c ↔ ∀ a : α, IsTrans (c ⁻¹' {a}) (D.induce (c ⁻¹' {a})).Adj :=
  forall_congr' fun a ↦ ((hD.induce (c ⁻¹' {a})).isTrans_iff_isAcyclic).symm

/-- Post-composing an acyclic coloring with an injective map preserves acyclicity. -/
theorem IsAcyclicColoring.comp_injective {D : Digraph V} {α β : Type*} {c : V → α}
    (hc : D.IsAcyclicColoring c) {f : α → β} (hf : Injective f) :
    D.IsAcyclicColoring (f ∘ c) := by
  intro b
  by_cases hb : ∃ a : α, f a = b
  · obtain ⟨a, rfl⟩ := hb
    have hpre : (f ∘ c) ⁻¹' {f a} = c ⁻¹' {a} := by ext v; simp [hf.eq_iff]
    exact hpre ▸ hc a
  · push Not at hb
    have hpre : (f ∘ c) ⁻¹' {b} = ∅ := by ext v; simpa using hb (c v)
    exact hpre ▸ isAcyclic_of_isEmpty _

/-- Restricting an acyclic coloring to an induced subdigraph yields an acyclic coloring. -/
theorem IsAcyclicColoring.induce {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsAcyclicColoring c) (S : Set V) :
    (D.induce S).IsAcyclicColoring (fun x : S ↦ c x.val) := by
  intro a
  let φ : ((D.induce S).induce ((fun x : S ↦ c x.val) ⁻¹' {a})).Hom (D.induce (c ⁻¹' {a})) :=
    ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun {x y} h ↦ by
      have h1 : (D.induce S).Adj x.val y.val := induce_adj.mp h
      have h2 : D.Adj x.val.val y.val.val := induce_adj.mp h1; exact induce_adj.mpr h2⟩
  exact φ.isAcyclic_of_codomain (hc a)

/-- Pulling an acyclic coloring back along a digraph isomorphism preserves acyclicity. -/
theorem Iso.isAcyclicColoring_comp {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : Type*}
    {c : W → α} (hc : E.IsAcyclicColoring c) : D.IsAcyclicColoring (c ∘ φ) := by
  intro a
  let ψ : (D.induce ((c ∘ φ) ⁻¹' {a})).Hom (E.induce (c ⁻¹' {a})) :=
    ⟨fun x ↦ ⟨φ x.val, x.property⟩, fun h ↦ induce_adj.mpr (φ.map_rel_iff.mpr (induce_adj.mp h))⟩
  exact ψ.isAcyclic_of_codomain (hc a)

/-- Arc reversal preserves and reflects acyclic colorings. -/
@[simp] theorem isAcyclicColoring_reverse_iff {D : Digraph V} {α : Type*} {c : V → α} :
    D.reverse.IsAcyclicColoring c ↔ D.IsAcyclicColoring c :=
  forall_congr' fun a ↦ by rw [← reverse_induce, isAcyclic_reverse_iff]

/-- A digraph `D` is `n`-acyclically colorable if it admits an acyclic coloring with `Fin n`. -/
def AcyclicColorable (D : Digraph V) (n : ℕ) : Prop := ∃ c : V → Fin n, D.IsAcyclicColoring c

lemma acyclicColorable_def (D : Digraph V) (n : ℕ) :
    D.AcyclicColorable n = ∃ c : V → Fin n, D.IsAcyclicColoring c := rfl

@[grind =] theorem acyclicColorable_iff {D : Digraph V} {n : ℕ} :
    D.AcyclicColorable n ↔ ∃ c : V → Fin n, D.IsAcyclicColoring c := .rfl

/-- `AcyclicColorable` is monotone in the number of colors. -/
theorem AcyclicColorable.mono {D : Digraph V} {m n : ℕ} (h : D.AcyclicColorable m) (hle : m ≤ n) :
    D.AcyclicColorable n :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

/-- Every `n`-acyclically colorable digraph is loopless. -/
theorem AcyclicColorable.isLoopless {D : Digraph V} {n : ℕ} (h : D.AcyclicColorable n) :
    D.IsLoopless := let ⟨_, hc⟩ := h; hc.isLoopless

/-- Every digraph on an empty vertex type is `n`-acyclically colorable for every `n : ℕ`. -/
theorem AcyclicColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (n : ℕ) :
    D.AcyclicColorable n := ⟨isEmptyElim, fun _ ↦ isAcyclic_of_isEmpty _⟩

@[simp] theorem acyclicColorable_zero_iff {D : Digraph V} :
    D.AcyclicColorable 0 ↔ IsEmpty V := ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ .of_isEmpty D 0⟩

@[simp] theorem acyclicColorable_one_iff {D : Digraph V} :
    D.AcyclicColorable 1 ↔ D.IsAcyclic := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hacyc ↦ ⟨fun _ ↦ 0, fun _ ↦ hacyc.induce _⟩⟩
  let φ : D.Hom (D.induce (c ⁻¹' {0})) :=
    ⟨fun v ↦ ⟨v, Subsingleton.elim (c v) 0⟩, fun h ↦ induce_adj.mpr h⟩
  exact φ.isAcyclic_of_codomain (hc 0)

/-- `AcyclicColorable` is hereditary under taking induced subdigraphs. -/
theorem AcyclicColorable.induce {D : Digraph V} {n : ℕ} (h : D.AcyclicColorable n) (S : Set V) :
    (D.induce S).AcyclicColorable n := let ⟨c, hc⟩ := h; ⟨fun x ↦ c x.val, hc.induce S⟩

/-- Digraph isomorphisms preserve and reflect `n`-acyclic colorability. -/
theorem Iso.acyclicColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} :
    D.AcyclicColorable n ↔ E.AcyclicColorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ φ.symm, Iso.isAcyclicColoring_comp φ.symm hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ φ, Iso.isAcyclicColoring_comp φ hc⟩⟩

@[simp] theorem acyclicColorable_reverse_iff {D : Digraph V} {n : ℕ} :
    D.reverse.AcyclicColorable n ↔ D.AcyclicColorable n := by
  simp only [acyclicColorable_iff, isAcyclicColoring_reverse_iff]

/-- Every loopless digraph on a finite vertex type `V` is `(Nat.card V)`-acyclically colorable. -/
theorem acyclicColorable_of_finite [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.AcyclicColorable (Nat.card V) := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  refine ⟨e, fun a x hx ↦ ?_⟩
  obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hx
  have hadj : D.Adj x.val y.val := induce_adj.mp hxy
  exact hD.not_adj_self x.val (e.injective (x.property.trans y.property.symm) ▸ hadj)

/-- Every tournament on a finite vertex type `V` is `(Nat.card V)`-acyclically colorable. -/
theorem IsTournament.acyclicColorable_of_finite [Finite V] {D : Digraph V} (hD : D.IsTournament) :
    D.AcyclicColorable (Nat.card V) := Digraph.acyclicColorable_of_finite hD.isLoopless

/-- Extended (`ℕ∞`) chromatic number of `D`: infimum of `n : ℕ∞` with `AcyclicColorable n`. -/
noncomputable def echromaticNumber (D : Digraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred D.AcyclicColorable, (n : ℕ∞)

lemma echromaticNumber_def (D : Digraph V) :
    D.echromaticNumber = ⨅ n ∈ Set.ofPred D.AcyclicColorable, (n : ℕ∞) := rfl

/-- The `ℕ`-valued chromatic number of a digraph `D`, defined as `D.echromaticNumber.toNat`. -/
noncomputable def chromaticNumber (D : Digraph V) : ℕ := D.echromaticNumber.toNat

lemma chromaticNumber_def (D : Digraph V) : D.chromaticNumber = D.echromaticNumber.toNat := rfl

/-- Lower-bound threshold characterization of `Digraph.echromaticNumber`. -/
theorem le_echromaticNumber_iff_acyclicColorable {D : Digraph V} {k : ℕ∞} :
    k ≤ D.echromaticNumber ↔ ∀ n : ℕ, D.AcyclicColorable n → k ≤ (n : ℕ∞) := by
  simp [echromaticNumber]

/-- Every `n`-acyclic coloring of `D` bounds `D.echromaticNumber` above by `n`. -/
theorem AcyclicColorable.echromaticNumber_le {D : Digraph V} {n : ℕ} (h : D.AcyclicColorable n) :
    D.echromaticNumber ≤ n := biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- If `D.AcyclicColorable n`, then `D.echromaticNumber = (sInf {m | AcyclicColorable m} : ℕ)`. -/
theorem AcyclicColorable.echromaticNumber_eq_sInf {D : Digraph V} {n : ℕ}
    (h : D.AcyclicColorable n) :
    D.echromaticNumber = (sInf {m : ℕ | D.AcyclicColorable m} : ℕ) := by
  rw [ENat.natCast_sInf ⟨n, h⟩, echromaticNumber]

theorem echromaticNumber_ne_top_iff {D : Digraph V} :
    D.echromaticNumber ≠ ⊤ ↔ ∃ n : ℕ, D.AcyclicColorable n := by simp [echromaticNumber]

/-- Upper-bound threshold characterization of `Digraph.echromaticNumber`. -/
theorem echromaticNumber_le_iff_acyclicColorable {D : Digraph V} {n : ℕ} :
    D.echromaticNumber ≤ n ↔ D.AcyclicColorable n := by
  refine ⟨fun h ↦ ?_, AcyclicColorable.echromaticNumber_le⟩
  obtain ⟨m, hm⟩ := echromaticNumber_ne_top_iff.mp (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
  rw [hm.echromaticNumber_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem (s := {k : ℕ | D.AcyclicColorable k}) ⟨m, hm⟩).mono h

theorem echromaticNumber_eq_add_one_iff {D : Digraph V} {n : ℕ} :
    D.echromaticNumber = n + 1 ↔ D.AcyclicColorable (n + 1) ∧ ¬ D.AcyclicColorable n := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top n), ← not_le,
    echromaticNumber_le_iff_acyclicColorable, ← Nat.cast_add_one,
    echromaticNumber_le_iff_acyclicColorable]

/-- When `D.echromaticNumber ≠ ⊤`, `D` is `D.chromaticNumber`-acyclically colorable. -/
theorem acyclicColorable_chromaticNumber_of_ne_top {D : Digraph V} (h : D.echromaticNumber ≠ ⊤) :
    D.AcyclicColorable D.chromaticNumber := by
  rw [← echromaticNumber_le_iff_acyclicColorable, chromaticNumber_def, ENat.natCast_toNat h]

/-- For a finite loopless digraph `D`, `D.echromaticNumber ≠ ⊤`. -/
theorem echromaticNumber_ne_top [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.echromaticNumber ≠ ⊤ :=
  echromaticNumber_ne_top_iff.mpr ⟨Nat.card V, acyclicColorable_of_finite hD⟩

/-- For a finite tournament `D`, `D.echromaticNumber ≠ ⊤`. -/
theorem IsTournament.echromaticNumber_ne_top [Finite V] {D : Digraph V} (hD : D.IsTournament) :
    D.echromaticNumber ≠ ⊤ := Digraph.echromaticNumber_ne_top hD.isLoopless

/-- For a finite loopless digraph `D`, `(D.chromaticNumber : ℕ∞) = D.echromaticNumber`. -/
theorem natCast_chromaticNumber_eq_echromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : (D.chromaticNumber : ℕ∞) = D.echromaticNumber :=
  ENat.natCast_toNat (echromaticNumber_ne_top hD)

/-- For a finite tournament `D`, `(D.chromaticNumber : ℕ∞) = D.echromaticNumber`. -/
theorem IsTournament.natCast_chromaticNumber_eq_echromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsTournament) : (D.chromaticNumber : ℕ∞) = D.echromaticNumber :=
  Digraph.natCast_chromaticNumber_eq_echromaticNumber hD.isLoopless

/-- For a finite loopless digraph `D`, `D.chromaticNumber ≤ n ↔ D.AcyclicColorable n`. -/
theorem chromaticNumber_le_iff_acyclicColorable [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {n : ℕ} : D.chromaticNumber ≤ n ↔ D.AcyclicColorable n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_chromaticNumber_eq_echromaticNumber hD,
    echromaticNumber_le_iff_acyclicColorable]

/-- For a finite tournament `D`, `D.chromaticNumber ≤ n ↔ D.AcyclicColorable n`. -/
theorem IsTournament.chromaticNumber_le_iff_acyclicColorable [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {n : ℕ} : D.chromaticNumber ≤ n ↔ D.AcyclicColorable n :=
  Digraph.chromaticNumber_le_iff_acyclicColorable hD.isLoopless

/-- For finite loopless `D`, `k ≤ D.chromaticNumber ↔ ∀ n, D.AcyclicColorable n → k ≤ n`. -/
theorem le_chromaticNumber_iff_acyclicColorable [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} :
    k ≤ D.chromaticNumber ↔ ∀ n : ℕ, D.AcyclicColorable n → k ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_chromaticNumber_eq_echromaticNumber hD,
    le_echromaticNumber_iff_acyclicColorable]; simp only [Nat.cast_le]

/-- For a finite tournament `D`, `k ≤ D.chromaticNumber ↔ ∀ n, D.AcyclicColorable n → k ≤ n`. -/
theorem IsTournament.le_chromaticNumber_iff_acyclicColorable [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} :
    k ≤ D.chromaticNumber ↔ ∀ n : ℕ, D.AcyclicColorable n → k ≤ n :=
  Digraph.le_chromaticNumber_iff_acyclicColorable hD.isLoopless

/-- **Partition characterization of tournament chromatic number**: for a tournament `D` on finite
`V`, `D.chromaticNumber` equals the minimum `k : ℕ` for which `V` partitions into `k` pairwise
disjoint sets each inducing a transitive subtournament of `D`. -/
theorem IsTournament.chromaticNumber_eq_sInf_partition [Finite V] {D : Digraph V}
    (hD : D.IsTournament) :
    D.chromaticNumber =
      sInf {k : ℕ | ∃ P : Fin k → Set V, Pairwise (Disjoint on P) ∧
        (⋃ i, P i) = Set.univ ∧ ∀ i, IsTrans (P i) (D.induce (P i)).Adj} := by
  classical
  have heq :
      {k : ℕ | D.AcyclicColorable k} =
        {k : ℕ | ∃ P : Fin k → Set V, Pairwise (Disjoint on P) ∧
          (⋃ i, P i) = Set.univ ∧ ∀ i, IsTrans (P i) (D.induce (P i)).Adj} := by
    ext k
    simp only [Set.mem_ofPred_eq, acyclicColorable_iff, hD.isAcyclicColoring_iff_forall_isTrans]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨fun i ↦ c ⁻¹' {i}, fun i j hij ↦
        Set.disjoint_left.mpr fun v hvi hvj ↦ hij (hvi.symm.trans hvj), by ext v; simp, hc⟩
    · rintro ⟨P, hdisj, hcov, htrans⟩
      have hex : ∀ v : V, ∃ i : Fin k, v ∈ P i :=
        fun v ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
      let c : V → Fin k := fun v ↦ (hex v).choose
      have hc_mem : ∀ v : V, v ∈ P (c v) := fun v ↦ (hex v).choose_spec
      have hpre : ∀ i : Fin k, c ⁻¹' {i} = P i := fun i ↦ Set.ext fun v ↦
        ⟨fun h ↦ h ▸ hc_mem v, fun hv ↦ by
          by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hc_mem v) hv⟩
      exact ⟨c, fun i ↦ (hpre i).symm ▸ htrans i⟩
  have hcast := hD.acyclicColorable_of_finite.echromaticNumber_eq_sInf
  rw [← hD.natCast_chromaticNumber_eq_echromaticNumber] at hcast
  exact (Nat.cast_injective (R := ℕ∞) hcast).trans (congrArg sInf heq)

/-- Induced subdigraph monotonicity of `Digraph.echromaticNumber` on arbitrary vertex types. -/
theorem echromaticNumber_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).echromaticNumber ≤ D.echromaticNumber :=
  le_echromaticNumber_iff_acyclicColorable.mpr fun _ hn ↦
    echromaticNumber_le_iff_acyclicColorable.mpr (hn.induce S)

/-- Induced subdigraph monotonicity of `Digraph.chromaticNumber` for finite loopless digraphs. -/
theorem chromaticNumber_induce_le [Finite V] {D : Digraph V} (hD : D.IsLoopless) (S : Set V) :
    (D.induce S).chromaticNumber ≤ D.chromaticNumber := by
  have hle := echromaticNumber_induce_le D S
  rwa [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce S),
    ← natCast_chromaticNumber_eq_echromaticNumber hD, Nat.cast_le] at hle

/-- Induced subdigraph monotonicity of `Digraph.chromaticNumber` for finite tournaments. -/
theorem IsTournament.chromaticNumber_induce_le [Finite V] {D : Digraph V} (hD : D.IsTournament)
    (S : Set V) : (D.induce S).chromaticNumber ≤ D.chromaticNumber :=
  Digraph.chromaticNumber_induce_le hD.isLoopless S

/-- Digraph isomorphisms preserve `echromaticNumber`. -/
theorem Iso.echromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.echromaticNumber = E.echromaticNumber := by
  simp only [echromaticNumber, Set.mem_ofPred_eq, φ.acyclicColorable_iff]

/-- Digraph isomorphisms preserve `chromaticNumber`. -/
theorem Iso.chromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.chromaticNumber = E.chromaticNumber := congrArg ENat.toNat φ.echromaticNumber_eq

/-- Arc reversal preserves `echromaticNumber`. -/
@[simp] theorem echromaticNumber_reverse (D : Digraph V) :
    D.reverse.echromaticNumber = D.echromaticNumber := by
  simp only [echromaticNumber, Set.mem_ofPred_eq, acyclicColorable_reverse_iff]

/-- Arc reversal preserves `chromaticNumber`. -/
@[simp] theorem chromaticNumber_reverse (D : Digraph V) :
    D.reverse.chromaticNumber = D.chromaticNumber :=
  congrArg ENat.toNat (echromaticNumber_reverse D)

/-- Every digraph on an empty vertex type has `echromaticNumber = 0`. -/
@[simp] theorem echromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.echromaticNumber = 0 := nonpos_iff_eq_zero.mp <|
  (echromaticNumber_le_iff_acyclicColorable (n := 0)).mpr (AcyclicColorable.of_isEmpty D 0)

/-- Every digraph on an empty vertex type has `chromaticNumber = 0`. -/
@[simp] theorem chromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.chromaticNumber = 0 := by simp [chromaticNumber]

/-- Every nonempty acyclic digraph has `echromaticNumber = 1`. -/
theorem IsAcyclic.echromaticNumber_eq_one [Nonempty V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.echromaticNumber = 1 := by
  simpa using (echromaticNumber_eq_add_one_iff (n := 0)).mpr ⟨acyclicColorable_one_iff.mpr hD,
    by simp⟩

/-- Every nonempty acyclic digraph has `chromaticNumber = 1`. -/
theorem IsAcyclic.chromaticNumber_eq_one [Nonempty V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.chromaticNumber = 1 := by simp [chromaticNumber, hD.echromaticNumber_eq_one]

/-- Every nonempty transitive tournament has `echromaticNumber = 1`. -/
theorem IsTournament.echromaticNumber_eq_one_of_isTrans [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) (htrans : IsTrans V D.Adj) : D.echromaticNumber = 1 :=
  (hD.isTrans_iff_isAcyclic.mp htrans).echromaticNumber_eq_one

/-- Every nonempty transitive tournament has `chromaticNumber = 1`. -/
theorem IsTournament.chromaticNumber_eq_one_of_isTrans [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) (htrans : IsTrans V D.Adj) : D.chromaticNumber = 1 :=
  (hD.isTrans_iff_isAcyclic.mp htrans).chromaticNumber_eq_one

/-- The cyclic `3`-tournament `cycTournamentFinThree` has `echromaticNumber = 2`. -/
theorem echromaticNumber_cycTournamentFinThree : cycTournamentFinThree.echromaticNumber = 2 := by
  have hcol2 : cycTournamentFinThree.AcyclicColorable 2 := by
    let c : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
    refine ⟨c, isTournament_cycTournamentFinThree.isAcyclicColoring_iff_forall_isTrans.mpr
      fun a ↦ ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz ↦ ?_⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, c] at hx hy hz
    rw [induce_adj] at hxy hyz ⊢
    fin_cases a <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
  have hnot1 : ¬ cycTournamentFinThree.AcyclicColorable 1 := by
    rw [acyclicColorable_one_iff, ← isTournament_cycTournamentFinThree.isTrans_iff_isAcyclic]
    exact not_isTrans_cycTournamentFinThree
  exact (echromaticNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩

/-- The cyclic `3`-tournament `cycTournamentFinThree` has `chromaticNumber = 2`. -/
theorem chromaticNumber_cycTournamentFinThree : cycTournamentFinThree.chromaticNumber = 2 := by
  simp [chromaticNumber, echromaticNumber_cycTournamentFinThree]

end AcyclicColoring
end Digraph

/-! ### 3. Backedge Tournament, Backedge Graph, and Chromatic–Clique Bounds -/

namespace SimpleGraph
section BackedgeDefinitions
variable {V : Type*}

/-- The backedge tournament `G.backedgeTournament l` of a simple graph `G` with respect to a linear
order `l : LinearOrder V`, orienting pairs `u < v` forward (`u → v`) when `¬ G.Adj u v` and
backward (`v → u`) when `G.Adj u v`. -/
def backedgeTournament (G : SimpleGraph V) (l : LinearOrder V) : Digraph V where
  Adj u v := (@LT.lt V l.toLT u v ∧ ¬ G.Adj u v) ∨ (@LT.lt V l.toLT v u ∧ G.Adj u v)

lemma backedgeTournament_def (G : SimpleGraph V) (l : LinearOrder V) :
    G.backedgeTournament l =
      ⟨fun u v ↦ (@LT.lt V l.toLT u v ∧ ¬ G.Adj u v) ∨ (@LT.lt V l.toLT v u ∧ G.Adj u v)⟩ := rfl

@[simp, grind =] theorem backedgeTournament_adj (G : SimpleGraph V) (l : LinearOrder V) (u v : V) :
    (G.backedgeTournament l).Adj u v ↔
      (@LT.lt V l.toLT u v ∧ ¬ G.Adj u v) ∨ (@LT.lt V l.toLT v u ∧ G.Adj u v) := .rfl

/-- For every simple graph `G` and linear order `l` on `V`, `G.backedgeTournament l` is a
tournament on `V`. -/
theorem isTournament_backedgeTournament (G : SimpleGraph V) (l : LinearOrder V) :
    (G.backedgeTournament l).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun v h ↦ h.elim (fun h1 ↦ @lt_irrefl V l.toPreorder v h1.1)
      (fun h2 ↦ @lt_irrefl V l.toPreorder v h2.1), fun u v hne ↦ ?_⟩
  rcases @lt_or_gt_of_ne V l u v hne with hlt | hgt
  · have hnvu : ¬ @LT.lt V l.toLT v u := @lt_asymm V l.toPreorder u v hlt
    simp only [backedgeTournament_adj, hlt, hnvu, true_and, false_and, or_false, false_or,
      G.adj_comm]
  · have hnuv : ¬ @LT.lt V l.toLT u v := @lt_asymm V l.toPreorder v u hgt
    simp only [backedgeTournament_adj, hgt, hnuv, true_and, false_and, or_false, false_or,
      G.adj_comm, not_not]

end BackedgeDefinitions
end SimpleGraph

namespace Digraph
section BackedgeGraph
variable {V : Type*}

/-- The backedge simple graph `D.backedgeGraph l` of a digraph `D` with respect to a linear order
`l : LinearOrder V`, with an undirected edge `{u, v}` whenever `D` contains the backward arc
against `l` (`u < v` and `D.Adj v u`, or `v < u` and `D.Adj u v`). -/
def backedgeGraph (D : Digraph V) (l : LinearOrder V) : SimpleGraph V where
  Adj u v := (@LT.lt V l.toLT u v ∧ D.Adj v u) ∨ (@LT.lt V l.toLT v u ∧ D.Adj u v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ h.elim (fun h1 ↦ @lt_irrefl V l.toPreorder v h1.1)
    (fun h2 ↦ @lt_irrefl V l.toPreorder v h2.1)⟩

lemma backedgeGraph_def (D : Digraph V) (l : LinearOrder V) :
    (D.backedgeGraph l).Adj =
      fun u v ↦ (@LT.lt V l.toLT u v ∧ D.Adj v u) ∨ (@LT.lt V l.toLT v u ∧ D.Adj u v) := rfl

@[simp, grind =] theorem backedgeGraph_adj (D : Digraph V) (l : LinearOrder V) (u v : V) :
    (D.backedgeGraph l).Adj u v ↔
      (@LT.lt V l.toLT u v ∧ D.Adj v u) ∨ (@LT.lt V l.toLT v u ∧ D.Adj u v) := .rfl

/-- For any tournament `D` and linear order `l` on `V`, the backedge tournament of
`D.backedgeGraph l` under `l` recovers `D`. -/
theorem IsTournament.backedgeTournament_backedgeGraph {D : Digraph V} (hD : D.IsTournament)
    (l : LinearOrder V) : (D.backedgeGraph l).backedgeTournament l = D := by
  ext u v
  by_cases hne : u = v
  · subst hne
    have hlt : ¬ @LT.lt V l.toLT u u := @lt_irrefl V l.toPreorder u
    simp only [SimpleGraph.backedgeTournament_adj, hlt, false_and, or_self,
      hD.isLoopless.not_adj_self u]
  · rcases @lt_or_gt_of_ne V l u v hne with hlt | hgt
    · have hnvu : ¬ @LT.lt V l.toLT v u := @lt_asymm V l.toPreorder u v hlt
      simp only [SimpleGraph.backedgeTournament_adj, backedgeGraph_adj, hlt, hnvu, true_and,
        false_and, or_false]
      exact (hD.adj_iff_not_adj hne).symm
    · have hnuv : ¬ @LT.lt V l.toLT u v := @lt_asymm V l.toPreorder v u hgt
      simp only [SimpleGraph.backedgeTournament_adj, backedgeGraph_adj, hgt, hnuv, true_and,
        false_and, false_or]

end BackedgeGraph
end Digraph

namespace SimpleGraph
section BackedgeRoundTrip
variable {V : Type*}

/-- For every simple graph `G` and linear order `l` on `V`, the backedge graph of
`G.backedgeTournament l` under `l` recovers `G`. -/
@[simp] theorem backedgeGraph_backedgeTournament (G : SimpleGraph V) (l : LinearOrder V) :
    (G.backedgeTournament l).backedgeGraph l = G := by
  ext u v
  by_cases hne : u = v
  · subst hne
    have hlt : ¬ @LT.lt V l.toLT u u := @lt_irrefl V l.toPreorder u
    simp only [Digraph.backedgeGraph_adj, hlt, false_and, or_self, G.loopless.irrefl u]
  · rcases @lt_or_gt_of_ne V l u v hne with hlt | hgt
    · have hnvu : ¬ @LT.lt V l.toLT v u := @lt_asymm V l.toPreorder u v hlt
      simp [hlt, hnvu, G.adj_comm]
    · have hnuv : ¬ @LT.lt V l.toLT u v := @lt_asymm V l.toPreorder v u hgt
      simp [hgt, hnuv]

/-- Every independent set `S` of `G` induces a transitive subtournament of `G.backedgeTournament l`
(all arcs inside `S` point forward along `l`). -/
theorem IsIndepSet.isTrans_induce_backedgeTournament {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (l : LinearOrder V) :
    IsTrans S ((G.backedgeTournament l).induce S).Adj := by
  have hadj : ∀ x y : S, ((G.backedgeTournament l).induce S).Adj x y ↔
      @LT.lt V l.toLT x.val y.val := by
    intro x y
    rw [Digraph.induce_adj, backedgeTournament_adj]
    exact ⟨fun h ↦ h.elim And.left fun ⟨hgt, hG⟩ ↦
        (hS x.property y.property (@ne_of_gt V l.toPreorder x.val y.val hgt) hG).elim,
      fun hlt ↦ .inl ⟨hlt, hS x.property y.property (@ne_of_lt V l.toPreorder x.val y.val hlt)⟩⟩
  exact ⟨fun x y z hxy hyz ↦ (hadj x z).mpr
    (@lt_trans V l.toPreorder x.val y.val z.val ((hadj x y).mp hxy) ((hadj y z).mp hyz))⟩

/-- Every cyclic triangle `C` of `G.backedgeTournament l` contains at least one undirected edge of
`G`. -/
theorem exists_adj_of_isCyclicTriangle_backedgeTournament {G : SimpleGraph V} {l : LinearOrder V}
    {C : Set V} (hC : (G.backedgeTournament l).IsCyclicTriangle C) :
    ∃ u ∈ C, ∃ v ∈ C, G.Adj u v := by
  by_contra hno
  push Not at hno
  have hindep : G.IsIndepSet C := fun x hx y hy _ ↦ hno x hx y hy
  have hno_tri :=
    ((G.isTournament_backedgeTournament l).induce C).isTrans_iff_not_exists_isCyclicTriangle.mp
      (hindep.isTrans_induce_backedgeTournament l)
  exact hno_tri ⟨Subtype.val ⁻¹' C,
    (Digraph.isCyclicTriangle_iff_induce_preimage Set.Subset.rfl).mp hC⟩

/-- No cyclic triangle of `G.backedgeTournament l` is an independent set of `G`. -/
theorem not_isIndepSet_of_isCyclicTriangle_backedgeTournament {G : SimpleGraph V}
    {l : LinearOrder V} {C : Set V} (hC : (G.backedgeTournament l).IsCyclicTriangle C) :
    ¬ G.IsIndepSet C := by
  intro hindep
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_of_isCyclicTriangle_backedgeTournament hC
  exact hindep hu hv huv.ne huv

end BackedgeRoundTrip
end SimpleGraph

namespace Digraph
section BackedgeChromaticBounds
variable {V : Type*}

/-- Every proper `n`-coloring of the backedge graph `D.backedgeGraph l` of a tournament `D` yields
an `n`-acyclic coloring of `D`. -/
theorem IsTournament.acyclicColorable_of_colorable_backedgeGraph {D : Digraph V}
    (hD : D.IsTournament) (l : LinearOrder V) {n : ℕ} (hcol : (D.backedgeGraph l).Colorable n) :
    D.AcyclicColorable n := by
  obtain ⟨C⟩ := hcol
  refine ⟨C, hD.isAcyclicColoring_iff_forall_isTrans.mpr fun a ↦ ?_⟩
  have htrans := (C.isIndepSet_colorClass a).isTrans_induce_backedgeTournament l
  rwa [hD.backedgeTournament_backedgeGraph l] at htrans

/-- **Backedge chromatic lower bound (`ℕ∞` form)**: for any tournament `D` and linear order `l` on
an arbitrary vertex type `V`, `D.echromaticNumber ≤ (D.backedgeGraph l).chromaticNumber`. -/
theorem IsTournament.echromaticNumber_le_chromaticNumber_backedgeGraph {D : Digraph V}
    (hD : D.IsTournament) (l : LinearOrder V) :
    D.echromaticNumber ≤ (D.backedgeGraph l).chromaticNumber := by
  by_cases htop : (D.backedgeGraph l).chromaticNumber = ⊤
  · exact htop ▸ le_top
  · have hcol := SimpleGraph.colorable_of_chromaticNumber_ne_top htop
    exact (ENat.natCast_toNat htop) ▸
      (hD.acyclicColorable_of_colorable_backedgeGraph l hcol).echromaticNumber_le

/-- **Backedge chromatic lower bound (`ℕ` form)**: for any tournament `D` and linear order `l` on a
finite vertex type `V`, `D.chromaticNumber ≤ (D.backedgeGraph l).chromaticNumber.toNat`. -/
theorem IsTournament.chromaticNumber_le_chromaticNumber_toNat_backedgeGraph [Finite V]
    {D : Digraph V} (hD : D.IsTournament) (l : LinearOrder V) :
    D.chromaticNumber ≤ (D.backedgeGraph l).chromaticNumber.toNat :=
  hD.chromaticNumber_le_iff_acyclicColorable.mpr
    (hD.acyclicColorable_of_colorable_backedgeGraph l
      (D.backedgeGraph l).colorable_chromaticNumber_of_fintype)

/-- On a transitive color class `W` of a tournament `D` ordered by `l`, if `D.backedgeGraph l` is
`(m + 1)`-clique-free, then `(D.backedgeGraph l).induce W` is properly `m`-colorable. -/
private lemma colorable_induce_backedgeGraph_of_isTrans_of_cliqueFree {D : Digraph V}
    (l : LinearOrder V) {W : Set V} (htrans : IsTrans W (D.induce W).Adj) {m : ℕ}
    (hcf : (D.backedgeGraph l).CliqueFree (m + 1)) :
    ((D.backedgeGraph l).induce W).Colorable m := by
  classical
  let H : Digraph W := ⟨fun x y ↦ @LT.lt V l.toLT x.val y.val ∧ D.Adj y.val x.val⟩
  have hH_trans : IsTrans W H.Adj :=
    ⟨fun x y z ⟨hxy_lt, hyx⟩ ⟨hyz_lt, hzy⟩ ↦
      ⟨@lt_trans V l.toPreorder x.val y.val z.val hxy_lt hyz_lt,
        induce_adj.mp (htrans.trans z y x (induce_adj.mpr hzy) (induce_adj.mpr hyx))⟩⟩
  have hle_inc : (D.backedgeGraph l).induce W ≤ H.toSimpleGraphInclusive := by
    intro x y hxy
    rw [SimpleGraph.induce_adj, backedgeGraph_adj] at hxy
    refine ⟨fun hEq ↦ ?_, hxy.imp id id⟩
    have hval : x.val = y.val := congrArg Subtype.val hEq
    exact hxy.elim (fun h ↦ @lt_irrefl V l.toPreorder x.val (hval ▸ h.1))
      fun h ↦ @lt_irrefl V l.toPreorder x.val (hval ▸ h.1)
  refine SimpleGraph.colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt hle_inc ?_
  intro u v p hp
  by_contra hge
  have hml : m ≤ p.length := Nat.le_of_not_lt hge
  have hpair : p.vertices.Pairwise H.Adj := List.isChain_iff_pairwise.mp (H.isChain_vertices p)
  have hmap_nodup : (p.vertices.map Subtype.val).Nodup :=
    (List.nodup_map_iff Subtype.val_injective).mpr ((TauCeti.ArrowWalk.isPath_def p).mp hp)
  let s : Finset V := (p.vertices.map Subtype.val).toFinset
  have hcard_s : s.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map,
      @Quiver.Path.vertices_length W ⟨H.AdjHom⟩ u v p]
  have hall_pair : ∀ {L : List W}, L.Pairwise H.Adj → ∀ ⦃x y : W⦄, x ∈ L → y ∈ L → x ≠ y →
      (D.backedgeGraph l).Adj x.val y.val := by
    intro L hL
    induction hL with
    | nil => intro x _ hx; cases hx
    | @cons z zs hzs _ ih =>
      intro x y hx hy hxy
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact .inl (hzs y hy')
      · exact .inr (hzs x hx')
      · exact ih hx' hy' hxy
  have hclique : (D.backedgeGraph l).IsClique (s : Set V) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hb))
    exact hall_pair hpair hx hy fun h ↦ hab (congrArg Subtype.val h)
  exact hcf.mono (Nat.succ_le_succ hml) s ⟨hclique, hcard_s⟩

/-- **Backedge product colorability**: on an arbitrary vertex type `V`, if a tournament `D` is
`k`-acyclically colorable and `D.backedgeGraph l` is `(m + 1)`-clique-free, then `D.backedgeGraph l`
is properly `(m * k)`-colorable. -/
theorem IsTournament.colorable_backedgeGraph_of_acyclicColorable_of_cliqueFree {D : Digraph V}
    (hD : D.IsTournament) (l : LinearOrder V) {k m : ℕ} (hcol : D.AcyclicColorable k)
    (hcf : (D.backedgeGraph l).CliqueFree (m + 1)) :
    (D.backedgeGraph l).Colorable (m * k) := by
  obtain ⟨c, hc⟩ := hcol
  rw [hD.isAcyclicColoring_iff_forall_isTrans] at hc
  let col : ∀ a : Fin k, ((D.backedgeGraph l).induce (c ⁻¹' {a})).Coloring (Fin m) :=
    fun a ↦ (colorable_induce_backedgeGraph_of_isTrans_of_cliqueFree l (hc a) hcf).some
  have haux : ∀ (u v : V) (a b : Fin k) (hu : c u = a) (hv : c v = b),
      finProdFinEquiv (col a ⟨u, hu⟩, a) = finProdFinEquiv (col b ⟨v, hv⟩, b) →
      (D.backedgeGraph l).Adj u v → False := by
    intro u v a b hu hv hEq huv
    have hp := finProdFinEquiv.injective hEq
    have hab : a = b := congrArg Prod.snd hp
    subst hab
    exact (col a).valid (SimpleGraph.induce_adj.mpr huv) (congrArg Prod.fst hp)
  exact ⟨SimpleGraph.Coloring.mk (fun v ↦ finProdFinEquiv (col (c v) ⟨v, rfl⟩, c v))
    fun {u v} huv hEq ↦ haux u v (c u) (c v) rfl rfl hEq huv⟩

/-- **Backedge chromatic–clique upper bound (`ℕ∞` form)**: for any tournament `D` and linear order
`l` on a finite vertex type `V`,
`(D.backedgeGraph l).chromaticNumber ≤ ((D.backedgeGraph l).cliqueNum : ℕ∞) * D.echromaticNumber`.
-/
theorem IsTournament.chromaticNumber_backedgeGraph_le_cliqueNum_mul [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (l : LinearOrder V) :
    (D.backedgeGraph l).chromaticNumber ≤
      ((D.backedgeGraph l).cliqueNum : ℕ∞) * D.echromaticNumber := by
  have hcf : (D.backedgeGraph l).CliqueFree ((D.backedgeGraph l).cliqueNum + 1) := by
    intro s hs
    have hle : s.card ≤ (D.backedgeGraph l).cliqueNum := hs.isClique.card_le_cliqueNum
    have hcard := hs.card_eq; omega
  have hcolD := acyclicColorable_chromaticNumber_of_ne_top hD.echromaticNumber_ne_top
  have hcolG := hD.colorable_backedgeGraph_of_acyclicColorable_of_cliqueFree l hcolD hcf
  calc
    (D.backedgeGraph l).chromaticNumber
      ≤ (((D.backedgeGraph l).cliqueNum * D.chromaticNumber : ℕ) : ℕ∞) := hcolG.chromaticNumber_le
    _ = ((D.backedgeGraph l).cliqueNum : ℕ∞) * (D.chromaticNumber : ℕ∞) := Nat.cast_mul _ _
    _ = ((D.backedgeGraph l).cliqueNum : ℕ∞) * D.echromaticNumber := by
      rw [hD.natCast_chromaticNumber_eq_echromaticNumber]

/-- **Backedge chromatic–clique upper bound (`ℕ` form)**: for any tournament `D` and linear order
`l` on a finite vertex type `V`,
`(D.backedgeGraph l).chromaticNumber.toNat ≤ (D.backedgeGraph l).cliqueNum * D.chromaticNumber`. -/
theorem IsTournament.chromaticNumber_toNat_backedgeGraph_le_cliqueNum_mul [Finite V]
    {D : Digraph V} (hD : D.IsTournament) (l : LinearOrder V) :
    (D.backedgeGraph l).chromaticNumber.toNat ≤
      (D.backedgeGraph l).cliqueNum * D.chromaticNumber := by
  cases nonempty_fintype V
  have hne : (D.backedgeGraph l).chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, (D.backedgeGraph l).colorable_of_fintype⟩
  have hle := hD.chromaticNumber_backedgeGraph_le_cliqueNum_mul l
  rwa [← ENat.natCast_toNat hne, ← hD.natCast_chromaticNumber_eq_echromaticNumber, ← Nat.cast_mul,
    Nat.cast_le] at hle

/-- **Triangle-free backedge chromatic upper bound (`ℕ∞` form)**: on an arbitrary vertex type `V`,
if `D` is a tournament and `D.backedgeGraph l` is triangle-free (`CliqueFree 3`), then
`(D.backedgeGraph l).chromaticNumber ≤ 2 * D.echromaticNumber`. -/
theorem IsTournament.chromaticNumber_backedgeGraph_le_two_mul_of_cliqueFree_three {D : Digraph V}
    (hD : D.IsTournament) (l : LinearOrder V) (hcf : (D.backedgeGraph l).CliqueFree 3) :
    (D.backedgeGraph l).chromaticNumber ≤ 2 * D.echromaticNumber := by
  by_cases htop : D.echromaticNumber = ⊤
  · exact htop ▸ le_top
  · have hcolD := acyclicColorable_chromaticNumber_of_ne_top htop
    have hcolG := hD.colorable_backedgeGraph_of_acyclicColorable_of_cliqueFree l hcolD (m := 2) hcf
    calc
      (D.backedgeGraph l).chromaticNumber ≤ ((2 * D.chromaticNumber : ℕ) : ℕ∞) :=
        hcolG.chromaticNumber_le
      _ = 2 * (D.chromaticNumber : ℕ∞) := by push_cast; rfl
      _ = 2 * D.echromaticNumber := by rw [chromaticNumber_def, ENat.natCast_toNat htop]

/-- **Triangle-free backedge chromatic upper bound (`ℕ` form)**: on a finite vertex type `V`, if
`D` is a tournament and `D.backedgeGraph l` is triangle-free (`CliqueFree 3`), then
`(D.backedgeGraph l).chromaticNumber.toNat ≤ 2 * D.chromaticNumber`. -/
theorem IsTournament.chromaticNumber_toNat_backedgeGraph_le_two_mul_of_cliqueFree_three [Finite V]
    {D : Digraph V} (hD : D.IsTournament) (l : LinearOrder V)
    (hcf : (D.backedgeGraph l).CliqueFree 3) :
    (D.backedgeGraph l).chromaticNumber.toNat ≤ 2 * D.chromaticNumber := by
  cases nonempty_fintype V
  have hne : (D.backedgeGraph l).chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, (D.backedgeGraph l).colorable_of_fintype⟩
  have hle := hD.chromaticNumber_backedgeGraph_le_two_mul_of_cliqueFree_three l hcf
  rw [← ENat.natCast_toNat hne, ← hD.natCast_chromaticNumber_eq_echromaticNumber] at hle
  exact_mod_cast hle

/-- **Triangle-free backedge chromatic lower bound (`ℝ` form)**: on a finite vertex type `V`, if
`D` is a tournament and `D.backedgeGraph l` is triangle-free (`CliqueFree 3`), then
`((D.backedgeGraph l).chromaticNumber.toNat : ℝ) / 2 ≤ (D.chromaticNumber : ℝ)`. -/
theorem IsTournament.chromaticNumber_toNat_div_two_le_chromaticNumber [Finite V]
    {D : Digraph V} (hD : D.IsTournament) (l : LinearOrder V)
    (hcf : (D.backedgeGraph l).CliqueFree 3) :
    ((D.backedgeGraph l).chromaticNumber.toNat : ℝ) / 2 ≤ (D.chromaticNumber : ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast hD.chromaticNumber_toNat_backedgeGraph_le_two_mul_of_cliqueFree_three l hcf

end BackedgeChromaticBounds
end Digraph

namespace SimpleGraph
section BackedgeTournamentBounds
variable {V : Type*}

/-- For any simple graph `G` and linear order `l` on `V`,
`(G.backedgeTournament l).echromaticNumber ≤ G.chromaticNumber`. -/
theorem echromaticNumber_backedgeTournament_le (G : SimpleGraph V) (l : LinearOrder V) :
    (G.backedgeTournament l).echromaticNumber ≤ G.chromaticNumber := by
  simpa [G.backedgeGraph_backedgeTournament l] using
    (G.isTournament_backedgeTournament l).echromaticNumber_le_chromaticNumber_backedgeGraph l

/-- For any simple graph `G` and linear order `l` on a finite vertex type `V`,
`(G.backedgeTournament l).chromaticNumber ≤ G.chromaticNumber.toNat`. -/
theorem chromaticNumber_backedgeTournament_le_toNat [Finite V] (G : SimpleGraph V)
    (l : LinearOrder V) :
    (G.backedgeTournament l).chromaticNumber ≤ G.chromaticNumber.toNat := by
  simpa [G.backedgeGraph_backedgeTournament l] using
    (G.isTournament_backedgeTournament l).chromaticNumber_le_chromaticNumber_toNat_backedgeGraph l

/-- If `(G.backedgeTournament l).AcyclicColorable k` and `G.CliqueFree (m + 1)`, then
`G.Colorable (m * k)`. -/
theorem colorable_of_acyclicColorable_backedgeTournament_of_cliqueFree {G : SimpleGraph V}
    {l : LinearOrder V} {k m : ℕ} (hcol : (G.backedgeTournament l).AcyclicColorable k)
    (hcf : G.CliqueFree (m + 1)) : G.Colorable (m * k) := by
  simpa [G.backedgeGraph_backedgeTournament l] using
    (G.isTournament_backedgeTournament l).colorable_backedgeGraph_of_acyclicColorable_of_cliqueFree
      l hcol (by simpa [G.backedgeGraph_backedgeTournament l] using hcf)

/-- On a finite vertex type `V`,
`G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) * (G.backedgeTournament l).echromaticNumber`. -/
theorem chromaticNumber_le_cliqueNum_mul_backedgeTournament [Finite V] (G : SimpleGraph V)
    (l : LinearOrder V) :
    G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) * (G.backedgeTournament l).echromaticNumber := by
  simpa [G.backedgeGraph_backedgeTournament l] using
    (G.isTournament_backedgeTournament l).chromaticNumber_backedgeGraph_le_cliqueNum_mul l

/-- On a finite vertex type `V`,
`G.chromaticNumber.toNat ≤ G.cliqueNum * (G.backedgeTournament l).chromaticNumber`. -/
theorem chromaticNumber_toNat_le_cliqueNum_mul_backedgeTournament [Finite V] (G : SimpleGraph V)
    (l : LinearOrder V) :
    G.chromaticNumber.toNat ≤ G.cliqueNum * (G.backedgeTournament l).chromaticNumber := by
  simpa [G.backedgeGraph_backedgeTournament l] using
    (G.isTournament_backedgeTournament l).chromaticNumber_toNat_backedgeGraph_le_cliqueNum_mul l

/-- For any triangle-free simple graph `G` (`G.CliqueFree 3`) and linear order `l` on `V`,
`G.chromaticNumber ≤ 2 * (G.backedgeTournament l).echromaticNumber`. -/
theorem chromaticNumber_le_two_mul_backedgeTournament_of_cliqueFree_three {G : SimpleGraph V}
    (l : LinearOrder V) (hcf : G.CliqueFree 3) :
    G.chromaticNumber ≤ 2 * (G.backedgeTournament l).echromaticNumber := by
  have hT := G.isTournament_backedgeTournament l
  have hcf' : ((G.backedgeTournament l).backedgeGraph l).CliqueFree 3 := by
    simpa [G.backedgeGraph_backedgeTournament l] using hcf
  simpa [G.backedgeGraph_backedgeTournament l] using
    hT.chromaticNumber_backedgeGraph_le_two_mul_of_cliqueFree_three l hcf'

/-- For any triangle-free simple graph `G` (`G.CliqueFree 3`) and linear order `l` on a finite
vertex type `V`, `G.chromaticNumber.toNat ≤ 2 * (G.backedgeTournament l).chromaticNumber`. -/
theorem chromaticNumber_toNat_le_two_mul_backedgeTournament_of_cliqueFree_three [Finite V]
    {G : SimpleGraph V} (l : LinearOrder V) (hcf : G.CliqueFree 3) :
    G.chromaticNumber.toNat ≤ 2 * (G.backedgeTournament l).chromaticNumber := by
  have hT := G.isTournament_backedgeTournament l
  have hcf' : ((G.backedgeTournament l).backedgeGraph l).CliqueFree 3 := by
    simpa [G.backedgeGraph_backedgeTournament l] using hcf
  simpa [G.backedgeGraph_backedgeTournament l] using
    hT.chromaticNumber_toNat_backedgeGraph_le_two_mul_of_cliqueFree_three l hcf'

/-- For any triangle-free simple graph `G` (`G.CliqueFree 3`) and linear order `l` on a finite
vertex type `V`,
`(G.chromaticNumber.toNat : ℝ) / 2 ≤ ((G.backedgeTournament l).chromaticNumber : ℝ)`. -/
theorem chromaticNumber_toNat_div_two_le_chromaticNumber_backedgeTournament [Finite V]
    {G : SimpleGraph V} (l : LinearOrder V) (hcf : G.CliqueFree 3) :
    (G.chromaticNumber.toNat : ℝ) / 2 ≤ ((G.backedgeTournament l).chromaticNumber : ℝ) := by
  simpa [G.backedgeGraph_backedgeTournament l] using
    (G.isTournament_backedgeTournament l).chromaticNumber_toNat_div_two_le_chromaticNumber
      l (by simpa [G.backedgeGraph_backedgeTournament l] using hcf)

end BackedgeTournamentBounds
end SimpleGraph
