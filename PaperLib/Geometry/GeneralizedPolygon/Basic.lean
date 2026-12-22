module

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Thick Generalized Polygons, Low-Gonality Equivalences, and Even-Gonality Cardinalities

Bipartite Levi-graph theory of thick generalized `n`-gons (`Configuration.IsGeneralizedPolygon`,
`3 ≤ n`) over arbitrary configurations `(P, L)` with `[Membership P L]`, equivalences at `n = 3`
and `n = 4`, finite `[Nontrivial]` separating witnesses, and finiteness, distance-sphere counts,
and closed point/line cardinalities for even gonality `n = 2 * m` (`Configuration.HasPolygonOrder`).

## Main declarations

- `Configuration.IsGeneralizedPolygon`, `Configuration.isGeneralizedPolygon_iff`,
  `Configuration.IsGeneralizedHexagon`, `Configuration.IsGeneralizedOctagon`.
- `Configuration.colorable_two_leviGraph`, `Configuration.dualLeviGraphIso`,
  `Configuration.partialLinear_iff_four_lt_egirth_leviGraph`,
  `Configuration.partialLinear_iff_six_le_egirth_leviGraph`,
  `Configuration.IsGeneralizedPolygon.instPartialLinear`,
  `Configuration.IsGeneralizedPolygon.instNondegenerate`,
  `Configuration.Dual.instIsGeneralizedPolygon`, `Configuration.Iso.isGeneralizedPolygon_iff`.
- `Configuration.IsGeneralizedPolygon.toProjectivePlane`,
  `Configuration.ProjectivePlane.isGeneralizedPolygon_three`,
  `Configuration.isGeneralizedPolygon_three_iff`,
  `Configuration.IsGeneralizedPolygon.isGeneralizedQuadrangle`,
  `Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four`,
  `Configuration.isGeneralizedPolygon_four_iff`.
- `Configuration.CompleteThreeLine`, `Configuration.completeThree_separating_witness`,
  `Configuration.ThinTriangleLine`, `Configuration.thinTriangle_separating_witness`,
  `Configuration.DisjointTwoFano`, `Configuration.disjointTwoFano_separating_witness`.
- `Configuration.HasPolygonOrder`, `Configuration.leviSphere`,
  `Configuration.existsUnique_adj_mem_leviSphere_sub_one`,
  `Configuration.not_adj_of_mem_leviSphere`, `Configuration.ncard_leviSphere_odd`,
  `Configuration.ncard_leviSphere_even`, `Configuration.ncard_leviSphere_two_mul`,
  `Configuration.natCard_points_of_even`, `Configuration.natCard_lines_of_even`.

## References

* Zixiang Xu, Gennian Ge, *A note on multicolor Ramsey number of small odd cycles versus a large
  clique*, arXiv:2110.09799 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Configuration

/-! ### Section 1: Thick Generalized Polygons -/

section GeneralizedPolygonAxioms
/-- A point-line configuration `(P, L)` is a *thick generalized `n`-gon* if `3 ≤ n`, its bipartite
Levi incidence graph `Configuration.leviGraph P L` is connected with extended diameter `n` and
extended girth `2 * n`, every line contains at least three pairwise distinct points, and every
point lies on at least three pairwise distinct lines. -/
class IsGeneralizedPolygon (P L : Type*) [Membership P L] (n : ℕ) : Prop where
  /-- Gonality is at least `3`. -/
  three_le_gonality : 3 ≤ n
  /-- The bipartite Levi incidence graph is connected. -/
  connected_leviGraph : (leviGraph P L).Connected
  /-- The extended diameter of the Levi incidence graph equals `n`. -/
  ediam_leviGraph : (leviGraph P L).ediam = n
  /-- The extended girth of the Levi incidence graph equals `2 * n`. -/
  egirth_leviGraph : (leviGraph P L).egirth = (2 * n : ℕ)
  /-- Line thickness: every line contains at least three pairwise distinct points. -/
  three_le_pointsOn : ∀ l : L, ∃ p₁ p₂ p₃ : P,
    p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃
  /-- Point thickness: every point lies on at least three pairwise distinct lines. -/
  three_le_linesThrough : ∀ p : P, ∃ l₁ l₂ l₃ : L,
    p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃
variable {P L : Type*} [Membership P L] {n : ℕ}
/-- Explicit characterization of `Configuration.IsGeneralizedPolygon`. -/
@[simp, grind =] lemma isGeneralizedPolygon_iff :
    IsGeneralizedPolygon P L n ↔
      3 ≤ n ∧ (leviGraph P L).Connected ∧ (leviGraph P L).ediam = n ∧
      (leviGraph P L).egirth = (2 * n : ℕ) ∧
      (∀ l : L, ∃ p₁ p₂ p₃ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
      (∀ p : P, ∃ l₁ l₂ l₃ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) :=
  ⟨fun h ↦ ⟨h.three_le_gonality, h.connected_leviGraph, h.ediam_leviGraph, h.egirth_leviGraph,
    h.three_le_pointsOn, h.three_le_linesThrough⟩,
   fun ⟨h3, hconn, hdiam, hgirth, hpts, hlns⟩ ↦ ⟨h3, hconn, hdiam, hgirth, hpts, hlns⟩⟩
end GeneralizedPolygonAxioms

/-- A *thick generalized hexagon* is a thick generalized `6`-gon. -/
abbrev IsGeneralizedHexagon (P L : Type*) [Membership P L] : Prop := IsGeneralizedPolygon P L 6
/-- A *thick generalized octagon* is a thick generalized `8`-gon. -/
abbrev IsGeneralizedOctagon (P L : Type*) [Membership P L] : Prop := IsGeneralizedPolygon P L 8

/-! ### Section 2: Bipartiteness, Walk/Distance Parity, Partial Linearity, Duality -/

section BasicProperties
private lemma simpleGraphIso_ediam_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.ediam = H.ediam :=
  le_antisymm
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ (e.edist_eq u v).symm.trans_le
      SimpleGraph.edist_le_ediam)
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ (e.symm.edist_eq u v).symm.trans_le
      SimpleGraph.edist_le_ediam)

section AnyConfiguration
variable {P L : Type*} [Membership P L]
variable (P L) in
/-- The Levi incidence graph of any point-line configuration is `2`-colorable. -/
theorem colorable_two_leviGraph : (leviGraph P L).Colorable 2 := isBipartite_leviGraph P L
/-- Every walk between two point vertices in `leviGraph P L` has even length. -/
theorem even_length_walk_inl_inl {p₁ p₂ : P}
    (w : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₂)) : Even w.length :=
  even_length_walk_leviGraph_inl_inl w
/-- Every walk between two line vertices in `leviGraph P L` has even length. -/
theorem even_length_walk_inr_inr {l₁ l₂ : L}
    (w : (leviGraph P L).Walk (Sum.inr l₁) (Sum.inr l₂)) : Even w.length :=
  even_length_walk_leviGraph_inr_inr w
/-- Every walk from a point vertex to a line vertex in `leviGraph P L` has odd length. -/
theorem odd_length_walk_inl_inr {p : P} {l : L}
    (w : (leviGraph P L).Walk (Sum.inl p) (Sum.inr l)) : Odd w.length :=
  odd_length_walk_leviGraph_inl_inr w
/-- Every walk from a line vertex to a point vertex in `leviGraph P L` has odd length. -/
theorem odd_length_walk_inr_inl {l : L} {p : P}
    (w : (leviGraph P L).Walk (Sum.inr l) (Sum.inl p)) : Odd w.length :=
  odd_length_walk_leviGraph_inr_inl w
/-- Two point vertices at finite extended distance in `leviGraph P L` have even graph distance. -/
theorem even_dist_leviGraph_inl_inl {p₁ p₂ : P}
    (h : (leviGraph P L).edist (Sum.inl p₁) (Sum.inl p₂) < ⊤) :
    Even ((leviGraph P L).dist (Sum.inl p₁) (Sum.inl p₂)) :=
  let ⟨w, hw⟩ := (SimpleGraph.reachable_of_edist_ne_top h.ne).exists_walk_length_eq_dist
  hw ▸ even_length_walk_inl_inl w
/-- Two line vertices at finite extended distance in `leviGraph P L` have even graph distance. -/
theorem even_dist_leviGraph_inr_inr {l₁ l₂ : L}
    (h : (leviGraph P L).edist (Sum.inr l₁) (Sum.inr l₂) < ⊤) :
    Even ((leviGraph P L).dist (Sum.inr l₁) (Sum.inr l₂)) :=
  let ⟨w, hw⟩ := (SimpleGraph.reachable_of_edist_ne_top h.ne).exists_walk_length_eq_dist
  hw ▸ even_length_walk_inr_inr w
/-- A point vertex and a line vertex at finite extended distance have odd graph distance. -/
theorem odd_dist_leviGraph_inl_inr {p : P} {l : L}
    (h : (leviGraph P L).edist (Sum.inl p) (Sum.inr l) < ⊤) :
    Odd ((leviGraph P L).dist (Sum.inl p) (Sum.inr l)) :=
  let ⟨w, hw⟩ := (SimpleGraph.reachable_of_edist_ne_top h.ne).exists_walk_length_eq_dist
  hw ▸ odd_length_walk_inl_inr w
/-- A line vertex and a point vertex at finite extended distance have odd graph distance. -/
theorem odd_dist_leviGraph_inr_inl {l : L} {p : P}
    (h : (leviGraph P L).edist (Sum.inr l) (Sum.inl p) < ⊤) :
    Odd ((leviGraph P L).dist (Sum.inr l) (Sum.inl p)) :=
  let ⟨w, hw⟩ := (SimpleGraph.reachable_of_edist_ne_top h.ne).exists_walk_length_eq_dist
  hw ▸ odd_length_walk_inr_inl w
/-- Every simple cycle in `leviGraph P L` has even length. -/
theorem even_length_of_isCycle_leviGraph {u : P ⊕ L} {c : (leviGraph P L).Walk u u}
    (_hc : c.IsCycle) : Even c.length := even_length_walk_leviGraph_self c
variable (P L) in
/-- Canonical graph isomorphism from `leviGraph (Dual L) (Dual P)` to `leviGraph P L`. -/
def dualLeviGraphIso : leviGraph (Dual L) (Dual P) ≃g leviGraph P L := (leviGraphDualIso P L).symm
variable (P L) in
/-- Definitional unfolding of `Configuration.dualLeviGraphIso`. -/
lemma dualLeviGraphIso_def : dualLeviGraphIso P L = (leviGraphDualIso P L).symm := rfl
/-- Action of `Configuration.dualLeviGraphIso` on a dual line vertex `Sum.inl l`. -/
@[simp, grind =] lemma dualLeviGraphIso_apply_inl (l : Dual L) :
    dualLeviGraphIso P L (Sum.inl l) = Sum.inr (Dual.ofDual l) := rfl
/-- Action of `Configuration.dualLeviGraphIso` on a dual point vertex `Sum.inr p`. -/
@[simp, grind =] lemma dualLeviGraphIso_apply_inr (p : Dual P) :
    dualLeviGraphIso P L (Sum.inr p) = Sum.inl (Dual.ofDual p) := rfl
/-- Action of `(Configuration.dualLeviGraphIso P L).symm` on a point vertex `Sum.inl p`. -/
@[simp, grind =] lemma dualLeviGraphIso_symm_apply_inl (p : P) :
    (dualLeviGraphIso P L).symm (Sum.inl p) = Sum.inr (Dual.toDual p) := rfl
/-- Action of `(Configuration.dualLeviGraphIso P L).symm` on a line vertex `Sum.inr l`. -/
@[simp, grind =] lemma dualLeviGraphIso_symm_apply_inr (l : L) :
    (dualLeviGraphIso P L).symm (Sum.inr l) = Sum.inl (Dual.toDual l) := rfl
/-- `(P, L)` is partial linear if and only if `(6 : ℕ∞) ≤ (leviGraph P L).egirth`. -/
theorem partialLinear_iff_six_le_egirth_leviGraph :
    PartialLinear P L ↔ (6 : ℕ∞) ≤ (leviGraph P L).egirth :=
  six_le_egirth_leviGraph_iff_partialLinear.symm
/-- `(P, L)` is partial linear if and only if `(4 : ℕ∞) < (leviGraph P L).egirth`. -/
theorem partialLinear_iff_four_lt_egirth_leviGraph :
    PartialLinear P L ↔ (4 : ℕ∞) < (leviGraph P L).egirth := by
  rw [partialLinear_iff_six_le_egirth_leviGraph]
  refine ⟨lt_of_lt_of_le (by decide), fun hlt ↦ ?_⟩
  by_contra hnot6
  have h4 := egirth_leviGraph_eq_four_iff_not_partialLinear.mpr
    (mt six_le_egirth_leviGraph_iff_partialLinear.mpr hnot6)
  exact lt_irrefl _ (h4 ▸ hlt)
end AnyConfiguration

section GeneralizedPolygonProperties
variable {P L : Type*} [Membership P L] {n : ℕ}
/-- Every thick generalized `n`-gon contains at least three pairwise distinct points. -/
theorem IsGeneralizedPolygon.exists_three_points [hG : IsGeneralizedPolygon P L n] :
    ∃ p₁ p₂ p₃ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  obtain ⟨u⟩ := hG.connected_leviGraph.nonempty
  rcases u with p | l
  · obtain ⟨l, -⟩ := hG.three_le_linesThrough p
    obtain ⟨p₁, p₂, p₃, _, _, _, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_pointsOn l
    exact ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃⟩
  · obtain ⟨p₁, p₂, p₃, _, _, _, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_pointsOn l
    exact ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃⟩
/-- The dual configuration `(Dual L, Dual P)` of a thick generalized `n`-gon is a thick
generalized `n`-gon. -/
instance Dual.instIsGeneralizedPolygon [hG : IsGeneralizedPolygon P L n] :
    IsGeneralizedPolygon (Dual L) (Dual P) n where
  three_le_gonality := hG.three_le_gonality
  connected_leviGraph := (dualLeviGraphIso P L).connected_iff.mpr hG.connected_leviGraph
  ediam_leviGraph := (simpleGraphIso_ediam_eq (dualLeviGraphIso P L)).trans hG.ediam_leviGraph
  egirth_leviGraph := (dualLeviGraphIso P L).egirth_eq.trans hG.egirth_leviGraph
  three_le_pointsOn p := by
    obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_linesThrough (Dual.ofDual p)
    exact ⟨Dual.toDual l₁, Dual.toDual l₂, Dual.toDual l₃, h₁, h₂, h₃,
      Dual.toDual.injective.ne h₁₂, Dual.toDual.injective.ne h₁₃, Dual.toDual.injective.ne h₂₃⟩
  three_le_linesThrough l := by
    obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_pointsOn (Dual.ofDual l)
    exact ⟨Dual.toDual p₁, Dual.toDual p₂, Dual.toDual p₃, h₁, h₂, h₃,
      Dual.toDual.injective.ne h₁₂, Dual.toDual.injective.ne h₁₃, Dual.toDual.injective.ne h₂₃⟩
/-- Every thick generalized `n`-gon contains at least three pairwise distinct lines. -/
theorem IsGeneralizedPolygon.exists_three_lines [IsGeneralizedPolygon P L n] :
    ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := by
  obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃⟩ := exists_three_points (P := Dual L) (L := Dual P) (n := n)
  exact ⟨Dual.ofDual l₁, Dual.ofDual l₂, Dual.ofDual l₃,
    Dual.ofDual.injective.ne h₁₂, Dual.ofDual.injective.ne h₁₃, Dual.ofDual.injective.ne h₂₃⟩
/-- The point carrier of a thick generalized `n`-gon is nonempty. -/
theorem IsGeneralizedPolygon.nonempty_points [IsGeneralizedPolygon P L n] : Nonempty P :=
  let ⟨p, _⟩ := exists_three_points (P := P) (L := L) (n := n); ⟨p⟩
/-- The line carrier of a thick generalized `n`-gon is nonempty. -/
theorem IsGeneralizedPolygon.nonempty_lines [IsGeneralizedPolygon P L n] : Nonempty L :=
  let ⟨l, _⟩ := exists_three_lines (P := P) (L := L) (n := n); ⟨l⟩
/-- The point carrier of a thick generalized `n`-gon is nontrivial. -/
theorem IsGeneralizedPolygon.nontrivial_points [IsGeneralizedPolygon P L n] : Nontrivial P :=
  let ⟨p₁, p₂, _, hne, _⟩ := exists_three_points (P := P) (L := L) (n := n); ⟨⟨p₁, p₂, hne⟩⟩
/-- The line carrier of a thick generalized `n`-gon is nontrivial. -/
theorem IsGeneralizedPolygon.nontrivial_lines [IsGeneralizedPolygon P L n] : Nontrivial L :=
  let ⟨l₁, l₂, _, hne, _⟩ := exists_three_lines (P := P) (L := L) (n := n); ⟨⟨l₁, l₂, hne⟩⟩
/-- Every thick generalized `n`-gon is partial linear. -/
theorem IsGeneralizedPolygon.instPartialLinear [hG : IsGeneralizedPolygon P L n] :
    PartialLinear P L := by
  rw [partialLinear_iff_six_le_egirth_leviGraph, hG.egirth_leviGraph]
  change ((6 : ℕ) : ℕ∞) ≤ (2 * n : ℕ)
  exact Nat.cast_le.mpr (by have := hG.three_le_gonality; omega)
private lemma exists_not_mem_point [hG : IsGeneralizedPolygon P L n] (l : L) :
    ∃ p : P, p ∉ l := by
  classical
  have hpl : PartialLinear P L := IsGeneralizedPolygon.instPartialLinear (P := P) (L := L) (n := n)
  obtain ⟨p₁, _, _, hp₁l, _⟩ := hG.three_le_pointsOn l
  obtain ⟨m₁, m₂, _, hm₁, hm₂, _, hm₁₂, _⟩ := hG.three_le_linesThrough p₁
  obtain ⟨m, hml, hp₁m⟩ : ∃ m : L, m ≠ l ∧ p₁ ∈ m :=
    if h : m₁ = l then ⟨m₂, fun h' ↦ hm₁₂ (h.trans h'.symm), hm₂⟩ else ⟨m₁, h, hm₁⟩
  obtain ⟨q₁, q₂, _, hq₁m, hq₂m, _, hq₁₂, _⟩ := hG.three_le_pointsOn m
  by_cases hqp : q₁ = p₁
  · exact ⟨q₂, fun hq₂l ↦ hml (hpl.eq_of_ne_point hq₁₂.symm hq₂m (hqp ▸ hp₁m) hq₂l (hqp ▸ hp₁l))⟩
  · exact ⟨q₁, fun hq₁l ↦ hml (hpl.eq_of_ne_point hqp hq₁m hp₁m hq₁l hp₁l)⟩
/-- Every thick generalized `n`-gon is a `Configuration.Nondegenerate` configuration. -/
theorem IsGeneralizedPolygon.instNondegenerate [IsGeneralizedPolygon P L n] :
    Nondegenerate P L where
  exists_point := exists_not_mem_point (P := P) (L := L) (n := n)
  exists_line p :=
    let ⟨l, hl⟩ := exists_not_mem_point (P := Dual L) (L := Dual P) (n := n) (Dual.toDual p)
    ⟨Dual.ofDual l, hl⟩
  eq_or_eq := (instPartialLinear (P := P) (L := L) (n := n)).eq_or_eq
end GeneralizedPolygonProperties

section IsoTransport
variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] {n : ℕ}
/-- Transport `Configuration.IsGeneralizedPolygon` forward along an incidence isomorphism. -/
theorem Iso.isGeneralizedPolygon (e : Iso P₁ L₁ P₂ L₂) [hG : IsGeneralizedPolygon P₁ L₁ n] :
    IsGeneralizedPolygon P₂ L₂ n where
  three_le_gonality := hG.three_le_gonality
  connected_leviGraph := e.leviGraphIso.connected_iff.mp hG.connected_leviGraph
  ediam_leviGraph := (simpleGraphIso_ediam_eq e.leviGraphIso).symm.trans hG.ediam_leviGraph
  egirth_leviGraph := e.leviGraphIso.egirth_eq.symm.trans hG.egirth_leviGraph
  three_le_pointsOn l := by
    obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_pointsOn (e.lineEquiv.symm l)
    exact ⟨e.pointEquiv p₁, e.pointEquiv p₂, e.pointEquiv p₃,
      e.pointEquiv_mem_iff.mpr h₁, e.pointEquiv_mem_iff.mpr h₂, e.pointEquiv_mem_iff.mpr h₃,
      e.pointEquiv.injective.ne h₁₂, e.pointEquiv.injective.ne h₁₃, e.pointEquiv.injective.ne h₂₃⟩
  three_le_linesThrough p := by
    obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      hG.three_le_linesThrough (e.pointEquiv.symm p)
    exact ⟨e.lineEquiv l₁, e.lineEquiv l₂, e.lineEquiv l₃,
      e.mem_lineEquiv_iff.mpr h₁, e.mem_lineEquiv_iff.mpr h₂, e.mem_lineEquiv_iff.mpr h₃,
      e.lineEquiv.injective.ne h₁₂, e.lineEquiv.injective.ne h₁₃, e.lineEquiv.injective.ne h₂₃⟩
/-- Being a thick generalized `n`-gon is invariant under incidence isomorphism. -/
theorem Iso.isGeneralizedPolygon_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsGeneralizedPolygon P₁ L₁ n ↔ IsGeneralizedPolygon P₂ L₂ n :=
  ⟨fun h ↦ @Iso.isGeneralizedPolygon _ _ _ _ _ _ n e h,
   fun h ↦ @Iso.isGeneralizedPolygon _ _ _ _ _ _ n e.symm h⟩
end IsoTransport
end BasicProperties

/-! ### Section 3: Equivalences at `n = 3` and `n = 4` -/

section LowGonalityEquivalences
variable {P L : Type*} [Membership P L]
/-- Every thick generalized `3`-gon (possibly infinite) admits a `Configuration.ProjectivePlane`
structure. -/
@[instance_reducible]
noncomputable def IsGeneralizedPolygon.toProjectivePlane [hG : IsGeneralizedPolygon P L 3] :
    ProjectivePlane P L :=
  projectivePlaneOfLeviGraph hG.connected_leviGraph
    (by rw [hG.egirth_leviGraph]; rfl) (by rw [hG.ediam_leviGraph]; rfl)
    (fun p ↦ by
      obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_linesThrough p
      exact ENat.three_le_card_iff.mpr ⟨⟨l₁, h₁⟩, ⟨l₂, h₂⟩, ⟨l₃, h₃⟩,
        Subtype.coe_ne_coe.mp h₁₂, Subtype.coe_ne_coe.mp h₁₃, Subtype.coe_ne_coe.mp h₂₃⟩)
    (fun l ↦ by
      obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_pointsOn l
      exact ENat.three_le_card_iff.mpr ⟨⟨p₁, h₁⟩, ⟨p₂, h₂⟩, ⟨p₃, h₃⟩,
        Subtype.coe_ne_coe.mp h₁₂, Subtype.coe_ne_coe.mp h₁₃, Subtype.coe_ne_coe.mp h₂₃⟩)
/-- Every (possibly infinite) `Configuration.ProjectivePlane` is a thick generalized `3`-gon. -/
theorem ProjectivePlane.isGeneralizedPolygon_three [ProjectivePlane P L] :
    IsGeneralizedPolygon P L 3 where
  three_le_gonality := le_rfl
  connected_leviGraph := ProjectivePlane.connected_leviGraph
  ediam_leviGraph := ProjectivePlane.ediam_leviGraph
  egirth_leviGraph := ProjectivePlane.egirth_leviGraph
  three_le_pointsOn l := by
    obtain ⟨⟨p₁, h₁⟩, ⟨p₂, h₂⟩, ⟨p₃, h₃⟩, h₁₂, h₁₃, h₂₃⟩ :=
      ENat.three_le_card_iff.mp (ProjectivePlane.three_le_enatCard_pointsOn l)
    exact ⟨p₁, p₂, p₃, h₁, h₂, h₃,
      Subtype.coe_ne_coe.mpr h₁₂, Subtype.coe_ne_coe.mpr h₁₃, Subtype.coe_ne_coe.mpr h₂₃⟩
  three_le_linesThrough p := by
    obtain ⟨⟨l₁, h₁⟩, ⟨l₂, h₂⟩, ⟨l₃, h₃⟩, h₁₂, h₁₃, h₂₃⟩ :=
      ENat.three_le_card_iff.mp (ProjectivePlane.three_le_enatCard_linesThrough (L := L) p)
    exact ⟨l₁, l₂, l₃, h₁, h₂, h₃,
      Subtype.coe_ne_coe.mpr h₁₂, Subtype.coe_ne_coe.mpr h₁₃, Subtype.coe_ne_coe.mpr h₂₃⟩
variable (P L) in
/-- An arbitrary point-line configuration `(P, L)` is a thick generalized `3`-gon if and only if
it admits a `Configuration.ProjectivePlane` structure. -/
theorem isGeneralizedPolygon_three_iff :
    IsGeneralizedPolygon P L 3 ↔ Nonempty (ProjectivePlane P L) :=
  ⟨fun h ↦ ⟨@IsGeneralizedPolygon.toProjectivePlane P L _ h⟩,
   fun ⟨h⟩ ↦ @ProjectivePlane.isGeneralizedPolygon_three P L _ h⟩
/-- Every thick generalized `4`-gon (possibly infinite) is a thick generalized quadrangle. -/
theorem IsGeneralizedPolygon.isGeneralizedQuadrangle [hG : IsGeneralizedPolygon P L 4] :
    IsGeneralizedQuadrangle P L := by
  have hpl_cfg : PartialLinear P L :=
    IsGeneralizedPolygon.instPartialLinear (P := P) (L := L) (n := 4)
  refine
    { toPartialLinear := hpl_cfg
      nonempty_points := IsGeneralizedPolygon.nonempty_points (P := P) (L := L) (n := 4)
      existsUnique_proj := fun {p l} hpl ↦ ?_
      three_le_pointsOn := hG.three_le_pointsOn
      three_le_linesThrough := hG.three_le_linesThrough }
  obtain ⟨w, hw⟩ := hG.connected_leviGraph.exists_walk_length_eq_edist (Sum.inl p) (Sum.inr l)
  have hle4 : w.length ≤ 4 := Nat.cast_le.mp <|
    hw.trans_le (SimpleGraph.edist_le_ediam.trans hG.ediam_leviGraph.le)
  obtain ⟨k, hk⟩ := odd_length_walk_inl_inr w
  have hne1 : w.length ≠ 1 := fun h1 ↦ hpl (w.adj_of_length_eq_one h1)
  have hlen3 : w.length = 3 := by omega
  have hex : ∃ q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m := by
    rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ <;> simp at hlen3
    rename_i v₁ v₂
    rcases v₁ with _ | m; · exact False.elim ha
    rcases v₂ with q | _; · exact ⟨q, hc, m, ha, hb⟩
    exact False.elim hb
  obtain ⟨q, hql, m, hpm, hqm⟩ := hex
  refine ⟨q, ⟨hql, m, hpm, hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦ ?_⟩
  by_contra hqq'
  have hpq : p ≠ q := fun h ↦ hpl (h ▸ hql)
  have hpq' : p ≠ q' := fun h ↦ hpl (h ▸ hq'l)
  have hml : m ≠ l := fun h ↦ hpl (h ▸ hpm)
  have hm'l : m' ≠ l := fun h ↦ hpl (h ▸ hpm')
  have hmm' : m ≠ m' := fun h ↦ hqq' (hpl_cfg.eq_of_ne_line hm'l hq'm' (h ▸ hqm) hq'l hql)
  let c : (leviGraph P L).Walk (Sum.inl p) (Sum.inl p) :=
    .cons (leviGraph_adj_inl_inr.mpr hpm) (.cons (leviGraph_adj_inr_inl.mpr hqm)
      (.cons (leviGraph_adj_inl_inr.mpr hql) (.cons (leviGraph_adj_inr_inl.mpr hq'l)
        (.cons (leviGraph_adj_inl_inr.mpr hq'm') (.cons (leviGraph_adj_inr_inl.mpr hpm') .nil)))))
  have hc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [c, SimpleGraph.Walk.isPath_def, hpq.symm, hpq'.symm, Ne.symm hqq',
          hml, hm'l.symm, hmm'], by simp [c]⟩
  have hle : 2 * 4 ≤ c.length := Nat.cast_le.mp (hG.egirth_leviGraph ▸ hc.egirth_le_length)
  have hc_len : c.length = 6 := rfl
  omega
private lemma edist_leviGraph_inl_inr_le_three_of_gq [IsGeneralizedQuadrangle P L]
    (p : P) (l : L) : (leviGraph P L).edist (Sum.inl p) (Sum.inr l) ≤ 3 := by
  by_cases hpl : p ∈ l
  · exact ((leviGraph_adj_inl_inr.mpr hpl).toWalk.edist_le).trans (Nat.cast_le.mpr (by simp))
  · let w : (leviGraph P L).Walk (Sum.inl p) (Sum.inr l) :=
      .cons (leviGraph_adj_inl_inr.mpr (IsGeneralizedQuadrangle.mem_projLine hpl))
        (.cons (leviGraph_adj_inr_inl.mpr (IsGeneralizedQuadrangle.projPoint_mem_projLine hpl))
          (.cons (leviGraph_adj_inl_inr.mpr (IsGeneralizedQuadrangle.projPoint_mem hpl)) .nil))
    exact w.edist_le.trans (by simp [w])
private lemma edist_leviGraph_le_four_of_gq [hQ : IsGeneralizedQuadrangle P L] (u v : P ⊕ L) :
    (leviGraph P L).edist u v ≤ 4 := by
  rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
  · obtain ⟨l, _, _, hp₂l, _⟩ := hQ.three_le_linesThrough p₂
    exact ((leviGraph P L).edist_triangle (v := Sum.inr l)).trans
      ((add_le_add (edist_leviGraph_inl_inr_le_three_of_gq p₁ l)
        (SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr hp₂l)).le).trans
        (by decide))
  · exact (edist_leviGraph_inl_inr_le_three_of_gq p₁ l₂).trans (by decide)
  · rw [SimpleGraph.edist_comm]
    exact (edist_leviGraph_inl_inr_le_three_of_gq p₂ l₁).trans (by decide)
  · obtain ⟨p, _, _, hpl₁, _⟩ := hQ.three_le_pointsOn l₁
    exact ((leviGraph P L).edist_triangle (v := Sum.inl p)).trans
      ((add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr hpl₁)).le
        (edist_leviGraph_inl_inr_le_three_of_gq p l₂)).trans (by decide))
private lemma not_isCycle_length_six_inl_of_gq [IsGeneralizedQuadrangle P L] {p₁ : P}
    {c : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₁)} (hc : c.IsCycle) :
    c.length ≠ 6 := by
  intro hlen
  rcases c with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  rename_i v₁ v₂ v₃ v₄ v₅
  have hnd := hc.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, hv₁₃, _, hv₁₅, _⟩, ⟨_, hv₂₄, _, hv₂₀⟩, ⟨_, hv₃₅, _⟩, ⟨_, hv₄₀⟩, _, _⟩ := hnd
  rcases v₁ with _ | l₁; · exact h₁
  rcases v₂ with p₂ | _; swap; · exact h₂
  rcases v₃ with _ | l₂; · exact h₃
  rcases v₄ with p₃ | _; swap; · exact h₄
  rcases v₅ with _ | l₃; · exact h₅
  exact IsGeneralizedQuadrangle.hasNoTriangles p₁ p₂ p₃ l₁ l₂ l₃
    (fun h ↦ hv₂₀ (congrArg Sum.inl h.symm)) (fun h ↦ hv₄₀ (congrArg Sum.inl h.symm))
    (fun h ↦ hv₂₄ (congrArg Sum.inl h)) (fun h ↦ hv₁₃ (congrArg Sum.inr h))
    (fun h ↦ hv₁₅ (congrArg Sum.inr h)) (fun h ↦ hv₃₅ (congrArg Sum.inr h))
    h₁ h₂ h₃ h₄ h₅ h₆
/-- Every (possibly infinite) thick generalized quadrangle is a thick generalized `4`-gon. -/
theorem IsGeneralizedQuadrangle.isGeneralizedPolygon_four [hQ : IsGeneralizedQuadrangle P L] :
    IsGeneralizedPolygon P L 4 := by
  obtain ⟨p_init⟩ := hQ.nonempty_points
  have : Nonempty (P ⊕ L) := ⟨Sum.inl p_init⟩
  have hdiam_le : (leviGraph P L).ediam ≤ 4 :=
    SimpleGraph.ediam_le_of_edist_le edist_leviGraph_le_four_of_gq
  have hconn : (leviGraph P L).Connected :=
    (leviGraph P L).connected_of_ediam_ne_top (lt_of_le_of_lt hdiam_le (by decide)).ne
  obtain ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃,
    hp₀₁, hp₀₂, hp₀₃, hp₁₂, hp₁₃, hp₂₃, hl₀₁, hl₀₂, hl₀₃, hl₁₂, hl₁₃, hl₂₃,
    h₀₀, h₁₀, h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₀₃, -, -⟩ :=
    IsGeneralizedQuadrangle.existsApartmentContaining (P := P) (L := L)
      (Sum.inl p_init) (Sum.inl p_init)
  have hgirth_le : (leviGraph P L).egirth ≤ 8 := by
    let c₈ : (leviGraph P L).Walk (Sum.inl p₀) (Sum.inl p₀) :=
      .cons (leviGraph_adj_inl_inr.mpr h₀₀) (.cons (leviGraph_adj_inr_inl.mpr h₁₀)
        (.cons (leviGraph_adj_inl_inr.mpr h₁₁) (.cons (leviGraph_adj_inr_inl.mpr h₂₁)
          (.cons (leviGraph_adj_inl_inr.mpr h₂₂) (.cons (leviGraph_adj_inr_inl.mpr h₃₂)
            (.cons (leviGraph_adj_inl_inr.mpr h₃₃)
              (.cons (leviGraph_adj_inr_inl.mpr h₀₃) .nil)))))))
    have hc₈ : c₈.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [c₈, SimpleGraph.Walk.isPath_def, hp₀₁.symm, hp₀₂.symm, hp₀₃.symm,
            hp₁₂, hp₁₃, hp₂₃, hl₀₁, hl₀₂, hl₀₃, hl₁₂, hl₁₃, hl₂₃], by simp [c₈]⟩
    exact hc₈.egirth_le_length
  have hgirth_ge : (8 : ℕ∞) ≤ (leviGraph P L).egirth := by
    rw [SimpleGraph.le_egirth]
    intro u c hc
    have h6 : 6 ≤ c.length := Nat.cast_le.mp <|
      (six_le_egirth_leviGraph_iff_partialLinear.mpr inferInstance).trans hc.egirth_le_length
    obtain ⟨k, hk⟩ := even_length_walk_leviGraph_self c
    have hne6 : c.length ≠ 6 := by
      rcases u with p | l
      · exact not_isCycle_length_six_inl_of_gq hc
      · let c' : (leviGraph (Dual L) (Dual P)).Walk
            (Sum.inl (Dual.toDual l)) (Sum.inl (Dual.toDual l)) :=
          (c.map (leviGraphDualIso P L).toHom).copy rfl rfl
        have hc' : c'.IsCycle :=
          SimpleGraph.Walk.isCycle_copy _ _ |>.mpr (hc.map (leviGraphDualIso P L).injective)
        exact fun hlen ↦ not_isCycle_length_six_inl_of_gq hc'
          ((c.length_map (leviGraphDualIso P L).toHom).trans hlen)
    change ((8 : ℕ) : ℕ∞) ≤ (c.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)
  have hdiam_ge : (4 : ℕ∞) ≤ (leviGraph P L).ediam := by
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_edist (Sum.inl p₀) (Sum.inl p₂)
    obtain ⟨k, hk⟩ := even_length_walk_inl_inl w
    have hne0 : w.length ≠ 0 := fun h0 ↦ hp₀₂ (Sum.inl.inj (w.eq_of_length_eq_zero h0))
    have hne2 : w.length ≠ 2 := by
      intro h2
      rcases w with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ <;> simp at h2
      rename_i vm
      rcases vm with _ | m
      · exact ha
      · have hml₀ : m ≠ l₀ := fun h ↦
          hl₀₁ (PartialLinear.eq_of_ne_point hp₁₂ h₁₀ (h ▸ hb) h₁₁ h₂₁)
        have hml₁ : m ≠ l₁ := fun h ↦
          hl₀₁ (PartialLinear.eq_of_ne_point hp₀₁ h₀₀ h₁₀ (h ▸ ha) h₁₁)
        exact IsGeneralizedQuadrangle.hasNoTriangles p₀ p₁ p₂ l₀ l₁ m
          hp₀₁ hp₀₂ hp₁₂ hl₀₁ hml₀.symm hml₁.symm h₀₀ h₁₀ h₁₁ h₂₁ hb ha
    exact (Nat.cast_le.mpr (by omega : 4 ≤ w.length)).trans
      (hw.trans_le SimpleGraph.edist_le_ediam)
  exact ⟨by decide, hconn, le_antisymm hdiam_le hdiam_ge, le_antisymm hgirth_le hgirth_ge,
    hQ.three_le_pointsOn, hQ.three_le_linesThrough⟩
variable (P L) in
/-- An arbitrary point-line configuration `(P, L)` is a thick generalized `4`-gon if and only if
it is a thick generalized quadrangle. -/
theorem isGeneralizedPolygon_four_iff :
    IsGeneralizedPolygon P L 4 ↔ IsGeneralizedQuadrangle P L :=
  ⟨fun h ↦ @IsGeneralizedPolygon.isGeneralizedQuadrangle P L _ h,
   fun h ↦ @IsGeneralizedQuadrangle.isGeneralizedPolygon_four P L _ h⟩
end LowGonalityEquivalences

/-! ### Section 4: Separating Axiom Witnesses -/

section SeparatingWitnesses
/-- Line carrier of the complete bipartite `3 × 3` incidence configuration (`K_{3, 3}`), in which
every point in `Fin 3` lies on every line. -/
structure CompleteThreeLine where
  /-- Line index in `Fin 3`. -/
  idx : Fin 3
namespace CompleteThreeLine
/-- Equivalence between `CompleteThreeLine` and `Fin 3`. -/
def equiv : CompleteThreeLine ≃ Fin 3 := ⟨idx, fun i ↦ ⟨i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Definitional unfolding of `CompleteThreeLine.equiv`. -/
lemma equiv_def : equiv = ⟨idx, fun i ↦ ⟨i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
/-- Applying `CompleteThreeLine.equiv` extracts the `Fin 3` index. -/
@[simp, grind =] lemma equiv_apply (l : CompleteThreeLine) : equiv l = l.idx := rfl
/-- Applying `CompleteThreeLine.equiv.symm` wraps a `Fin 3` index as a line. -/
@[simp, grind =] lemma equiv_symm_apply (i : Fin 3) : equiv.symm i = ⟨i⟩ := rfl
/-- Decidable equality on `CompleteThreeLine`. -/
instance instDecidableEq : DecidableEq CompleteThreeLine := equiv.decidableEq
/-- `Fintype` structure on `CompleteThreeLine`. -/
instance instFintype : Fintype CompleteThreeLine := Fintype.ofEquiv (Fin 3) equiv.symm
/-- `Nontrivial` structure on `CompleteThreeLine`. -/
instance instNontrivial : Nontrivial CompleteThreeLine := equiv.nontrivial
/-- Full incidence on `(Fin 3, CompleteThreeLine)`: every point lies on every line. -/
instance instMembership : Membership (Fin 3) CompleteThreeLine := ⟨fun _ _ ↦ True⟩
/-- Characterization of full incidence on `(Fin 3, CompleteThreeLine)`. -/
@[simp, grind =] lemma mem_iff {p : Fin 3} {l : CompleteThreeLine} : p ∈ l ↔ True := Iff.rfl
/-- Decidable incidence on `(Fin 3, CompleteThreeLine)`. -/
instance instDecidableMem (p : Fin 3) (l : CompleteThreeLine) : Decidable (p ∈ l) := isTrue trivial
end CompleteThreeLine

/-- **Separating witness (1): failure of partial linearity (`K_{3, 3}`).**
On `(Fin 3, CompleteThreeLine)`, `leviGraph` is connected and both point and line thickness hold,
yet `egirth = 4` and `(Fin 3, CompleteThreeLine)` is not a thick generalized `n`-gon for any `n`.
-/
theorem completeThree_separating_witness :
    (leviGraph (Fin 3) CompleteThreeLine).Connected ∧
    (∀ l : CompleteThreeLine, ∃ p₁ p₂ p₃ : Fin 3,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
    (∀ p : Fin 3, ∃ l₁ l₂ l₃ : CompleteThreeLine,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) ∧
    (leviGraph (Fin 3) CompleteThreeLine).egirth = 4 ∧
    ∀ n : ℕ, ¬ IsGeneralizedPolygon (Fin 3) CompleteThreeLine n := by
  have hnot_pl : ¬ PartialLinear (Fin 3) CompleteThreeLine := fun h ↦ by
    rcases h.eq_or_eq (p₁ := 0) (p₂ := 1) (l₁ := ⟨0⟩) (l₂ := ⟨1⟩)
        trivial trivial trivial trivial with hp | hl
    · exact absurd hp (by decide)
    · exact absurd (congrArg CompleteThreeLine.idx hl) (by decide)
  have hconn : (leviGraph (Fin 3) CompleteThreeLine).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun w ↦ ?_⟩
    rcases w with p | l
    · exact ⟨.cons ((leviGraph_adj_inl_inr (l := ⟨0⟩)).mpr trivial)
        (.cons (leviGraph_adj_inr_inl.mpr trivial) .nil)⟩
    · exact ⟨.cons (leviGraph_adj_inl_inr.mpr trivial) .nil⟩
  exact ⟨hconn,
    fun _ ↦ ⟨0, 1, 2, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    fun _ ↦ ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    egirth_leviGraph_eq_four_iff_not_partialLinear.mpr hnot_pl,
    fun n _ ↦ hnot_pl (IsGeneralizedPolygon.instPartialLinear (n := n))⟩
/-- Line carrier of the thin ordinary triangle (`C_6`) on `ZMod 3`, where `p ∈ l` iff
`p - l.val ∈ ({0, 1} : Set (ZMod 3))`. -/
structure ThinTriangleLine where
  /-- Cyclic residue parameter in `ZMod 3`. -/
  val : ZMod 3
namespace ThinTriangleLine
/-- Equivalence between `ThinTriangleLine` and `ZMod 3`. -/
def equiv : ThinTriangleLine ≃ ZMod 3 := ⟨val, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Definitional unfolding of `ThinTriangleLine.equiv`. -/
lemma equiv_def : equiv = ⟨val, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
/-- Applying `ThinTriangleLine.equiv` extracts the `ZMod 3` residue. -/
@[simp, grind =] lemma equiv_apply (l : ThinTriangleLine) : equiv l = l.val := rfl
/-- Applying `ThinTriangleLine.equiv.symm` wraps a `ZMod 3` residue as a line. -/
@[simp, grind =] lemma equiv_symm_apply (x : ZMod 3) : equiv.symm x = ⟨x⟩ := rfl
/-- Decidable equality on `ThinTriangleLine`. -/
instance instDecidableEq : DecidableEq ThinTriangleLine := equiv.decidableEq
/-- `Fintype` structure on `ThinTriangleLine`. -/
instance instFintype : Fintype ThinTriangleLine := Fintype.ofEquiv (ZMod 3) equiv.symm
/-- `Nontrivial` structure on `ThinTriangleLine`. -/
instance instNontrivial : Nontrivial ThinTriangleLine := equiv.nontrivial
/-- Thin-triangle incidence: `p ∈ l` iff `p - l.val ∈ ({0, 1} : Set (ZMod 3))`. -/
instance instMembership : Membership (ZMod 3) ThinTriangleLine :=
  ⟨fun l p ↦ p - l.val ∈ ({0, 1} : Set (ZMod 3))⟩
/-- Characterization of incidence on `(ZMod 3, ThinTriangleLine)`. -/
@[simp, grind =] lemma mem_iff {p : ZMod 3} {l : ThinTriangleLine} :
    p ∈ l ↔ p - l.val = 0 ∨ p - l.val = 1 := Iff.rfl
/-- Decidable incidence on `(ZMod 3, ThinTriangleLine)`. -/
instance instDecidableMem (p : ZMod 3) (l : ThinTriangleLine) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (p - l.val = 0 ∨ p - l.val = 1))
end ThinTriangleLine

private lemma edist_thinTriangle_inl_inr_le_three (p : ZMod 3) (l : ThinTriangleLine) :
    (leviGraph (ZMod 3) ThinTriangleLine).edist (Sum.inl p) (Sum.inr l) ≤ 3 := by
  by_cases hpl : p ∈ l
  · exact ((leviGraph_adj_inl_inr.mpr hpl).toWalk.edist_le).trans (Nat.cast_le.mpr (by simp))
  · have hp_mem : p ∈ (⟨l.val + 1⟩ : ThinTriangleLine) ∧
        l.val + 1 ∈ (⟨l.val + 1⟩ : ThinTriangleLine) ∧ l.val + 1 ∈ l := by
      rcases l with ⟨v⟩; revert p v hpl; decide
    let w : (leviGraph (ZMod 3) ThinTriangleLine).Walk (Sum.inl p) (Sum.inr l) :=
      .cons (leviGraph_adj_inl_inr.mpr hp_mem.1)
        (.cons (leviGraph_adj_inr_inl.mpr hp_mem.2.1)
          (.cons (leviGraph_adj_inl_inr.mpr hp_mem.2.2) .nil))
    exact w.edist_le.trans (by simp [w])
private lemma zmodThree_sub_cases (x y : ZMod 3) :
    x - y = 0 ∨ x - y = 1 ∨ x - y = 2 := by fin_cases x <;> fin_cases y <;> decide
private lemma zmodThree_pair_common (a b : ZMod 3) :
    ∃ c : ZMod 3, (a - c = 0 ∨ a - c = 1) ∧ (b - c = 0 ∨ b - c = 1) := by
  rcases zmodThree_sub_cases a b with h | h | h
  · exact ⟨b, Or.inl h, Or.inl (sub_self b)⟩
  · exact ⟨b, Or.inr h, Or.inl (sub_self b)⟩
  · exact ⟨a, Or.inl (sub_self a), Or.inr (by
      have h' : -(a - b) = 1 := by rw [h]; decide
      simpa only [neg_sub] using h')⟩
private lemma zmodThree_pair_common_rev (a b : ZMod 3) :
    ∃ c : ZMod 3, (c - a = 0 ∨ c - a = 1) ∧ (c - b = 0 ∨ c - b = 1) := by
  rcases zmodThree_sub_cases a b with h | h | h
  · exact ⟨a, Or.inl (sub_self a), Or.inl h⟩
  · exact ⟨a, Or.inl (sub_self a), Or.inr h⟩
  · exact ⟨b, Or.inr (by
      have h' : -(a - b) = 1 := by rw [h]; decide
      simpa only [neg_sub] using h'), Or.inl (sub_self b)⟩
private lemma edist_thinTriangle_le_three (u v : ZMod 3 ⊕ ThinTriangleLine) :
    (leviGraph (ZMod 3) ThinTriangleLine).edist u v ≤ 3 := by
  rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
  · obtain ⟨c, h₁, h₂⟩ := zmodThree_pair_common p₁ p₂
    have h₁' : p₁ ∈ (⟨c⟩ : ThinTriangleLine) := h₁
    have h₂' : p₂ ∈ (⟨c⟩ : ThinTriangleLine) := h₂
    exact (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr h₁')
      (.cons (leviGraph_adj_inr_inl.mpr h₂') .nil)).edist_le.trans (Nat.cast_le.mpr (by simp))
  · exact edist_thinTriangle_inl_inr_le_three p₁ l₂
  · rw [SimpleGraph.edist_comm]; exact edist_thinTriangle_inl_inr_le_three p₂ l₁
  · obtain ⟨p, h₁, h₂⟩ := zmodThree_pair_common_rev l₁.val l₂.val
    exact (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr h₁)
      (.cons (leviGraph_adj_inl_inr.mpr h₂) .nil)).edist_le.trans (Nat.cast_le.mpr (by simp))
/-- **Separating witness (2): failure of thickness (`C_6` thin ordinary triangle).**
On `(ZMod 3, ThinTriangleLine)`, `leviGraph` is connected with `ediam = 3` and `egirth = 6`, yet
every line has only `2` points and every point lies on only `2` lines, so it is not a thick
generalized `3`-gon. -/
theorem thinTriangle_separating_witness :
    (leviGraph (ZMod 3) ThinTriangleLine).Connected ∧
    (leviGraph (ZMod 3) ThinTriangleLine).ediam = 3 ∧
    (leviGraph (ZMod 3) ThinTriangleLine).egirth = 6 ∧
    (∀ l : ThinTriangleLine, pointCount (ZMod 3) l = 2) ∧
    (∀ p : ZMod 3, lineCount ThinTriangleLine p = 2) ∧
    ¬ IsGeneralizedPolygon (ZMod 3) ThinTriangleLine 3 := by
  have : Nonempty (ZMod 3 ⊕ ThinTriangleLine) := ⟨Sum.inl 0⟩
  have hdiam_le : (leviGraph (ZMod 3) ThinTriangleLine).ediam ≤ 3 :=
    SimpleGraph.ediam_le_of_edist_le edist_thinTriangle_le_three
  have hconn : (leviGraph (ZMod 3) ThinTriangleLine).Connected :=
    (leviGraph (ZMod 3) ThinTriangleLine).connected_of_ediam_ne_top
      (lt_of_le_of_lt hdiam_le (by decide)).ne
  have hdiam_ge : (3 : ℕ∞) ≤ (leviGraph (ZMod 3) ThinTriangleLine).ediam := by
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_edist
      (Sum.inl (0 : ZMod 3)) (Sum.inr (⟨1⟩ : ThinTriangleLine))
    obtain ⟨k, hk⟩ := odd_length_walk_inl_inr w
    have hnot : (0 : ZMod 3) ∉ (⟨1⟩ : ThinTriangleLine) := by decide
    have hne1 : w.length ≠ 1 := fun h1 ↦ hnot (w.adj_of_length_eq_one h1)
    exact (Nat.cast_le.mpr (by omega : 3 ≤ w.length)).trans (hw.trans_le SimpleGraph.edist_le_ediam)
  have hpl : PartialLinear (ZMod 3) ThinTriangleLine :=
    ⟨fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ by
      rcases l₁ with ⟨v₁⟩; rcases l₂ with ⟨v₂⟩
      by_contra hnot; push Not at hnot; obtain ⟨hp, hl⟩ := hnot
      have hv : v₁ ≠ v₂ := fun h ↦ hl (congrArg ThinTriangleLine.mk h)
      revert p₁ p₂ v₁ v₂ h₁₁ h₂₁ h₁₂ h₂₂ hp hv; decide⟩
  have hgirth_le : (leviGraph (ZMod 3) ThinTriangleLine).egirth ≤ 6 := by
    let c₆ : (leviGraph (ZMod 3) ThinTriangleLine).Walk (Sum.inl 0) (Sum.inl 0) :=
      .cons ((leviGraph_adj_inl_inr (l := ⟨0⟩)).mpr (by decide))
        (.cons ((leviGraph_adj_inr_inl (p := 1)).mpr (by decide))
          (.cons ((leviGraph_adj_inl_inr (l := ⟨1⟩)).mpr (by decide))
            (.cons ((leviGraph_adj_inr_inl (p := 2)).mpr (by decide))
              (.cons ((leviGraph_adj_inl_inr (l := ⟨2⟩)).mpr (by decide))
                (.cons (leviGraph_adj_inr_inl.mpr (by decide)) .nil)))))
    have hc₆ : c₆.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by rw [SimpleGraph.Walk.isPath_def]; decide, by simp [c₆]⟩
    exact hc₆.egirth_le_length
  refine ⟨hconn, le_antisymm hdiam_le hdiam_ge,
    le_antisymm hgirth_le (six_le_egirth_leviGraph_iff_partialLinear.mpr hpl),
    fun ⟨v⟩ ↦ by rw [pointCount, Nat.card_eq_fintype_card]; revert v; decide,
    fun p ↦ by rw [lineCount, Nat.card_eq_fintype_card]; revert p; decide, fun hgp ↦ ?_⟩
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hgp.three_le_pointsOn ⟨0⟩
  revert p₁ p₂ p₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃; decide
/-- Disjoint-union point-line incidence on `(P₁ ⊕ P₂, L₁ ⊕ L₂)`. -/
instance instMembershipSum {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] :
    Membership (P₁ ⊕ P₂) (L₁ ⊕ L₂) where
  mem
    | Sum.inl l₁, Sum.inl p₁ => p₁ ∈ l₁
    | Sum.inr l₂, Sum.inr p₂ => p₂ ∈ l₂
    | _, _ => False
/-- Left-component incidence in `Configuration.instMembershipSum`. -/
@[simp, grind =] lemma inl_mem_inl_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    {p₁ : P₁} {l₁ : L₁} : (Sum.inl p₁ : P₁ ⊕ P₂) ∈ (Sum.inl l₁ : L₁ ⊕ L₂) ↔ p₁ ∈ l₁ := Iff.rfl
/-- Right-component incidence in `Configuration.instMembershipSum`. -/
@[simp, grind =] lemma inr_mem_inr_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    {p₂ : P₂} {l₂ : L₂} : (Sum.inr p₂ : P₁ ⊕ P₂) ∈ (Sum.inr l₂ : L₁ ⊕ L₂) ↔ p₂ ∈ l₂ := Iff.rfl
/-- No left-component point lies on a right-component line in `Configuration.instMembershipSum`. -/
@[simp] lemma not_inl_mem_inr {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    {p₁ : P₁} {l₂ : L₂} : ¬ ((Sum.inl p₁ : P₁ ⊕ P₂) ∈ (Sum.inr l₂ : L₁ ⊕ L₂)) := id
/-- No right-component point lies on a left-component line in `Configuration.instMembershipSum`. -/
@[simp] lemma not_inr_mem_inl {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    {p₂ : P₂} {l₁ : L₁} : ¬ ((Sum.inr p₂ : P₁ ⊕ P₂) ∈ (Sum.inl l₁ : L₁ ⊕ L₂)) := id
private def sumComponentSide {P₁ L₁ P₂ L₂ : Type*} : (P₁ ⊕ P₂) ⊕ (L₁ ⊕ L₂) → Bool
  | Sum.inl (Sum.inl _) | Sum.inr (Sum.inl _) => false
  | Sum.inl (Sum.inr _) | Sum.inr (Sum.inr _) => true
private lemma sumComponentSide_eq_of_walk {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] {u v : (P₁ ⊕ P₂) ⊕ (L₁ ⊕ L₂)}
    (w : (leviGraph (P₁ ⊕ P₂) (L₁ ⊕ L₂)).Walk u v) :
    sumComponentSide u = sumComponentSide v := by
  induction w with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    have hab : sumComponentSide a = sumComponentSide b := by
      rcases a with (p₁ | p₂) | (l₁ | l₂) <;> rcases b with (q₁ | q₂) | (m₁ | m₂) <;>
        simp_all [sumComponentSide]
    exact hab.trans ih
private def leviGraphSumInlEmbedding (P₁ L₁ P₂ L₂ : Type*)
    [Membership P₁ L₁] [Membership P₂ L₂] :
    leviGraph P₁ L₁ ↪g leviGraph (P₁ ⊕ P₂) (L₁ ⊕ L₂) where
  toEmbedding := ⟨Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl), fun u v h ↦ by
    cases u <;> cases v <;> simp_all⟩
  map_rel_iff' {u v} := by cases u <;> cases v <;> rfl
private lemma disjointSum_separating_of_projectivePlane (P L : Type*)
    [Membership P L] [ProjectivePlane P L] :
    (∀ l : L ⊕ L, ∃ p₁ p₂ p₃ : P ⊕ P,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
    (∀ p : P ⊕ P, ∃ l₁ l₂ l₃ : L ⊕ L,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) ∧
    (leviGraph (P ⊕ P) (L ⊕ L)).egirth = 6 ∧ ¬ (leviGraph (P ⊕ P) (L ⊕ L)).Connected ∧
    (leviGraph (P ⊕ P) (L ⊕ L)).ediam = ⊤ ∧
    ∀ n : ℕ, ¬ IsGeneralizedPolygon (P ⊕ P) (L ⊕ L) n := by
  have hGP : IsGeneralizedPolygon P L 3 := ProjectivePlane.isGeneralizedPolygon_three
  have hpts : ∀ l : L ⊕ L, ∃ p₁ p₂ p₃ : P ⊕ P,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    rintro (l | l) <;> obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hGP.three_le_pointsOn l
    · exact ⟨Sum.inl p₁, Sum.inl p₂, Sum.inl p₃, h₁, h₂, h₃,
        Sum.inl_injective.ne h₁₂, Sum.inl_injective.ne h₁₃, Sum.inl_injective.ne h₂₃⟩
    · exact ⟨Sum.inr p₁, Sum.inr p₂, Sum.inr p₃, h₁, h₂, h₃,
        Sum.inr_injective.ne h₁₂, Sum.inr_injective.ne h₁₃, Sum.inr_injective.ne h₂₃⟩
  have hlns : ∀ p : P ⊕ P, ∃ l₁ l₂ l₃ : L ⊕ L,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := by
    rintro (p | p) <;> obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hGP.three_le_linesThrough p
    · exact ⟨Sum.inl l₁, Sum.inl l₂, Sum.inl l₃, h₁, h₂, h₃,
        Sum.inl_injective.ne h₁₂, Sum.inl_injective.ne h₁₃, Sum.inl_injective.ne h₂₃⟩
    · exact ⟨Sum.inr l₁, Sum.inr l₂, Sum.inr l₃, h₁, h₂, h₃,
        Sum.inr_injective.ne h₁₂, Sum.inr_injective.ne h₁₃, Sum.inr_injective.ne h₂₃⟩
  have hpl : PartialLinear (P ⊕ P) (L ⊕ L) :=
    ⟨fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ by
      have hpl₀ : PartialLinear P L := inferInstance
      rcases p₁ with p₁ | p₁ <;> rcases p₂ with p₂ | p₂ <;>
        rcases l₁ with l₁ | l₁ <;> rcases l₂ with l₂ | l₂
      · exact (hpl₀.eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂).imp (congrArg Sum.inl) (congrArg Sum.inl)
      all_goals try exact False.elim h₁₁
      all_goals try exact False.elim h₂₁
      all_goals try exact False.elim h₁₂
      · exact (hpl₀.eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂).imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
  have hgirth : (leviGraph (P ⊕ P) (L ⊕ L)).egirth = 6 :=
    le_antisymm
      ((SimpleGraph.IsContained.egirth_le ⟨(leviGraphSumInlEmbedding P L P L).toCopy⟩).trans
        hGP.egirth_leviGraph.le)
      (six_le_egirth_leviGraph_iff_partialLinear.mpr hpl)
  obtain ⟨p₀⟩ := IsGeneralizedPolygon.nonempty_points (P := P) (L := L) (n := 3)
  have hnot_conn : ¬ (leviGraph (P ⊕ P) (L ⊕ L)).Connected := fun hconn ↦ by
    obtain ⟨w⟩ := hconn (Sum.inl (Sum.inl p₀)) (Sum.inl (Sum.inr p₀))
    have hside := sumComponentSide_eq_of_walk w
    simp [sumComponentSide] at hside
  have : Nonempty ((P ⊕ P) ⊕ (L ⊕ L)) := ⟨Sum.inl (Sum.inl p₀)⟩
  exact ⟨hpts, hlns, hgirth, hnot_conn, SimpleGraph.ediam_eq_top_of_not_connected hnot_conn,
    fun _ hn ↦ hnot_conn hn.connected_leviGraph⟩
open scoped LinearAlgebra.Projectivization in
/-- Point/line carrier of the disjoint union of two copies of the Fano plane
`ℙ (ZMod 2) (Fin 3 → ZMod 2)`. -/
abbrev DisjointTwoFano : Type := ℙ (ZMod 2) (Fin 3 → ZMod 2) ⊕ ℙ (ZMod 2) (Fin 3 → ZMod 2)
/-- **Separating witness (3): failure of connectedness (disjoint union of two Fano planes).**
On `(DisjointTwoFano, DisjointTwoFano)`, line thickness and point thickness hold and `egirth = 6`,
yet `leviGraph` is disconnected with `ediam = ⊤`, so it is not a thick generalized `n`-gon for any
`n`. -/
theorem disjointTwoFano_separating_witness :
    (∀ l : DisjointTwoFano, ∃ p₁ p₂ p₃ : DisjointTwoFano,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
    (∀ p : DisjointTwoFano, ∃ l₁ l₂ l₃ : DisjointTwoFano,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) ∧
    (leviGraph DisjointTwoFano DisjointTwoFano).egirth = 6 ∧
    ¬ (leviGraph DisjointTwoFano DisjointTwoFano).Connected ∧
    (leviGraph DisjointTwoFano DisjointTwoFano).ediam = ⊤ ∧
    ∀ n : ℕ, ¬ IsGeneralizedPolygon DisjointTwoFano DisjointTwoFano n := by
  open scoped LinearAlgebra.Projectivization in
  exact disjointSum_separating_of_projectivePlane
    (ℙ (ZMod 2) (Fin 3 → ZMod 2)) (ℙ (ZMod 2) (Fin 3 → ZMod 2))
end SeparatingWitnesses

/-! ### Section 5: Polygon Order, Distance Spheres, and Even-Gonality Cardinalities -/
/-- A point-line configuration `(P, L)` *has polygon order `(s, t)`* if every line contains a
finite range of `s + 1` points and every point lies on a finite pencil of `t + 1` lines, i.e.
`(P, L)` is `(t + 1, s + 1)`-tactical. -/
class HasPolygonOrder (P L : Type*) [Membership P L] (s t : ℕ) : Prop extends
    IsTactical P L (t + 1) (s + 1)

section PolygonOrderAPI
variable {P L : Type*} [Membership P L] {s t : ℕ}
/-- Explicit characterization of `Configuration.HasPolygonOrder`. -/
@[simp, grind =] lemma hasPolygonOrder_iff :
    HasPolygonOrder P L s t ↔ IsTactical P L (t + 1) (s + 1) :=
  ⟨fun h ↦ h.toIsTactical, fun h ↦ { toIsTactical := h }⟩
/-- Construct `Configuration.HasPolygonOrder P L s t` directly from `pointCount P l = s + 1` and
`lineCount L p = t + 1`, deducing fiber finiteness automatically since `s + 1 ≠ 0` and
`t + 1 ≠ 0`. -/
theorem HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
    (hp : ∀ l : L, pointCount P l = s + 1) (hl : ∀ p : P, lineCount L p = t + 1) :
    HasPolygonOrder P L s t where
  finite_linesThrough p :=
    Nat.finite_of_card_ne_zero (by rw [← lineCount, hl p]; exact Nat.succ_ne_zero t)
  lineCount_eq := hl
  finite_pointsOn l :=
    Nat.finite_of_card_ne_zero (by rw [← pointCount, hp l]; exact Nat.succ_ne_zero s)
  pointCount_eq := hp
/-- Duality interchanges the polygon order parameters `(s, t)` to `(t, s)`. -/
instance Dual.instHasPolygonOrder [HasPolygonOrder P L s t] :
    HasPolygonOrder (Dual L) (Dual P) t s where
/-- In a configuration of polygon order `(s, t)`, the set of lines through `p` is finite. -/
theorem HasPolygonOrder.finite_linesThrough_set [HasPolygonOrder P L s t] (p : P) :
    {l : L | p ∈ l}.Finite :=
  @Set.toFinite _ _ (IsPointRegular.finite_linesThrough (L := L) (r := t + 1) p)
/-- In a configuration of polygon order `(s, t)`, the set of points on `l` is finite. -/
theorem HasPolygonOrder.finite_pointsOn_set [HasPolygonOrder P L s t] (l : L) :
    {p : P | p ∈ l}.Finite :=
  @Set.toFinite _ _ (IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l)
/-- In a configuration of polygon order `(s, t)`, `{l : L | p ∈ l}.ncard = t + 1`. -/
theorem HasPolygonOrder.ncard_linesThrough [HasPolygonOrder P L s t] (p : P) :
    {l : L | p ∈ l}.ncard = t + 1 := by
  rw [← Nat.card_coe_set_eq]; exact IsPointRegular.lineCount_eq (L := L) (r := t + 1) p
/-- In a configuration of polygon order `(s, t)`, `{p : P | p ∈ l}.ncard = s + 1`. -/
theorem HasPolygonOrder.ncard_pointsOn [HasPolygonOrder P L s t] (l : L) :
    {p : P | p ∈ l}.ncard = s + 1 := by
  rw [← Nat.card_coe_set_eq]; exact IsLineRegular.pointCount_eq (P := P) (k := s + 1) l
/-- In a configuration of polygon order `(s, t)`, every vertex of `leviGraph P L` has finitely
many neighbors. -/
theorem HasPolygonOrder.finite_adj_leviGraph [HasPolygonOrder P L s t] (v : P ⊕ L) :
    {w : P ⊕ L | (leviGraph P L).Adj v w}.Finite := by
  rcases v with p | l
  · have : Finite ((leviGraph P L).neighborSet (Sum.inl p)) :=
      @Finite.of_equiv _ _ (IsPointRegular.finite_linesThrough (L := L) (r := t + 1) p)
        (leviGraphNeighborInlEquiv (P := P) (L := L) p).symm
    exact Set.toFinite ((leviGraph P L).neighborSet (Sum.inl p))
  · have : Finite ((leviGraph P L).neighborSet (Sum.inr l)) :=
      @Finite.of_equiv _ _ (IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l)
        (leviGraphNeighborInrEquiv (P := P) (L := L) l).symm
    exact Set.toFinite ((leviGraph P L).neighborSet (Sum.inr l))
/-- In a configuration of polygon order `(s, t)`, `Sum.inl p` has `t + 1` Levi neighbors. -/
theorem HasPolygonOrder.ncard_adj_leviGraph_inl [HasPolygonOrder P L s t] (p : P) :
    {w : P ⊕ L | (leviGraph P L).Adj (Sum.inl p) w}.ncard = t + 1 := by
  rw [← Nat.card_coe_set_eq]
  exact (natCard_neighborSet_leviGraph_inl (P := P) (L := L) p).trans
    (IsPointRegular.lineCount_eq (L := L) (r := t + 1) p)
/-- In a configuration of polygon order `(s, t)`, `Sum.inr l` has `s + 1` Levi neighbors. -/
theorem HasPolygonOrder.ncard_adj_leviGraph_inr [HasPolygonOrder P L s t] (l : L) :
    {w : P ⊕ L | (leviGraph P L).Adj (Sum.inr l) w}.ncard = s + 1 := by
  rw [← Nat.card_coe_set_eq]
  exact (natCard_neighborSet_leviGraph_inr (P := P) (L := L) l).trans
    (IsLineRegular.pointCount_eq (P := P) (k := s + 1) l)
end PolygonOrderAPI

section IsoPolygonOrder
variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] {s t : ℕ}
/-- Transport `Configuration.HasPolygonOrder` forward along an incidence isomorphism. -/
theorem Iso.hasPolygonOrder (e : Iso P₁ L₁ P₂ L₂) [HasPolygonOrder P₁ L₁ s t] :
    HasPolygonOrder P₂ L₂ s t where
  toIsTactical := (e.isTactical_iff (r := t + 1) (k := s + 1)).mp inferInstance
/-- Having polygon order `(s, t)` is invariant under incidence isomorphism. -/
theorem Iso.hasPolygonOrder_iff (e : Iso P₁ L₁ P₂ L₂) :
    HasPolygonOrder P₁ L₁ s t ↔ HasPolygonOrder P₂ L₂ s t := by
  rw [Configuration.hasPolygonOrder_iff, Configuration.hasPolygonOrder_iff, e.isTactical_iff]
end IsoPolygonOrder

section ThicknessAndFiniteness
private lemma finite_edist_le_of_locallyFinite {V : Type*} {G : SimpleGraph V}
    (hfin : ∀ u : V, (G.neighborSet u).Finite) (u₀ : V) :
    ∀ k : ℕ, {v : V | G.edist u₀ v ≤ k}.Finite
  | 0 => by
    have heq : {v : V | G.edist u₀ v ≤ (0 : ℕ)} = {u₀} := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, eq_comm]
    exact heq ▸ Set.finite_singleton u₀
  | k + 1 => by
    have ih := finite_edist_le_of_locallyFinite hfin u₀ k
    refine (ih.union (ih.biUnion fun x _ ↦ hfin x)).subset fun v hv ↦ ?_
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (lt_of_le_of_lt hv (ENat.natCast_lt_top (k + 1))).ne
    have hlen : w.length ≤ k + 1 := Nat.cast_le.mp (hw.trans_le hv)
    by_cases hlek : w.length ≤ k
    · exact Or.inl (hw.symm.trans_le (Nat.cast_le.mpr hlek))
    · have hwk : w.length = k + 1 := by omega
      rcases hrev : w.reverse with _ | @⟨_, x, _, hadj, q⟩
      · have hc := congrArg SimpleGraph.Walk.length hrev; simp [hwk] at hc
      · have hqlen : q.reverse.length = k := by
          have hc := congrArg SimpleGraph.Walk.length hrev
          simp [hwk] at hc; rw [SimpleGraph.Walk.length_reverse]; omega
        exact Or.inr (Set.mem_biUnion
          (q.reverse.edist_le.trans (Nat.cast_le.mpr hqlen.le)) hadj.symm)
variable {P L : Type*} [Membership P L] {n s t : ℕ}
/-- In a thick generalized `n`-gon of polygon order `(s, t)`, line thickness implies `2 ≤ s`. -/
theorem HasPolygonOrder.two_le_left [hG : IsGeneralizedPolygon P L n]
    [HasPolygonOrder P L s t] : 2 ≤ s := by
  classical
  obtain ⟨l⟩ := IsGeneralizedPolygon.nonempty_lines (P := P) (L := L) (n := n)
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hG.three_le_pointsOn l
  have hsub : ({p₁, p₂, p₃} : Set P) ⊆ {p : P | p ∈ l} := by
    intro p hp; rcases hp with rfl | rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub (HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) l)
  rw [HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l,
    Set.ncard_insert_of_notMem (by simp [h₁₂, h₁₃]),
    Set.ncard_insert_of_notMem (by simp [h₂₃]), Set.ncard_singleton] at hle
  omega
/-- In a thick generalized `n`-gon of polygon order `(s, t)`, point thickness implies `2 ≤ t`. -/
theorem HasPolygonOrder.two_le_right [IsGeneralizedPolygon P L n] [HasPolygonOrder P L s t] :
    2 ≤ t := HasPolygonOrder.two_le_left (P := Dual L) (L := Dual P) (n := n) (s := t) (t := s)
/-- In a thick generalized `n`-gon of polygon order `(s, t)`, the point carrier `P` is finite. -/
theorem HasPolygonOrder.finite_points [hG : IsGeneralizedPolygon P L n]
    [HasPolygonOrder P L s t] : Finite P := by
  obtain ⟨u₀⟩ := hG.connected_leviGraph.nonempty
  have hball := finite_edist_le_of_locallyFinite (G := leviGraph P L)
    (HasPolygonOrder.finite_adj_leviGraph (s := s) (t := t)) u₀ n
  have hfin : Finite (P ⊕ L) := Set.finite_univ_iff.mp
    (hball.subset fun _ _ ↦ SimpleGraph.edist_le_ediam.trans hG.ediam_leviGraph.le)
  exact @Finite.of_injective P (P ⊕ L) hfin Sum.inl Sum.inl_injective
/-- In a thick generalized `n`-gon of polygon order `(s, t)`, the line carrier `L` is finite. -/
theorem HasPolygonOrder.finite_lines [IsGeneralizedPolygon P L n] [HasPolygonOrder P L s t] :
    Finite L := HasPolygonOrder.finite_points (P := Dual L) (L := Dual P) (n := n) (s := t) (t := s)
end ThicknessAndFiniteness

section LeviSpheres
/-- Distance sphere of radius `r` around a base point `p₀ : P` in `Configuration.leviGraph P L`. -/
def leviSphere (P L : Type*) [Membership P L] (p₀ : P) (r : ℕ) : Set (P ⊕ L) :=
  {v : P ⊕ L | (leviGraph P L).edist (Sum.inl p₀) v = r}
variable {P L : Type*} [Membership P L]
variable (P L) in
/-- Definitional unfolding of `Configuration.leviSphere`. -/
lemma leviSphere_def (p₀ : P) (r : ℕ) :
    leviSphere P L p₀ r = {v : P ⊕ L | (leviGraph P L).edist (Sum.inl p₀) v = r} := rfl
/-- Membership in `Configuration.leviSphere P L p₀ r`. -/
@[simp, grind =] lemma mem_leviSphere_iff {p₀ : P} {r : ℕ} {v : P ⊕ L} :
    v ∈ leviSphere P L p₀ r ↔ (leviGraph P L).edist (Sum.inl p₀) v = r := Iff.rfl
variable (P L) in
/-- The `0`-sphere around `p₀` in `leviGraph P L` is the singleton `{Sum.inl p₀}`. -/
@[simp] theorem leviSphere_zero (p₀ : P) : leviSphere P L p₀ 0 = {Sum.inl p₀} := by
  ext v
  rw [mem_leviSphere_iff, Set.mem_singleton_iff, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff,
    eq_comm]
variable (P L) in
/-- The `0`-sphere around `p₀` in `leviGraph P L` has `Set.ncard` equal to `1`. -/
@[grind =] theorem ncard_leviSphere_zero (p₀ : P) : (leviSphere P L p₀ 0).ncard = 1 := by
  rw [leviSphere_zero, Set.ncard_singleton]
/-- If a point vertex `Sum.inl x` lies in `leviSphere P L p₀ r`, then `r` is even. -/
theorem even_of_inl_mem_leviSphere {p₀ x : P} {r : ℕ}
    (hx : Sum.inl x ∈ leviSphere P L p₀ r) : Even r :=
  let ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hx
  hw ▸ even_length_walk_inl_inl w
/-- If a line vertex `Sum.inr l` lies in `leviSphere P L p₀ r`, then `r` is odd. -/
theorem odd_of_inr_mem_leviSphere {p₀ : P} {l : L} {r : ℕ}
    (hl : Sum.inr l ∈ leviSphere P L p₀ r) : Odd r :=
  let ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hl
  hw ▸ odd_length_walk_inl_inr w
/-- No two vertices in the same distance sphere `leviSphere P L p₀ r` are adjacent in
`leviGraph P L`. -/
theorem not_adj_of_mem_leviSphere {p₀ : P} {r : ℕ} {u v : P ⊕ L}
    (hu : u ∈ leviSphere P L p₀ r) (hv : v ∈ leviSphere P L p₀ r) :
    ¬ (leviGraph P L).Adj u v := by
  rcases u with x | l <;> rcases v with y | m
  · exact not_leviGraph_adj_inl_inl
  · exact fun _ ↦ Nat.not_odd_iff_even.mpr (even_of_inl_mem_leviSphere hu)
      (odd_of_inr_mem_leviSphere hv)
  · exact fun _ ↦ Nat.not_odd_iff_even.mpr (even_of_inl_mem_leviSphere hv)
      (odd_of_inr_mem_leviSphere hu)
  · exact not_leviGraph_adj_inr_inr
/-- Any neighbor of `u ∈ leviSphere P L p₀ r` (`1 ≤ r`) lies in `leviSphere P L p₀ (r - 1)` or
`leviSphere P L p₀ (r + 1)`. -/
theorem mem_leviSphere_sub_one_or_add_one_of_adj {p₀ : P} {r : ℕ} (hr : 1 ≤ r) {u v : P ⊕ L}
    (hu : u ∈ leviSphere P L p₀ r) (hadj : (leviGraph P L).Adj u v) :
    v ∈ leviSphere P L p₀ (r - 1) ∨ v ∈ leviSphere P L p₀ (r + 1) := by
  have huv : (leviGraph P L).edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
  have hvu : (leviGraph P L).edist v u = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm
  have hle_top : (leviGraph P L).edist (Sum.inl p₀) v ≤ (r + 1 : ℕ) := by
    calc (leviGraph P L).edist (Sum.inl p₀) v
        ≤ (leviGraph P L).edist (Sum.inl p₀) u + (leviGraph P L).edist u v :=
          (leviGraph P L).edist_triangle
      _ = ((r + 1 : ℕ) : ℕ∞) := by rw [mem_leviSphere_iff.mp hu, huv]; push_cast; rfl
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (lt_of_le_of_lt hle_top (ENat.natCast_lt_top (r + 1))).ne
  have hd_eq : (leviGraph P L).edist (Sum.inl p₀) v = (d : ℕ) := hd.symm
  have hd_le : d ≤ r + 1 := Nat.cast_le.mp (hd_eq ▸ hle_top)
  have hr_le : r ≤ d + 1 := Nat.cast_le.mp <| by
    calc ((r : ℕ) : ℕ∞)
        = (leviGraph P L).edist (Sum.inl p₀) u := (mem_leviSphere_iff.mp hu).symm
      _ ≤ (leviGraph P L).edist (Sum.inl p₀) v + (leviGraph P L).edist v u :=
          (leviGraph P L).edist_triangle
      _ = ((d + 1 : ℕ) : ℕ∞) := by rw [hd_eq, hvu]; push_cast; rfl
  have hd_ne : d ≠ r := fun hdr ↦ not_adj_of_mem_leviSphere hu (hdr ▸ hd_eq) hadj
  rcases (by omega : d = r - 1 ∨ d = r + 1) with rfl | rfl
  · exact Or.inl hd_eq
  · exact Or.inr hd_eq
private lemma exists_shortest_isPath_cons {p₀ : P} {r : ℕ} (hr₁ : 1 ≤ r) {v u : P ⊕ L}
    (hv : v ∈ leviSphere P L p₀ r) (hadj : (leviGraph P L).Adj v u)
    (hu : u ∈ leviSphere P L p₀ (r - 1)) :
    ∃ q : (leviGraph P L).Walk v (Sum.inl p₀), q.IsPath ∧ q.length = r ∧ q.snd = u := by
  classical
  have hreach : (leviGraph P L).Reachable u (Sum.inl p₀) :=
    (SimpleGraph.reachable_of_edist_ne_top
      (by rw [mem_leviSphere_iff.mp hu]; exact ENat.natCast_ne_top _)).symm
  have hdist : (leviGraph P L).dist u (Sum.inl p₀) = r - 1 := by
    rw [SimpleGraph.dist_comm, SimpleGraph.dist, mem_leviSphere_iff.mp hu]; rfl
  obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
  have hv_not : v ∉ p.support := fun hv_mem ↦ by
    have hlen_le : (p.dropUntil v hv_mem).length ≤ r - 1 := by
      have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hv_mem)
      rw [SimpleGraph.Walk.length_append, hp_len, hdist] at hspec; omega
    have hed : ((r : ℕ) : ℕ∞) ≤ ((r - 1 : ℕ) : ℕ∞) :=
      (mem_leviSphere_iff.mp hv).symm.trans_le <|
        (p.dropUntil v hv_mem).reverse.edist_le.trans <| by
          rw [SimpleGraph.Walk.length_reverse]; exact Nat.cast_le.mpr hlen_le
    have := Nat.cast_le.mp hed; omega
  refine ⟨SimpleGraph.Walk.cons hadj p,
    (SimpleGraph.Walk.cons_isPath_iff hadj p).mpr ⟨hp_path, hv_not⟩, ?_, by simp⟩
  rw [SimpleGraph.Walk.length_cons, hp_len, hdist]; omega
/-- In a thick generalized `n`-gon, every vertex `v ∈ leviSphere P L p₀ r` with `1 ≤ r` and
`r ≤ n - 1` has a unique neighbor in `leviSphere P L p₀ (r - 1)`. -/
theorem existsUnique_adj_mem_leviSphere_sub_one {n : ℕ} [hG : IsGeneralizedPolygon P L n]
    {p₀ : P} {r : ℕ} {v : P ⊕ L} (hv : v ∈ leviSphere P L p₀ r) (hr₁ : 1 ≤ r)
    (hr₂ : r ≤ n - 1) :
    ∃! u : P ⊕ L, (leviGraph P L).Adj v u ∧ u ∈ leviSphere P L p₀ (r - 1) := by
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hv
  have hex : ∃ u : P ⊕ L, (leviGraph P L).Adj v u ∧ u ∈ leviSphere P L p₀ (r - 1) := by
    rcases hrev : w.reverse with _ | @⟨_, u, _, hadj, q⟩
    · have hc := congrArg SimpleGraph.Walk.length hrev; simp [hw] at hc; omega
    · have hqlen : q.reverse.length = r - 1 := by
        have hc := congrArg SimpleGraph.Walk.length hrev
        simp [hw] at hc; rw [SimpleGraph.Walk.length_reverse]; omega
      have hu_le : (leviGraph P L).edist (Sum.inl p₀) u ≤ (r - 1 : ℕ) :=
        q.reverse.edist_le.trans (Nat.cast_le.mpr hqlen.le)
      rcases mem_leviSphere_sub_one_or_add_one_of_adj hr₁ hv hadj with hu | hu
      · exact ⟨u, hadj, hu⟩
      · have hbad := Nat.cast_le.mp ((mem_leviSphere_iff.mp hu).symm.trans_le hu_le); omega
  obtain ⟨u, hadj, hu⟩ := hex
  refine ⟨u, ⟨hadj, hu⟩, fun u' ⟨hadj', hu'⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨q₁, hq₁_path, hq₁_len, hq₁_snd⟩ := exists_shortest_isPath_cons hr₁ hv hadj' hu'
  obtain ⟨q₂, hq₂_path, hq₂_len, hq₂_snd⟩ := exists_shortest_isPath_cons hr₁ hv hadj hu
  have hq_ne : q₁ ≠ q₂ := fun hq ↦
    hne (hq₁_snd.symm.trans ((congrArg SimpleGraph.Walk.snd hq).trans hq₂_snd))
  obtain ⟨_, -, -, c, hc, hc_len⟩ := hq₁_path.exists_isCycle_length_le_add_of_ne hq₂_path hq_ne
  have hg' : 2 * n ≤ c.length := Nat.cast_le.mp (hG.egirth_leviGraph ▸ hc.egirth_le_length)
  have h3 := hG.three_le_gonality; omega
end LeviSpheres

section EvenGonalitySpheresAndCounts
/-- For a thick generalized `(2 * m)`-gon, `2 ≤ m`. -/
theorem IsGeneralizedPolygon.two_le_of_even {P L : Type*} [Membership P L] {m : ℕ}
    [hG : IsGeneralizedPolygon P L (2 * m)] : 2 ≤ m := by
  have := hG.three_le_gonality; omega

section LocalSphereIncidence
variable {P L : Type*} [Membership P L] {m s t : ℕ}
/-- For `1 ≤ j < m`, every point `x` at distance `2 * j` from `p₀` lies on a unique line at
distance `2 * j - 1` from `p₀`. -/
theorem existsUnique_line_mem_leviSphere_sub_one [IsGeneralizedPolygon P L (2 * m)]
    {p₀ x : P} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m)
    (hx : Sum.inl x ∈ leviSphere P L p₀ (2 * j)) :
    ∃! l : L, x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j - 1) := by
  obtain ⟨u, ⟨hadj, hu⟩, huniq⟩ :=
    existsUnique_adj_mem_leviSphere_sub_one (n := 2 * m) hx (by omega) (by omega)
  rcases u with _ | l
  · exact False.elim hadj
  · exact ⟨l, ⟨hadj, hu⟩, fun l' ⟨hxl', hl'⟩ ↦ Sum.inr.inj (huniq (Sum.inr l') ⟨hxl', hl'⟩)⟩
/-- For `j < m`, every line `l` at distance `2 * j + 1` from `p₀` contains a unique point at
distance `2 * j` from `p₀`. -/
theorem existsUnique_point_mem_leviSphere_even [IsGeneralizedPolygon P L (2 * m)]
    {p₀ : P} {l : L} {j : ℕ} (hj : j < m)
    (hl : Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)) :
    ∃! x : P, x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j) := by
  obtain ⟨u, ⟨hadj, hu⟩, huniq⟩ :=
    existsUnique_adj_mem_leviSphere_sub_one (n := 2 * m) hl (by omega) (by omega)
  rcases u with x | _
  · exact ⟨x, ⟨hadj, hu⟩, fun x' ⟨hx'l, hx'⟩ ↦ Sum.inl.inj (huniq (Sum.inl x') ⟨hx'l, hx'⟩)⟩
  · exact False.elim hadj
/-- Backward line count: for `1 ≤ j < m`, `x` in `leviSphere P L p₀ (2 * j)` lies on `1` line in
`leviSphere P L p₀ (2 * j - 1)`. -/
theorem ncard_linesThrough_mem_leviSphere_sub_one [IsGeneralizedPolygon P L (2 * m)]
    {p₀ x : P} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m)
    (hx : Sum.inl x ∈ leviSphere P L p₀ (2 * j)) :
    {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j - 1)}.ncard = 1 := by
  obtain ⟨l₀, hl₀, huniq⟩ := existsUnique_line_mem_leviSphere_sub_one (m := m) hj₁ hj₂ hx
  refine Set.ncard_eq_one.mpr ⟨l₀, Set.ext fun l ↦ ⟨fun hl ↦ huniq l hl, ?_⟩⟩
  rintro rfl; exact hl₀
/-- Forward line count: for `1 ≤ j < m`, `x` in `leviSphere P L p₀ (2 * j)` lies on `t` lines in
`leviSphere P L p₀ (2 * j + 1)`. -/
theorem ncard_linesThrough_mem_leviSphere_add_one [IsGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {p₀ x : P} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m)
    (hx : Sum.inl x ∈ leviSphere P L p₀ (2 * j)) :
    {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)}.ncard = t := by
  have hfin : {l : L | x ∈ l}.Finite := HasPolygonOrder.finite_linesThrough_set (s := s) (t := t) x
  have hAB_eq : {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j - 1)} ∪
      {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)} = {l : L | x ∈ l} := by
    ext l; refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hxl ↦ ?_⟩
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with h | h
    · exact Or.inl ⟨hxl, h⟩
    · exact Or.inr ⟨hxl, h⟩
  have hdisj : Disjoint {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j - 1)}
      {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)} :=
    Set.disjoint_left.mpr fun _ hlA hlB ↦ by
      have := Nat.cast_injective ((mem_leviSphere_iff.mp hlA.2).symm.trans
        (mem_leviSphere_iff.mp hlB.2)); omega
  have hunion := Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1)
  rw [hAB_eq, HasPolygonOrder.ncard_linesThrough (s := s) (t := t) x,
    ncard_linesThrough_mem_leviSphere_sub_one (m := m) hj₁ hj₂ hx] at hunion
  omega
/-- Backward point count: for `j < m`, `l` in `leviSphere P L p₀ (2 * j + 1)` contains `1` point
in `leviSphere P L p₀ (2 * j)`. -/
theorem ncard_pointsOn_mem_leviSphere_even [IsGeneralizedPolygon P L (2 * m)]
    {p₀ : P} {l : L} {j : ℕ} (hj : j < m)
    (hl : Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)) :
    {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j)}.ncard = 1 := by
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_point_mem_leviSphere_even (m := m) hj hl
  refine Set.ncard_eq_one.mpr ⟨x₀, Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, ?_⟩⟩
  rintro rfl; exact hx₀
/-- Forward point count: for `j < m`, `l` in `leviSphere P L p₀ (2 * j + 1)` contains `s` points
in `leviSphere P L p₀ (2 * j + 2)`. -/
theorem ncard_pointsOn_mem_leviSphere_add_two [IsGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {p₀ : P} {l : L} {j : ℕ} (hj : j < m)
    (hl : Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)) :
    {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)}.ncard = s := by
  have hfin : {x : P | x ∈ l}.Finite := HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) l
  have hAB_eq : {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j)} ∪
      {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)} = {x : P | x ∈ l} := by
    ext x; refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hxl ↦ ?_⟩
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl
        (leviGraph_adj_inr_inl.mpr hxl) with h | h
    · exact Or.inl ⟨hxl, h⟩
    · exact Or.inr ⟨hxl, h⟩
  have hdisj : Disjoint {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j)}
      {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)} :=
    Set.disjoint_left.mpr fun _ hxA hxB ↦ by
      have := Nat.cast_injective ((mem_leviSphere_iff.mp hxA.2).symm.trans
        (mem_leviSphere_iff.mp hxB.2)); omega
  have hunion := Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1)
  rw [hAB_eq, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l,
    ncard_pointsOn_mem_leviSphere_even (m := m) hj hl] at hunion
  omega
/-- Antipodal incidence: for any point `x` at maximum distance `2 * m` from `p₀`, every line `l`
through `x` lies in `leviSphere P L p₀ (2 * m - 1)`. -/
theorem inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul
    [hG : IsGeneralizedPolygon P L (2 * m)] {p₀ x : P} {l : L}
    (hx : Sum.inl x ∈ leviSphere P L p₀ (2 * m)) (hxl : x ∈ l) :
    Sum.inr l ∈ leviSphere P L p₀ (2 * m - 1) := by
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
      (leviGraph_adj_inl_inr.mpr hxl) with h | h
  · exact h
  · exfalso
    have hle : ((2 * m + 1 : ℕ) : ℕ∞) ≤ (2 * m : ℕ) :=
      (mem_leviSphere_iff.mp h).symm.trans_le
        (SimpleGraph.edist_le_ediam.trans hG.ediam_leviGraph.le)
    have := Nat.cast_le.mp hle; omega
/-- In a thick generalized `(2 * m)`-gon, every point `x : P` lies in `leviSphere P L p₀ (2 * j)`
for some `j ≤ m`. -/
theorem exists_mem_leviSphere_even_of_point [hG : IsGeneralizedPolygon P L (2 * m)]
    (p₀ x : P) : ∃ j ≤ m, Sum.inl x ∈ leviSphere P L p₀ (2 * j) := by
  obtain ⟨w, hw⟩ := hG.connected_leviGraph.exists_walk_length_eq_edist (Sum.inl p₀) (Sum.inl x)
  obtain ⟨j, hj_eq⟩ := even_length_walk_inl_inl w
  have hle : w.length ≤ 2 * m := Nat.cast_le.mp <|
    hw.trans_le (SimpleGraph.edist_le_ediam.trans hG.ediam_leviGraph.le)
  refine ⟨j, by omega, ?_⟩
  rw [mem_leviSphere_iff, ← hw, hj_eq, two_mul]
end LocalSphereIncidence

section SphereAndPolygonCardinalities
private lemma ncard_rel_eq_mul {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ a ∈ A, {b : β | b ∈ B ∧ R a b}.ncard = c) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard = A.ncard * c := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  let e : ↑{q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} ≃
      Σ a : A, {b : β // b ∈ B ∧ R a.val b} :=
    ⟨fun q ↦ ⟨⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩⟩, fun ab ↦ ⟨(ab.1.val, ab.2.val),
        ab.1.property, ab.2.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ a : A, Fintype.card {b : β // b ∈ B ∧ R a.val b} = c := fun a ↦ by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq _).trans (h a.val a.property)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
private lemma ncard_rel_eq_mul_right {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ b ∈ B, {a : α | a ∈ A ∧ R a b}.ncard = c) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard = B.ncard * c := by
  let e : ↑{q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} ≃
      ↑{q : β × α | q.1 ∈ B ∧ q.2 ∈ A ∧ R q.2 q.1} :=
    ⟨fun q ↦ ⟨q.val.swap, q.property.2.1, q.property.1, q.property.2.2⟩,
     fun q ↦ ⟨q.val.swap, q.property.2.1, q.property.1, q.property.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← ncard_rel_eq_mul B A (fun b a ↦ R a b) h, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e
variable {P L : Type*} [Membership P L] {m s t : ℕ}
private lemma ncard_leviSphere_succ_eq_mul [IsGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {r c : ℕ} (hr : r + 1 ≤ 2 * m - 1)
    (hfwd : ∀ u ∈ leviSphere P L p₀ r,
      {v : P ⊕ L | v ∈ leviSphere P L p₀ (r + 1) ∧ (leviGraph P L).Adj u v}.ncard = c) :
    (leviSphere P L p₀ (r + 1)).ncard = (leviSphere P L p₀ r).ncard * c := by
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := HasPolygonOrder.finite_lines (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hL := ncard_rel_eq_mul (leviSphere P L p₀ r) (leviSphere P L p₀ (r + 1))
    (leviGraph P L).Adj hfwd
  have hR := ncard_rel_eq_mul_right (leviSphere P L p₀ r) (leviSphere P L p₀ (r + 1))
    (leviGraph P L).Adj (c := 1) fun v hv ↦ by
      obtain ⟨u₀, ⟨hadj₀, hu₀⟩, huniq⟩ :=
        existsUnique_adj_mem_leviSphere_sub_one (n := 2 * m) hv (by omega) hr
      rw [Nat.add_sub_cancel] at hu₀ huniq
      refine Set.ncard_eq_one.mpr ⟨u₀, Set.ext fun u ↦ ⟨fun ⟨hu, hadj⟩ ↦ huniq u ⟨hadj.symm, hu⟩,
        ?_⟩⟩
      rintro rfl; exact ⟨hu₀, hadj₀.symm⟩
  simpa using hR.symm.trans hL
private lemma ncard_leviSphere_one [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (p₀ : P) : (leviSphere P L p₀ 1).ncard = t + 1 := by
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have h := ncard_leviSphere_succ_eq_mul (m := m) (s := s) (t := t) p₀ (r := 0) (c := t + 1)
    (by omega) fun u hu ↦ by
      rw [leviSphere_zero, Set.mem_singleton_iff] at hu; subst hu
      have heq : {v : P ⊕ L | v ∈ leviSphere P L p₀ 1 ∧ (leviGraph P L).Adj (Sum.inl p₀) v} =
          {v : P ⊕ L | (leviGraph P L).Adj (Sum.inl p₀) v} := by
        ext v; simp [SimpleGraph.edist_eq_one_iff_adj]
      rw [heq]; exact HasPolygonOrder.ncard_adj_leviGraph_inl (P := P) (L := L) (s := s) (t := t) p₀
  simpa using h
private lemma ncard_leviSphere_step_even_of_odd [IsGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {j : ℕ} (hj : j + 1 < m) :
    (leviSphere P L p₀ (2 * j + 2)).ncard = (leviSphere P L p₀ (2 * j + 1)).ncard * s :=
  ncard_leviSphere_succ_eq_mul (m := m) (s := s) (t := t) p₀ (r := 2 * j + 1) (c := s)
    (by omega) fun u hu ↦ by
      rcases u with x | l
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_of_inl_mem_leviSphere hu) ⟨j, rfl⟩)
      · have himg : {v : P ⊕ L | v ∈ leviSphere P L p₀ (2 * j + 2) ∧
            (leviGraph P L).Adj (Sum.inr l) v} =
            Sum.inl '' {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)} := by
          ext v; rcases v with x | _ <;> simp [and_comm]
        rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
        exact ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) (by omega) hu
private lemma ncard_leviSphere_step_odd_of_even [IsGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) :
    (leviSphere P L p₀ (2 * j + 1)).ncard = (leviSphere P L p₀ (2 * j)).ncard * t :=
  ncard_leviSphere_succ_eq_mul (m := m) (s := s) (t := t) p₀ (r := 2 * j) (c := t)
    (by omega) fun u hu ↦ by
      rcases u with x | l
      · have himg : {v : P ⊕ L | v ∈ leviSphere P L p₀ (2 * j + 1) ∧
            (leviGraph P L).Adj (Sum.inl x) v} =
            Sum.inr '' {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)} := by
          ext v; rcases v with _ | l <;> simp [and_comm]
        rw [himg, Set.ncard_image_of_injective _ Sum.inr_injective]
        exact ncard_linesThrough_mem_leviSphere_add_one (m := m) (s := s) (t := t) hj₁ hj₂ hu
      · exact False.elim (Nat.not_odd_iff_even.mpr ⟨j, two_mul j⟩ (odd_of_inr_mem_leviSphere hu))
/-- Odd distance-sphere cardinality: for `0 ≤ j < m`,
`(leviSphere P L p₀ (2 * j + 1)).ncard = (t + 1) * (s * t) ^ j`. -/
theorem ncard_leviSphere_odd [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (p₀ : P) {j : ℕ} (hj : j < m) :
    (leviSphere P L p₀ (2 * j + 1)).ncard = (t + 1) * (s * t) ^ j := by
  induction j with
  | zero => simpa using ncard_leviSphere_one (L := L) (m := m) (s := s) (t := t) p₀
  | succ j ih =>
    have hstep1 := ncard_leviSphere_step_odd_of_even (P := P) (L := L) (m := m) (s := s) (t := t)
      p₀ (j := j + 1) (by omega) hj
    have hstep2 := ncard_leviSphere_step_even_of_odd (P := P) (L := L) (m := m) (s := s) (t := t)
      p₀ hj
    have h2 : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [hstep1, h2, hstep2, ih (by omega)]; ring
/-- Even interior distance-sphere cardinality: for `1 ≤ j < m`,
`(leviSphere P L p₀ (2 * j)).ncard = s * (t + 1) * (s * t) ^ (j - 1)`. -/
theorem ncard_leviSphere_even [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (p₀ : P) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) :
    (leviSphere P L p₀ (2 * j)).ncard = s * (t + 1) * (s * t) ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [h2, ncard_leviSphere_step_even_of_odd (m := m) (s := s) (t := t) p₀ hj₂,
    ncard_leviSphere_odd (m := m) (s := s) (t := t) p₀ (by omega), Nat.add_sub_cancel]; ring
/-- Antipodal distance-sphere cardinality:
`(leviSphere P L p₀ (2 * m)).ncard = s ^ m * t ^ (m - 1)`. -/
theorem ncard_leviSphere_two_mul [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (p₀ : P) : (leviSphere P L p₀ (2 * m)).ncard = s ^ m * t ^ (m - 1) := by
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := HasPolygonOrder.finite_lines (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨k, hmk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk_lt : k < m := by omega
  have h2m1 : 2 * m - 1 = 2 * k + 1 := by omega
  have h2m2 : 2 * m = 2 * k + 2 := by omega
  have hL := ncard_rel_eq_mul (leviSphere P L p₀ (2 * m - 1)) (leviSphere P L p₀ (2 * m))
    (leviGraph P L).Adj (c := s) fun u hu ↦ by
      rw [h2m1] at hu
      rcases u with x | l
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_of_inl_mem_leviSphere hu) ⟨k, rfl⟩)
      · have himg : {v : P ⊕ L | v ∈ leviSphere P L p₀ (2 * m) ∧
            (leviGraph P L).Adj (Sum.inr l) v} =
            Sum.inl '' {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * k + 2)} := by
          rw [h2m2]; ext v; rcases v with x | _ <;> simp [and_comm]
        rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
        exact ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) hk_lt hu
  have hR := ncard_rel_eq_mul_right (leviSphere P L p₀ (2 * m - 1)) (leviSphere P L p₀ (2 * m))
    (leviGraph P L).Adj (c := t + 1) fun v hv ↦ by
      rcases v with x | l
      · have heq : {u : P ⊕ L | u ∈ leviSphere P L p₀ (2 * m - 1) ∧
            (leviGraph P L).Adj u (Sum.inl x)} =
            {u : P ⊕ L | (leviGraph P L).Adj (Sum.inl x) u} := by
          ext u; rcases u with _ | l
          · simp
          · simp only [Set.mem_ofPred_eq, leviGraph_adj_inr_inl, leviGraph_adj_inl_inr,
              and_iff_right_iff_imp]
            exact inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul (m := m) hv
        rw [heq]; exact HasPolygonOrder.ncard_adj_leviGraph_inl (s := s) (t := t) x
      · exact False.elim (Nat.not_odd_iff_even.mpr ⟨m, two_mul m⟩ (odd_of_inr_mem_leviSphere hv))
  have heq := hR.symm.trans hL
  rw [h2m1, ncard_leviSphere_odd (m := m) (s := s) (t := t) p₀ hk_lt] at heq
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t) ?_
  change (leviSphere P L p₀ (2 * m)).ncard * (t + 1) = s ^ m * t ^ (m - 1) * (t + 1)
  rw [heq, hmk, Nat.add_sub_cancel]; ring
private lemma geom_sphere_sum_identity (s t : ℕ) : ∀ k : ℕ,
    1 + (∑ i ∈ Finset.range k, s * (t + 1) * (s * t) ^ i) + s ^ (k + 1) * t ^ k =
      (s + 1) * ∑ i ∈ Finset.range (k + 1), (s * t) ^ i
  | 0 => by simp; ring
  | k + 1 => by
    calc 1 + (∑ i ∈ Finset.range (k + 1), s * (t + 1) * (s * t) ^ i) + s ^ (k + 2) * t ^ (k + 1)
        = (1 + (∑ i ∈ Finset.range k, s * (t + 1) * (s * t) ^ i) + s ^ (k + 1) * t ^ k) +
            (s + 1) * (s * t) ^ (k + 1) := by
          rw [Finset.sum_range_succ, mul_pow s t k, mul_pow s t (k + 1)]; ring
      _ = (s + 1) * (∑ i ∈ Finset.range (k + 1), (s * t) ^ i) + (s + 1) * (s * t) ^ (k + 1) := by
          rw [geom_sphere_sum_identity s t k]
      _ = (s + 1) * ∑ i ∈ Finset.range (k + 2), (s * t) ^ i := by
          conv_rhs => rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ, mul_add]
/-- Exact `Nat.card` point formula for a thick generalized `(2 * m)`-gon of polygon order
`(s, t)`: `Nat.card P = (s + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i`. -/
theorem natCard_points_of_even [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    Nat.card P = (s + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i := by
  classical
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  cases nonempty_fintype P
  obtain ⟨p₀⟩ := IsGeneralizedPolygon.nonempty_points (P := P) (L := L) (n := 2 * m)
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  let layer : ℕ → Finset P := fun j ↦
    Finset.univ.filter fun x : P ↦ Sum.inl x ∈ leviSphere P L p₀ (2 * j)
  have huniv : (Finset.univ : Finset P) = (Finset.range (m + 1)).biUnion layer := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff, layer]
    obtain ⟨j, hjm, hjx⟩ := exists_mem_leviSphere_even_of_point (L := L) (m := m) p₀ x
    exact ⟨j, Nat.lt_succ_of_le hjm, hjx⟩
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint layer := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_leviSphere_iff, layer] at hxi hxj
    have := Nat.cast_injective (hxi.symm.trans hxj); omega
  have hlayer_card : ∀ j, (layer j).card = (leviSphere P L p₀ (2 * j)).ncard := fun j ↦ by
    have himg : leviSphere P L p₀ (2 * j) =
        Sum.inl '' {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * j)} := by
      ext v; rcases v with x | l
      · simp
      · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        exact fun hl ↦ Nat.not_odd_iff_even.mpr ⟨j, two_mul j⟩ (odd_of_inr_mem_leviSphere hl)
    rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Fintype.card_ofFinset]
    rfl
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
  simp_rw [hlayer_card]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.mul_zero, ncard_leviSphere_zero,
    ncard_leviSphere_two_mul (m := k + 1) (s := s) (t := t) p₀, Nat.add_sub_cancel]
  have hmid : ∑ i ∈ Finset.range k, (leviSphere P L p₀ (2 * (i + 1))).ncard =
      ∑ i ∈ Finset.range k, s * (t + 1) * (s * t) ^ i := Finset.sum_congr rfl fun i hi ↦ by
    rw [ncard_leviSphere_even (m := k + 1) (s := s) (t := t) p₀ (by omega)
      (Nat.add_lt_add_right (Finset.mem_range.mp hi) 1), Nat.add_sub_cancel]
  rw [hmid, add_comm _ 1, geom_sphere_sum_identity s t k]
/-- Exact `Nat.card` line formula for a thick generalized `(2 * m)`-gon of polygon order `(s, t)`:
`Nat.card L = (t + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i`. -/
theorem natCard_lines_of_even [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    Nat.card L = (t + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i := by
  rw [Nat.card_congr Dual.toDual]
  simpa only [mul_comm t s] using
    natCard_points_of_even (P := Dual L) (L := Dual P) (m := m) (s := t) (t := s)
/-- `Fintype.card` point formula for a thick generalized `(2 * m)`-gon of polygon order `(s, t)`. -/
theorem fintypeCard_points_of_even [Fintype P] [IsGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] :
    Fintype.card P = (s + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i :=
  Nat.card_eq_fintype_card.symm.trans
    (natCard_points_of_even (P := P) (L := L) (m := m) (s := s) (t := t))
/-- `Fintype.card` line formula for a thick generalized `(2 * m)`-gon of polygon order `(s, t)`. -/
theorem fintypeCard_lines_of_even [Fintype L] [IsGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] :
    Fintype.card L = (t + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i :=
  Nat.card_eq_fintype_card.symm.trans
    (natCard_lines_of_even (P := P) (L := L) (m := m) (s := s) (t := t))
/-- Point cardinality `(s + 1) * (1 + s * t)` for a thick generalized `4`-gon of order `(s, t)`. -/
theorem natCard_points_four [IsGeneralizedPolygon P L 4] [HasPolygonOrder P L s t] :
    Nat.card P = (s + 1) * (1 + s * t) := by
  simpa [Finset.sum_range_succ] using natCard_points_of_even (P := P) (L := L) (m := 2) (s := s)
    (t := t)
/-- Line cardinality `(t + 1) * (1 + s * t)` for a thick generalized `4`-gon of order `(s, t)`. -/
theorem natCard_lines_four [IsGeneralizedPolygon P L 4] [HasPolygonOrder P L s t] :
    Nat.card L = (t + 1) * (1 + s * t) := by
  simpa [Finset.sum_range_succ] using natCard_lines_of_even (P := P) (L := L) (m := 2) (s := s)
    (t := t)
/-- `Fintype.card` point cardinality `(s + 1) * (1 + s * t)` for `n = 4`. -/
theorem fintypeCard_points_four [Fintype P] [IsGeneralizedPolygon P L 4] [HasPolygonOrder P L s t] :
    Fintype.card P = (s + 1) * (1 + s * t) :=
  Nat.card_eq_fintype_card.symm.trans (natCard_points_four (P := P) (L := L) (s := s) (t := t))
/-- `Fintype.card` line cardinality `(t + 1) * (1 + s * t)` for `n = 4`. -/
theorem fintypeCard_lines_four [Fintype L] [IsGeneralizedPolygon P L 4] [HasPolygonOrder P L s t] :
    Fintype.card L = (t + 1) * (1 + s * t) :=
  Nat.card_eq_fintype_card.symm.trans (natCard_lines_four (P := P) (L := L) (s := s) (t := t))
/-- Point cardinality `(s + 1) * (1 + s * t + (s * t) ^ 2)` for a thick generalized hexagon. -/
theorem natCard_points_six [IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t] :
    Nat.card P = (s + 1) * (1 + s * t + (s * t) ^ 2) := by
  simpa [Finset.sum_range_succ, add_assoc] using
    natCard_points_of_even (P := P) (L := L) (m := 3) (s := s) (t := t)
/-- Line cardinality `(t + 1) * (1 + s * t + (s * t) ^ 2)` for a thick generalized hexagon. -/
theorem natCard_lines_six [IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t] :
    Nat.card L = (t + 1) * (1 + s * t + (s * t) ^ 2) := by
  simpa [Finset.sum_range_succ, add_assoc] using
    natCard_lines_of_even (P := P) (L := L) (m := 3) (s := s) (t := t)
/-- `Fintype.card` point cardinality `(s + 1) * (1 + s * t + (s * t) ^ 2)` for `n = 6`. -/
theorem fintypeCard_points_six [Fintype P] [IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t] :
    Fintype.card P = (s + 1) * (1 + s * t + (s * t) ^ 2) :=
  Nat.card_eq_fintype_card.symm.trans (natCard_points_six (P := P) (L := L) (s := s) (t := t))
/-- `Fintype.card` line cardinality `(t + 1) * (1 + s * t + (s * t) ^ 2)` for `n = 6`. -/
theorem fintypeCard_lines_six [Fintype L] [IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t] :
    Fintype.card L = (t + 1) * (1 + s * t + (s * t) ^ 2) :=
  Nat.card_eq_fintype_card.symm.trans (natCard_lines_six (P := P) (L := L) (s := s) (t := t))
/-- Point cardinality `(s + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3)` for `n = 8`. -/
theorem natCard_points_eight [IsGeneralizedPolygon P L 8] [HasPolygonOrder P L s t] :
    Nat.card P = (s + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3) := by
  simpa [Finset.sum_range_succ, add_assoc] using
    natCard_points_of_even (P := P) (L := L) (m := 4) (s := s) (t := t)
/-- Line cardinality `(t + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3)` for `n = 8`. -/
theorem natCard_lines_eight [IsGeneralizedPolygon P L 8] [HasPolygonOrder P L s t] :
    Nat.card L = (t + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3) := by
  simpa [Finset.sum_range_succ, add_assoc] using
    natCard_lines_of_even (P := P) (L := L) (m := 4) (s := s) (t := t)
/-- `Fintype.card` point cardinality `(s + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3)`
(`n = 8`). -/
theorem fintypeCard_points_eight [Fintype P] [IsGeneralizedPolygon P L 8]
    [HasPolygonOrder P L s t] :
    Fintype.card P = (s + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3) :=
  Nat.card_eq_fintype_card.symm.trans (natCard_points_eight (P := P) (L := L) (s := s) (t := t))
/-- `Fintype.card` line cardinality `(t + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3)`
(`n = 8`). -/
theorem fintypeCard_lines_eight [Fintype L] [IsGeneralizedPolygon P L 8]
    [HasPolygonOrder P L s t] :
    Fintype.card L = (t + 1) * (1 + s * t + (s * t) ^ 2 + (s * t) ^ 3) :=
  Nat.card_eq_fintype_card.symm.trans (natCard_lines_eight (P := P) (L := L) (s := s) (t := t))
end SphereAndPolygonCardinalities
end EvenGonalitySpheresAndCounts
end Configuration
end
