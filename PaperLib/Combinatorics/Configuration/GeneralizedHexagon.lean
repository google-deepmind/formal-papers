/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeneralizedPolygon.Basic

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Generalized Hexagons, Distance-Six Counting, and Thin Realization

This module develops generalized hexagons (`Configuration.IsMetricGeneralizedHexagon`) and
finite-order generalized hexagons of order `(s, t)`
(`Configuration.IsMetricGeneralizedHexagonOfOrder`) as incidence configurations `(P, L)`
(`[Membership P L]`) whose bipartite Levi incidence graph `Configuration.leviGraph P L` is
connected with extended diameter `6` and extended girth `12`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions, bridges, and invariance**: `Configuration.IsMetricGeneralizedHexagon` and
   `Configuration.IsMetricGeneralizedHexagonOfOrder`, together with bridges from thick generalized
   hexagons (`Configuration.IsGeneralizedHexagon` and `Configuration.HasPolygonOrder`) and
   invariance under incidence isomorphism (`Configuration.Iso`) and duality (`Configuration.Dual`).
2. **Structural properties**: partial linearity (`Configuration.PartialLinear`), flag existence,
   nonemptiness of points and lines, short-cycle exclusion (`length < 12`), and unique geodesics
   at extended Levi distance at most `5`.
3. **Levi distance spheres and finite order counts**: unique predecessors up to distance `5`,
   finiteness of distance spheres, point set, and line set, exact sphere cardinalities for radii
   `1` through `6`, Feit–Higman-type point and line count polynomials, symmetric `(q, q)`
   specialization, and `(q + 1)`-regularity of `Configuration.leviGraph`.
4. **Thin `(1, 1)` realization and cyclic Fano non-example**: explicit realization on
   `(ZMod 6, Configuration.ThinHexagonLine)` with `leviGraph ≃g SimpleGraph.cycleGraph 12`, and
   a nontrivial non-example on `(ZMod 7, Configuration.FanoCyclicLine)`.

## Main definitions

- `Configuration.IsMetricGeneralizedHexagon`: predicate requiring `Configuration.leviGraph P L`
  to be connected with extended diameter `6` and extended girth `12`.
- `Configuration.IsMetricGeneralizedHexagonOfOrder`: finite-order refinement with `1 ≤ s`,
  `1 ≤ t`, `(s + 1)`-line regularity, and `(t + 1)`-point regularity.
- `Configuration.thinHexagonDiffSet`, `Configuration.ThinHexagonLine`,
  `Configuration.thinHexagonLeviGraphIso`: cyclic `{0, 1}` difference set on `ZMod 6`, line
  type, and explicit isomorphism `leviGraph (ZMod 6) ThinHexagonLine ≃g SimpleGraph.cycleGraph 12`.

## Main results

- `Configuration.IsGeneralizedHexagon.isMetricGeneralizedHexagon`,
  `Configuration.IsGeneralizedHexagon.isMetricGeneralizedHexagonOfOrder`: bridges from thick
  generalized hexagons and polygon order.
- `Configuration.Iso.isMetricGeneralizedHexagon_iff`,
  `Configuration.Iso.isMetricGeneralizedHexagonOfOrder_iff`,
  `Configuration.Dual.isMetricGeneralizedHexagon_iff`,
  `Configuration.Dual.isMetricGeneralizedHexagonOfOrder_iff`: isomorphism and duality invariance.
- `Configuration.IsMetricGeneralizedHexagon.partialLinear`,
  `Configuration.IsMetricGeneralizedHexagon.exists_flag`,
  `Configuration.IsMetricGeneralizedHexagon.nonempty_points`,
  `Configuration.IsMetricGeneralizedHexagon.nonempty_lines`,
  `Configuration.IsMetricGeneralizedHexagon.not_isCycle_of_length_lt_twelve`,
  `Configuration.IsMetricGeneralizedHexagon.unique_geodesic_of_edist_le_five`: structural
  properties of metric generalized hexagons.
- `Configuration.IsMetricGeneralizedHexagon.existsUnique_pred_hexLeviSphere`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.finite_leviSphere`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.finite_points`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.finite_lines`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_one`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_two`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_three`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_four`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_five`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_six`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.natCard_points_eq`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.natCard_lines_eq`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.card_points_eq`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.card_lines_eq`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.card_points_eq_of_symmetric`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.card_lines_eq_of_symmetric`,
  `Configuration.IsMetricGeneralizedHexagonOfOrder.isRegularOfDegree_leviGraph`: distance-sphere
  cardinalities, closed point/line counts, and symmetric `(q, q)` regularity.
- `Configuration.isMetricGeneralizedHexagon_thinHexagon`,
  `Configuration.isMetricGeneralizedHexagonOfOrder_thinHexagon`,
  `Configuration.exists_isMetricGeneralizedHexagonOfOrder_one_one`,
  `Configuration.not_isMetricGeneralizedHexagon_fanoCyclic`,
  `Configuration.not_isMetricGeneralizedHexagonOfOrder_fanoCyclic`,
  `Configuration.exists_not_isMetricGeneralizedHexagon`: thin `(1, 1)` realization and cyclic Fano
  non-examples.

## References

- W. Feit and G. Higman, *The nonexistence of certain generalized polygons*, J. Algebra **1**
  (1964), 114–131, `doi:10.1016/0021-8693(64)90028-6`.
- W. T. Tutte, *A family of cubical graphs*, Math. Proc. Cambridge Philos. Soc. **43** (1947),
  459–474, `doi:10.1017/s0305004100023720`.
- H. S. M. Coxeter, *Self-dual configurations and regular graphs*, Bull. Amer. Math. Soc. **56**
  (1950), 413–455, `doi:10.1090/s0002-9904-1950-09407-5`.
- H. Van Maldeghem, *Generalized Polygons*, Monographs in Mathematics **93**, Birkhäuser, Basel,
  1998, `doi:10.1007/978-3-0348-0271-0`.
- P. Dembowski, *Finite Geometries*, Ergebnisse der Mathematik und ihrer Grenzgebiete **44**,
  Springer, Berlin, 1968, `doi:10.1007/978-3-642-62012-6`.
* Dean Crnković, Maarten De Boeck, Francesco Pavese, Andrea Švob, *q-Analogs of divisible design
  graphs and Deza graphs*, arXiv:2405.13230 (2025) (source licensed under CC BY 4.0).

## Tags

generalized hexagon, Levi graph, incidence configuration, generalized polygon, Feit-Higman
-/

public section

namespace Configuration

/-! ### Generalized hexagons, order parameters, and isomorphism/duality invariance -/

section DefsAndInvariance

variable {P L : Type*} [Membership P L]

variable (P L) in
/-- A point-line configuration `(P, L)` is a *generalized hexagon* if its Levi incidence graph
`Configuration.leviGraph P L` is connected, has extended diameter `6`, and has extended girth
`12`. -/
@[expose]
def IsMetricGeneralizedHexagon : Prop :=
  (leviGraph P L).Connected ∧ (leviGraph P L).ediam = 6 ∧ (leviGraph P L).egirth = 12

variable (P L) in
/-- Definitional unfolding of `Configuration.IsMetricGeneralizedHexagon`. -/
lemma isMetricGeneralizedHexagon_def :
    IsMetricGeneralizedHexagon P L =
      ((leviGraph P L).Connected ∧ (leviGraph P L).ediam = 6 ∧ (leviGraph P L).egirth = 12) := rfl

variable (P L) in
/-- Explicit characterization of `Configuration.IsMetricGeneralizedHexagon`. -/
lemma isMetricGeneralizedHexagon_iff :
    IsMetricGeneralizedHexagon P L ↔
      (leviGraph P L).Connected ∧ (leviGraph P L).ediam = 6 ∧ (leviGraph P L).egirth = 12 :=
  Iff.rfl

/-- The Levi incidence graph of a generalized hexagon is connected. -/
lemma IsMetricGeneralizedHexagon.connected (h : IsMetricGeneralizedHexagon P L) :
    (leviGraph P L).Connected := h.1

/-- The Levi incidence graph of a generalized hexagon has extended diameter `6`. -/
lemma IsMetricGeneralizedHexagon.ediam_eq (h : IsMetricGeneralizedHexagon P L) :
    (leviGraph P L).ediam = 6 := h.2.1

/-- The Levi incidence graph of a generalized hexagon has extended girth `12`. -/
lemma IsMetricGeneralizedHexagon.egirth_eq (h : IsMetricGeneralizedHexagon P L) :
    (leviGraph P L).egirth = 12 := h.2.2

/-- The Levi incidence graph of a generalized hexagon has `ℕ`-valued diameter `6`. -/
lemma IsMetricGeneralizedHexagon.diam_eq (h : IsMetricGeneralizedHexagon P L) :
    (leviGraph P L).diam = 6 := by
  rw [SimpleGraph.diam, h.ediam_eq]; rfl

/-- The Levi incidence graph of a generalized hexagon has `ℕ`-valued girth `12`. -/
lemma IsMetricGeneralizedHexagon.girth_eq (h : IsMetricGeneralizedHexagon P L) :
    (leviGraph P L).girth = 12 := by
  rw [SimpleGraph.girth, h.egirth_eq]; rfl

variable (P L) in
/-- A point-line configuration `(P, L)` is a *generalized hexagon of order `(s, t)`* (`1 ≤ s`,
`1 ≤ t`) if it is a generalized hexagon in which every line is incident with `s + 1` points and
every point is incident with `t + 1` lines. -/
@[expose]
def IsMetricGeneralizedHexagonOfOrder (s t : ℕ) : Prop :=
  IsMetricGeneralizedHexagon P L ∧ 1 ≤ s ∧ 1 ≤ t ∧
    IsLineRegular P L (s + 1) ∧ IsPointRegular P L (t + 1)

variable (P L) in
/-- Definitional unfolding of `Configuration.IsMetricGeneralizedHexagonOfOrder`. -/
lemma isMetricGeneralizedHexagonOfOrder_def (s t : ℕ) :
    IsMetricGeneralizedHexagonOfOrder P L s t =
      (IsMetricGeneralizedHexagon P L ∧ 1 ≤ s ∧ 1 ≤ t ∧
        IsLineRegular P L (s + 1) ∧ IsPointRegular P L (t + 1)) := rfl

variable (P L) in
/-- Explicit characterization of `Configuration.IsMetricGeneralizedHexagonOfOrder`. -/
lemma isMetricGeneralizedHexagonOfOrder_iff (s t : ℕ) :
    IsMetricGeneralizedHexagonOfOrder P L s t ↔
      IsMetricGeneralizedHexagon P L ∧ 1 ≤ s ∧ 1 ≤ t ∧
        IsLineRegular P L (s + 1) ∧ IsPointRegular P L (t + 1) := Iff.rfl

/-- A generalized hexagon of order `(s, t)` is a generalized hexagon. -/
lemma IsMetricGeneralizedHexagonOfOrder.isMetricGeneralizedHexagon {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) : IsMetricGeneralizedHexagon P L := h.1

/-- Every line of a generalized hexagon of order `(s, t)` has `s + 1` incident points. -/
lemma IsMetricGeneralizedHexagonOfOrder.isLineRegular {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) : IsLineRegular P L (s + 1) := h.2.2.2.1

/-- Every point of a generalized hexagon of order `(s, t)` lies on `t + 1` incident lines. -/
lemma IsMetricGeneralizedHexagonOfOrder.isPointRegular {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) : IsPointRegular P L (t + 1) := h.2.2.2.2

/-- A generalized hexagon of order `(s, t)` is a `(t + 1, s + 1)`-tactical configuration. -/
lemma IsMetricGeneralizedHexagonOfOrder.isTactical {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) : IsTactical P L (t + 1) (s + 1) :=
  { toIsPointRegular := h.isPointRegular
    toIsLineRegular := h.isLineRegular }

/-- A generalized hexagon of symmetric order `(q, q)` is a `(q + 1)`-symmetric configuration. -/
lemma IsMetricGeneralizedHexagonOfOrder.isSymmetricConfig {q : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L q q) : IsSymmetricConfig P L (q + 1) :=
  { toIsTactical := h.isTactical }

/-- Every thick generalized hexagon is a metric generalized hexagon. -/
theorem IsGeneralizedHexagon.isMetricGeneralizedHexagon [hG : IsGeneralizedHexagon P L] :
    IsMetricGeneralizedHexagon P L :=
  ⟨hG.connected_leviGraph, hG.ediam_leviGraph, hG.egirth_leviGraph⟩

/-- Every thick generalized hexagon of polygon order `(s, t)` is a metric generalized hexagon of
order `(s, t)`. -/
theorem IsGeneralizedHexagon.isMetricGeneralizedHexagonOfOrder {s t : ℕ}
    [IsGeneralizedHexagon P L] [hO : HasPolygonOrder P L s t] :
    IsMetricGeneralizedHexagonOfOrder P L s t := by
  have hs : 2 ≤ s :=
    HasPolygonOrder.two_le_left (P := P) (L := L) (n := 6) (s := s) (t := t)
  have ht : 2 ≤ t :=
    HasPolygonOrder.two_le_right (P := P) (L := L) (n := 6) (s := s) (t := t)
  exact ⟨IsGeneralizedHexagon.isMetricGeneralizedHexagon, by omega, by omega,
    hO.toIsLineRegular, hO.toIsPointRegular⟩

private lemma simpleGraphIso_ediam_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.ediam = H.ediam :=
  le_antisymm
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ (e.edist_eq u v).symm.trans_le
      SimpleGraph.edist_le_ediam)
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ (e.symm.edist_eq u v).symm.trans_le
      SimpleGraph.edist_le_ediam)

/-- Being a generalized hexagon is invariant under incidence isomorphism. -/
theorem Iso.isMetricGeneralizedHexagon_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    IsMetricGeneralizedHexagon P₁ L₁ ↔ IsMetricGeneralizedHexagon P₂ L₂ := by
  simp only [Configuration.isMetricGeneralizedHexagon_iff]
  rw [e.leviGraphIso.connected_iff, simpleGraphIso_ediam_eq e.leviGraphIso,
    e.leviGraphIso.egirth_eq]

/-- Being a generalized hexagon of order `(s, t)` is invariant under incidence isomorphism. -/
theorem Iso.isMetricGeneralizedHexagonOfOrder_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) {s t : ℕ} :
    IsMetricGeneralizedHexagonOfOrder P₁ L₁ s t ↔
      IsMetricGeneralizedHexagonOfOrder P₂ L₂ s t := by
  simp only [Configuration.isMetricGeneralizedHexagonOfOrder_iff]
  rw [e.isMetricGeneralizedHexagon_iff, e.isLineRegular_iff, e.isPointRegular_iff]

/-- The dual configuration `(Dual L, Dual P)` is a generalized hexagon if and only if `(P, L)` is
a generalized hexagon. -/
theorem Dual.isMetricGeneralizedHexagon_iff :
    IsMetricGeneralizedHexagon (Dual L) (Dual P) ↔ IsMetricGeneralizedHexagon P L := by
  simp only [Configuration.isMetricGeneralizedHexagon_iff]
  rw [← (leviGraphDualIso P L).connected_iff, ← simpleGraphIso_ediam_eq (leviGraphDualIso P L),
    ← (leviGraphDualIso P L).egirth_eq]

/-- The dual configuration `(Dual L, Dual P)` is a generalized hexagon of order `(t, s)` if and
only if `(P, L)` is a generalized hexagon of order `(s, t)`. -/
theorem Dual.isMetricGeneralizedHexagonOfOrder_iff {s t : ℕ} :
    IsMetricGeneralizedHexagonOfOrder (Dual L) (Dual P) t s ↔
      IsMetricGeneralizedHexagonOfOrder P L s t := by
  simp only [Configuration.isMetricGeneralizedHexagonOfOrder_iff]
  rw [Dual.isMetricGeneralizedHexagon_iff, Dual.isLineRegular_iff_isPointRegular,
    Dual.isPointRegular_iff_isLineRegular]
  tauto

end DefsAndInvariance

/-! ### Structural properties: partial linearity, nonemptiness, short cycles, unique geodesics -/

section StructuralProperties

variable {P L : Type*} [Membership P L]

/-- Every generalized hexagon is partial linear. -/
theorem IsMetricGeneralizedHexagon.partialLinear (h : IsMetricGeneralizedHexagon P L) :
    PartialLinear P L :=
  six_le_egirth_leviGraph_iff_partialLinear.mp (by rw [h.egirth_eq]; decide)

/-- Every generalized hexagon admits at least one incident point-line flag. -/
theorem IsMetricGeneralizedHexagon.exists_flag (h : IsMetricGeneralizedHexagon P L) :
    ∃ (p : P) (l : L), p ∈ l := by
  have hnot_acyc : ¬ (leviGraph P L).IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top, h.egirth_eq]
    decide
  obtain ⟨u, w, hw, -⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
  cases w with
  | nil => exact False.elim (hw.not_nil .nil)
  | @cons _ v _ hadj _ =>
    rcases u with p | l <;> rcases v with p' | l'
    · exact False.elim hadj
    · exact ⟨p, l', hadj⟩
    · exact ⟨p', l, hadj⟩
    · exact False.elim hadj

/-- Every generalized hexagon has a nonempty point set. -/
theorem IsMetricGeneralizedHexagon.nonempty_points (h : IsMetricGeneralizedHexagon P L) :
    Nonempty P :=
  let ⟨p, _, _⟩ := h.exists_flag; ⟨p⟩

/-- Every generalized hexagon has a nonempty line set. -/
theorem IsMetricGeneralizedHexagon.nonempty_lines (h : IsMetricGeneralizedHexagon P L) :
    Nonempty L :=
  let ⟨_, l, _⟩ := h.exists_flag; ⟨l⟩

/-- The Levi incidence graph of a generalized hexagon contains no cycle of length strictly less
than `12`. -/
theorem IsMetricGeneralizedHexagon.not_isCycle_of_length_lt_twelve
    (h : IsMetricGeneralizedHexagon P L) {u : P ⊕ L} {w : (leviGraph P L).Walk u u}
    (hlt : w.length < 12) : ¬ w.IsCycle := by
  intro hw
  have hle : (12 : ℕ∞) ≤ (w.length : ℕ∞) := by
    rw [← h.egirth_eq]
    exact hw.egirth_le_length
  exact absurd (by exact_mod_cast hle : 12 ≤ w.length) (not_le.mpr hlt)

/-- **Unique geodesics up to distance `5`.** In a generalized hexagon `(P, L)`, any two shortest
walks between vertices `u, v : P ⊕ L` at extended Levi distance at most `5` coincide. -/
theorem IsMetricGeneralizedHexagon.unique_geodesic_of_edist_le_five
    (h : IsMetricGeneralizedHexagon P L) {u v : P ⊕ L} (hd : (leviGraph P L).edist u v ≤ 5)
    {w₁ w₂ : (leviGraph P L).Walk u v}
    (hw₁ : w₁.length = (leviGraph P L).dist u v)
    (hw₂ : w₂.length = (leviGraph P L).dist u v) : w₁ = w₂ := by
  by_contra hne
  have hp₁ : w₁.IsPath := w₁.isPath_of_length_eq_dist hw₁
  have hp₂ : w₂.IsPath := w₂.isPath_of_length_eq_dist hw₂
  obtain ⟨_, _, _, c, hc, hclen⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hne
  have hdist_le : (leviGraph P L).dist u v ≤ 5 :=
    ENat.toNat_le_of_le_natCast (by simpa using hd)
  exact h.not_isCycle_of_length_lt_twelve (by omega) hc

end StructuralProperties

/-! ### Levi distance spheres and exact finite point/line counts -/

section DistanceSpheresAndCounting

variable {P L : Type*} [Membership P L]

variable (L) in
/-- The distance-`1` Levi sphere around `p₀` is the neighbor set of `Sum.inl p₀`. -/
lemma hexLeviSphere_one (p₀ : P) :
    leviSphere P L p₀ 1 = (leviGraph P L).neighborSet (Sum.inl p₀) := by
  ext v
  simp [mem_leviSphere_iff, SimpleGraph.mem_neighborSet]

variable (L) in
/-- Distinct distance spheres around `p₀` in `Configuration.leviGraph P L` are pairwise
disjoint. -/
lemma pairwiseDisjoint_hexLeviSphere (p₀ : P) :
    Pairwise fun j k ↦ Disjoint (leviSphere P L p₀ j) (leviSphere P L p₀ k) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro v hvj hvk
  rw [mem_leviSphere_iff] at hvj hvk
  exact hjk (Nat.cast_injective (hvj.symm.trans hvk))

private lemma exists_inl_of_mem_leviSphere_even {p₀ : P} {k : ℕ} {v : P ⊕ L}
    (hv : v ∈ leviSphere P L p₀ k) (hk : Even k) : ∃ p : P, v = Sum.inl p := by
  rcases v with p | l
  · exact ⟨p, rfl⟩
  · exact False.elim ((Nat.not_even_iff_odd.mpr (odd_of_inr_mem_leviSphere hv)) hk)

private lemma exists_inr_of_mem_leviSphere_odd {p₀ : P} {k : ℕ} {v : P ⊕ L}
    (hv : v ∈ leviSphere P L p₀ k) (hk : Odd k) : ∃ l : L, v = Sum.inr l := by
  rcases v with p | l
  · exact False.elim ((Nat.not_even_iff_odd.mpr hk) (even_of_inl_mem_leviSphere hv))
  · exact ⟨l, rfl⟩

private lemma exists_pred_leviSphere {p₀ : P} {k : ℕ} {v : P ⊕ L}
    (hv : v ∈ leviSphere P L p₀ (k + 1)) :
    ∃ u : P ⊕ L, u ∈ leviSphere P L p₀ k ∧ (leviGraph P L).Adj u v := by
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (mem_leviSphere_iff.mp hv)
  have hrev_len : w.reverse.length = k + 1 := by simp [hw]
  cases hr : w.reverse with
  | nil => simp [hr] at hrev_len
  | @cons _ u _ hadj w' =>
    have hw'_len : w'.length = k := by
      rw [hr, SimpleGraph.Walk.length_cons] at hrev_len
      omega
    have hle : (leviGraph P L).edist (Sum.inl p₀) u ≤ k := by
      simpa [hw'_len] using w'.reverse.edist_le
    have htri : ((k + 1 : ℕ) : ℕ∞) ≤ (leviGraph P L).edist (Sum.inl p₀) u + 1 := by
      have h1 : (leviGraph P L).edist u v = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm
      rw [← mem_leviSphere_iff.mp hv, ← h1]
      exact (leviGraph P L).edist_triangle
    have heq : (leviGraph P L).edist (Sum.inl p₀) u = k := by
      refine le_antisymm hle ?_
      have hne_top : (leviGraph P L).edist (Sum.inl p₀) u ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
      rw [← hm] at htri ⊢
      norm_cast at htri ⊢
      omega
    exact ⟨u, mem_leviSphere_iff.mpr heq, hadj.symm⟩

private lemma mem_leviSphere_five_of_mem_six_adj (h : IsMetricGeneralizedHexagon P L) {p₀ : P}
    {u v : P ⊕ L} (hu : u ∈ leviSphere P L p₀ 6) (hadj : (leviGraph P L).Adj u v) :
    v ∈ leviSphere P L p₀ 5 := by
  rcases mem_leviSphere_sub_one_or_add_one_of_adj (by decide) hu hadj with h5 | h7
  · exact h5
  · exfalso
    have hle : ((7 : ℕ) : ℕ∞) ≤ 6 := by
      calc ((7 : ℕ) : ℕ∞) = (leviGraph P L).edist (Sum.inl p₀) v :=
        (mem_leviSphere_iff.mp h7).symm
        _ ≤ (leviGraph P L).ediam := SimpleGraph.edist_le_ediam
        _ = 6 := h.ediam_eq
    exact absurd (Nat.cast_le.mp hle) (by decide)

private lemma dist_inl_le_six (h : IsMetricGeneralizedHexagon P L) (p₀ : P) (v : P ⊕ L) :
    (leviGraph P L).dist (Sum.inl p₀) v ≤ 6 := by
  have hreach := h.connected (Sum.inl p₀) v
  have hed : ((leviGraph P L).dist (Sum.inl p₀) v : ℕ∞) ≤ 6 := by
    rw [hreach.coe_dist_eq_edist, ← h.ediam_eq]
    exact SimpleGraph.edist_le_ediam
  exact Nat.cast_le.mp hed

/-- In a generalized hexagon `(P, L)`, every vertex at Levi distance `k + 1 ≤ 5` from
`Sum.inl p₀` has a unique neighbor in `Configuration.leviSphere P L p₀ k`. -/
theorem IsMetricGeneralizedHexagon.existsUnique_pred_hexLeviSphere
    (h : IsMetricGeneralizedHexagon P L) (p₀ : P) {k : ℕ} (hk : k ≤ 4) {v : P ⊕ L}
    (hv : v ∈ leviSphere P L p₀ (k + 1)) :
    ∃! u : P ⊕ L, u ∈ leviSphere P L p₀ k ∧ (leviGraph P L).Adj u v := by
  obtain ⟨u₀, hu₀, hadj₀⟩ := exists_pred_leviSphere hv
  refine ⟨u₀, ⟨hu₀, hadj₀⟩, ?_⟩
  rintro u ⟨hu, hadj⟩
  obtain ⟨p₁, hp₁⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (mem_leviSphere_iff.mp hu)
  obtain ⟨p₂, hp₂⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (mem_leviSphere_iff.mp hu₀)
  have hed : (leviGraph P L).edist v (Sum.inl p₀) = ((k + 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_comm]; exact mem_leviSphere_iff.mp hv
  have hdist : (leviGraph P L).dist v (Sum.inl p₀) = k + 1 := by
    rw [SimpleGraph.dist, hed, ENat.toNat_natCast]
  have hle5 : (leviGraph P L).edist v (Sum.inl p₀) ≤ 5 := by
    rw [hed]
    exact_mod_cast (by omega : k + 1 ≤ 5)
  let q₁ : (leviGraph P L).Walk v (Sum.inl p₀) := .cons hadj.symm p₁.reverse
  let q₂ : (leviGraph P L).Walk v (Sum.inl p₀) := .cons hadj₀.symm p₂.reverse
  have hq : q₁ = q₂ := h.unique_geodesic_of_edist_le_five hle5
    (by simp [q₁, hp₁, hdist]) (by simp [q₂, hp₂, hdist])
  simpa [q₁, q₂] using congrArg SimpleGraph.Walk.snd hq

private lemma finite_neighborSet_leviGraph {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (u : P ⊕ L) :
    ((leviGraph P L).neighborSet u).Finite := by
  rcases u with p | l
  · have : Finite {l : L // p ∈ l} := h.isPointRegular.finite_linesThrough p
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (leviGraphNeighborInlEquiv p).symm)
  · have : Finite {p : P // p ∈ l} := h.isLineRegular.finite_pointsOn l
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (leviGraphNeighborInrEquiv l).symm)

/-- Every Levi distance sphere in a generalized hexagon of order `(s, t)` is finite. -/
theorem IsMetricGeneralizedHexagonOfOrder.finite_leviSphere {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) (k : ℕ) :
    (leviSphere P L p₀ k).Finite := by
  induction k with
  | zero =>
    rw [leviSphere_zero]
    exact Set.finite_singleton _
  | succ k ih =>
    refine (ih.biUnion fun u _ ↦ finite_neighborSet_leviGraph h u).subset ?_
    intro v hv
    obtain ⟨u, hu, hadj⟩ := exists_pred_leviSphere hv
    exact Set.mem_biUnion hu (((leviGraph P L).mem_neighborSet u v).mpr hadj)

/-- Every generalized hexagon of finite order `(s, t)` has finitely many points. -/
theorem IsMetricGeneralizedHexagonOfOrder.finite_points {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) : Finite P := by
  obtain ⟨p₀⟩ := h.isMetricGeneralizedHexagon.nonempty_points
  have huniv : (Set.univ : Set (P ⊕ L)) ⊆ ⋃ k ∈ Finset.range 7, leviSphere P L p₀ k := by
    intro v _
    have hreach := h.isMetricGeneralizedHexagon.connected (Sum.inl p₀) v
    have hle6 := dist_inl_le_six h.isMetricGeneralizedHexagon p₀ v
    exact Set.mem_biUnion (Finset.mem_range.mpr (by omega))
      (mem_leviSphere_iff.mpr hreach.coe_dist_eq_edist.symm)
  have hfin_sum : Finite (P ⊕ L) := Set.finite_univ_iff.mp <|
    ((Finset.range 7).finite_toSet.biUnion fun k _ ↦ h.finite_leviSphere p₀ k).subset huniv
  exact @Finite.of_injective P (P ⊕ L) hfin_sum Sum.inl Sum.inl_injective

/-- Every generalized hexagon of finite order `(s, t)` has finitely many lines. -/
theorem IsMetricGeneralizedHexagonOfOrder.finite_lines {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) : Finite L := by
  have hdual : IsMetricGeneralizedHexagonOfOrder (Dual L) (Dual P) t s :=
    Dual.isMetricGeneralizedHexagonOfOrder_iff.mpr h
  have : Finite (Dual L) := hdual.finite_points
  exact Finite.of_equiv (Dual L) Dual.ofDual

private lemma natCard_forwardNeighbors_eq {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    {u : P ⊕ L} (hu : u ∈ leviSphere P L p₀ k) :
    Nat.card {v : P ⊕ L // (leviGraph P L).Adj u v ∧ v ∈ leviSphere P L p₀ (k + 1)} =
      Nat.card ((leviGraph P L).neighborSet u) - 1 := by
  classical
  have : Finite P := h.finite_points
  have : Finite L := h.finite_lines
  cases nonempty_fintype P; cases nonempty_fintype L
  have hkm : k - 1 + 1 = k := by omega
  obtain ⟨u', ⟨hu', hadj'⟩, huniq⟩ :=
    h.isMetricGeneralizedHexagon.existsUnique_pred_hexLeviSphere
      p₀ (k := k - 1) (by omega) (hkm ▸ hu)
  have heq_pred : ∀ v : P ⊕ L, ((leviGraph P L).Adj u v ∧ v ∈ leviSphere P L p₀ (k + 1)) ↔
      (v ∈ (leviGraph P L).neighborSet u ∧ v ≠ u') := by
    intro v
    constructor
    · rintro ⟨hadj, hv⟩
      refine ⟨((leviGraph P L).mem_neighborSet u v).mpr hadj, fun hvu ↦ ?_⟩
      subst hvu
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_hexLeviSphere L p₀ (by omega : k - 1 ≠ k + 1)) hu' hv
    · rintro ⟨hmem, hne⟩
      have hadj : (leviGraph P L).Adj u v := ((leviGraph P L).mem_neighborSet u v).mp hmem
      refine ⟨hadj, ?_⟩
      rcases mem_leviSphere_sub_one_or_add_one_of_adj hk1 hu hadj with hprev | hnext
      · exact False.elim (hne (huniq v ⟨hprev, hadj.symm⟩))
      · exact hnext
  let e : {v : P ⊕ L // (leviGraph P L).Adj u v ∧ v ∈ leviSphere P L p₀ (k + 1)} ≃
      {x : (leviGraph P L).neighborSet u // x.val ≠ u'} :=
    { toFun := fun v ↦ ⟨⟨v.val, (heq_pred v.val).mp v.property |>.1⟩,
        ((heq_pred v.val).mp v.property).2⟩
      invFun := fun x ↦ ⟨x.val.val, (heq_pred x.val.val).mpr ⟨x.val.property, x.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl fun x : (leviGraph P L).neighborSet u ↦ x.val = u']
  have h1 : Fintype.card {x : (leviGraph P L).neighborSet u // x.val = u'} = 1 := by
    have hmem' : u' ∈ (leviGraph P L).neighborSet u :=
      ((leviGraph P L).mem_neighborSet u u').mpr hadj'.symm
    convert Fintype.card_subtype_eq (⟨u', hmem'⟩ : (leviGraph P L).neighborSet u) using 2
    simp [Subtype.ext_iff]
  rw [h1]

private lemma natCard_sigma_forward_of_eq {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) {k c : ℕ}
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hdeg : ∀ u ∈ leviSphere P L p₀ k, Nat.card ((leviGraph P L).neighborSet u) - 1 = c) :
    Nat.card (Σ u : leviSphere P L p₀ k,
        {v : P ⊕ L // (leviGraph P L).Adj u.val v ∧ v ∈ leviSphere P L p₀ (k + 1)}) =
      (leviSphere P L p₀ k).ncard * c := by
  classical
  have : Finite P := h.finite_points
  have : Finite L := h.finite_lines
  cases nonempty_fintype P; cases nonempty_fintype L
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  have hfib : ∀ u : leviSphere P L p₀ k,
      Fintype.card {v : P ⊕ L // (leviGraph P L).Adj u.val v ∧
        v ∈ leviSphere P L p₀ (k + 1)} = c := fun u ↦ by
    rw [← Nat.card_eq_fintype_card, natCard_forwardNeighbors_eq h p₀ hk1 hk5 u.property, hdeg
        u.val u.property]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma natCard_sigma_forward_odd {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) {k : ℕ}
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hodd : Odd k) :
    Nat.card (Σ u : leviSphere P L p₀ k,
        {v : P ⊕ L // (leviGraph P L).Adj u.val v ∧ v ∈ leviSphere P L p₀ (k + 1)}) =
      (leviSphere P L p₀ k).ncard * s :=
  natCard_sigma_forward_of_eq h p₀ hk1 hk5 fun _ hu ↦ by
    obtain ⟨l, rfl⟩ := exists_inr_of_mem_leviSphere_odd hu hodd
    rw [natCard_neighborSet_leviGraph_inr, h.isLineRegular.pointCount_eq l]
    omega

private lemma natCard_sigma_forward_even {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) {k : ℕ}
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (heven : Even k) :
    Nat.card (Σ u : leviSphere P L p₀ k,
        {v : P ⊕ L // (leviGraph P L).Adj u.val v ∧ v ∈ leviSphere P L p₀ (k + 1)}) =
      (leviSphere P L p₀ k).ncard * t :=
  natCard_sigma_forward_of_eq h p₀ hk1 hk5 fun _ hu ↦ by
    obtain ⟨p, rfl⟩ := exists_inl_of_mem_leviSphere_even hu heven
    rw [natCard_neighborSet_leviGraph_inl, h.isPointRegular.lineCount_eq p]
    omega

private noncomputable def leviSphereSuccEquivSigma (h : IsMetricGeneralizedHexagon P L)
    (p₀ : P) {k : ℕ} (hk : k ≤ 4) :
    leviSphere P L p₀ (k + 1) ≃
      Σ u : leviSphere P L p₀ k,
        {v : P ⊕ L // (leviGraph P L).Adj u.val v ∧ v ∈ leviSphere P L p₀ (k + 1)} where
  toFun v :=
    let hu := h.existsUnique_pred_hexLeviSphere p₀ hk v.property
    ⟨⟨Classical.choose hu, (Classical.choose_spec hu).1.1⟩,
      ⟨v.val, (Classical.choose_spec hu).1.2, v.property⟩⟩
  invFun x := ⟨x.2.val, x.2.property.2⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨u, hu⟩, ⟨v, hadj, hv⟩⟩
    have huniq := h.existsUnique_pred_hexLeviSphere p₀ hk hv
    have heq : Classical.choose huniq = u :=
      (Classical.choose_spec huniq).2 u ⟨hu, hadj⟩ |>.symm
    cases heq
    rfl

/-- The distance-`1` Levi sphere around any point `p₀` has cardinality `t + 1`. -/
theorem IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_one {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) :
    (leviSphere P L p₀ 1).ncard = t + 1 := by
  rw [hexLeviSphere_one, ← Nat.card_coe_set_eq, natCard_neighborSet_leviGraph_inl,
    h.isPointRegular.lineCount_eq p₀]

/-- The distance-`2` Levi sphere around any point `p₀` has cardinality `(t + 1) * s`. -/
theorem IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_two {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) :
    (leviSphere P L p₀ 2).ncard = (t + 1) * s := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (leviSphereSuccEquivSigma h.isMetricGeneralizedHexagon p₀ (k := 1) (by decide)),
    natCard_sigma_forward_odd h p₀ (by decide) (by decide) (by decide),
    h.ncard_leviSphere_one p₀]

/-- The distance-`3` Levi sphere around any point `p₀` has cardinality `(t + 1) * s * t`. -/
theorem IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_three {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) :
    (leviSphere P L p₀ 3).ncard = (t + 1) * s * t := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (leviSphereSuccEquivSigma h.isMetricGeneralizedHexagon p₀ (k := 2) (by decide)),
    natCard_sigma_forward_even h p₀ (by decide) (by decide) (by decide),
    h.ncard_leviSphere_two p₀]

/-- The distance-`4` Levi sphere around any point `p₀` has cardinality `(t + 1) * s ^ 2 * t`. -/
theorem IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_four {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) :
    (leviSphere P L p₀ 4).ncard = (t + 1) * s ^ 2 * t := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (leviSphereSuccEquivSigma h.isMetricGeneralizedHexagon p₀ (k := 3) (by decide)),
    natCard_sigma_forward_odd h p₀ (by decide) (by decide) (by decide),
    h.ncard_leviSphere_three p₀]
  ring

/-- The distance-`5` Levi sphere around any point `p₀` has cardinality
`(t + 1) * s ^ 2 * t ^ 2`. -/
theorem IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_five {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) :
    (leviSphere P L p₀ 5).ncard = (t + 1) * s ^ 2 * t ^ 2 := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (leviSphereSuccEquivSigma h.isMetricGeneralizedHexagon p₀ (k := 4) (by decide)),
    natCard_sigma_forward_even h p₀ (by decide) (by decide) (by decide),
    h.ncard_leviSphere_four p₀]
  ring

/-- The distance-`6` Levi sphere around any point `p₀` has cardinality `s ^ 3 * t ^ 2`. -/
theorem IsMetricGeneralizedHexagonOfOrder.ncard_leviSphere_six {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) (p₀ : P) :
    (leviSphere P L p₀ 6).ncard = s ^ 3 * t ^ 2 := by
  classical
  have : Finite P := h.finite_points
  have : Finite L := h.finite_lines
  cases nonempty_fintype P; cases nonempty_fintype L
  let e : (Σ u : leviSphere P L p₀ 5,
        {v : P ⊕ L // (leviGraph P L).Adj u.val v ∧ v ∈ leviSphere P L p₀ 6}) ≃
      (Σ v : leviSphere P L p₀ 6, (leviGraph P L).neighborSet v.val) :=
    { toFun := fun x ↦ ⟨⟨x.2.val, x.2.property.2⟩, ⟨x.1.val, x.2.property.1.symm⟩⟩
      invFun := fun y ↦
        ⟨⟨y.2.val, mem_leviSphere_five_of_mem_six_adj h.isMetricGeneralizedHexagon y.1.property
            y.2.property⟩,
          ⟨y.1.val, y.2.property.symm, y.1.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlhs : Nat.card (Σ u : leviSphere P L p₀ 5,
      {v : P ⊕ L // (leviGraph P L).Adj u.val v ∧ v ∈ leviSphere P L p₀ 6}) =
      (t + 1) * (s ^ 3 * t ^ 2) := by
    rw [natCard_sigma_forward_odd h p₀ (by decide) (by decide) (by decide),
      h.ncard_leviSphere_five p₀]
    ring
  have hrhs : Nat.card (Σ v : leviSphere P L p₀ 6, (leviGraph P L).neighborSet v.val) =
      (t + 1) * (leviSphere P L p₀ 6).ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
    have hfib : ∀ v : leviSphere P L p₀ 6,
        Fintype.card ((leviGraph P L).neighborSet v.val) = t + 1 := by
      intro v
      obtain ⟨p, hp⟩ := exists_inl_of_mem_leviSphere_even v.property (by decide)
      rw [← Nat.card_eq_fintype_card, hp, natCard_neighborSet_leviGraph_inl,
        h.isPointRegular.lineCount_eq p]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hmul : (t + 1) * (leviSphere P L p₀ 6).ncard = (t + 1) * (s ^ 3 * t ^ 2) := by
    rw [← hrhs, ← Nat.card_congr e, hlhs]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos t) hmul

private lemma range_inl_eq_leviSpheres (h : IsMetricGeneralizedHexagon P L) (p₀ : P) :
    Set.range (Sum.inl : P → P ⊕ L) =
      leviSphere P L p₀ 0 ∪ leviSphere P L p₀ 2 ∪ leviSphere P L p₀ 4 ∪
        leviSphere P L p₀ 6 := by
  ext v
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨p, rfl⟩
    have hreach := h.connected (Sum.inl p₀) (Sum.inl p)
    have hle6 := dist_inl_le_six h p₀ (Sum.inl p)
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    have heven : Even ((leviGraph P L).dist (Sum.inl p₀) (Sum.inl p)) :=
      hw ▸ even_length_walk_leviGraph_inl_inl w
    have hmem :
        Sum.inl p ∈ leviSphere P L p₀ ((leviGraph P L).dist (Sum.inl p₀) (Sum.inl p)) :=
      mem_leviSphere_iff.mpr hreach.coe_dist_eq_edist.symm
    rcases heven with ⟨m, hm⟩
    have hm3 : m ≤ 3 := by omega
    interval_cases m
    · left; left; left; simpa [hm] using hmem
    · left; left; right; simpa [hm] using hmem
    · left; right; simpa [hm] using hmem
    · right; simpa [hm] using hmem
  · rintro (((h0 | h2) | h4) | h6)
    · obtain ⟨p, rfl⟩ := exists_inl_of_mem_leviSphere_even h0 (by decide); exact ⟨p, rfl⟩
    · obtain ⟨p, rfl⟩ := exists_inl_of_mem_leviSphere_even h2 (by decide); exact ⟨p, rfl⟩
    · obtain ⟨p, rfl⟩ := exists_inl_of_mem_leviSphere_even h4 (by decide); exact ⟨p, rfl⟩
    · obtain ⟨p, rfl⟩ := exists_inl_of_mem_leviSphere_even h6 (by decide); exact ⟨p, rfl⟩

private lemma range_inr_eq_leviSpheres (h : IsMetricGeneralizedHexagon P L) (p₀ : P) :
    Set.range (Sum.inr : L → P ⊕ L) =
      leviSphere P L p₀ 1 ∪ leviSphere P L p₀ 3 ∪ leviSphere P L p₀ 5 := by
  ext v
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨l, rfl⟩
    have hreach := h.connected (Sum.inl p₀) (Sum.inr l)
    have hle6 := dist_inl_le_six h p₀ (Sum.inr l)
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    have hodd : Odd ((leviGraph P L).dist (Sum.inl p₀) (Sum.inr l)) :=
      hw ▸ odd_length_walk_leviGraph_inl_inr w
    have hmem :
        Sum.inr l ∈ leviSphere P L p₀ ((leviGraph P L).dist (Sum.inl p₀) (Sum.inr l)) :=
      mem_leviSphere_iff.mpr hreach.coe_dist_eq_edist.symm
    rcases hodd with ⟨m, hm⟩
    have hm2 : m ≤ 2 := by omega
    interval_cases m
    · left; left; simpa [hm] using hmem
    · left; right; simpa [hm] using hmem
    · right; simpa [hm] using hmem
  · rintro ((h1 | h3) | h5)
    · obtain ⟨l, rfl⟩ := exists_inr_of_mem_leviSphere_odd h1 (by decide); exact ⟨l, rfl⟩
    · obtain ⟨l, rfl⟩ := exists_inr_of_mem_leviSphere_odd h3 (by decide); exact ⟨l, rfl⟩
    · obtain ⟨l, rfl⟩ := exists_inr_of_mem_leviSphere_odd h5 (by decide); exact ⟨l, rfl⟩

/-- **Exact point count (`Nat.card`).** A generalized hexagon of order `(s, t)` has
`(s + 1) * (s ^ 2 * t ^ 2 + s * t + 1)` points. -/
theorem IsMetricGeneralizedHexagonOfOrder.natCard_points_eq {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) :
    Nat.card P = (s + 1) * (s ^ 2 * t ^ 2 + s * t + 1) := by
  obtain ⟨p₀⟩ := h.isMetricGeneralizedHexagon.nonempty_points
  have hdisj := pairwiseDisjoint_hexLeviSphere L p₀
  have h0 := h.finite_leviSphere p₀ 0
  have h2 := h.finite_leviSphere p₀ 2
  have h4 := h.finite_leviSphere p₀ 4
  have h6 := h.finite_leviSphere p₀ 6
  have hcard : Nat.card P = (Set.range (Sum.inl : P → P ⊕ L)).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofInjective Sum.inl Sum.inl_injective)
  rw [hcard, range_inl_eq_leviSpheres h.isMetricGeneralizedHexagon p₀,
    Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨hdisj (by decide), hdisj (by decide)⟩, hdisj (by decide)⟩) ((h0.union h2).union h4) h6,
    Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩)
      (h0.union h2) h4,
    Set.ncard_union_eq (hdisj (by decide)) h0 h2,
    ncard_leviSphere_zero P L p₀, h.ncard_leviSphere_two p₀,
    h.ncard_leviSphere_four p₀, h.ncard_leviSphere_six p₀]
  ring

/-- **Exact line count (`Nat.card`).** A generalized hexagon of order `(s, t)` has
`(t + 1) * (s ^ 2 * t ^ 2 + s * t + 1)` lines. -/
theorem IsMetricGeneralizedHexagonOfOrder.natCard_lines_eq {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) :
    Nat.card L = (t + 1) * (s ^ 2 * t ^ 2 + s * t + 1) := by
  obtain ⟨p₀⟩ := h.isMetricGeneralizedHexagon.nonempty_points
  have hdisj := pairwiseDisjoint_hexLeviSphere L p₀
  have h1 := h.finite_leviSphere p₀ 1
  have h3 := h.finite_leviSphere p₀ 3
  have h5 := h.finite_leviSphere p₀ 5
  have hcard : Nat.card L = (Set.range (Sum.inr : L → P ⊕ L)).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofInjective Sum.inr Sum.inr_injective)
  rw [hcard, range_inr_eq_leviSpheres h.isMetricGeneralizedHexagon p₀,
    Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩)
      (h1.union h3) h5,
    Set.ncard_union_eq (hdisj (by decide)) h1 h3,
    h.ncard_leviSphere_one p₀, h.ncard_leviSphere_three p₀, h.ncard_leviSphere_five p₀]
  ring

/-- **Exact point count (`Fintype.card`).** A finite generalized hexagon of order `(s, t)` has
`(s + 1) * (s ^ 2 * t ^ 2 + s * t + 1)` points. -/
theorem IsMetricGeneralizedHexagonOfOrder.card_points_eq [Fintype P] {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) :
    Fintype.card P = (s + 1) * (s ^ 2 * t ^ 2 + s * t + 1) := by
  rw [← Nat.card_eq_fintype_card]; exact h.natCard_points_eq

/-- **Exact line count (`Fintype.card`).** A finite generalized hexagon of order `(s, t)` has
`(t + 1) * (s ^ 2 * t ^ 2 + s * t + 1)` lines. -/
theorem IsMetricGeneralizedHexagonOfOrder.card_lines_eq [Fintype L] {s t : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L s t) :
    Fintype.card L = (t + 1) * (s ^ 2 * t ^ 2 + s * t + 1) := by
  rw [← Nat.card_eq_fintype_card]; exact h.natCard_lines_eq

/-- In a generalized hexagon of symmetric order `(q, q)`, the number of points equals
`q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1`. -/
theorem IsMetricGeneralizedHexagonOfOrder.card_points_eq_of_symmetric [Fintype P] {q : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L q q) :
    Fintype.card P = q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [h.card_points_eq]; ring

/-- In a generalized hexagon of symmetric order `(q, q)`, the number of lines equals
`q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1`. -/
theorem IsMetricGeneralizedHexagonOfOrder.card_lines_eq_of_symmetric [Fintype L] {q : ℕ}
    (h : IsMetricGeneralizedHexagonOfOrder P L q q) :
    Fintype.card L = q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [h.card_lines_eq]; ring

/-- The Levi incidence graph of a generalized hexagon of symmetric order `(q, q)` is
`(q + 1)`-regular whenever it is locally finite. -/
theorem IsMetricGeneralizedHexagonOfOrder.isRegularOfDegree_leviGraph
    [(leviGraph P L).LocallyFinite] {q : ℕ} (h : IsMetricGeneralizedHexagonOfOrder P L q q) :
    (leviGraph P L).IsRegularOfDegree (q + 1) :=
  isRegularOfDegree_leviGraph_iff.mpr h.isSymmetricConfig

end DistanceSpheresAndCounting

/-! ### Thin `(1, 1)` realization and cyclic Fano non-example -/

section ConcreteWitnesses

/-- Base difference set `{0, 1}` in `ZMod 6`, realizing the thin `(1, 1)` generalized
hexagon. -/
@[expose]
def thinHexagonDiffSet : Finset (ZMod 6) := {0, 1}

/-- Definitional unfolding of `Configuration.thinHexagonDiffSet`. -/
lemma thinHexagonDiffSet_def : thinHexagonDiffSet = ({0, 1} : Finset (ZMod 6)) := rfl

/-- Line carrier for the thin `(1, 1)` generalized hexagon on `ZMod 6` (`p ∈ l` iff
`p = l.shift` or `p = l.shift + 1`). -/
abbrev ThinHexagonLine : Type := CyclicLine 6 thinHexagonDiffSet

/-- A point `p : ZMod 6` lies on `l : ThinHexagonLine` if and only if
`p = l.shift ∨ p = l.shift + 1`. -/
lemma ThinHexagonLine.mem_iff {p : ZMod 6} {l : ThinHexagonLine} :
    p ∈ l ↔ p = l.shift ∨ p = l.shift + 1 := by
  rcases l with ⟨s⟩
  rw [CyclicLine.mem_iff, thinHexagonDiffSet_def]
  revert p s; decide

/-- The thin hexagon `(ZMod 6, ThinHexagonLine)` is `2`-symmetric (`s = t = 1`). -/
@[expose]
instance instIsSymmetricConfigThinHexagon : IsSymmetricConfig (ZMod 6) ThinHexagonLine 2 where
  lineCount_eq p := (CyclicLine.lineCount_eq thinHexagonDiffSet p).trans
    (by rw [thinHexagonDiffSet_def]; decide)
  pointCount_eq l := (CyclicLine.pointCount_eq thinHexagonDiffSet l).trans
    (by rw [thinHexagonDiffSet_def]; decide)

/-- Explicit graph isomorphism between the Levi incidence graph of `(ZMod 6, ThinHexagonLine)`
and the `12`-cycle `SimpleGraph.cycleGraph 12`, mapping `Sum.inl p ↦ 2 * p.val` and
`Sum.inr l ↦ 2 * l.shift.val + 1`. -/
@[expose]
def thinHexagonLeviGraphIso : leviGraph (ZMod 6) ThinHexagonLine ≃g SimpleGraph.cycleGraph 12 where
  toFun
    | Sum.inl p => ⟨2 * p.val, by have := p.val_lt; omega⟩
    | Sum.inr l => ⟨2 * l.shift.val + 1, by have := l.shift.val_lt; omega⟩
  invFun x :=
    if x.val % 2 = 0 then Sum.inl ((x.val / 2 : ℕ) : ZMod 6)
    else Sum.inr ⟨((x.val / 2 : ℕ) : ZMod 6)⟩
  left_inv u := by
    cases u with
    | inl p =>
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
        ZMod.natCast_zmod_val]
    | inr l =>
      have hmod : (2 * l.shift.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * l.shift.val + 1) / 2 = l.shift.val := by omega
      simp only [hmod, ↓reduceIte, hdiv, ZMod.natCast_zmod_val]
  right_inv x := by
    have hlt : x.val / 2 < 6 := by omega
    by_cases hmod : x.val % 2 = 0
    · simp only [hmod, ↓reduceIte]
      ext
      simp only [ZMod.val_natCast_of_lt hlt]
      omega
    · simp only [hmod, ↓reduceIte]
      ext
      simp only [ZMod.val_natCast_of_lt hlt]
      omega
  map_rel_iff' {u v} := by
    cases u with
    | inl p₁ =>
      cases v with
      | inl p₂ =>
        simp only [Equiv.coe_fn_mk, not_leviGraph_adj_inl_inl, iff_false]
        revert p₁ p₂; decide
      | inr l₂ =>
        rcases l₂ with ⟨s₂⟩
        simp only [Equiv.coe_fn_mk, leviGraph_adj_inl_inr, ThinHexagonLine.mem_iff]
        revert p₁ s₂; decide
    | inr l₁ =>
      cases v with
      | inl p₂ =>
        rcases l₁ with ⟨s₁⟩
        simp only [Equiv.coe_fn_mk, leviGraph_adj_inr_inl, ThinHexagonLine.mem_iff]
        revert s₁ p₂; decide
      | inr l₂ =>
        rcases l₁ with ⟨s₁⟩; rcases l₂ with ⟨s₂⟩
        simp only [Equiv.coe_fn_mk, not_leviGraph_adj_inr_inr, iff_false]
        revert s₁ s₂; decide

/-- Definitional unfolding of the forward map of `Configuration.thinHexagonLeviGraphIso`. -/
lemma thinHexagonLeviGraphIso_def :
    (thinHexagonLeviGraphIso : ZMod 6 ⊕ ThinHexagonLine → Fin 12) = fun
      | Sum.inl p => ⟨2 * p.val, by have := p.val_lt; omega⟩
      | Sum.inr l => ⟨2 * l.shift.val + 1, by have := l.shift.val_lt; omega⟩ := rfl

/-- Evaluation of `Configuration.thinHexagonLeviGraphIso` on a point vertex `Sum.inl p`. -/
@[simp, grind =] lemma thinHexagonLeviGraphIso_apply_inl (p : ZMod 6) :
    thinHexagonLeviGraphIso (Sum.inl p) = ⟨2 * p.val, by have := p.val_lt; omega⟩ := rfl

/-- Evaluation of `Configuration.thinHexagonLeviGraphIso` on a line vertex `Sum.inr l`. -/
@[simp, grind =] lemma thinHexagonLeviGraphIso_apply_inr (l : ThinHexagonLine) :
    thinHexagonLeviGraphIso (Sum.inr l) =
      ⟨2 * l.shift.val + 1, by have := l.shift.val_lt; omega⟩ := rfl

/-- Evaluation of `Configuration.thinHexagonLeviGraphIso.symm` on `x : Fin 12`. -/
@[simp, grind =] lemma thinHexagonLeviGraphIso_symm_apply (x : Fin 12) :
    thinHexagonLeviGraphIso.symm x =
      if x.val % 2 = 0 then Sum.inl ((x.val / 2 : ℕ) : ZMod 6)
      else Sum.inr ⟨((x.val / 2 : ℕ) : ZMod 6)⟩ := rfl

private lemma adj_cycleGraph12_add_one (a : Fin 12) :
    (SimpleGraph.cycleGraph 12).Adj a (a + 1) := by
  revert a; decide

private lemma edist_cycleGraph12_le_six (x y : Fin 12) :
    (SimpleGraph.cycleGraph 12).edist x y ≤ 6 := by
  let fn : ℕ → Fin 12 := fun k ↦ ⟨k % 12, Nat.mod_lt _ (by decide)⟩
  have hfn0 : fn 0 = 0 := rfl
  have hfn_succ : ∀ k : ℕ, fn (k + 1) = fn k + 1 := fun k ↦ Fin.ext (by
    change (k + 1) % 12 = (k % 12 + 1) % 12
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by decide : 1 < 12)])
  have hfn_val : ∀ (k : ℕ) (hk : k < 12), fn k = ⟨k, hk⟩ := fun k hk ↦ Fin.ext (by
    change k % 12 = k; exact Nat.mod_eq_of_lt hk)
  have hstep : ∀ (k : ℕ) (a : Fin 12),
      (SimpleGraph.cycleGraph 12).edist a (a + fn k) ≤ k := by
    intro k
    induction k with
    | zero => intro a; simp [hfn0]
    | succ k ih =>
      intro a
      have hadj : (SimpleGraph.cycleGraph 12).Adj (a + fn k) (a + fn (k + 1)) := by
        rw [hfn_succ, ← add_assoc]
        exact adj_cycleGraph12_add_one (a + fn k)
      have htri : (SimpleGraph.cycleGraph 12).edist a (a + fn (k + 1)) ≤
          (SimpleGraph.cycleGraph 12).edist a (a + fn k) +
          (SimpleGraph.cycleGraph 12).edist (a + fn k) (a + fn (k + 1)) :=
        (SimpleGraph.cycleGraph 12).edist_triangle
      have h1 : (SimpleGraph.cycleGraph 12).edist (a + fn k) (a + fn (k + 1)) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      calc (SimpleGraph.cycleGraph 12).edist a (a + fn (k + 1))
          ≤ (SimpleGraph.cycleGraph 12).edist a (a + fn k) + 1 := h1 ▸ htri
        _ ≤ (k : ℕ∞) + 1 := add_le_add (ih a) le_rfl
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  let d : ℕ := (y - x).val
  by_cases hd : d ≤ 6
  · have hxy : x + fn d = y := by
      have : fn d = y - x := hfn_val d (y - x).isLt
      rw [this, add_sub_cancel]
    exact (hxy ▸ hstep d x).trans (by exact_mod_cast hd)
  · have hd_lt : d < 12 := (y - x).isLt
    let e : ℕ := 12 - d
    have he : e ≤ 6 := by omega
    have hyx : y + fn e = x := by
      have he_eq : fn e = x - y := by
        apply Fin.ext
        change (12 - (y - x).val) % 12 = (x - y).val
        have hsum : (y - x) + (x - y) = 0 := sub_add_sub_cancel y x y |>.trans (sub_self y)
        have hmod := congrArg Fin.val hsum
        change ((y - x).val + (x - y).val) % 12 = 0 at hmod
        omega
      rw [he_eq, add_sub_cancel]
    rw [SimpleGraph.edist_comm]
    exact (hyx ▸ hstep e y).trans (by exact_mod_cast he)

private lemma edist_cycleGraph12_zero_six :
    (SimpleGraph.cycleGraph 12).edist (0 : Fin 12) 6 = 6 := by
  let dist0 (x : Fin 12) : ℕ := if x.val ≤ 6 then x.val else 12 - x.val
  have hstep : ∀ x y : Fin 12,
      (SimpleGraph.cycleGraph 12).Adj x y → dist0 y ≤ dist0 x + 1 := by
    decide
  have hwalk : ∀ {u v : Fin 12} (w : (SimpleGraph.cycleGraph 12).Walk u v),
      dist0 v ≤ dist0 u + w.length := by
    intro u v w
    induction w with
    | nil => omega
    | @cons a b c h _ ih =>
      have := hstep a b h
      simp only [SimpleGraph.Walk.length_cons]
      omega
  refine le_antisymm (edist_cycleGraph12_le_six 0 6) ?_
  by_contra hlt
  push Not at hlt
  have hne : (SimpleGraph.cycleGraph 12).edist (0 : Fin 12) 6 ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (ENat.natCast_toNat hne).symm
  have hlt_nat : ((SimpleGraph.cycleGraph 12).edist (0 : Fin 12) 6).toNat < 6 := by
    cases h : (SimpleGraph.cycleGraph 12).edist (0 : Fin 12) 6 with
    | top => rw [h] at hlt; simp at hlt
    | coe n => rw [h] at hlt; simpa using hlt
  have h6 : dist0 6 ≤ dist0 0 + w.length := hwalk w
  have hd0 : dist0 0 = 0 := by decide
  have hd6 : dist0 6 = 6 := by decide
  omega

/-- The thin hexagon `(ZMod 6, ThinHexagonLine)` is a generalized hexagon. -/
theorem isMetricGeneralizedHexagon_thinHexagon :
    IsMetricGeneralizedHexagon (ZMod 6) ThinHexagonLine := by
  rw [isMetricGeneralizedHexagon_iff]
  refine ⟨thinHexagonLeviGraphIso.connected_iff.mpr SimpleGraph.connected_cycleGraph_add_one,
    ?_, ?_⟩
  · rw [simpleGraphIso_ediam_eq thinHexagonLeviGraphIso]
    exact le_antisymm (SimpleGraph.ediam_le_of_edist_le edist_cycleGraph12_le_six)
      (edist_cycleGraph12_zero_six ▸ SimpleGraph.edist_le_ediam)
  · rw [thinHexagonLeviGraphIso.egirth_eq]
    exact SimpleGraph.egirth_cycleGraph_of_three_le (by decide)

/-- The thin hexagon `(ZMod 6, ThinHexagonLine)` is a generalized hexagon of order `(1, 1)`. -/
theorem isMetricGeneralizedHexagonOfOrder_thinHexagon :
    IsMetricGeneralizedHexagonOfOrder (ZMod 6) ThinHexagonLine 1 1 :=
  ⟨isMetricGeneralizedHexagon_thinHexagon, le_rfl, le_rfl,
    instIsSymmetricConfigThinHexagon.toIsLineRegular,
    instIsSymmetricConfigThinHexagon.toIsPointRegular⟩

/-- There exists a generalized hexagon of order `(1, 1)` with nontrivial point and line sets. -/
theorem exists_isMetricGeneralizedHexagonOfOrder_one_one :
    ∃ (P L : Type) (_ : Membership P L),
      Nontrivial P ∧ Nontrivial L ∧ IsMetricGeneralizedHexagonOfOrder P L 1 1 :=
  ⟨ZMod 6, ThinHexagonLine, inferInstance, ⟨0, 1, by decide⟩, ⟨⟨0⟩, ⟨1⟩, by decide⟩,
    isMetricGeneralizedHexagonOfOrder_thinHexagon⟩

/-- The cyclic Fano plane `(ZMod 7, FanoCyclicLine)` is not a generalized hexagon, since its Levi
graph has extended girth `6 ≠ 12`. -/
theorem not_isMetricGeneralizedHexagon_fanoCyclic :
    ¬ IsMetricGeneralizedHexagon (ZMod 7) FanoCyclicLine := by
  intro h
  have h6 : (leviGraph (ZMod 7) FanoCyclicLine).egirth = 6 := ProjectivePlane.egirth_leviGraph
  have h12 : (leviGraph (ZMod 7) FanoCyclicLine).egirth = 12 := h.egirth_eq
  rw [h6] at h12
  exact absurd h12 (by decide)

/-- The cyclic Fano plane `(ZMod 7, FanoCyclicLine)` is not a generalized hexagon of any order
`(s, t)`. -/
theorem not_isMetricGeneralizedHexagonOfOrder_fanoCyclic (s t : ℕ) :
    ¬ IsMetricGeneralizedHexagonOfOrder (ZMod 7) FanoCyclicLine s t :=
  fun h ↦ not_isMetricGeneralizedHexagon_fanoCyclic h.isMetricGeneralizedHexagon

/-- There exists an incidence configuration with nontrivial point and line sets that is not a
generalized hexagon. -/
theorem exists_not_isMetricGeneralizedHexagon :
    ∃ (P L : Type) (_ : Membership P L),
      Nontrivial P ∧ Nontrivial L ∧ ¬ IsMetricGeneralizedHexagon P L :=
  ⟨ZMod 7, FanoCyclicLine, inferInstance, ⟨0, 1, by decide⟩, ⟨⟨0⟩, ⟨1⟩, by decide⟩,
    not_isMetricGeneralizedHexagon_fanoCyclic⟩

end ConcreteWitnesses

end Configuration

end
