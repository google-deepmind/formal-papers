/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph

import TauCeti.Combinatorics.Graph.Connectivity.Walk.Isomorphism

/-!
# Definitions and Isomorphism Invariance of Reliability Polynomials

This module defines the **all-terminal reliability polynomial** (`Graph.reliabilityPoly`) and the
**two-terminal split reliability polynomial** (`Graph.splitReliabilityPoly`) on finite-edge
multigraphs `Graph α β`, together with their evaluations (`Graph.reliability`,
`Graph.splitReliability`) in arbitrary commutative rings and multigraph isomorphism invariance.

## Main declarations

* `Graph.Reliability.instFiniteEdgeSetOfSimpleGraph`: finiteness of `E(Graph.ofSimpleGraph G)`
  for `[Finite V]`.
* `Graph.reliabilityPoly`, `Graph.reliabilityPoly_def`, `Graph.reliabilityPoly_eq_sum`,
  `Graph.reliability`, `Graph.reliability_def`, `Graph.reliability_intCast`,
  `Graph.reliability_eq_aeval`, `Graph.reliability_eq_sum`, `Graph.reliability_ofReal`,
  `Graph.continuous_reliability`, `Graph.analyticOnNhd_reliability`: all-terminal reliability
  polynomial and ring/real/complex evaluation API.
* `Graph.IsSplitEdgeSet`, `Graph.isSplitEdgeSet_def`, `Graph.isSplitEdgeSet_comm`,
  `Graph.not_isSplitEdgeSet_self`, `Graph.isSplitEdgeSet_iff_forall_reachable_or`: split edge sets
  and their reachability characterization.
* `Graph.splitReliabilityPoly`, `Graph.splitReliability`, and their full sum, symmetry, cast,
  continuity, and analyticity API.
* `Graph.Iso.reliabilityPoly_eq`, `Graph.Iso.reliability_eq`, `Graph.Iso.splitReliabilityPoly_eq`,
  `Graph.Iso.splitReliability_eq`: multigraph isomorphism invariance.

## References

* Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk*, arXiv:2604.07541
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Set
open scoped Graph

universe u v u' v'

namespace Graph

section ReliabilityDefinitions

variable {α : Type u} {β : Type v}

namespace Reliability

/-- A simple graph on a finite vertex type induces a multigraph with finitely many actual edges.
-/
scoped instance instFiniteEdgeSetOfSimpleGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite E(Graph.ofSimpleGraph G) := by
  change Finite G.edgeSet
  infer_instance

end Reliability

/-- The **all-terminal reliability polynomial** `R(G; q) ∈ ℤ[X]` of a finite-edge multigraph `G`,
where `X` represents the edge-failure probability `q`:
`R(G; q) = ∑ S ⊆ E(G), [G.restrict S is connected] (1 - X)^|S| X^(|E(G)| - |S|)`. -/
noncomputable def reliabilityPoly (G : Graph α β) [Finite E(G)] : Polynomial ℤ :=
  let _ : DecidablePred (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) :=
    Classical.decPred _
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
    (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
      (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card)

/-- Definitional expansion of `Graph.reliabilityPoly`. -/
theorem reliabilityPoly_def (G : Graph α β) [Finite E(G)] :
    G.reliabilityPoly =
      let _ : DecidablePred (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) :=
        Classical.decPred _
      let E₀ : Finset β := (Set.toFinite E(G)).toFinset
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card) := by
  rw [reliabilityPoly]

/-- Expansion of `Graph.reliabilityPoly` over any `E₀ : Finset β` whose coercion is `E(G)`. -/
theorem reliabilityPoly_eq_sum (G : Graph α β) [Finite E(G)] {E₀ : Finset β}
    (hE₀ : (E₀ : Set β) = E(G))
    [DecidablePred fun S : Finset β ↦ (G.restrict (S : Set β)).Connected] :
    G.reliabilityPoly =
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card) := by
  rw [reliabilityPoly_def]
  have hEq : (Set.toFinite E(G)).toFinset = E₀ := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, hE₀]
  rw [hEq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  convert rfl

/-- Evaluation of the all-terminal reliability polynomial `G.reliabilityPoly` at `q : R` in any
commutative ring `R`. -/
noncomputable def reliability (G : Graph α β) [Finite E(G)] {R : Type*} [CommRing R] (q : R) : R :=
  G.reliabilityPoly.eval₂ (Int.castRingHom R) q

/-- Definitional expansion of `Graph.reliability`. -/
theorem reliability_def (G : Graph α β) [Finite E(G)] {R : Type*} [CommRing R] (q : R) :
    G.reliability q = G.reliabilityPoly.eval₂ (Int.castRingHom R) q := by
  rw [reliability]

/-- Evaluating `G.reliability` at a cast integer agrees with casting the integer polynomial
evaluation. -/
@[simp]
theorem reliability_intCast (G : Graph α β) [Finite E(G)] {R : Type*} [CommRing R] (n : ℤ) :
    G.reliability (n : R) = ((G.reliabilityPoly.eval n : ℤ) : R) := by
  rw [reliability_def, Polynomial.eval₂_at_intCast]
  rfl

/-- `Graph.reliability` agrees with `Polynomial.aeval`. -/
theorem reliability_eq_aeval (G : Graph α β) [Finite E(G)] {R : Type*} [CommRing R] (q : R) :
    G.reliability q = Polynomial.aeval q G.reliabilityPoly := by
  rw [reliability_def, Polynomial.aeval_def]
  congr 1

/-- Expansion of `Graph.reliability` as a finite sum over connected spanning edge subsets. -/
theorem reliability_eq_sum (G : Graph α β) [Finite E(G)] {R : Type*} [CommRing R] (q : R)
    {E₀ : Finset β} (hE₀ : (E₀ : Set β) = E(G))
    [DecidablePred fun S : Finset β ↦ (G.restrict (S : Set β)).Connected] :
    G.reliability q =
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        (1 - q) ^ S.card * q ^ (E₀.card - S.card) := by
  rw [reliability_def, G.reliabilityPoly_eq_sum hE₀, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]

/-- Evaluating `G.reliability` at a real number embedded in `ℂ` equals the complex embedding of the
real evaluation. -/
@[simp]
theorem reliability_ofReal (G : Graph α β) [Finite E(G)] (q : ℝ) :
    G.reliability (q : ℂ) = ((G.reliability q : ℝ) : ℂ) := by
  rw [reliability_def, reliability_def]
  exact (Polynomial.ringHom_eval₂_intCastRingHom G.reliabilityPoly Complex.ofRealHom q).symm

/-- `G.reliability` is continuous on any topological commutative ring `R`. -/
theorem continuous_reliability (G : Graph α β) [Finite E(G)] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (fun q : R ↦ G.reliability q) := by
  simpa only [reliability_def] using G.reliabilityPoly.continuous_eval₂ (Int.castRingHom R)

/-- `G.reliability` is entire (analytic on `Set.univ`) as a function on `ℂ`. -/
theorem analyticOnNhd_reliability (G : Graph α β) [Finite E(G)] :
    AnalyticOnNhd ℂ (fun q : ℂ ↦ G.reliability q) Set.univ := by
  simpa only [reliability_eq_aeval] using analyticOnNhd_id.aeval_polynomial G.reliabilityPoly

end ReliabilityDefinitions

section SplitEdgeSets

variable {α : Type u} {β : Type v} {H : Graph α β} {u v : α} {S : Set β}

/-- An edge subset `S ⊆ E(H)` is a **split edge set** for terminals `u, v ∈ V(H)` if `H.restrict S`
has exactly two connected components and `u` and `v` lie in distinct components. -/
def IsSplitEdgeSet (H : Graph α β) (u v : α) (S : Set β) : Prop :=
  u ∈ V(H) ∧ v ∈ V(H) ∧ S ⊆ E(H) ∧ (H.restrict S).componentCount = 2 ∧
    ¬ (H.restrict S).Reachable u v

/-- Unfolding characterization of `Graph.IsSplitEdgeSet`. -/
theorem isSplitEdgeSet_def (H : Graph α β) (u v : α) (S : Set β) :
    H.IsSplitEdgeSet u v S ↔
      u ∈ V(H) ∧ v ∈ V(H) ∧ S ⊆ E(H) ∧ (H.restrict S).componentCount = 2 ∧
        ¬ (H.restrict S).Reachable u v :=
  Iff.rfl

/-- `Graph.IsSplitEdgeSet` is symmetric in its two terminal vertices. -/
theorem isSplitEdgeSet_comm (H : Graph α β) (u v : α) (S : Set β) :
    H.IsSplitEdgeSet u v S ↔ H.IsSplitEdgeSet v u S := by
  simp only [isSplitEdgeSet_def]
  have hrc : (H.restrict S).Reachable u v ↔ (H.restrict S).Reachable v u :=
    ⟨Reachable.symm, Reachable.symm⟩
  rw [hrc]
  tauto

/-- No edge subset splits a vertex from itself. -/
@[simp]
theorem not_isSplitEdgeSet_self (H : Graph α β) (u : α) (S : Set β) :
    ¬ H.IsSplitEdgeSet u u S := by
  rintro ⟨hu, -, -, -, hnr⟩
  exact hnr (Reachable.refl (by simpa using hu))

/-- For vertices `u, v ∈ V(H)`, `S` is a split edge set for `(u, v)` if and only if
`S ⊆ E(H)`, `u` and `v` are unreachable in `H.restrict S`, and every vertex of `H` is reachable in
`H.restrict S` from either `u` or `v`. -/
theorem isSplitEdgeSet_iff_forall_reachable_or (hu : u ∈ V(H)) (hv : v ∈ V(H)) :
    H.IsSplitEdgeSet u v S ↔
      S ⊆ E(H) ∧ ¬ (H.restrict S).Reachable u v ∧
        ∀ w ∈ V(H), (H.restrict S).Reachable u w ∨ (H.restrict S).Reachable v w := by
  classical
  let R := H.restrict S
  have huR : u ∈ V(R) := by simpa [R] using hu
  have hvR : v ∈ V(R) := by simpa [R] using hv
  let Cu := R.connectedComponentOf u huR
  let Cv := R.connectedComponentOf v hvR
  constructor
  · rintro ⟨-, -, hS, hcnt, hnr⟩
    refine ⟨hS, hnr, fun w hw ↦ ?_⟩
    have hwR : w ∈ V(R) := by simpa [R] using hw
    have hfin : Finite R.ConnectedComponent := by
      rw [componentCount_def] at hcnt
      exact Nat.finite_of_card_ne_zero (by rw [hcnt]; omega)
    let _ : Fintype R.ConnectedComponent := Fintype.ofFinite R.ConnectedComponent
    have hne_uv : Cu ≠ Cv := fun h ↦
      hnr ((R.connectedComponentOf_eq_connectedComponentOf_iff huR hvR).mp h)
    let Cw := R.connectedComponentOf w hwR
    by_contra hnot
    push Not at hnot
    have hne_uw : Cw ≠ Cu := fun h ↦
      hnot.1 ((R.connectedComponentOf_eq_connectedComponentOf_iff huR hwR).mp h.symm)
    have hne_vw : Cw ≠ Cv := fun h ↦
      hnot.2 ((R.connectedComponentOf_eq_connectedComponentOf_iff hvR hwR).mp h.symm)
    have hcard3 : ({Cu, Cv, Cw} : Finset R.ConnectedComponent).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hne_vw.symm
      · simp [hne_uv, hne_uw.symm]
    have hle : ({Cu, Cv, Cw} : Finset R.ConnectedComponent).card ≤
        Fintype.card R.ConnectedComponent := Finset.card_le_univ _
    rw [hcard3, ← Nat.card_eq_fintype_card, ← componentCount_def, hcnt] at hle
    omega
  · rintro ⟨hS, hnr, hall⟩
    refine ⟨hu, hv, hS, ?_, hnr⟩
    have hne_uv : Cu ≠ Cv := fun h ↦
      hnr ((R.connectedComponentOf_eq_connectedComponentOf_iff huR hvR).mp h)
    have hmem : ∀ C : R.ConnectedComponent, C = Cu ∨ C = Cv := fun C ↦ by
      obtain ⟨w, hwC⟩ := C.property.nonempty
      have hwR : w ∈ V(R) := C.property.le.vertexSet_mono hwC
      have hwH : w ∈ V(H) := by simpa [R] using hwR
      rw [C.eq_connectedComponentOf hwC]
      rcases hall w hwH with hwu | hwv
      · exact Or.inl ((R.connectedComponentOf_eq_connectedComponentOf_iff hwR huR).mpr hwu.symm)
      · exact Or.inr ((R.connectedComponentOf_eq_connectedComponentOf_iff hwR hvR).mpr hwv.symm)
    let φ : R.ConnectedComponent → Bool := fun C ↦ decide (C = Cu)
    have hbij : Function.Bijective φ := by
      refine ⟨fun C D hCD ↦ ?_, fun b ↦ ?_⟩
      · rcases hmem C with rfl | rfl <;> rcases hmem D with rfl | rfl <;>
          simp_all [φ, hne_uv.symm]
      · cases b
        · exact ⟨Cv, by simp [φ, hne_uv.symm]⟩
        · exact ⟨Cu, by simp [φ]⟩
    rw [componentCount_def, Nat.card_congr (Equiv.ofBijective φ hbij)]
    simp

end SplitEdgeSets

section SplitReliabilityDefinitions

variable {α : Type u} {β : Type v}

/-- The **split reliability polynomial** `S(H; u, v; q) ∈ ℤ[X]` of a finite-edge multigraph `H`
for terminals `u, v`, summing `(1 - X)^|S| X^(|E(H)| - |S|)` over all split edge sets `S` for
`(u, v)`. -/
noncomputable def splitReliabilityPoly (H : Graph α β) [Finite E(H)] (u v : α) : Polynomial ℤ :=
  let _ : DecidablePred (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)) :=
    Classical.decPred _
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)),
    (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
      (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card)

/-- Definitional expansion of `Graph.splitReliabilityPoly`. -/
theorem splitReliabilityPoly_def (H : Graph α β) [Finite E(H)] (u v : α) :
    H.splitReliabilityPoly u v =
      let _ : DecidablePred (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)) :=
        Classical.decPred _
      let E₀ : Finset β := (Set.toFinite E(H)).toFinset
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card) := by
  rw [splitReliabilityPoly]

/-- Expansion of `Graph.splitReliabilityPoly` over any `E₀ : Finset β` with `(E₀ : Set β) = E(H)`.
-/
theorem splitReliabilityPoly_eq_sum (H : Graph α β) [Finite E(H)] (u v : α) {E₀ : Finset β}
    (hE₀ : (E₀ : Set β) = E(H))
    [DecidablePred fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)] :
    H.splitReliabilityPoly u v =
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card) := by
  rw [splitReliabilityPoly_def]
  have hEq : (Set.toFinite E(H)).toFinset = E₀ := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, hE₀]
  rw [hEq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  convert rfl

/-- `Graph.splitReliabilityPoly` is symmetric in its two terminal vertices. -/
theorem splitReliabilityPoly_comm (H : Graph α β) [Finite E(H)] (u v : α) :
    H.splitReliabilityPoly u v = H.splitReliabilityPoly v u := by
  classical
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
  rw [H.splitReliabilityPoly_eq_sum u v hE₀, H.splitReliabilityPoly_eq_sum v u hE₀]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, and_congr_right_iff]
  intro _
  exact H.isSplitEdgeSet_comm u v (S : Set β)

/-- The split reliability polynomial vanishes when both terminals coincide. -/
@[simp]
theorem splitReliabilityPoly_self (H : Graph α β) [Finite E(H)] (u : α) :
    H.splitReliabilityPoly u u = 0 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(H) := Set.Finite.coe_toFinset _
  rw [H.splitReliabilityPoly_eq_sum u u hE₀]
  have hEmpty :
      (E₀.powerset.filter fun S : Finset β ↦ H.IsSplitEdgeSet u u (S : Set β)) = ∅ := by
    ext S
    simp
  rw [hEmpty, Finset.sum_empty]

/-- Evaluation of the split reliability polynomial `H.splitReliabilityPoly u v` at `q : R` in any
commutative ring `R`. -/
noncomputable def splitReliability (H : Graph α β) [Finite E(H)] (u v : α) {R : Type*}
    [CommRing R] (q : R) : R :=
  (H.splitReliabilityPoly u v).eval₂ (Int.castRingHom R) q

/-- Definitional expansion of `Graph.splitReliability`. -/
theorem splitReliability_def (H : Graph α β) [Finite E(H)] (u v : α) {R : Type*}
    [CommRing R] (q : R) :
    H.splitReliability u v q = (H.splitReliabilityPoly u v).eval₂ (Int.castRingHom R) q := by
  rw [splitReliability]

/-- Evaluating `H.splitReliability u v` at a cast integer agrees with casting the integer
polynomial evaluation. -/
@[simp]
theorem splitReliability_intCast (H : Graph α β) [Finite E(H)] (u v : α) {R : Type*}
    [CommRing R] (n : ℤ) :
    H.splitReliability u v (n : R) = (((H.splitReliabilityPoly u v).eval n : ℤ) : R) := by
  rw [splitReliability_def, Polynomial.eval₂_at_intCast]
  rfl

/-- `Graph.splitReliability` agrees with `Polynomial.aeval`. -/
theorem splitReliability_eq_aeval (H : Graph α β) [Finite E(H)] (u v : α) {R : Type*}
    [CommRing R] (q : R) :
    H.splitReliability u v q = Polynomial.aeval q (H.splitReliabilityPoly u v) := by
  rw [splitReliability_def, Polynomial.aeval_def]
  congr 1

/-- Expansion of `Graph.splitReliability` as a finite sum over split edge sets. -/
theorem splitReliability_eq_sum (H : Graph α β) [Finite E(H)] (u v : α) {R : Type*}
    [CommRing R] (q : R) {E₀ : Finset β} (hE₀ : (E₀ : Set β) = E(H))
    [DecidablePred fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)] :
    H.splitReliability u v q =
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ H.IsSplitEdgeSet u v (S : Set β)),
        (1 - q) ^ S.card * q ^ (E₀.card - S.card) := by
  rw [splitReliability_def, H.splitReliabilityPoly_eq_sum u v hE₀, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]

/-- `Graph.splitReliability` is symmetric in its two terminal vertices. -/
theorem splitReliability_comm (H : Graph α β) [Finite E(H)] (u v : α) {R : Type*}
    [CommRing R] (q : R) :
    H.splitReliability u v q = H.splitReliability v u q := by
  rw [splitReliability_def, splitReliability_def, H.splitReliabilityPoly_comm u v]

/-- Split reliability vanishes when both terminals coincide. -/
@[simp]
theorem splitReliability_self (H : Graph α β) [Finite E(H)] (u : α) {R : Type*}
    [CommRing R] (q : R) :
    H.splitReliability u u q = 0 := by
  rw [splitReliability_def, H.splitReliabilityPoly_self u, Polynomial.eval₂_zero]

/-- Evaluating `H.splitReliability u v` at a real number embedded in `ℂ` equals the complex
embedding of the real evaluation. -/
@[simp]
theorem splitReliability_ofReal (H : Graph α β) [Finite E(H)] (u v : α) (q : ℝ) :
    H.splitReliability u v (q : ℂ) = ((H.splitReliability u v q : ℝ) : ℂ) := by
  rw [splitReliability_def, splitReliability_def]
  exact (Polynomial.ringHom_eval₂_intCastRingHom
    (H.splitReliabilityPoly u v) Complex.ofRealHom q).symm

/-- `H.splitReliability u v` is continuous on any topological commutative ring `R`. -/
theorem continuous_splitReliability (H : Graph α β) [Finite E(H)] (u v : α) {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (fun q : R ↦ H.splitReliability u v q) := by
  simpa only [splitReliability_def] using
    (H.splitReliabilityPoly u v).continuous_eval₂ (Int.castRingHom R)

/-- `H.splitReliability u v` is entire (analytic on `Set.univ`) as a function on `ℂ`. -/
theorem analyticOnNhd_splitReliability (H : Graph α β) [Finite E(H)] (u v : α) :
    AnalyticOnNhd ℂ (fun q : ℂ ↦ H.splitReliability u v q) Set.univ := by
  simpa only [splitReliability_eq_aeval] using
    analyticOnNhd_id.aeval_polynomial (H.splitReliabilityPoly u v)

end SplitReliabilityDefinitions

section IsomorphismInvariance

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- Restricting an isomorphism `f : Iso G H` to `F ⊆ E(G)` yields an isomorphism
`Iso (G.restrict F) (H.restrict (f.mapEdgeSet F))`. -/
private def Iso.restrictIso (f : Iso G H) {F : Set β} (_ : F ⊆ E(G)) :
    Iso (G.restrict F) (H.restrict (f.mapEdgeSet F)) where
  vertexEquiv := f.vertexEquiv
  edgeEquiv :=
    { toFun := fun e ↦ ⟨f.edgeEquiv ⟨e.val, e.property.1⟩,
        ⟨(f.edgeEquiv ⟨e.val, e.property.1⟩).property,
          (f.mem_mapEdgeSet_iff F (f.edgeEquiv ⟨e.val, e.property.1⟩)).mpr
            (by simpa using e.property.2)⟩⟩
      invFun := fun e' ↦ ⟨f.edgeEquiv.symm ⟨e'.val, e'.property.1⟩,
        ⟨(f.edgeEquiv.symm ⟨e'.val, e'.property.1⟩).property,
          (f.mem_mapEdgeSet_iff F ⟨e'.val, e'.property.1⟩).mp e'.property.2⟩⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e' ↦ Subtype.ext (by simp) }
  map_isLink_iff e x y := by
    have heF : (e : β) ∈ F := e.property.2
    have hmap : H.IsLink (f.edgeEquiv ⟨e.val, e.property.1⟩) (f.vertexEquiv x) (f.vertexEquiv y) ↔
        G.IsLink e.val x.val y.val := f.map_isLink_iff ⟨e.val, e.property.1⟩ x y
    simp only [Equiv.coe_fn_mk, restrict_isLink, f.mem_mapEdgeSet_iff, Equiv.symm_apply_apply,
      heF, true_and]
    exact hmap

/-- Multigraph isomorphisms preserve `componentCount`. -/
private theorem Iso.componentCount_eq (f : Iso G H) : G.componentCount = H.componentCount := by
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
  exact Nat.card_congr f.toSimpleGraphIso.connectedComponentEquiv

private theorem Iso.isSplitEdgeSet_mapEdgeSet_iff (f : Iso G H) (u v : V(G)) {F : Set β}
    (hF : F ⊆ E(G)) :
    H.IsSplitEdgeSet (f.vertexEquiv u) (f.vertexEquiv v) (f.mapEdgeSet F) ↔
      G.IsSplitEdgeSet u v F := by
  have hcomp := (f.restrictIso hF).componentCount_eq
  have hreach := (f.restrictIso hF).reachable_iff ⟨u.val, by simp⟩ ⟨v.val, by simp⟩
  have hre : (H.restrict (f.mapEdgeSet F)).Reachable (f.vertexEquiv u) (f.vertexEquiv v) ↔
      (G.restrict F).Reachable u v := by exact hreach
  simp [IsSplitEdgeSet, f.mapEdgeSet_subset_edgeSet, hF, ← hcomp, hre]

/-- Helper for transport of reliability sums along a graph isomorphism `f : Iso G H`. -/
private theorem Iso.sum_pow_mul_eq (f : Iso G H) [Finite E(G)] [Finite E(H)]
    (P : Set β → Prop) (Q : Set β' → Prop)
    (hPQ : ∀ F : Set β, F ⊆ E(G) → (Q (f.mapEdgeSet F) ↔ P F)) :
    (let _ : DecidablePred (fun S : Finset β ↦ P (S : Set β)) := Classical.decPred _
     ∑ S ∈ (Set.toFinite E(G)).toFinset.powerset.filter (fun S : Finset β ↦ P (S : Set β)),
       (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
         (Polynomial.X : Polynomial ℤ) ^ ((Set.toFinite E(G)).toFinset.card - S.card)) =
    (let _ : DecidablePred (fun T : Finset β' ↦ Q (T : Set β')) := Classical.decPred _
     ∑ T ∈ (Set.toFinite E(H)).toFinset.powerset.filter (fun T : Finset β' ↦ Q (T : Set β')),
       (1 - (Polynomial.X : Polynomial ℤ)) ^ T.card *
         (Polynomial.X : Polynomial ℤ) ^ ((Set.toFinite E(H)).toFinset.card - T.card)) := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  let E₁ : Finset β' := (Set.toFinite E(H)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  have hE₁ : (E₁ : Set β') = E(H) := Set.Finite.coe_toFinset _
  let ψ : Finset β → Finset β' := fun S ↦
    E₁.filter fun e' ↦ ∃ he' : e' ∈ E(H), (f.edgeEquiv.symm ⟨e', he'⟩ : β) ∈ S
  let ψ_inv : Finset β' → Finset β := fun T ↦
    E₀.filter fun e ↦ ∃ he : e ∈ E(G), (f.edgeEquiv ⟨e, he⟩ : β') ∈ T
  have hψ_coe : ∀ S ⊆ E₀, (ψ S : Set β') = f.mapEdgeSet (S : Set β) := fun S _ ↦ by
    ext e'
    by_cases he' : e' ∈ E(H)
    · have h1 := f.mem_mapEdgeSet_iff (S : Set β) ⟨e', he'⟩
      have he'E₁ : e' ∈ E₁ := by rw [← Finset.mem_coe, hE₁]; exact he'
      simp only [ψ, Finset.coe_filter, Set.mem_ofPred_eq, he'E₁, he',
        exists_true_left, true_and]
      exact h1.symm
    · have hnot : e' ∉ f.mapEdgeSet (S : Set β) :=
        fun h ↦ he' (f.mapEdgeSet_subset_edgeSet _ h)
      simp [ψ, he', hnot]
  have hψ_inv_coe : ∀ T ⊆ E₁, (ψ_inv T : Set β) = f.symm.mapEdgeSet (T : Set β') := fun T _ ↦ by
    ext e
    by_cases he : e ∈ E(G)
    · have h1 := f.symm.mem_mapEdgeSet_iff (T : Set β') ⟨e, he⟩
      have heE₀ : e ∈ E₀ := by rw [← Finset.mem_coe, hE₀]; exact he
      simp only [ψ_inv, Finset.coe_filter, Set.mem_ofPred_eq, heE₀, he,
        exists_true_left, true_and]
      have hsym : f.symm.edgeEquiv.symm ⟨e, he⟩ = f.edgeEquiv ⟨e, he⟩ := by
        apply f.symm.edgeEquiv.injective
        rw [Equiv.apply_symm_apply, f.symm_edgeEquiv, Equiv.symm_apply_apply]
      rw [← hsym]
      exact h1.symm
    · have hnot : e ∉ f.symm.mapEdgeSet (T : Set β') :=
        fun h ↦ he (f.symm.mapEdgeSet_subset_edgeSet _ h)
      simp [ψ_inv, he, hnot]
  have hEcard : E₀.card = E₁.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hE₀, hE₁, Set.ncard_def, Set.ncard_def]
    exact Nat.card_congr f.edgeEquiv
  dsimp only
  convert_to
      (∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ P (S : Set β)),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ S.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₀.card - S.card)) =
      ∑ T ∈ E₁.powerset.filter (fun T : Finset β' ↦ Q (T : Set β')),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ T.card *
          (Polynomial.X : Polynomial ℤ) ^ (E₁.card - T.card)
  refine Finset.sum_nbij' ψ ψ_inv (fun S hS ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
    (fun T hT ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    have hSG : (S : Set β) ⊆ E(G) := hE₀ ▸ Finset.coe_subset.mpr hS.1
    refine ⟨Finset.coe_subset.mp ?_, ?_⟩
    · rw [hψ_coe S hS.1, hE₁]
      exact f.mapEdgeSet_subset_edgeSet _
    · rw [hψ_coe S hS.1]
      exact (hPQ (S : Set β) hSG).mpr hS.2
  · rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    have hTH : (T : Set β') ⊆ E(H) := hE₁ ▸ Finset.coe_subset.mpr hT.1
    refine ⟨Finset.coe_subset.mp ?_, ?_⟩
    · rw [hψ_inv_coe T hT.1, hE₀]
      exact f.symm.mapEdgeSet_subset_edgeSet _
    · rw [hψ_inv_coe T hT.1]
      have h' := (hPQ (f.symm.mapEdgeSet (T : Set β'))
        (f.symm.mapEdgeSet_subset_edgeSet _)).mp
      have hround : f.mapEdgeSet (f.symm.mapEdgeSet (T : Set β')) = (T : Set β') := by
        have hr := f.symm.symm_mapEdgeSet_mapEdgeSet hTH
        simpa using hr
      rw [hround] at h'
      exact h' hT.2
  · rw [Finset.mem_filter, Finset.mem_powerset] at hS
    apply Finset.coe_injective
    rw [hψ_inv_coe _ (Finset.filter_subset _ _), hψ_coe _ hS.1]
    exact f.symm_mapEdgeSet_mapEdgeSet (hE₀ ▸ Finset.coe_subset.mpr hS.1)
  · rw [Finset.mem_filter, Finset.mem_powerset] at hT
    apply Finset.coe_injective
    rw [hψ_coe _ (Finset.filter_subset _ _), hψ_inv_coe _ hT.1]
    have hr := f.symm.symm_mapEdgeSet_mapEdgeSet (hE₁ ▸ Finset.coe_subset.mpr hT.1)
    simpa using hr
  · rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hcard : S.card = (ψ S).card := by
      refine Finset.card_bij (fun e he ↦ (f.edgeEquiv ⟨e, hE₀ ▸ hS.1 he⟩ : β'))
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun e' he' ↦ ?_)
      · refine Finset.mem_filter.mpr ⟨?_, ⟨Subtype.coe_prop _, by simpa⟩⟩
        rw [← Finset.mem_coe, hE₁]
        exact Subtype.coe_prop _
      · exact Subtype.ext_iff.mp (f.edgeEquiv.injective (Subtype.ext heq))
      · have he'm : e' ∈ (ψ S : Set β') := he'
        rw [hψ_coe S hS.1] at he'm
        have he'H : e' ∈ E(H) := f.mapEdgeSet_subset_edgeSet _ he'm
        have hmem : (f.edgeEquiv.symm ⟨e', he'H⟩ : β) ∈ S :=
          (f.mem_mapEdgeSet_iff (S : Set β) ⟨e', he'H⟩).mp he'm
        refine ⟨(f.edgeEquiv.symm ⟨e', he'H⟩ : β), hmem, ?_⟩
        simp
    rw [hcard, hEcard]

/-- The all-terminal reliability polynomial is invariant under multigraph isomorphism. -/
theorem Iso.reliabilityPoly_eq (f : Iso G H) [Finite E(G)] [Finite E(H)] :
    G.reliabilityPoly = H.reliabilityPoly := by
  rw [reliabilityPoly_def, reliabilityPoly_def]
  exact Iso.sum_pow_mul_eq f
    (fun F ↦ (G.restrict F).Connected) (fun F' ↦ (H.restrict F').Connected)
    fun F hF ↦ by
      rw [← componentCount_eq_one_iff, ← componentCount_eq_one_iff,
        (f.restrictIso hF).componentCount_eq]

/-- All-terminal reliability is invariant under multigraph isomorphism. -/
theorem Iso.reliability_eq (f : Iso G H) [Finite E(G)] [Finite E(H)] {R : Type*}
    [CommRing R] (q : R) :
    G.reliability q = H.reliability q := by
  rw [reliability_def, reliability_def, f.reliabilityPoly_eq]

/-- The split reliability polynomial is invariant under multigraph isomorphism, mapping terminal
vertices along `f.vertexEquiv`. -/
theorem Iso.splitReliabilityPoly_eq (f : Iso G H) [Finite E(G)] [Finite E(H)]
    (u v : V(G)) :
    G.splitReliabilityPoly u v = H.splitReliabilityPoly (f.vertexEquiv u) (f.vertexEquiv v) := by
  rw [splitReliabilityPoly_def, splitReliabilityPoly_def]
  exact Iso.sum_pow_mul_eq f
    (fun F ↦ G.IsSplitEdgeSet u v F)
    (fun F' ↦ H.IsSplitEdgeSet (f.vertexEquiv u) (f.vertexEquiv v) F')
    fun F hF ↦ Iso.isSplitEdgeSet_mapEdgeSet_iff f u v hF

/-- Split reliability is invariant under multigraph isomorphism, mapping terminal vertices along
`f.vertexEquiv`. -/
theorem Iso.splitReliability_eq (f : Iso G H) [Finite E(G)] [Finite E(H)]
    (u v : V(G)) {R : Type*} [CommRing R] (q : R) :
    G.splitReliability u v q = H.splitReliability (f.vertexEquiv u) (f.vertexEquiv v) q := by
  rw [splitReliability_def, splitReliability_def, f.splitReliabilityPoly_eq u v]

end IsomorphismInvariance

end Graph

end
