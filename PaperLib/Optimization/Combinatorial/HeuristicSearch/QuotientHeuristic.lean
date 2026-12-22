/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Set.Finite.Basic
import PaperLib.Optimization.Combinatorial.MinPlusClosure

/-!
# Admissible and Consistent Heuristics, Quotient Projections, and Target-Sink Preprocessing

Heuristic distance lower bounds on weighted directed multigraphs (`Quiver V`) over a linearly
ordered commutative additive monoid `K` extended to `WithTop K`, covering:

1. **Admissible and consistent heuristics**: `PaperLib.Quiver.IsAdmissibleHeuristic` and
   `PaperLib.Quiver.IsConsistentHeuristic`, proving that consistency propagates along arbitrary
   walks, implies admissibility under conservative arc weights, is monotone in edge weights, and
   holds for the zero heuristic under nonnegative weights.
2. **Quotient graph projection heuristics**: outgoing-closed vertex subsets
   `PaperLib.Quiver.IsOutgoingClosed`, exact shortest-path preservation on the induced subquiver
   `PaperLib.Quiver.shortestPathDist_inducedSubquiver_eq`, and consistency and admissibility of
   pulled-back quotient distances `fun u ↦ shortestPathDist c_H (η u) (η t)`.
3. **Target-sink removal and preprocessed distance decomposition**: sink vertex sets
   `PaperLib.Quiver.IsSinkSet`, shortest-path preservation on the non-sink complement
   `PaperLib.Quiver.shortestPathDist_sinkCompl_eq`, and exact greatest-lower-bound and
   finite-infimum decompositions of distances into a target sink `t ∈ D`.
4. **Concrete `Fin 3` witnesses and admissibility sharpness**: a consistent heuristic on the
   3-vertex graph (`0 ⟶ 1`, `1 ⟶ 2`, `0 ⟶ 2` with weights `1, 2, 5`) and a sharp counterexample
   showing that omitting the intermediate arc `0 ⟶ 1` from the quotient violates admissibility.

## Main declarations
- `PaperLib.Quiver.IsAdmissibleHeuristic`, `PaperLib.Quiver.IsConsistentHeuristic`,
  `PaperLib.Quiver.IsConsistentHeuristic.addWeight_le`,
  `PaperLib.Quiver.IsConsistentHeuristic.isAdmissible`,
  `PaperLib.Quiver.shortestPathDist_mono_weight`,
  `PaperLib.Quiver.IsAdmissibleHeuristic.of_weight_le`,
  `PaperLib.Quiver.IsConsistentHeuristic.of_weight_le`,
  `PaperLib.Quiver.isConsistentHeuristic_zero`, `PaperLib.Quiver.isAdmissibleHeuristic_zero`.
- `PaperLib.Quiver.IsOutgoingClosed`,
  `PaperLib.Quiver.isConsistentHeuristic_inducedSubquiver_of_quotient`,
  `PaperLib.Quiver.shortestPathDist_inducedSubquiver_eq`,
  `PaperLib.Quiver.isAdmissibleHeuristic_of_quotient`.
- `PaperLib.Quiver.IsSinkSet`, `PaperLib.Quiver.shortestPathDist_sinkCompl_eq`,
  `PaperLib.Quiver.isGLB_shortestPathDist_sink_preprocessing`,
  `PaperLib.Quiver.shortestPathDist_sink_eq_inf`.
- `PaperLib.Quiver.finThreeHeuristicQuiver`, `PaperLib.Quiver.finThreeOmittedArcQuiver`,
  `PaperLib.Quiver.finThreeHeuristicCost`, `PaperLib.Quiver.finThreeExactHeuristic`,
  `PaperLib.Quiver.isConsistentHeuristic_fin3`,
  `PaperLib.Quiver.not_isAdmissibleHeuristic_omitted_arc_fin3`.

## References

* Benedikt Lienkamp, Maximilian Schiffer, *Optimizing intermodal transportation networks at
  scale via column generation*, arXiv:2210.09190 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Quiver

open _root_.Quiver

universe u v' u' v''

/-! ### Admissible and consistent heuristics -/

section AdmissibleConsistent

section Defs
variable {V : Type u} [Quiver.{v'} V] {K : Type*}

/-- A heuristic `h : V → WithTop K` is *admissible* for arc weights `c` and target `t : V` if
`h t = 0` and `h u ≤ shortestPathDist c u t` for every vertex `u : V`. -/
def IsAdmissibleHeuristic [AddMonoid K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (t : V)
    (h : V → WithTop K) : Prop :=
  h t = 0 ∧ ∀ u : V, h u ≤ shortestPathDist c u t

/-- Definitional equality for `PaperLib.Quiver.IsAdmissibleHeuristic`. -/
lemma isAdmissibleHeuristic_def [AddMonoid K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (t : V)
    (h : V → WithTop K) :
    IsAdmissibleHeuristic c t h = (h t = 0 ∧ ∀ u : V, h u ≤ shortestPathDist c u t) := by rfl

/-- Characterization of admissibility for a heuristic `h : V → WithTop K`. -/
@[grind =] lemma isAdmissibleHeuristic_iff [AddMonoid K] [LE K]
    {c : ∀ {u v : V}, (u ⟶ v) → K} {t : V} {h : V → WithTop K} :
    IsAdmissibleHeuristic c t h ↔ h t = 0 ∧ ∀ u : V, h u ≤ shortestPathDist c u t := by rfl

/-- An admissible heuristic vanishes at the target vertex `t`. -/
theorem IsAdmissibleHeuristic.at_target [AddMonoid K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {t : V} {h : V → WithTop K} (hh : IsAdmissibleHeuristic c t h) : h t = 0 := by exact hh.1

/-- An admissible heuristic lower-bounds `shortestPathDist c u t` at every vertex `u`. -/
theorem IsAdmissibleHeuristic.le_dist [AddMonoid K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {t : V} {h : V → WithTop K} (hh : IsAdmissibleHeuristic c t h) (u : V) :
    h u ≤ shortestPathDist c u t := by exact hh.2 u

/-- A heuristic `h : V → WithTop K` is *consistent* (or *monotone*) for arc weights `c` and target
`t : V` if `h t = 0` and `h u ≤ (c e : WithTop K) + h v` for every arrow `e : u ⟶ v`. -/
def IsConsistentHeuristic [Add K] [Zero K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (t : V)
    (h : V → WithTop K) : Prop :=
  h t = 0 ∧ ∀ ⦃u v : V⦄ (e : u ⟶ v), h u ≤ (c e : WithTop K) + h v

/-- Definitional equality for `PaperLib.Quiver.IsConsistentHeuristic`. -/
lemma isConsistentHeuristic_def [Add K] [Zero K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (t : V)
    (h : V → WithTop K) :
    IsConsistentHeuristic c t h =
      (h t = 0 ∧ ∀ ⦃u v : V⦄ (e : u ⟶ v), h u ≤ (c e : WithTop K) + h v) := by rfl

/-- Characterization of consistency for a heuristic `h : V → WithTop K`. -/
@[grind =] lemma isConsistentHeuristic_iff [Add K] [Zero K] [LE K]
    {c : ∀ {u v : V}, (u ⟶ v) → K} {t : V} {h : V → WithTop K} :
    IsConsistentHeuristic c t h ↔
      h t = 0 ∧ ∀ ⦃u v : V⦄ (e : u ⟶ v), h u ≤ (c e : WithTop K) + h v := by rfl

/-- A consistent heuristic vanishes at the target vertex `t`. -/
theorem IsConsistentHeuristic.at_target [Add K] [Zero K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {t : V} {h : V → WithTop K} (hh : IsConsistentHeuristic c t h) : h t = 0 := by exact hh.1

/-- Triangle consistency bound `h u ≤ (c e : WithTop K) + h v` along any arrow `e : u ⟶ v`. -/
theorem IsConsistentHeuristic.step_le [Add K] [Zero K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {t : V} {h : V → WithTop K} (hh : IsConsistentHeuristic c t h) {u v : V} (e : u ⟶ v) :
    h u ≤ (c e : WithTop K) + h v := by exact hh.2 e

end Defs

section BasicProperties
variable {V : Type u} [Quiver.{v'} V] {K : Type*}

/-- **Walk propagation of consistency**: if `h` is consistent for `(c, t)`, then
`h u ≤ (p.addWeight c : WithTop K) + h v` for every directed walk `p : Path u v`. -/
theorem IsConsistentHeuristic.addWeight_le [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K} {t : V} {h : V → WithTop K}
    (hh : IsConsistentHeuristic c t h) {u v : V} (p : Path u v) :
    h u ≤ ((p.addWeight c : K) : WithTop K) + h v := by
  induction p with
  | nil => simp
  | cons p' e ih =>
    have hstep : ((p'.addWeight c : K) : WithTop K) + h _ ≤
        ((p'.addWeight c : K) : WithTop K) + ((c e : WithTop K) + h _) :=
      add_le_add_right (hh.step_le e) _
    simpa [Path.addWeight_cons, WithTop.coe_add, add_assoc] using ih.trans hstep

/-- **Consistency implies admissibility**: on a finite quiver with conservative arc weights `c` in a
linearly ordered commutative additive monoid `K`, any consistent heuristic `h` for `(c, t)` is
admissible for `(c, t)`. -/
theorem IsConsistentHeuristic.isAdmissible [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {t : V} {h : V → WithTop K} (hh : IsConsistentHeuristic c t h)
    (hc : IsConservativeWeight c) : IsAdmissibleHeuristic c t h := by
  exact ⟨hh.at_target, fun u ↦ (hc.le_shortestPathDist_iff).mpr fun p ↦ by
    simpa [hh.at_target] using hh.addWeight_le p⟩

/-- **Edgewise weight monotonicity of shortest-path distance**: on a finite quiver with conservative
weights `c` satisfying `c e ≤ c' e` on every arrow `e`, `shortestPathDist c u v ≤
shortestPathDist c' u v` for all `u, v : V`. -/
theorem shortestPathDist_mono_weight [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {c c' : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : IsConservativeWeight c) (hle : ∀ ⦃u v : V⦄ (e : u ⟶ v), c e ≤ c' e) (u v : V) :
    shortestPathDist c u v ≤ shortestPathDist c' u v := by
  have hwalk : ∀ ⦃a b : V⦄ (p : Path a b), p.addWeight c ≤ p.addWeight c' := by
    intro a b p
    induction p with
    | nil => simp
    | cons _ e ih => simpa [Path.addWeight_cons] using add_le_add ih (hle e)
  have hc' : IsConservativeWeight c' := fun a p ↦ (hc a p).trans (hwalk p)
  exact hc'.le_shortestPathDist_iff.mpr fun p ↦
    (hc.shortestPathDist_le_addWeight p).trans (WithTop.coe_le_coe.mpr (hwalk p))

/-- Any heuristic admissible for conservative arc weights `c` remains admissible for any edgewise
larger arc weights `c' ≥ c`. -/
theorem IsAdmissibleHeuristic.of_weight_le [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {c c' : ∀ {u v : V}, (u ⟶ v) → K}
    {t : V} {h : V → WithTop K} (hh : IsAdmissibleHeuristic c t h) (hc : IsConservativeWeight c)
    (hle : ∀ ⦃u v : V⦄ (e : u ⟶ v), c e ≤ c' e) : IsAdmissibleHeuristic c' t h := by
  exact ⟨hh.at_target, fun u ↦ (hh.le_dist u).trans (shortestPathDist_mono_weight hc hle u t)⟩

/-- Any heuristic consistent for `c` remains consistent for any edgewise larger arc weights
`c' ≥ c`. -/
theorem IsConsistentHeuristic.of_weight_le [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c c' : ∀ {u v : V}, (u ⟶ v) → K} {t : V} {h : V → WithTop K}
    (hh : IsConsistentHeuristic c t h) (hle : ∀ ⦃u v : V⦄ (e : u ⟶ v), c e ≤ c' e) :
    IsConsistentHeuristic c' t h := by
  exact ⟨hh.at_target, fun _ _ e ↦
    (hh.step_le e).trans (add_le_add_left (WithTop.coe_le_coe.mpr (hle e)) _)⟩

/-- The identically zero heuristic `fun _ ↦ 0` is consistent whenever all arc weights are
nonnegative. -/
theorem isConsistentHeuristic_zero [AddMonoid K] [Preorder K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e) (t : V) :
    IsConsistentHeuristic c t (fun _ ↦ (0 : WithTop K)) := by
  exact ⟨rfl, fun _ _ e ↦ by simpa [add_zero] using WithTop.coe_le_coe.mpr (hc e)⟩

/-- The identically zero heuristic `fun _ ↦ 0` is admissible whenever all arc weights are
nonnegative. -/
theorem isAdmissibleHeuristic_zero [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e) (t : V) :
    IsAdmissibleHeuristic c t (fun _ ↦ (0 : WithTop K)) :=
  (isConsistentHeuristic_zero hc t).isAdmissible (isConservativeWeight_of_nonneg hc)

end BasicProperties
end AdmissibleConsistent

/-! ### Outgoing-closed vertex subsets and quotient projection heuristics -/

section QuotientHeuristic

section OutgoingClosed
variable {V : Type u} [Quiver.{v'} V]

/-- A vertex subset `S : V → Prop` is *outgoing-closed* if every arrow starting in `S` terminates
in `S`. -/
def IsOutgoingClosed (S : V → Prop) : Prop :=
  ∀ ⦃u v : V⦄, S u → Nonempty (u ⟶ v) → S v

/-- Definitional equality for `PaperLib.Quiver.IsOutgoingClosed`. -/
lemma isOutgoingClosed_def (S : V → Prop) :
    IsOutgoingClosed S = ∀ ⦃u v : V⦄, S u → Nonempty (u ⟶ v) → S v := by rfl

/-- Characterization of outgoing-closure for a vertex predicate `S : V → Prop`. -/
@[grind =] lemma isOutgoingClosed_iff {S : V → Prop} :
    IsOutgoingClosed S ↔ ∀ ⦃u v : V⦄, S u → Nonempty (u ⟶ v) → S v := by rfl

/-- Along any walk starting in an outgoing-closed vertex subset `S`, the endpoint lies in `S`. -/
theorem IsOutgoingClosed.mem_end {S : V → Prop} (hS : IsOutgoingClosed S) {u v : V}
    (hu : S u) (p : Path u v) : S v := by
  induction p with
  | nil => exact hu
  | cons _ e ih => exact hS ih ⟨e⟩

/-- Private local quiver structure on `Subtype P` for internal path-lifting proofs. -/
@[instance_reducible]
private def inducedQuiver {U : Type u} [Quiver.{v'} U] (P : U → Prop) : Quiver (Subtype P) :=
  ⟨fun a b ↦ a.val ⟶ b.val⟩

section OutgoingClosedLift
attribute [local instance] inducedQuiver

/-- Lift a walk starting in an outgoing-closed subset `S` into the induced subquiver on
`Subtype S`. -/
private def liftPathOfOutgoingClosed {S : V → Prop} (hS : IsOutgoingClosed S) {u : V}
    (hu : S u) : ∀ {v : V} (p : Path u v), Path (⟨u, hu⟩ : Subtype S) ⟨v, hS.mem_end hu p⟩
  | _, .nil => .nil
  | _, .cons p e => (liftPathOfOutgoingClosed hS hu p).cons e

private lemma addWeight_liftPathOfOutgoingClosed {K : Type*} [AddMonoid K]
    {S : V → Prop} (hS : IsOutgoingClosed S) (c : ∀ {a b : V}, (a ⟶ b) → K)
    {u : V} (hu : S u) {v : V} (p : Path u v) :
    (liftPathOfOutgoingClosed hS hu p).addWeight (fun {a b : Subtype S} (e : a ⟶ b) ↦ c e) =
      p.addWeight c := by
  induction p with
  | nil => simp [liftPathOfOutgoingClosed]
  | cons p' e ih => simp [liftPathOfOutgoingClosed, ih]

/-- Forgetful projection of a walk in the induced subquiver on `Subtype S` back to `V`. -/
private def forgetSubquiverPath {S : V → Prop} {u : Subtype S} :
    ∀ {v : Subtype S}, Path u v → Path u.val v.val
  | _, .nil => .nil
  | _, .cons p e => (forgetSubquiverPath p).cons e

private lemma addWeight_forgetSubquiverPath {K : Type*} [AddMonoid K]
    {S : V → Prop} (c : ∀ {a b : V}, (a ⟶ b) → K) {u v : Subtype S} (p : Path u v) :
    (forgetSubquiverPath p).addWeight c =
      p.addWeight (fun {a b : Subtype S} (e : a ⟶ b) ↦ c e) := by
  induction p with
  | nil => simp [forgetSubquiverPath]
  | cons p' e ih => simp [forgetSubquiverPath, ih]

end OutgoingClosedLift

/-- **Exact shortest-path equality on an outgoing-closed induced subquiver**: when `S` is
outgoing-closed, every walk in `V` starting at `u : Subtype S` stays inside `S`, so the induced
subquiver shortest-path distance equals `shortestPathDist c u.1 v.1` identically. -/
theorem shortestPathDist_inducedSubquiver_eq {K : Type*} [AddMonoid K] [PartialOrder K]
    {S : V → Prop} (hS : IsOutgoingClosed S) (c : ∀ {a b : V}, (a ⟶ b) → K)
    (u v : Subtype S) :
    @shortestPathDist (Subtype S) ⟨fun a b ↦ a.val ⟶ b.val⟩ K _ _ (fun {_ _} e ↦ c e) u v =
      shortestPathDist c u.val v.val := by
  have hrange :
      (Set.range fun q : @Path (Subtype S) (inducedQuiver S) u v ↦
        ((@Path.addWeight (Subtype S) (inducedQuiver S) K _
          (fun {_ _} e ↦ c e) u v q : K) : WithTop K)) =
      (Set.range fun p : Path u.val v.val ↦ ((p.addWeight c : K) : WithTop K)) := by
    ext d
    simp only [Set.mem_range]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨forgetSubquiverPath q, ?_⟩, fun ⟨p, hp⟩ ↦ ?_⟩
    · exact (congrArg WithTop.some (addWeight_forgetSubquiverPath c q)).trans hq
    · exact ⟨liftPathOfOutgoingClosed hS u.property p,
        (congrArg WithTop.some (addWeight_liftPathOfOutgoingClosed hS c u.property p)).trans hp⟩
  change @shortestPathDist (Subtype S) (inducedQuiver S) K _ _ (fun {_ _} e ↦ c e) u v =
    shortestPathDist c u.val v.val
  rw [@shortestPathDist_def (Subtype S) (inducedQuiver S), shortestPathDist_def, hrange]

end OutgoingClosed

section QuotientProjection
variable {V : Type u} [Quiver.{v'} V]
variable {V_H : Type u'} [Quiver.{v''} V_H]
variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Quotient heuristic consistency on the induced subquiver `G|_S`**: if `0 ≤ c ≤ c'` on `G`,
`c_H ≥ 0` on a finite quotient quiver `V_H`, and `η : Subtype S → V_H` maps every arrow `e : u ⟶ v`
between vertices of `S` either onto a single quotient vertex (`η u = η v`) or to a quotient arrow
`e_H : η u ⟶ η v` with `c_H e_H ≤ c e`, then `fun u ↦ shortestPathDist c_H (η u) (η t)` is
consistent on the induced subquiver of `S` for `(c', t)`. -/
theorem isConsistentHeuristic_inducedSubquiver_of_quotient
    [Finite V_H] [∀ x y : V_H, Finite (x ⟶ y)]
    {S : V → Prop} {c c' : ∀ {u v : V}, (u ⟶ v) → K}
    {c_H : ∀ {x y : V_H}, (x ⟶ y) → K}
    (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e)
    (hle : ∀ ⦃u v : V⦄ (e : u ⟶ v), c e ≤ c' e)
    (hcH : ∀ ⦃x y : V_H⦄ (e : x ⟶ y), 0 ≤ c_H e)
    (η : Subtype S → V_H) (t : Subtype S)
    (hlift : ∀ (u v : Subtype S) (e : u.val ⟶ v.val),
      η u = η v ∨ ∃ e_H : η u ⟶ η v, c_H e_H ≤ c e) :
    @IsConsistentHeuristic (Subtype S) ⟨fun a b ↦ a.val ⟶ b.val⟩ K _ _ _
      (fun {_ _} e ↦ c' e) t (fun u ↦ shortestPathDist c_H (η u) (η t)) := by
  have hcH_cons : IsConservativeWeight c_H := isConservativeWeight_of_nonneg hcH
  refine ⟨hcH_cons.shortestPathDist_self (η t), fun u v e ↦ ?_⟩
  dsimp only
  rcases hlift u v e with hsame | ⟨e_H, heH⟩
  · rw [hsame]
    have hc'e : (0 : WithTop K) ≤ (c' e : WithTop K) :=
      WithTop.coe_le_coe.mpr ((hc e).trans (hle e))
    simpa [zero_add] using add_le_add_left hc'e (shortestPathDist c_H (η v) (η t))
  · have htri := PaperLib.Optimization.shortestPathDist_triangle hcH_cons (η u) (η v) (η t)
    have hedge : shortestPathDist c_H (η u) (η v) ≤ (c_H e_H : WithTop K) := by
      simpa [Hom.toPath] using hcH_cons.shortestPathDist_le_addWeight e_H.toPath
    have hcost : (c_H e_H : WithTop K) ≤ (c' e : WithTop K) :=
      WithTop.coe_le_coe.mpr (heH.trans (hle e))
    exact htri.trans (add_le_add_left (hedge.trans hcost) _)

/-- **Quotient projection heuristic admissibility**: under the hypotheses of
`isConsistentHeuristic_inducedSubquiver_of_quotient` on finite quivers `V` and `V_H` with
outgoing-closed `S`, the pulled-back quotient distance `shortestPathDist c_H (η ⟨u, hu⟩) (η t)`
lower-bounds the global shortest-path distance `shortestPathDist c' u t.1` for every `u` in `S`. -/
theorem isAdmissibleHeuristic_of_quotient
    [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    [Finite V_H] [∀ x y : V_H, Finite (x ⟶ y)]
    {S : V → Prop} (hS : IsOutgoingClosed S)
    {c c' : ∀ {u v : V}, (u ⟶ v) → K}
    {c_H : ∀ {x y : V_H}, (x ⟶ y) → K}
    (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e)
    (hle : ∀ ⦃u v : V⦄ (e : u ⟶ v), c e ≤ c' e)
    (hcH : ∀ ⦃x y : V_H⦄ (e : x ⟶ y), 0 ≤ c_H e)
    (η : Subtype S → V_H) (t : Subtype S)
    (hlift : ∀ (u v : Subtype S) (e : u.val ⟶ v.val),
      η u = η v ∨ ∃ e_H : η u ⟶ η v, c_H e_H ≤ c e) :
    shortestPathDist c_H (η t) (η t) = 0 ∧
      ∀ (u : V) (hu : S u), shortestPathDist c_H (η ⟨u, hu⟩) (η t) ≤
          shortestPathDist c' u t.val := by
  have hcons := isConsistentHeuristic_inducedSubquiver_of_quotient hc hle hcH η t hlift
  have hc'_sub : @IsConservativeWeight (Subtype S) ⟨fun a b ↦ a.val ⟶ b.val⟩ K _ _
      (fun {_ _} e ↦ c' e) :=
    @isConservativeWeight_of_nonneg (Subtype S) ⟨fun a b ↦ a.val ⟶ b.val⟩ K _ _ _
      (fun {_ _} e ↦ c' e) (fun _ _ e ↦ (hc e).trans (hle e))
  have hadm := @IsConsistentHeuristic.isAdmissible (Subtype S) ⟨fun a b ↦ a.val ⟶ b.val⟩ K
    inferInstance (fun a b ↦ ‹∀ u v : V, Finite (u ⟶ v)› a.val b.val) _ _ _
    (fun {_ _} e ↦ c' e) t (fun u ↦ shortestPathDist c_H (η u) (η t)) hcons hc'_sub
  refine ⟨hadm.1, fun u hu ↦ ?_⟩
  have hle_sub := hadm.2 ⟨u, hu⟩
  rwa [shortestPathDist_inducedSubquiver_eq hS c' ⟨u, hu⟩ t] at hle_sub

end QuotientProjection
end QuotientHeuristic

/-! ### Target-sink removal and preprocessed distance decomposition -/

section SinkPreprocessing
variable {V_H : Type u'} [Quiver.{v''} V_H]

/-- A vertex subset `D : V_H → Prop` is a *sink set* if no vertex in `D` has any outgoing arrow. -/
def IsSinkSet (D : V_H → Prop) : Prop :=
  ∀ (d x : V_H), D d → IsEmpty (d ⟶ x)

/-- Definitional equality for `PaperLib.Quiver.IsSinkSet`. -/
lemma isSinkSet_def (D : V_H → Prop) :
    IsSinkSet D = ∀ (d x : V_H), D d → IsEmpty (d ⟶ x) := by rfl

/-- Characterization of a sink vertex set `D : V_H → Prop`. -/
@[grind =] lemma isSinkSet_iff {D : V_H → Prop} :
    IsSinkSet D ↔ ∀ (d x : V_H), D d → IsEmpty (d ⟶ x) := by rfl

/-- Any walk starting in a sink set `D` has length `0` (cannot take any step out of `D`). -/
private lemma eq_of_path_from_sink {D : V_H → Prop} (hD : IsSinkSet D) {d x : V_H}
    (hd : D d) (p : Path d x) : d = x := by
  induction p with
  | nil => rfl
  | cons _ e ih => exact False.elim ((hD _ _ (ih ▸ hd)).elim e)

section SinkComplLift
attribute [local instance] inducedQuiver

/-- Any walk ending outside a sink set `D` stays wholly outside `D` and lifts into the induced
subquiver on `{v : V_H // ¬ D v}`. -/
private def liftPathOfSinkCompl {D : V_H → Prop} (hD : IsSinkSet D) {i : V_H} :
    ∀ {q : V_H} (p : Path i q) (hq : ¬ D q),
      Path (⟨i, fun hi ↦ hq (eq_of_path_from_sink hD hi p ▸ hi)⟩ : {v : V_H // ¬ D v}) ⟨q, hq⟩
  | _, .nil, _ => .nil
  | _, .cons p' e, _ =>
    have hmid : ¬ D _ := fun hd ↦ (hD _ _ hd).elim e
    (liftPathOfSinkCompl hD p' hmid).cons e

private lemma addWeight_liftPathOfSinkCompl {K : Type*} [AddMonoid K]
    {D : V_H → Prop} (hD : IsSinkSet D) (c_H : ∀ {x y : V_H}, (x ⟶ y) → K)
    {i q : V_H} (p : Path i q) (hq : ¬ D q) :
    (liftPathOfSinkCompl hD p hq).addWeight
      (fun {a b : {v : V_H // ¬ D v}} (e : a ⟶ b) ↦ c_H e) = p.addWeight c_H := by
  induction p with
  | nil => simp [liftPathOfSinkCompl]
  | cons p' e ih => simp [liftPathOfSinkCompl, ih]

end SinkComplLift

/-- **Sink-complement shortest-path preservation**: deleting a sink set `D` leaves all
shortest-path distances between vertices in `V_H \ D` unchanged. -/
theorem shortestPathDist_sinkCompl_eq {K : Type*} [AddMonoid K] [PartialOrder K]
    {D : V_H → Prop} (hD : IsSinkSet D) (c_H : ∀ {x y : V_H}, (x ⟶ y) → K)
    (i q : {v : V_H // ¬ D v}) :
    shortestPathDist c_H i.val q.val =
      @shortestPathDist {v : V_H // ¬ D v} ⟨fun a b ↦ a.val ⟶ b.val⟩ K _ _
        (fun {_ _} e ↦ c_H e) i q := by
  have hrange :
      (Set.range fun p : Path i.val q.val ↦ ((p.addWeight c_H : K) : WithTop K)) =
      (Set.range fun r : @Path {v : V_H // ¬ D v} (inducedQuiver (fun v ↦ ¬ D v)) i q ↦
        ((@Path.addWeight {v : V_H // ¬ D v} (inducedQuiver (fun v ↦ ¬ D v)) K _
          (fun {_ _} e ↦ c_H e) i q r : K) : WithTop K)) := by
    ext d
    simp only [Set.mem_range]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨forgetSubquiverPath r, ?_⟩⟩
    · exact ⟨liftPathOfSinkCompl hD p q.property,
        (congrArg WithTop.some (addWeight_liftPathOfSinkCompl hD c_H p q.property)).trans hp⟩
    · exact (congrArg WithTop.some (addWeight_forgetSubquiverPath c_H r)).trans hr
  change shortestPathDist c_H i.val q.val =
    @shortestPathDist {v : V_H // ¬ D v} (inducedQuiver (fun v ↦ ¬ D v)) K _ _
      (fun {_ _} e ↦ c_H e) i q
  rw [shortestPathDist_def,
    @shortestPathDist_def {v : V_H // ¬ D v} (inducedQuiver (fun v ↦ ¬ D v)), hrange]

section PreprocessedDecomposition
variable [Finite V_H] [∀ x y : V_H, Finite (x ⟶ y)]
variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Target-sink preprocessed GLB decomposition**: for a sink set `D`, nonnegative arc weights
`c_H`, a non-sink source `i : {v : V_H // ¬ D v}`, and a sink target `t` (`D t`),
`shortestPathDist c_H i.1 t` is the greatest lower bound in `WithTop K` of
`d^{H'}(i, q) + c_H(e)` over all `q : {v : V_H // ¬ D v}` and incoming arrows `e : q.1 ⟶ t`. -/
theorem isGLB_shortestPathDist_sink_preprocessing
    {D : V_H → Prop} (hD : IsSinkSet D)
    {c_H : ∀ {x y : V_H}, (x ⟶ y) → K}
    (hcH : ∀ ⦃x y : V_H⦄ (e : x ⟶ y), 0 ≤ c_H e)
    (i : {v : V_H // ¬ D v}) {t : V_H} (ht : D t) :
    IsGLB (Set.range fun qe : (Σ q : {v : V_H // ¬ D v}, q.val ⟶ t) ↦
        @shortestPathDist {v : V_H // ¬ D v} ⟨fun a b ↦ a.val ⟶ b.val⟩ K _ _
          (fun {_ _} e ↦ c_H e) i qe.1 + (c_H qe.2 : WithTop K))
      (shortestPathDist c_H i.val t) := by
  have hcH_cons : IsConservativeWeight c_H := isConservativeWeight_of_nonneg hcH
  rw [isGLB_iff_le_iff]
  intro y
  rw [hcH_cons.le_shortestPathDist_iff, mem_lowerBounds]
  refine ⟨fun hy _ ⟨⟨q, e⟩, hqe⟩ ↦ ?_, fun hy p ↦ ?_⟩
  · subst hqe
    have hcomp := shortestPathDist_sinkCompl_eq hD c_H i q
    suffices hgoal : y ≤ shortestPathDist c_H i.val q.val + (c_H e : WithTop K) from
      hgoal.trans_eq (congrArg (· + (c_H e : WithTop K)) hcomp)
    by_cases hreach : Nonempty (Path i.val q.val)
    · classical
      let _ := Fintype.ofFinite V_H
      obtain ⟨p₀, -, -, hp₀⟩ := hcH_cons.exists_lt_card_addWeight_eq_shortestPathDist hreach
      rw [← hp₀, ← WithTop.coe_add, ← Path.addWeight_cons]
      exact hy (p₀.cons e)
    · rw [hcH_cons.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp hreach), WithTop.top_add]
      exact le_top
  · cases p with
    | nil => exact False.elim (i.property ht)
    | @cons q _ p₀ e =>
      have hq : ¬ D q := fun hqd ↦ (hD q t hqd).elim e
      have hbound : y ≤ shortestPathDist c_H i.val q + (c_H e : WithTop K) := by
        have hb := hy _ ⟨⟨⟨q, hq⟩, e⟩, rfl⟩
        have hcomp := shortestPathDist_sinkCompl_eq hD c_H i ⟨q, hq⟩
        exact hb.trans_eq (congrArg (· + (c_H e : WithTop K)) hcomp.symm)
      have hp₀_le := add_le_add_left (hcH_cons.shortestPathDist_le_addWeight p₀) (c_H e : WithTop K)
      simpa [Path.addWeight_cons, WithTop.coe_add] using hbound.trans hp₀_le

/-- **Target-sink preprocessed finite-infimum identity**: on a finite quiver with `Fintype`
instances on `{v : V_H // ¬ D v}` and incoming arrows `q.1 ⟶ t`, `shortestPathDist c_H i.1 t`
equals `Finset.univ.inf` over `Σ q : {v : V_H // ¬ D v}, q.1 ⟶ t` of
`d^{H'}(i, q) + c_H(e)` in `WithTop K` (returning `⊤` when no incoming path exists). -/
theorem shortestPathDist_sink_eq_inf
    {D : V_H → Prop} (hD : IsSinkSet D) {t : V_H} (ht : D t)
    [Fintype {v : V_H // ¬ D v}] [∀ q : {v : V_H // ¬ D v}, Fintype (q.val ⟶ t)]
    {c_H : ∀ {x y : V_H}, (x ⟶ y) → K}
    (hcH : ∀ ⦃x y : V_H⦄ (e : x ⟶ y), 0 ≤ c_H e)
    (i : {v : V_H // ¬ D v}) :
    shortestPathDist c_H i.val t =
      Finset.univ.inf fun qe : (Σ q : {v : V_H // ¬ D v}, q.val ⟶ t) ↦
        @shortestPathDist {v : V_H // ¬ D v} ⟨fun a b ↦ a.val ⟶ b.val⟩ K _ _
          (fun {_ _} e ↦ c_H e) i qe.1 + (c_H qe.2 : WithTop K) := by
  have hglb := isGLB_shortestPathDist_sink_preprocessing hD hcH i ht
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf fun qe _ ↦ hglb.1 ⟨qe, rfl⟩
  · exact hglb.2 (by rintro _ ⟨qe, rfl⟩; exact Finset.inf_le (Finset.mem_univ qe))

end PreprocessedDecomposition
end SinkPreprocessing

/-! ### Concrete `Fin 3` witnesses and quotient admissibility sharpness -/

section Witnesses

/-- Concrete 3-vertex directed graph on `Fin 3` with arcs `0 ⟶ 1`, `1 ⟶ 2`, and `0 ⟶ 2`. -/
@[expose, instance_reducible] def finThreeHeuristicQuiver : Quiver (Fin 3) where
  Hom u v := PLift (u < v)

/-- Definitional formula for `PaperLib.Quiver.finThreeHeuristicQuiver`. -/
lemma finThreeHeuristicQuiver_def :
    finThreeHeuristicQuiver = ⟨fun u v : Fin 3 ↦ PLift (u < v)⟩ := rfl

/-- Omitted-arc 3-vertex quotient graph on `Fin 3` retaining only `1 ⟶ 2` and `0 ⟶ 2` (omitting
the cross-quotient arc `0 ⟶ 1`). -/
@[expose, instance_reducible] def finThreeOmittedArcQuiver : Quiver (Fin 3) where
  Hom u v := PLift ((u.val = 1 ∧ v.val = 2) ∨ (u.val = 0 ∧ v.val = 2))

/-- Definitional formula for `PaperLib.Quiver.finThreeOmittedArcQuiver`. -/
lemma finThreeOmittedArcQuiver_def :
    finThreeOmittedArcQuiver =
      ⟨fun u v : Fin 3 ↦ PLift ((u.val = 1 ∧ v.val = 2) ∨ (u.val = 0 ∧ v.val = 2))⟩ := rfl

section Fin3HeuristicWitness
attribute [local instance] finThreeHeuristicQuiver

/-- Arc weights on `finThreeHeuristicQuiver`: `1` on `0 ⟶ 1`, `2` on `1 ⟶ 2`, and `5` on
`0 ⟶ 2`. -/
def finThreeHeuristicCost {u v : Fin 3} (_ : u ⟶ v) : ℤ :=
  if u.val = 0 ∧ v.val = 1 then 1 else if u.val = 1 ∧ v.val = 2 then 2 else 5

/-- Pointwise evaluation of `PaperLib.Quiver.finThreeHeuristicCost`. -/
@[simp, grind =] lemma finThreeHeuristicCost_apply {u v : Fin 3} (e : u ⟶ v) :
    finThreeHeuristicCost e =
      if u.val = 0 ∧ v.val = 1 then 1 else if u.val = 1 ∧ v.val = 2 then 2 else 5 := by rfl

/-- Exact heuristic on `Fin 3` for target `2`: `h(0) = 3`, `h(1) = 2`, `h(2) = 0`. -/
def finThreeExactHeuristic (v : Fin 3) : WithTop ℤ :=
  if v.val = 0 then ((3 : ℤ) : WithTop ℤ) else if v.val = 1 then ((2 : ℤ) : WithTop ℤ) else 0

/-- Pointwise evaluation of `PaperLib.Quiver.finThreeExactHeuristic`. -/
@[simp, grind =] lemma finThreeExactHeuristic_apply (v : Fin 3) :
    finThreeExactHeuristic v =
      if v.val = 0 then ((3 : ℤ) : WithTop ℤ) else if v.val =
          1 then ((2 : ℤ) : WithTop ℤ) else 0 := by
  rfl

/-- Concrete `Fin 3` witness: `finThreeExactHeuristic` (`h(0) = 3, h(1) = 2, h(2) = 0`) is
consistent and admissible for `finThreeHeuristicCost` and target `2`, and
`shortestPathDist finThreeHeuristicCost 0 2 = 3`. -/
theorem isConsistentHeuristic_fin3 :
    IsConsistentHeuristic finThreeHeuristicCost (2 : Fin 3) finThreeExactHeuristic ∧
      IsAdmissibleHeuristic finThreeHeuristicCost (2 : Fin 3) finThreeExactHeuristic ∧
      shortestPathDist finThreeHeuristicCost 0 2 = ((3 : ℤ) : WithTop ℤ) := by
  have hfin_hom : ∀ u v : Fin 3, Finite (u ⟶ v) := fun u v ↦ by
    change Finite (PLift (u < v)); infer_instance
  have hcons : IsConsistentHeuristic finThreeHeuristicCost (2 : Fin 3) finThreeExactHeuristic := by
    refine ⟨by simp, fun u v e ↦ ?_⟩
    have hlt : u.val < v.val := e.down
    have hu : u.val < 3 := u.isLt
    have hv : v.val < 3 := v.isLt
    rcases (show (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) from by
      rcases (show (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧
          v.val = 2) by omega) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · change finThreeExactHeuristic _ ≤ (finThreeHeuristicCost e : WithTop ℤ) +
          finThreeExactHeuristic _
        dsimp [finThreeHeuristicCost, finThreeExactHeuristic]
        decide
  have hc_nonneg : ∀ ⦃u v : Fin 3⦄ (e : u ⟶ v), 0 ≤ finThreeHeuristicCost e := fun u v e ↦ by
    dsimp [finThreeHeuristicCost]; split_ifs <;> omega
  have hadm : IsAdmissibleHeuristic finThreeHeuristicCost (2 : Fin 3) finThreeExactHeuristic :=
    @IsConsistentHeuristic.isAdmissible (Fin 3) finThreeHeuristicQuiver ℤ inferInstance hfin_hom
      _ _ _ _ _ _ hcons (isConservativeWeight_of_nonneg hc_nonneg)
  let e01 : (0 : Fin 3) ⟶ 1 := ⟨by decide⟩
  let e12 : (1 : Fin 3) ⟶ 2 := ⟨by decide⟩
  have hdist : shortestPathDist finThreeHeuristicCost 0 2 = ((3 : ℤ) : WithTop ℤ) := by
    refine le_antisymm ?_ (by simpa using hadm.le_dist 0)
    have hle := @IsConservativeWeight.shortestPathDist_le_addWeight (Fin 3) finThreeHeuristicQuiver
      hfin_hom ℤ _ _ _ _ inferInstance (isConservativeWeight_of_nonneg hc_nonneg) 0 2
      (e01.toPath.cons e12)
    simpa [Hom.toPath, Path.addWeight_cons, Path.addWeight_nil, finThreeHeuristicCost_apply]
      using hle
  exact ⟨hcons, hadm, hdist⟩

/-- **Quotient-coverage sharpness witness on `Fin 3`**: under the identity projection `η = id`,
omitting the arc `0 ⟶ 1` from the quotient graph raises the quotient distance from `0` to `2` from
`3` to `5 > 3 = d_c(0, 2)`, so the resulting pulled-back heuristic fails admissibility at `0`. -/
theorem not_isAdmissibleHeuristic_omitted_arc_fin3 :
    let c_H : ∀ {u v : Fin 3}, @_root_.Quiver.Hom (Fin 3) finThreeOmittedArcQuiver u v → ℤ :=
      fun {u v} _ ↦ if u.val = 1 ∧ v.val = 2 then 2 else 5
    @shortestPathDist (Fin 3) finThreeOmittedArcQuiver ℤ _ _ c_H 0 2 = ((5 : ℤ) : WithTop ℤ) ∧
      ¬ IsAdmissibleHeuristic finThreeHeuristicCost (2 : Fin 3)
          (fun u ↦ @shortestPathDist (Fin 3) finThreeOmittedArcQuiver ℤ _ _ c_H u 2) := by
  intro c_H
  have hdistH : @shortestPathDist (Fin 3) finThreeOmittedArcQuiver ℤ _ _ c_H 0 2 =
      ((5 : ℤ) : WithTop ℤ) := by
    let e02 : @_root_.Quiver.Hom (Fin 3) finThreeOmittedArcQuiver 0 2 := ⟨Or.inr ⟨rfl, rfl⟩⟩
    have he02_wt :
        @Path.addWeight (Fin 3) finThreeOmittedArcQuiver ℤ _ c_H 0 2
          (@Path.cons (Fin 3) finThreeOmittedArcQuiver 0 0 2
            (@Path.nil (Fin 3) finThreeOmittedArcQuiver 0) e02) = 5 := by
      have h1 := @Path.addWeight_cons (Fin 3) finThreeOmittedArcQuiver ℤ _ c_H 0 0 2
        (@Path.nil (Fin 3) finThreeOmittedArcQuiver 0) e02
      have h0 := @Path.addWeight_nil (Fin 3) finThreeOmittedArcQuiver ℤ _ c_H 0
      have he : c_H e02 = 5 := rfl
      exact h1.trans (by rw [h0, he, zero_add])
    have hge : ∀ p : @Path (Fin 3) finThreeOmittedArcQuiver 0 2,
        (5 : ℤ) ≤ @Path.addWeight (Fin 3) finThreeOmittedArcQuiver ℤ _ c_H 0 2 p := by
      intro p
      cases p with
      | @cons mid _ p' e =>
        rcases e.down with ⟨hmid, _⟩ | ⟨hmid, _⟩
        · exfalso
          have hmid1 : mid = 1 := Fin.ext hmid
          subst hmid1
          cases p' with
          | cons _ e' => rcases e'.down with ⟨_, h12⟩ | ⟨_, h12⟩ <;> omega
        · have hmid0 : mid = 0 := Fin.ext hmid
          subst hmid0
          have hcH_nonneg : ∀ ⦃a b : Fin 3⦄
              (e₀ : @_root_.Quiver.Hom (Fin 3) finThreeOmittedArcQuiver a b), 0 ≤ c_H e₀ := by
            intro a b e₀; dsimp [c_H]; split_ifs <;> omega
          have hp'_nonneg :
              0 ≤ @Path.addWeight (Fin 3) finThreeOmittedArcQuiver ℤ _ c_H 0 0 p' :=
            @Path.addWeight_nonneg (Fin 3) finThreeOmittedArcQuiver ℤ _ _ _ c_H hcH_nonneg 0 0 p'
          have hstep := @Path.addWeight_cons (Fin 3) finThreeOmittedArcQuiver ℤ _ c_H 0 0 2 p' e
          have he5 : c_H e = 5 := rfl
          omega
    exact @shortestPathDist_eq_of_isGLB (Fin 3) finThreeOmittedArcQuiver ℤ _ _ c_H 0 2
      ((5 : ℤ) : WithTop ℤ)
      (IsLeast.isGLB ⟨⟨@Path.cons (Fin 3) finThreeOmittedArcQuiver 0 0 2
        (@Path.nil (Fin 3) finThreeOmittedArcQuiver 0) e02, congrArg WithTop.some he02_wt⟩, by
          rintro _ ⟨p, rfl⟩; exact WithTop.coe_le_coe.mpr (hge p)⟩)
  refine ⟨hdistH, fun hadm ↦ ?_⟩
  have hle := hadm.le_dist 0
  rw [hdistH, isConsistentHeuristic_fin3.2.2] at hle
  have h53 : (5 : ℤ) ≤ 3 := WithTop.coe_le_coe.mp hle
  omega

end Fin3HeuristicWitness
end Witnesses
end PaperLib.Quiver
