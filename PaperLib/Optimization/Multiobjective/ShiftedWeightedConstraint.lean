/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.WeightedConstraint

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reference-Shifted Weighted-Constraint Scalarization and Pareto Filtering

This module develops the reference-shifted weighted-constraint scalarization method (`P_w^k`) of
Burachik, Kaya, and Rizvi for finite-criterion multiobjective optimization over a decision space
`U`, feasible set `S : Set U`, finite criterion index type `ι`, and objective map `J : U → ι → ℝ`
with an arbitrary reference vector `zStar : ι → ℝ`, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sector feasible sets and shifted subproblem objectives**: `weightedConstraintSector`,
  `shiftedWeightedObj`, and `IsShiftedWeightedConstraintOpt`, together with positive scalar
  rescaling invariance (`0 < c`) and two-criterion (`Fin 2`) reductions.
- **Covering, topology, and Chebyshev equivalence**: finite sector covering
  `iUnion_weightedConstraintSector`, closedness and compactness permanence (without separation
  axioms on `U`), Weierstrass attainment (`exists_isShiftedWeightedConstraintOpt_of_isCompact`),
  and sector–Chebyshev equivalence characterizing global minimizers of `chebyshevObj w zStar J` as
  cross-sector minimal solutions of `P_w^k` whenever `zStar ≤ J u` on `S`.
- **Strong-dominance transfer, bi-objective filtering, and general cross-sector filtering**:
  proving (for arbitrary `zStar : ι → ℝ`) that any feasible point strongly dominating a `P_w^k`
  sector optimum lies strictly outside sector `k` and yields strictly smaller shifted objective in
  its own sector `j ≠ k`; in the bi-objective case (`Fin 2`), any solution of `(P_w^0)` or
  `(P_w^1)` not strongly dominated by an optimal solution of the complementary sector is globally
  weakly Pareto efficient on `S`, while for arbitrary finite `ι` cross-sector minimal solutions are
  globally weakly Pareto efficient (and Pareto efficient under objective uniqueness). A 3-criterion
  counterexample demonstrates that pairwise dominance comparison among `{sol k}` alone does not
  suffice when `|ι| ≥ 3`.
- **Non-convex Pareto completeness**: exact recovery of every weakly Pareto-efficient and Pareto-
  efficient point via normalized strictly positive reciprocal weights
  `reciprocalSimplexWeights zStar J uStar ∈ posSimplexSet ι` under a strict lower utopia bound
  `zStar < J u`.
- **Separating counterexamples and non-convex recovery**: concrete finite counterexamples on
  `Fin 2 → ℝ`, `Fin 3 → ℝ`, and `[0, 1]` demonstrating dominated single-sector solutions, tied
  weak-vs-strict Pareto boundaries, 3-criterion pairwise-filtering failure, and recovery of
  non-scalarizable Pareto points on `{(1, 5), (5, 1), (4, 4)}` and the parabolic arc.

## Main definitions

- `Multiobjective.weightedConstraintSector`: `k`-th reference-shifted
  weighted-constraint sector `{u ∈ S | ∀ i, w i * (J u i - zStar i) ≤ w k * (J u k - zStar k)}`.
- `Multiobjective.shiftedWeightedObj`: shifted scalar subproblem objective
  `u ↦ w k * (J u k - zStar k)`.
- `Multiobjective.IsShiftedWeightedConstraintOpt`: optimality predicate for `(P_w^k)`.
- `Multiobjective.reciprocalSimplexWeights`: normalized positive reciprocal weights
  `(J uStar i - zStar i)⁻¹ / ∑ j, (J uStar j - zStar j)⁻¹`.

## Main results

- `Multiobjective.posSimplexSet_nonempty_iff`,
  `Multiobjective.uniformWeights_mem_posSimplexSet`,
  `Multiobjective.mem_posSimplexSet_fin_two_iff`.
- `Multiobjective.iUnion_weightedConstraintSector`,
  `Multiobjective.isClosed_weightedConstraintSector`,
  `Multiobjective.isCompact_weightedConstraintSector`,
  `Multiobjective.exists_isShiftedWeightedConstraintOpt_of_isCompact`.
- `Multiobjective.isMinOn_chebyshevObj_iff_exists_isShiftedWeightedConstraintOpt`,
  `Multiobjective.isWeaklyEfficient_of_isShiftedWeightedConstraintOpt_minimal`,
  `Multiobjective.isEfficient_of_isShiftedWeightedConstraintOpt_unique`.
- `Multiobjective.not_mem_sector_of_stronglyDominates_opt`,
  `Multiobjective.shiftedWeightedObj_lt_of_stronglyDominates_sector`,
  `Multiobjective.stronglyDominates_fin_two_sectorOpt_of_stronglyDominates`,
  `Multiobjective.isWeaklyEfficient_of_isShiftedWeightedConstraintOpt_value_le`,
  `Multiobjective.isWeaklyEfficient_fin_two_of_not_stronglyDominates`.
- `PaperLib.Multiobjective.isShiftedWeightedConstraintOpt_reciprocalSimplexWeights`,
  `PaperLib.Multiobjective.isShiftedWeightedConstraintOpt_reciprocalSimplexWeights_strict`,
  `Multiobjective.exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isWeaklyEfficient`,
  `Multiobjective.exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isEfficient`.
- `Multiobjective.exists_isShiftedWeightedConstraintOpt_stronglyDominated_witness`,
  `Multiobjective.exists_isShiftedWeightedConstraintOpt_weakly_not_efficient_witness`,
  `Multiobjective.exists_fin_three_pairwise_filter_fails`,
  `Multiobjective.isShiftedWeightedConstraintOpt_nonscalarizable_fin_two`,
  `PaperLib.Multiobjective.isShiftedWeightedConstraintOpt_nonscalarizable_fin_two_all`,
  `Multiobjective.isShiftedWeightedConstraintOpt_parabola_arc`.

## References

- R. S. Burachik, C. Y. Kaya, and M. M. Rizvi, *A new scalarization technique and new algorithms
  to generate Pareto fronts*, J. Optim. Theory Appl. **162** (2014), no. 2, 428–446.
* Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah, Micah Nehring, *A Multiobjective Optimization
  Framework for Irrigation Water Allocation*, arXiv:2509.19629 (2025) (source licensed under CC
  BY 4.0).

## Tags

multiobjective optimization, weighted-constraint scalarization, Pareto efficiency, Chebyshev
scalarization
-/

public section

namespace Multiobjective

open Filter Topology

/-! ### Positive weight simplex helpers, sector feasible sets, and subproblems -/

section WeightedConstraintDefs

/-- `posSimplexSet ι` is nonempty if and only if `[Nonempty ι]`. -/
theorem posSimplexSet_nonempty_iff (ι : Type*) [Fintype ι] :
    (posSimplexSet ι).Nonempty ↔ Nonempty ι := by
  classical
  constructor
  · rintro ⟨w, -, hsum⟩
    by_contra hne
    have : IsEmpty ι := not_nonempty_iff.mp hne
    simp at hsum
  · rintro ⟨i₀⟩
    have : Nonempty ι := ⟨i₀⟩
    exact posSimplexSet_nonempty

/-- Uniform weights `(Fintype.card ι : ℝ)⁻¹` lie in `posSimplexSet ι` whenever `[Nonempty ι]`. -/
theorem uniformWeights_mem_posSimplexSet (ι : Type*) [Fintype ι] [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ posSimplexSet ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun _ ↦ inv_pos.mpr hcard, by simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']⟩

/-- Two-criterion expansion of `posSimplexSet (Fin 2)`. -/
theorem mem_posSimplexSet_fin_two_iff {w : Fin 2 → ℝ} :
    w ∈ posSimplexSet (Fin 2) ↔ 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 = 1 := by
  simp only [mem_posSimplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

/-- The `k`-th reference-shifted weighted-constraint sector feasible set
`{u ∈ S | ∀ i, w i * (J u i - zStar i) ≤ w k * (J u k - zStar k)}` for `P_w^k`. -/
@[expose]
def weightedConstraintSector {U ι : Type*} (S : Set U) (w zStar : ι → ℝ) (J : U → ι → ℝ)
    (k : ι) : Set U :=
  {u ∈ S | ∀ i, w i * (J u i - zStar i) ≤ w k * (J u k - zStar k)}

/-- Definitional equality for `Multiobjective.weightedConstraintSector`. -/
theorem weightedConstraintSector_def {U ι : Type*} (S : Set U) (w zStar : ι → ℝ)
    (J : U → ι → ℝ) (k : ι) :
    weightedConstraintSector S w zStar J k =
      {u ∈ S | ∀ i, w i * (J u i - zStar i) ≤ w k * (J u k - zStar k)} := rfl

/-- Membership characterization for `Multiobjective.weightedConstraintSector`. -/
@[simp, grind =]
theorem mem_weightedConstraintSector_iff {U ι : Type*} {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k : ι} {u : U} :
    u ∈ weightedConstraintSector S w zStar J k ↔
      u ∈ S ∧ ∀ i, w i * (J u i - zStar i) ≤ w k * (J u k - zStar k) := Iff.rfl

/-- Off-diagonal (`i ≠ k`) membership characterization for `weightedConstraintSector`. -/
theorem mem_weightedConstraintSector_iff_ne {U ι : Type*} {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k : ι} {u : U} :
    u ∈ weightedConstraintSector S w zStar J k ↔
      u ∈ S ∧ ∀ i, i ≠ k → w i * (J u i - zStar i) ≤ w k * (J u k - zStar k) := by
  refine and_congr_right fun _ ↦ ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hik : i = k
  · subst hik; exact le_rfl
  · exact h i hik

/-- Every `weightedConstraintSector` is contained in the ambient feasible set `S`. -/
theorem weightedConstraintSector_subset {U ι : Type*} (S : Set U) (w zStar : ι → ℝ)
    (J : U → ι → ℝ) (k : ι) :
    weightedConstraintSector S w zStar J k ⊆ S := fun _ hu ↦ hu.1

/-- Bi-objective expansion of `weightedConstraintSector` at `k = 0`. -/
theorem mem_weightedConstraintSector_fin_two_zero_iff {U : Type*} {S : Set U}
    {w zStar : Fin 2 → ℝ} {J : U → Fin 2 → ℝ} {u : U} :
    u ∈ weightedConstraintSector S w zStar J 0 ↔
      u ∈ S ∧ w 1 * (J u 1 - zStar 1) ≤ w 0 * (J u 0 - zStar 0) := by
  rw [mem_weightedConstraintSector_iff_ne]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h 1 (by decide), fun h i hi ↦ ?_⟩
  fin_cases i
  · exact (hi rfl).elim
  · exact h

/-- Bi-objective expansion of `weightedConstraintSector` at `k = 1`. -/
theorem mem_weightedConstraintSector_fin_two_one_iff {U : Type*} {S : Set U}
    {w zStar : Fin 2 → ℝ} {J : U → Fin 2 → ℝ} {u : U} :
    u ∈ weightedConstraintSector S w zStar J 1 ↔
      u ∈ S ∧ w 0 * (J u 0 - zStar 0) ≤ w 1 * (J u 1 - zStar 1) := by
  rw [mem_weightedConstraintSector_iff_ne]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h 0 (by decide), fun h i hi ↦ ?_⟩
  fin_cases i
  · exact h
  · exact (hi rfl).elim

/-- The shifted scalar subproblem objective `w k * (J u k - zStar k)` for `P_w^k`. -/
@[expose]
def shiftedWeightedObj {U ι : Type*} (w zStar : ι → ℝ) (J : U → ι → ℝ) (k : ι) (u : U) : ℝ :=
  w k * (J u k - zStar k)

/-- Definitional equality for `Multiobjective.shiftedWeightedObj`. -/
theorem shiftedWeightedObj_def {U ι : Type*} (w zStar : ι → ℝ) (J : U → ι → ℝ) (k : ι)
    (u : U) :
    shiftedWeightedObj w zStar J k u = w k * (J u k - zStar k) := rfl

/-- Evaluation lemma for `Multiobjective.shiftedWeightedObj`. -/
@[simp, grind =]
theorem shiftedWeightedObj_apply {U ι : Type*} (w zStar : ι → ℝ) (J : U → ι → ℝ) (k : ι)
    (u : U) :
    shiftedWeightedObj w zStar J k u = w k * (J u k - zStar k) := rfl

/-- When `w k > 0`, minimizing `shiftedWeightedObj w zStar J k` on any set `T` is equivalent to
minimizing `J · k` on `T`. -/
theorem isMinOn_shiftedWeightedObj_iff {U ι : Type*} {T : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k : ι} (hwk : 0 < w k) {uStar : U} :
    IsMinOn (shiftedWeightedObj w zStar J k) T uStar ↔
      IsMinOn (fun u ↦ J u k) T uStar := by
  simp only [isMinOn_iff, shiftedWeightedObj_apply, mul_le_mul_iff_right₀ hwk, sub_le_sub_iff_right]

/-- `uStar` is an optimal solution of the `k`-th reference-shifted weighted-constraint
scalarization subproblem `(P_w^k)` relative to `(w, zStar)` if
`uStar ∈ weightedConstraintSector S w zStar J k` and `uStar` minimizes
`shiftedWeightedObj w zStar J k` over `weightedConstraintSector S w zStar J k`. -/
@[expose]
def IsShiftedWeightedConstraintOpt {U ι : Type*} (S : Set U) (w zStar : ι → ℝ) (J : U → ι → ℝ)
    (k : ι) (uStar : U) : Prop :=
  uStar ∈ weightedConstraintSector S w zStar J k ∧
    IsMinOn (shiftedWeightedObj w zStar J k) (weightedConstraintSector S w zStar J k) uStar

/-- Definitional equality for `Multiobjective.IsShiftedWeightedConstraintOpt`. -/
theorem isShiftedWeightedConstraintOpt_def {U ι : Type*} (S : Set U) (w zStar : ι → ℝ)
    (J : U → ι → ℝ) (k : ι) (uStar : U) :
    IsShiftedWeightedConstraintOpt S w zStar J k uStar =
      (uStar ∈ weightedConstraintSector S w zStar J k ∧
        IsMinOn (shiftedWeightedObj w zStar J k) (weightedConstraintSector S w zStar J k) uStar) :=
  rfl

/-- Logical characterization of `Multiobjective.IsShiftedWeightedConstraintOpt`. -/
@[simp, grind =]
theorem isShiftedWeightedConstraintOpt_iff {U ι : Type*} {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k : ι} {uStar : U} :
    IsShiftedWeightedConstraintOpt S w zStar J k uStar ↔
      uStar ∈ weightedConstraintSector S w zStar J k ∧
        IsMinOn (shiftedWeightedObj w zStar J k) (weightedConstraintSector S w zStar J k) uStar :=
  Iff.rfl

/-- Feasibility projection for `IsShiftedWeightedConstraintOpt`. -/
theorem IsShiftedWeightedConstraintOpt.mem {U ι : Type*} {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k : ι} {uStar : U}
    (h : IsShiftedWeightedConstraintOpt S w zStar J k uStar) :
    uStar ∈ S := h.1.1

/-- Sector-membership projection for `IsShiftedWeightedConstraintOpt`. -/
theorem IsShiftedWeightedConstraintOpt.mem_sector {U ι : Type*} {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k : ι} {uStar : U}
    (h : IsShiftedWeightedConstraintOpt S w zStar J k uStar) :
    uStar ∈ weightedConstraintSector S w zStar J k := h.1

/-- Minimality projection for `IsShiftedWeightedConstraintOpt`. -/
theorem IsShiftedWeightedConstraintOpt.isMinOn {U ι : Type*} {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k : ι} {uStar : U}
    (h : IsShiftedWeightedConstraintOpt S w zStar J k uStar) :
    IsMinOn (shiftedWeightedObj w zStar J k) (weightedConstraintSector S w zStar J k) uStar := h.2

/-- Rescaling all weights by `c > 0` leaves `weightedConstraintSector` unchanged. -/
theorem weightedConstraintSector_smul {U ι : Type*} (S : Set U) {c : ℝ} (hc : 0 < c)
    (w zStar : ι → ℝ) (J : U → ι → ℝ) (k : ι) :
    weightedConstraintSector S (fun i ↦ c * w i) zStar J k =
      weightedConstraintSector S w zStar J k := by
  ext u
  simp only [mem_weightedConstraintSector_iff, mul_assoc, mul_le_mul_iff_right₀ hc]

/-- Rescaling all weights by `c > 0` leaves `IsShiftedWeightedConstraintOpt` unchanged. -/
theorem isShiftedWeightedConstraintOpt_smul_iff {U ι : Type*} {S : Set U} {c : ℝ} (hc : 0 < c)
    {w zStar : ι → ℝ} {J : U → ι → ℝ} {k : ι} {uStar : U} :
    IsShiftedWeightedConstraintOpt S (fun i ↦ c * w i) zStar J k uStar ↔
      IsShiftedWeightedConstraintOpt S w zStar J k uStar := by
  simp only [isShiftedWeightedConstraintOpt_iff, weightedConstraintSector_smul S hc, isMinOn_iff,
    shiftedWeightedObj_apply, mul_assoc, mul_le_mul_iff_right₀ hc]

end WeightedConstraintDefs

end Multiobjective

section

open Multiobjective

namespace PaperLib.Multiobjective

/-- Monotonicity of `weightedConstraintSector` with respect to the feasible set `S`. -/
@[gcongr]
theorem weightedConstraintSector_mono {U ι : Type*} {S T : Set U} (hST : S ⊆ T)
    (w zStar : ι → ℝ) (J : U → ι → ℝ) (k : ι) :
    weightedConstraintSector S w zStar J k ⊆ weightedConstraintSector T w zStar J k :=
  fun _ ⟨huS, hsec⟩ ↦ ⟨hST huS, hsec⟩

/-- Continuity of `shiftedWeightedObj w zStar J k` on `S` when `J · k` is continuous on `S`. -/
@[fun_prop]
theorem continuousOn_shiftedWeightedObj {U ι : Type*} [TopologicalSpace U] {S : Set U}
    (w zStar : ι → ℝ) {J : U → ι → ℝ} {k : ι} (hJk : ContinuousOn (fun u ↦ J u k) S) :
    ContinuousOn (shiftedWeightedObj w zStar J k) S :=
  continuousOn_const.mul (hJk.sub continuousOn_const)

end PaperLib.Multiobjective

end

namespace Multiobjective

open Filter Topology

/-! ### Sector covering, topology, and Chebyshev equivalence -/

section SectorAndChebyshev

section CoveringAndTopology

variable {U ι : Type*}

/-- Every feasible point `u ∈ S` belongs to at least one weighted-constraint sector
`weightedConstraintSector S w zStar J k`. -/
theorem exists_mem_weightedConstraintSector [Finite ι] [Nonempty ι] {S : Set U} (w zStar : ι → ℝ)
    (J : U → ι → ℝ) {u : U} (hu : u ∈ S) :
    ∃ k : ι, u ∈ weightedConstraintSector S w zStar J k := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ w i * (J u i - zStar i)) Finset.univ_nonempty
  exact ⟨k, hu, fun i ↦ hk i (Finset.mem_univ i)⟩

/-- The weighted-constraint sectors cover the feasible set:
`⋃ k : ι, weightedConstraintSector S w zStar J k = S`. -/
theorem iUnion_weightedConstraintSector [Finite ι] [Nonempty ι] (S : Set U) (w zStar : ι → ℝ)
    (J : U → ι → ℝ) :
    ⋃ k : ι, weightedConstraintSector S w zStar J k = S := by
  ext u
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, hk⟩ ↦ hk.1, fun hu ↦ exists_mem_weightedConstraintSector w zStar J hu⟩

/-- On any point `u ∈ weightedConstraintSector S w zStar J k` where `zStar ≤ J u` coordinatewise,
`chebyshevObj w zStar J u` equals `shiftedWeightedObj w zStar J k u`. -/
theorem chebyshevObj_eq_shiftedWeightedObj_of_mem_sector [Fintype ι] [Nonempty ι] {S : Set U}
    {w zStar : ι → ℝ} {J : U → ι → ℝ} {k : ι} {u : U}
    (hu : u ∈ weightedConstraintSector S w zStar J k) (hz : ∀ i, zStar i ≤ J u i) :
    chebyshevObj w zStar J u = shiftedWeightedObj w zStar J k u := by
  rw [chebyshevObj_eq_sup'_sub hz, shiftedWeightedObj_apply]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hu.2 i)
    (Finset.le_sup' (fun i ↦ w i * (J u i - zStar i)) (Finset.mem_univ k))

/-- When `∀ i, zStar i ≤ J u i` and `u ∈ S`, `u` lies in `weightedConstraintSector S w zStar J k`
if and only if `shiftedWeightedObj w zStar J k u = chebyshevObj w zStar J u`. -/
theorem mem_weightedConstraintSector_iff_shiftedWeightedObj_eq_chebyshevObj [Fintype ι]
    [Nonempty ι] {S : Set U} {w zStar : ι → ℝ} {J : U → ι → ℝ} {k : ι} {u : U} (hu : u ∈ S)
    (hz : ∀ i, zStar i ≤ J u i) :
    u ∈ weightedConstraintSector S w zStar J k ↔
      shiftedWeightedObj w zStar J k u = chebyshevObj w zStar J u := by
  constructor
  · intro hk; exact (chebyshevObj_eq_shiftedWeightedObj_of_mem_sector hk hz).symm
  · intro heq
    refine ⟨hu, fun i ↦ ?_⟩
    change shiftedWeightedObj w zStar J i u ≤ shiftedWeightedObj w zStar J k u
    rw [heq, chebyshevObj_eq_sup'_sub hz]
    exact Finset.le_sup' (fun j ↦ w j * (J u j - zStar j)) (Finset.mem_univ i)

/-- Under `zStar ≤ J u`, `shiftedWeightedObj w zStar J k u ≤ chebyshevObj w zStar J u` for
every `u` and every `k : ι`. -/
theorem shiftedWeightedObj_le_chebyshevObj [Fintype ι] [Nonempty ι] {w zStar : ι → ℝ}
    {J : U → ι → ℝ} (k : ι) {u : U} (hz : ∀ i, zStar i ≤ J u i) :
    shiftedWeightedObj w zStar J k u ≤ chebyshevObj w zStar J u := by
  rw [shiftedWeightedObj_apply, chebyshevObj_eq_sup'_sub hz]
  exact Finset.le_sup' (fun j ↦ w j * (J u j - zStar j)) (Finset.mem_univ k)

end CoveringAndTopology

section ClosedCompact

variable {U ι : Type*}

/-- Closedness permanence: if `S` is closed and each coordinate `J · i` is continuous on `S`,
then every sector `weightedConstraintSector S w zStar J k` is closed. -/
theorem isClosed_weightedConstraintSector [TopologicalSpace U] {S : Set U} (hS : IsClosed S)
    (w zStar : ι → ℝ) {J : U → ι → ℝ} (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) (k : ι) :
    IsClosed (weightedConstraintSector S w zStar J k) := by
  have heq : weightedConstraintSector S w zStar J k =
      ⋂ i : ι, {u ∈ S | w i * (J u i - zStar i) ≤ w k * (J u k - zStar k)} := by
    ext u
    simp only [mem_weightedConstraintSector_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hu, h⟩ i ↦ ⟨hu, h i⟩, fun h ↦ ⟨(h k).1, fun i ↦ (h i).2⟩⟩
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : ContinuousOn
      (fun u ↦ w i * (J u i - zStar i) - w k * (J u k - zStar k)) S :=
    ((continuousOn_const.mul ((hJ i).sub continuousOn_const)).sub
      (continuousOn_const.mul ((hJ k).sub continuousOn_const)))
  have hsub : {u ∈ S | w i * (J u i - zStar i) ≤ w k * (J u k - zStar k)} =
      S ∩ (fun u ↦ w i * (J u i - zStar i) - w k * (J u k - zStar k)) ⁻¹' Set.Iic 0 := by
    ext u; simp
  rw [hsub]
  exact hcont.preimage_isClosed_of_isClosed hS isClosed_Iic

/-- Compactness permanence (without separation axioms on `U`): if `S` is compact and each `J · i`
is continuous on `S`, then every sector `weightedConstraintSector S w zStar J k` is compact. -/
theorem isCompact_weightedConstraintSector [TopologicalSpace U] {S : Set U} (hS : IsCompact S)
    (w zStar : ι → ℝ) {J : U → ι → ℝ} (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) (k : ι) :
    IsCompact (weightedConstraintSector S w zStar J k) := by
  have hcompact_space : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let T : Set S :=
    ⋂ i : ι, (fun u : S ↦ w i * (J u.val i - zStar i) - w k * (J u.val k - zStar k)) ⁻¹'
      Set.Iic 0
  have hT_closed : IsClosed T := by
    refine isClosed_iInter fun i ↦ isClosed_Iic.preimage (Continuous.sub ?_ ?_)
    · exact continuous_const.mul ((hJ i).domRestrict.sub continuous_const)
    · exact continuous_const.mul ((hJ k).domRestrict.sub continuous_const)
  have himg : (Subtype.val : S → U) '' T = weightedConstraintSector S w zStar J k := by
    ext u
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
      Subtype.exists, mem_weightedConstraintSector_iff, T]
    exact ⟨fun ⟨v, hvS, hle, hvu⟩ ↦ hvu ▸ ⟨hvS, fun i ↦ sub_nonpos.mp (hle i)⟩,
      fun ⟨huS, hle⟩ ↦ ⟨u, huS, fun i ↦ sub_nonpos.mpr (hle i), rfl⟩⟩
  rw [← himg]
  exact hT_closed.isCompact.image continuous_subtypeVal

/-- Weierstrass attainment for `(P_w^k)`: if `S` is compact, each `J · i` is continuous on `S`,
and the sector `weightedConstraintSector S w zStar J k` is nonempty, then `(P_w^k)` attains an
optimal solution. -/
theorem exists_isShiftedWeightedConstraintOpt_of_isCompact [TopologicalSpace U] {S : Set U}
    (hS : IsCompact S) (w zStar : ι → ℝ) {J : U → ι → ℝ}
    (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) {k : ι}
    (hne : (weightedConstraintSector S w zStar J k).Nonempty) :
    ∃ uStar, IsShiftedWeightedConstraintOpt S w zStar J k uStar := by
  have hK : IsCompact (weightedConstraintSector S w zStar J k) :=
    isCompact_weightedConstraintSector hS w zStar hJ k
  have hcont : ContinuousOn (shiftedWeightedObj w zStar J k)
      (weightedConstraintSector S w zStar J k) :=
    (PaperLib.Multiobjective.continuousOn_shiftedWeightedObj w zStar (hJ k)).mono
      (weightedConstraintSector_subset S w zStar J k)
  exact hK.exists_isMinOn hne hcont

end ClosedCompact

section ChebyshevEquivalence

variable {U ι : Type*}

/-- **Sector–Chebyshev equivalence**: under `zStar ≤ J u` on `S`, a decision `uStar ∈ S`
globally minimizes `chebyshevObj w zStar J` on `S` if and only if there exists a sector index
`k : ι` such that `uStar` solves `(P_w^k)` and attains no worse weighted objective than any
feasible solution of any sector `(P_w^j)`. -/
theorem isMinOn_chebyshevObj_iff_exists_isShiftedWeightedConstraintOpt [Fintype ι] [Nonempty ι]
    {S : Set U} {w zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hz : ∀ u ∈ S, ∀ i, zStar i ≤ J u i) :
    IsMinOn (chebyshevObj w zStar J) S uStar ↔
      ∃ k : ι, IsShiftedWeightedConstraintOpt S w zStar J k uStar ∧
        ∀ j : ι, ∀ v ∈ weightedConstraintSector S w zStar J j,
          shiftedWeightedObj w zStar J k uStar ≤ shiftedWeightedObj w zStar J j v := by
  constructor
  · intro hmin
    obtain ⟨k, hk⟩ := exists_mem_weightedConstraintSector w zStar J huStar
    have heq_star : chebyshevObj w zStar J uStar = shiftedWeightedObj w zStar J k uStar :=
      chebyshevObj_eq_shiftedWeightedObj_of_mem_sector hk (hz uStar huStar)
    refine ⟨k, ⟨hk, fun v hv ↦ ?_⟩, fun j v hv ↦ ?_⟩
    · calc shiftedWeightedObj w zStar J k uStar = chebyshevObj w zStar J uStar := heq_star.symm
        _ ≤ chebyshevObj w zStar J v := hmin hv.1
        _ = shiftedWeightedObj w zStar J k v :=
            chebyshevObj_eq_shiftedWeightedObj_of_mem_sector hv (hz v hv.1)
    · calc shiftedWeightedObj w zStar J k uStar = chebyshevObj w zStar J uStar := heq_star.symm
        _ ≤ chebyshevObj w zStar J v := hmin hv.1
        _ = shiftedWeightedObj w zStar J j v :=
            chebyshevObj_eq_shiftedWeightedObj_of_mem_sector hv (hz v hv.1)
  · rintro ⟨k, hkopt, hcross⟩ v hv
    obtain ⟨j, hj⟩ := exists_mem_weightedConstraintSector w zStar J hv
    calc chebyshevObj w zStar J uStar
        = shiftedWeightedObj w zStar J k uStar :=
          chebyshevObj_eq_shiftedWeightedObj_of_mem_sector hkopt.mem_sector (hz uStar huStar)
      _ ≤ shiftedWeightedObj w zStar J j v := hcross j v hj
      _ = chebyshevObj w zStar J v :=
          (chebyshevObj_eq_shiftedWeightedObj_of_mem_sector hj (hz v hv)).symm

/-- Every cross-sector minimum solution of `(P_w^k)` with strictly positive weights and
`zStar ≤ J u` on `S` is weakly Pareto efficient on `S`. -/
theorem isWeaklyEfficient_of_isShiftedWeightedConstraintOpt_minimal [Finite ι] [Nonempty ι]
    {S : Set U} {w zStar : ι → ℝ} {J : U → ι → ℝ} {k : ι} {uStar : U} (hw : ∀ i, 0 < w i)
    (hz : ∀ u ∈ S, ∀ i, zStar i ≤ J u i)
    (hkopt : IsShiftedWeightedConstraintOpt S w zStar J k uStar)
    (hcross : ∀ j : ι, ∀ v ∈ weightedConstraintSector S w zStar J j,
      shiftedWeightedObj w zStar J k uStar ≤ shiftedWeightedObj w zStar J j v) :
    IsWeaklyEfficient S J uStar := by
  have : Fintype ι := Fintype.ofFinite ι
  exact isWeaklyEfficient_of_isMinOn_chebyshevObj hkopt.mem hw hz
    ((isMinOn_chebyshevObj_iff_exists_isShiftedWeightedConstraintOpt hkopt.mem hz).mpr
      ⟨k, hkopt, hcross⟩)

/-- Objective-unique cross-sector minimum solutions of `(P_w^k)` with `∀ i, 0 < w i` and
`∀ u ∈ S, ∀ i, zStar i ≤ J u i` are Pareto efficient on `S`. -/
theorem isEfficient_of_isShiftedWeightedConstraintOpt_unique [Fintype ι] [Nonempty ι] {S : Set U}
    {w zStar : ι → ℝ} {J : U → ι → ℝ} {k : ι} {uStar : U} (hw : ∀ i, 0 < w i)
    (hz : ∀ u ∈ S, ∀ i, zStar i ≤ J u i)
    (hkopt : IsShiftedWeightedConstraintOpt S w zStar J k uStar)
    (hcross : ∀ j : ι, ∀ v ∈ weightedConstraintSector S w zStar J j,
      shiftedWeightedObj w zStar J k uStar ≤ shiftedWeightedObj w zStar J j v)
    (huniq : ∀ u ∈ S,
      chebyshevObj w zStar J u = chebyshevObj w zStar J uStar → J u = J uStar) :
    IsEfficient S J uStar :=
  isEfficient_of_isMinOn_chebyshevObj_of_obj_eq hkopt.mem (fun i ↦ (hw i).le) hz
    ((isMinOn_chebyshevObj_iff_exists_isShiftedWeightedConstraintOpt hkopt.mem hz).mpr
      ⟨k, hkopt, hcross⟩)
    huniq

end ChebyshevEquivalence

end SectorAndChebyshev

/-! ### Strong-dominance transfer, finite Pareto filtering, and non-convex completeness -/

section FilteringAndCompleteness

section Filtering

variable {U ι : Type*}

/-- If `uStar` solves `(P_w^k)` and `0 < w k`, then no point `y` inside the same sector
`weightedConstraintSector S w zStar J k` can strongly dominate `J uStar`. -/
theorem not_mem_sector_of_stronglyDominates_opt {S : Set U} {w zStar : ι → ℝ} {J : U → ι → ℝ}
    {k : ι} {uStar y : U} (hwk : 0 < w k)
    (hk : IsShiftedWeightedConstraintOpt S w zStar J k uStar)
    (hdom : StronglyDominates (J y) (J uStar)) :
    y ∉ weightedConstraintSector S w zStar J k := by
  intro hy
  have hle : J uStar k ≤ J y k := ((isMinOn_shiftedWeightedObj_iff hwk).mp hk.isMinOn) hy
  exact not_lt_of_ge hle (hdom k)

/-- If `uStar` solves `(P_w^k)`, `∀ i, 0 < w i`, and `y ∈ weightedConstraintSector S w zStar J j`
strongly dominates `J uStar`, then any optimal solution `vStar` of `(P_w^j)` achieves strictly
smaller shifted objective than `uStar`:
`shiftedWeightedObj w zStar J j vStar < shiftedWeightedObj w zStar J k uStar`, and furthermore
`J vStar i < J uStar i` for both `i = j` and `i = k`. -/
theorem shiftedWeightedObj_lt_of_stronglyDominates_sector {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {k j : ι} {uStar vStar y : U} (hw : ∀ i, 0 < w i)
    (hk : IsShiftedWeightedConstraintOpt S w zStar J k uStar)
    (hdom : StronglyDominates (J y) (J uStar))
    (hjy : y ∈ weightedConstraintSector S w zStar J j)
    (hj : IsShiftedWeightedConstraintOpt S w zStar J j vStar) :
    shiftedWeightedObj w zStar J j vStar < shiftedWeightedObj w zStar J k uStar ∧
      J vStar j < J uStar j ∧ J vStar k < J uStar k := by
  have hj_le_y : shiftedWeightedObj w zStar J j vStar ≤ shiftedWeightedObj w zStar J j y :=
    hj.isMinOn hjy
  have hy_lt_uj : shiftedWeightedObj w zStar J j y < shiftedWeightedObj w zStar J j uStar := by
    simp only [shiftedWeightedObj_apply]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hdom j) _) (hw j)
  have hvj_lt_uj_obj :
      shiftedWeightedObj w zStar J j vStar < shiftedWeightedObj w zStar J j uStar :=
    hj_le_y.trans_lt hy_lt_uj
  have huj_le_uk_obj :
      shiftedWeightedObj w zStar J j uStar ≤ shiftedWeightedObj w zStar J k uStar :=
    hk.mem_sector.2 j
  have hvj_lt_uj : J vStar j < J uStar j := by
    have hmul : w j * (J vStar j - zStar j) < w j * (J uStar j - zStar j) := hvj_lt_uj_obj
    rw [mul_lt_mul_iff_right₀ (hw j), sub_lt_sub_iff_right] at hmul
    exact hmul
  have hvk_lt_uk : J vStar k < J uStar k := by
    have hmul : w k * (J vStar k - zStar k) < w k * (J uStar k - zStar k) :=
      (hj.mem_sector.2 k).trans_lt (hvj_lt_uj_obj.trans_le huj_le_uk_obj)
    rw [mul_lt_mul_iff_right₀ (hw k), sub_lt_sub_iff_right] at hmul
    exact hmul
  exact ⟨hvj_lt_uj_obj.trans_le huj_le_uk_obj, hvj_lt_uj, hvk_lt_uk⟩

/-- **General cross-sector filtering soundness**: if `[Finite ι]`, `∀ i, 0 < w i`,
`uStar` solves `(P_w^k)`, and for every nonempty sector `j` there exists an optimal solution `vStar`
of `(P_w^j)` with `shiftedWeightedObj w zStar J k uStar ≤ shiftedWeightedObj w zStar J j vStar`,
then `uStar` is globally weakly Pareto efficient on `S`. -/
theorem isWeaklyEfficient_of_isShiftedWeightedConstraintOpt_value_le [Finite ι] {S : Set U}
    {w zStar : ι → ℝ} {J : U → ι → ℝ} {k : ι} {uStar : U} (hw : ∀ i, 0 < w i)
    (hk : IsShiftedWeightedConstraintOpt S w zStar J k uStar)
    (hfilt : ∀ j : ι, (weightedConstraintSector S w zStar J j).Nonempty →
      ∃ vStar, IsShiftedWeightedConstraintOpt S w zStar J j vStar ∧
        shiftedWeightedObj w zStar J k uStar ≤ shiftedWeightedObj w zStar J j vStar) :
    IsWeaklyEfficient S J uStar := by
  refine ⟨hk.mem, fun y hyS hdom ↦ ?_⟩
  have : Nonempty ι := ⟨k⟩
  obtain ⟨j, hjy⟩ := exists_mem_weightedConstraintSector w zStar J hyS
  obtain ⟨vStar, hj, hle⟩ := hfilt j ⟨y, hjy⟩
  have hlt := (shiftedWeightedObj_lt_of_stronglyDominates_sector hw hk hdom hjy hj).1
  exact not_lt_of_ge hle hlt

private lemma mem_fin_two_sector_one_sub_of_stronglyDominates {S : Set U} {w zStar : Fin 2 → ℝ}
    {J : U → Fin 2 → ℝ} {k : Fin 2} {uStar y : U} (hwk : 0 < w k)
    (hk : IsShiftedWeightedConstraintOpt S w zStar J k uStar) (hyS : y ∈ S)
    (hdom : StronglyDominates (J y) (J uStar)) :
    y ∈ weightedConstraintSector S w zStar J (1 - k) := by
  have hy_not_k : y ∉ weightedConstraintSector S w zStar J k :=
    not_mem_sector_of_stronglyDominates_opt hwk hk hdom
  obtain ⟨j, hjy⟩ := exists_mem_weightedConstraintSector w zStar J hyS
  have hj_eq : j = 1 - k := by
    fin_cases k <;> fin_cases j
    · exact False.elim (hy_not_k hjy)
    · rfl
    · rfl
    · exact False.elim (hy_not_k hjy)
  rwa [← hj_eq]

/-- **Bi-objective (`Fin 2`) strong-dominance transfer**: if `uStar` solves `(P_w^k)` (`k : Fin 2`)
with `0 < w 0, 0 < w 1`, and some feasible `y ∈ S` strongly dominates `J uStar`, then `y` belongs to
the complementary sector `1 - k` and every optimal solution `vStar` of `(P_w^{1-k})` also strongly
dominates `J uStar`. -/
theorem stronglyDominates_fin_two_sectorOpt_of_stronglyDominates {S : Set U} {w zStar : Fin 2 → ℝ}
    {J : U → Fin 2 → ℝ} {k : Fin 2} {uStar vStar y : U} (hw : ∀ i, 0 < w i)
    (hk : IsShiftedWeightedConstraintOpt S w zStar J k uStar) (hyS : y ∈ S)
    (hdom : StronglyDominates (J y) (J uStar))
    (hother : IsShiftedWeightedConstraintOpt S w zStar J (1 - k) vStar) :
    y ∈ weightedConstraintSector S w zStar J (1 - k) ∧ StronglyDominates (J vStar) (J uStar) := by
  have hjy : y ∈ weightedConstraintSector S w zStar J (1 - k) :=
    mem_fin_two_sector_one_sub_of_stronglyDominates (hw k) hk hyS hdom
  have hres := shiftedWeightedObj_lt_of_stronglyDominates_sector hw hk hdom hjy hother
  refine ⟨hjy, fun i ↦ ?_⟩
  fin_cases k <;> fin_cases i <;> first | exact hres.2.1 | exact hres.2.2

/-- **Bi-objective (`Fin 2`) Pareto filtering theorem (Burachik–Kaya–Rizvi)**:
Suppose `w : Fin 2 → ℝ` satisfies `0 < w 0, 0 < w 1` and `uStar` solves `(P_w^k)`. If either the
complementary sector `1 - k` is empty, or its optimal solution `vStar` does not strongly dominate
`J uStar` (in particular, when `uStar = vStar` or when dominated solutions between the two
subproblems `(P_w^0)` and `(P_w^1)` are discarded), then `uStar` is globally weakly Pareto efficient
on the full feasible set `S`. -/
theorem isWeaklyEfficient_fin_two_of_not_stronglyDominates {S : Set U} {w zStar : Fin 2 → ℝ}
    {J : U → Fin 2 → ℝ} {k : Fin 2} {uStar : U} (hw : ∀ i, 0 < w i)
    (hk : IsShiftedWeightedConstraintOpt S w zStar J k uStar)
    (hfilter : (weightedConstraintSector S w zStar J (1 - k) = ∅) ∨
      ∃ vStar, IsShiftedWeightedConstraintOpt S w zStar J (1 - k) vStar ∧
        ¬ StronglyDominates (J vStar) (J uStar)) :
    IsWeaklyEfficient S J uStar := by
  refine ⟨hk.mem, fun y hyS hdom ↦ ?_⟩
  have hjy : y ∈ weightedConstraintSector S w zStar J (1 - k) :=
    mem_fin_two_sector_one_sub_of_stronglyDominates (hw k) hk hyS hdom
  rcases hfilter with hempty | ⟨vStar, hother, hnot⟩
  · rw [hempty] at hjy; exact hjy
  · exact hnot (stronglyDominates_fin_two_sectorOpt_of_stronglyDominates hw hk hyS hdom hother).2

end Filtering

section Completeness

variable {U ι : Type*}

/-- Normalized strictly positive reciprocal weights
`wStar i = (J uStar i - zStar i)⁻¹ / ∑ j, (J uStar j - zStar j)⁻¹` associated with a reference
point `zStar < J uStar`. -/
@[expose]
noncomputable def reciprocalSimplexWeights [Fintype ι] (zStar : ι → ℝ) (J : U → ι → ℝ)
    (uStar : U) (i : ι) : ℝ :=
  (J uStar i - zStar i)⁻¹ / ∑ j, (J uStar j - zStar j)⁻¹

/-- Definitional equality for `Multiobjective.reciprocalSimplexWeights`. -/
theorem reciprocalSimplexWeights_def [Fintype ι] (zStar : ι → ℝ) (J : U → ι → ℝ) (uStar : U)
    (i : ι) :
    reciprocalSimplexWeights zStar J uStar i =
      (J uStar i - zStar i)⁻¹ / ∑ j, (J uStar j - zStar j)⁻¹ := rfl

/-- When `∀ i, zStar i < J uStar i`, `reciprocalSimplexWeights zStar J uStar` lies in
`posSimplexSet ι`. -/
theorem reciprocalSimplexWeights_mem_posSimplexSet [Fintype ι] [Nonempty ι] {zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (hz : ∀ i, zStar i < J uStar i) :
    reciprocalSimplexWeights zStar J uStar ∈ posSimplexSet ι := by
  have hsum_pos : 0 < ∑ j : ι, (J uStar j - zStar j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (sub_pos.mpr (hz j))) Finset.univ_nonempty
  refine ⟨fun i ↦ div_pos (inv_pos.mpr (sub_pos.mpr (hz i))) hsum_pos, ?_⟩
  simp only [reciprocalSimplexWeights_def, ← Finset.sum_div, div_self hsum_pos.ne']

/-- At `w = reciprocalSimplexWeights zStar J uStar`, `shiftedWeightedObj` is constant across all
criteria at `uStar` (equal to `(∑ j, (J uStar j - zStar j)⁻¹)⁻¹`). -/
theorem shiftedWeightedObj_reciprocalSimplexWeights_self [Fintype ι] {zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (hz : ∀ i, zStar i < J uStar i) (k : ι) :
    shiftedWeightedObj (reciprocalSimplexWeights zStar J uStar) zStar J k uStar =
      (∑ j, (J uStar j - zStar j)⁻¹)⁻¹ := by
  have hne : J uStar k - zStar k ≠ 0 := (sub_pos.mpr (hz k)).ne'
  simp only [shiftedWeightedObj_apply, reciprocalSimplexWeights_def, div_mul_eq_mul_div,
    inv_mul_cancel₀ hne, one_div]

/-- Hence `uStar ∈ S` belongs simultaneously to every sector
`weightedConstraintSector S (reciprocalSimplexWeights zStar J uStar) zStar J k`. -/
theorem mem_weightedConstraintSector_reciprocalSimplexWeights [Fintype ι] {S : Set U}
    {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hz : ∀ i, zStar i < J uStar i) (k : ι) :
    uStar ∈ weightedConstraintSector S (reciprocalSimplexWeights zStar J uStar) zStar J k := by
  refine ⟨huStar, fun i ↦ ?_⟩
  change shiftedWeightedObj (reciprocalSimplexWeights zStar J uStar) zStar J i uStar ≤
    shiftedWeightedObj (reciprocalSimplexWeights zStar J uStar) zStar J k uStar
  rw [shiftedWeightedObj_reciprocalSimplexWeights_self hz i,
    shiftedWeightedObj_reciprocalSimplexWeights_self hz k]

private lemma chebyshevObj_reciprocalSimplexWeights_eq [Fintype ι] [Nonempty ι] {zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (hz : ∀ i, zStar i < J uStar i) (x : U) :
    chebyshevObj (reciprocalSimplexWeights zStar J uStar) zStar J x =
      (∑ j : ι, (J uStar j - zStar j)⁻¹)⁻¹ *
        chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J x := by
  let C : ℝ := ∑ j : ι, (J uStar j - zStar j)⁻¹
  have hC_pos : 0 < C :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (sub_pos.mpr (hz j))) Finset.univ_nonempty
  have hC_inv_nonneg : 0 ≤ C⁻¹ := inv_nonneg.mpr hC_pos.le
  apply le_antisymm
  · rw [chebyshevObj_le_iff]
    intro i
    have hmul : reciprocalSimplexWeights zStar J uStar i * |J x i - zStar i| =
        C⁻¹ * ((J uStar i - zStar i)⁻¹ * |J x i - zStar i|) := by
      dsimp [C]; simp only [reciprocalSimplexWeights_def, div_eq_inv_mul]; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left
      (le_chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J x i) hC_inv_nonneg
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ (J uStar i - zStar i)⁻¹ * |J x i - zStar i|) Finset.univ_nonempty
    have hsup : chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J x =
        (J uStar i₀ - zStar i₀)⁻¹ * |J x i₀ - zStar i₀| := by
      simp only [chebyshevObj_apply]
      exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hi₀ j (Finset.mem_univ j))
        (Finset.le_sup' (fun j ↦ (J uStar j - zStar j)⁻¹ * |J x j - zStar j|) (Finset.mem_univ i₀))
    rw [hsup]
    have hmul : C⁻¹ * ((J uStar i₀ - zStar i₀)⁻¹ * |J x i₀ - zStar i₀|) =
        reciprocalSimplexWeights zStar J uStar i₀ * |J x i₀ - zStar i₀| := by
      dsimp [C]; simp only [reciprocalSimplexWeights_def, div_eq_inv_mul]; ring
    rw [hmul]
    exact le_chebyshevObj (reciprocalSimplexWeights zStar J uStar) zStar J x i₀

end Completeness

end FilteringAndCompleteness

end Multiobjective

section

open Multiobjective

namespace PaperLib.Multiobjective

variable {U ι : Type*}

/-- Explicit reciprocal-weight sector optimality: whenever `zStar < J u` on `S`, any weakly
Pareto-efficient point `uStar` minimizes `(P_{wStar}^k)` on **every** sector `k : ι` for
`wStar = reciprocalSimplexWeights zStar J uStar`. -/
theorem isShiftedWeightedConstraintOpt_reciprocalSimplexWeights
    [Fintype ι] [Nonempty ι] {S : Set U} {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    (hW : IsWeaklyEfficient S J uStar) (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) :
    ∀ k : ι, IsShiftedWeightedConstraintOpt S
      (reciprocalSimplexWeights zStar J uStar) zStar J k uStar := by
  let w := reciprocalSimplexWeights zStar J uStar
  have hC_pos : 0 < ∑ j : ι, (J uStar j - zStar j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (sub_pos.mpr (hz uStar hW.mem j))) Finset.univ_nonempty
  refine fun k ↦ ⟨mem_weightedConstraintSector_reciprocalSimplexWeights hW.mem
    (hz uStar hW.mem) k, fun v hv ↦ ?_⟩
  have hcheb_le := isMinOn_chebyshevObj_inv_sub_of_isWeaklyEfficient hW hz hv.1
  calc shiftedWeightedObj w zStar J k uStar
      = chebyshevObj w zStar J uStar :=
        (chebyshevObj_eq_shiftedWeightedObj_of_mem_sector
          (mem_weightedConstraintSector_reciprocalSimplexWeights hW.mem (hz uStar hW.mem) k)
          (fun i ↦ (hz uStar hW.mem i).le)).symm
    _ = (∑ j : ι, (J uStar j - zStar j)⁻¹)⁻¹ *
          chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J uStar :=
        chebyshevObj_reciprocalSimplexWeights_eq (hz uStar hW.mem) uStar
    _ ≤ (∑ j : ι, (J uStar j - zStar j)⁻¹)⁻¹ *
          chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J v :=
        mul_le_mul_of_nonneg_left hcheb_le (inv_nonneg.mpr hC_pos.le)
    _ = chebyshevObj w zStar J v :=
        (chebyshevObj_reciprocalSimplexWeights_eq (hz uStar hW.mem) v).symm
    _ = shiftedWeightedObj w zStar J k v :=
        chebyshevObj_eq_shiftedWeightedObj_of_mem_sector hv (fun i ↦ (hz v hv.1 i).le)

/-- Explicit reciprocal-weight strict sector optimality: if `uStar` is Pareto efficient on `S`
and `zStar < J u` on `S`, then `wStar = reciprocalSimplexWeights zStar J uStar` solves
`(P_{wStar}^k)` on every sector `k : ι`, and every feasible `v` in sector `k` with `J v ≠ J uStar`
strictly loses to `uStar`:
`shiftedWeightedObj wStar zStar J k uStar < shiftedWeightedObj wStar zStar J k v`. -/
theorem isShiftedWeightedConstraintOpt_reciprocalSimplexWeights_strict [Fintype ι] [Nonempty ι]
    {S : Set U} {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U} (hEff : IsEfficient S J uStar)
    (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) (k : ι) :
    IsShiftedWeightedConstraintOpt S (reciprocalSimplexWeights zStar J uStar) zStar J k uStar ∧
      ∀ v ∈ weightedConstraintSector S (reciprocalSimplexWeights zStar J uStar) zStar J k,
        J v ≠ J uStar →
          shiftedWeightedObj (reciprocalSimplexWeights zStar J uStar) zStar J k uStar <
            shiftedWeightedObj (reciprocalSimplexWeights zStar J uStar) zStar J k v := by
  let w := reciprocalSimplexWeights zStar J uStar
  have hw := reciprocalSimplexWeights_mem_posSimplexSet (hz uStar hEff.mem)
  have hw_min :=
    isShiftedWeightedConstraintOpt_reciprocalSimplexWeights hEff.isWeaklyEfficient hz k
  refine ⟨hw_min, fun v hv hne ↦ ?_⟩
  have hnot_le : ¬ J v ≤ J uStar := fun hle ↦
    hne ((isEfficient_iff_eq_of_le.mp hEff).2 v hv.1 hle)
  have hex_gt : ∃ i₀, J uStar i₀ < J v i₀ := by
    by_contra hall
    push Not at hall
    exact hnot_le hall
  obtain ⟨i₀, hi₀⟩ := hex_gt
  calc shiftedWeightedObj w zStar J k uStar
      = shiftedWeightedObj w zStar J i₀ uStar := by
        rw [shiftedWeightedObj_reciprocalSimplexWeights_self (hz uStar hEff.mem) k,
          shiftedWeightedObj_reciprocalSimplexWeights_self (hz uStar hEff.mem) i₀]
    _ < shiftedWeightedObj w zStar J i₀ v := by
        simp only [shiftedWeightedObj_apply]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right hi₀ _) (hw.1 i₀)
    _ ≤ shiftedWeightedObj w zStar J k v := hv.2 i₀

end PaperLib.Multiobjective

end

namespace Multiobjective

open Filter Topology

section FilteringAndCompleteness

section Completeness

variable {U ι : Type*}

/-- **Non-convex weak-efficiency completeness of `(P_w^k)`**: whenever `zStar < J u` on `S`, every
weakly Pareto-efficient point `uStar` minimizes `(P_{wStar}^k)` on **every** sector `k : ι` for
the explicit positive simplex weight `wStar = reciprocalSimplexWeights zStar J uStar`. -/
theorem exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isWeaklyEfficient [Fintype ι]
    [Nonempty ι] {S : Set U} {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    (hW : IsWeaklyEfficient S J uStar) (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) :
    ∃ w ∈ posSimplexSet ι, ∀ k : ι, IsShiftedWeightedConstraintOpt S w zStar J k uStar :=
  ⟨reciprocalSimplexWeights zStar J uStar,
    reciprocalSimplexWeights_mem_posSimplexSet (hz uStar hW.mem),
    PaperLib.Multiobjective.isShiftedWeightedConstraintOpt_reciprocalSimplexWeights hW hz⟩

/-- **Non-convex Pareto completeness of `(P_w^k)`**: if `uStar` is Pareto efficient on `S` and
`zStar < J u` on `S`, then `wStar = reciprocalSimplexWeights zStar J uStar ∈ posSimplexSet ι`
yields `IsShiftedWeightedConstraintOpt S wStar zStar J k uStar` on every sector `k : ι`, and every
feasible `v` in sector `k` with `J v ≠ J uStar` strictly loses to `uStar`:
`shiftedWeightedObj wStar zStar J k uStar < shiftedWeightedObj wStar zStar J k v`. -/
theorem exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isEfficient [Fintype ι] [Nonempty ι]
    {S : Set U} {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U} (hEff : IsEfficient S J uStar)
    (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) :
    ∃ w ∈ posSimplexSet ι, ∀ k : ι,
      IsShiftedWeightedConstraintOpt S w zStar J k uStar ∧
        ∀ v ∈ weightedConstraintSector S w zStar J k, J v ≠ J uStar →
          shiftedWeightedObj w zStar J k uStar < shiftedWeightedObj w zStar J k v :=
  ⟨reciprocalSimplexWeights zStar J uStar,
    reciprocalSimplexWeights_mem_posSimplexSet (hz uStar hEff.mem),
    PaperLib.Multiobjective.isShiftedWeightedConstraintOpt_reciprocalSimplexWeights_strict
      hEff hz⟩

end Completeness

end FilteringAndCompleteness

/-! ### Separating counterexamples and non-convex Pareto recovery -/

section Counterexamples

/-- On `S = {![1, 1], ![1 / 5, 4 / 5], ![2, 1 / 2]} ⊆ Fin 2 → ℝ` with uniform weights
`w = ![1 / 2, 1 / 2]` and `zStar = 0`:
`![1, 1]` solves `(P_w^0)` and `![1 / 5, 4 / 5]` solves `(P_w^1)`, yet `![1 / 5, 4 / 5]`
strongly dominates `![1, 1]`, demonstrating why filtering dominated sector solutions is essential.
-/
theorem exists_isShiftedWeightedConstraintOpt_stronglyDominated_witness :
    ∃ (S : Set (Fin 2 → ℝ)) (w : Fin 2 → ℝ) (u₀ u₁ : Fin 2 → ℝ),
      w ∈ posSimplexSet (Fin 2) ∧
        IsShiftedWeightedConstraintOpt S w 0 id 0 u₀ ∧
        IsShiftedWeightedConstraintOpt S w 0 id 1 u₁ ∧
        StronglyDominates u₁ u₀ ∧
        ¬ IsWeaklyEfficient S id u₀ ∧
        IsWeaklyEfficient S id u₁ := by
  let S : Set (Fin 2 → ℝ) := {![1, 1], ![1 / 5, 4 / 5], ![2, 1 / 2]}
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw : w ∈ posSimplexSet (Fin 2) := by rw [mem_posSimplexSet_fin_two_iff]; norm_num [w]
  have hu₀ : IsShiftedWeightedConstraintOpt S w 0 id 0 ![1, 1] := by
    refine ⟨⟨by simp [S], fun i ↦ by fin_cases i <;> norm_num [w]⟩, ?_⟩
    rintro v ⟨(rfl | rfl | rfl), hsec⟩
    · exact le_rfl
    · have h0 := hsec 1; norm_num [w] at h0
    · norm_num [w, shiftedWeightedObj]
  have hu₁ : IsShiftedWeightedConstraintOpt S w 0 id 1 ![1 / 5, 4 / 5] := by
    refine ⟨⟨by simp [S], fun i ↦ by fin_cases i <;> norm_num [w]⟩, ?_⟩
    rintro v ⟨(rfl | rfl | rfl), hsec⟩
    · norm_num [w, shiftedWeightedObj]
    · exact le_rfl
    · have h0 := hsec 0; norm_num [w] at h0
  refine ⟨S, w, ![1, 1], ![1 / 5, 4 / 5], hw, hu₀, hu₁, ?_, ?_, ?_⟩
  · rw [stronglyDominates_fin_two]; norm_num
  · intro hW
    exact hW.not_stronglyDominates (u := ![1 / 5, 4 / 5]) (by simp [S])
      (by rw [stronglyDominates_fin_two]; norm_num)
  · refine isWeaklyEfficient_fin_two_of_not_stronglyDominates (k := 1)
      (fun i ↦ by fin_cases i <;> norm_num [w]) hu₁
      (Or.inr ⟨![1, 1], hu₀, by rw [stronglyDominates_fin_two]; norm_num⟩)

/-- On `{![1, 1], ![1, 2]} ⊆ Fin 2 → ℝ` with `w = ![3 / 5, 2 / 5]` and `zStar = 0`, `![1, 1]`
solves `(P_w^0)` and `![1, 2]` solves `(P_w^1)` and passes pairwise `¬ StronglyDominates` filtering
against `![1, 1]`, making `![1, 2]` globally weakly Pareto efficient without being Pareto
efficient. -/
theorem exists_isShiftedWeightedConstraintOpt_weakly_not_efficient_witness :
    ∃ (S : Set (Fin 2 → ℝ)) (w : Fin 2 → ℝ) (u₀ u₁ : Fin 2 → ℝ),
      w ∈ posSimplexSet (Fin 2) ∧
        IsShiftedWeightedConstraintOpt S w 0 id 0 u₀ ∧
        IsShiftedWeightedConstraintOpt S w 0 id 1 u₁ ∧
        ¬ StronglyDominates u₀ u₁ ∧
        IsWeaklyEfficient S id u₁ ∧
        ¬ IsEfficient S id u₁ := by
  let S : Set (Fin 2 → ℝ) := {![1, 1], ![1, 2]}
  let w : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  have hw : w ∈ posSimplexSet (Fin 2) := by rw [mem_posSimplexSet_fin_two_iff]; norm_num [w]
  have hu₀ : IsShiftedWeightedConstraintOpt S w 0 id 0 ![1, 1] := by
    refine ⟨⟨by simp [S], fun i ↦ by fin_cases i <;> norm_num [w]⟩, ?_⟩
    rintro v ⟨(rfl | rfl), hsec⟩
    · exact le_rfl
    · have h0 := hsec 1; norm_num [w] at h0
  have hu₁ : IsShiftedWeightedConstraintOpt S w 0 id 1 ![1, 2] := by
    refine ⟨⟨by simp [S], fun i ↦ by fin_cases i <;> norm_num [w]⟩, ?_⟩
    rintro v ⟨(rfl | rfl), hsec⟩
    · have h0 := hsec 0; norm_num [w] at h0
    · exact le_rfl
  refine ⟨S, w, ![1, 1], ![1, 2], hw, hu₀, hu₁, ?_, ?_, ?_⟩
  · rw [stronglyDominates_fin_two]; norm_num
  · exact isWeaklyEfficient_fin_two_of_not_stronglyDominates (k := 1)
      (fun i ↦ by fin_cases i <;> norm_num [w]) hu₁ (Or.inr ⟨![1, 1], hu₀, by
        rw [stronglyDominates_fin_two]; norm_num⟩)
  · intro hEff
    have hlt : (![1, 1] : Fin 2 → ℝ) < ![1, 2] :=
      Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, (1 : Fin 2), by norm_num⟩
    exact hEff.not_lt (u := ![1, 1]) (by simp [S]) hlt

/-- **Three-criterion sharpness counterexample**: on
`S = {![5, 4, 1], ![2, 7 / 2, 1 / 2], ![3, 16 / 5, 16 / 5]} ⊆ Fin 3 → ℝ` with uniform weights
`w = fun _ ↦ 1 / 3` and `zStar = 0`, `![5, 4, 1]` solves `(P_w^0)` and `![3, 16 / 5, 16 / 5]`
solves both `(P_w^1)` and `(P_w^2)`. Neither `![3, 16 / 5, 16 / 5]` nor `![5, 4, 1]` strongly
dominates the other, yet `![5, 4, 1]` is strongly dominated by `![2, 7 / 2, 1 / 2] ∈ S` (so
pairwise dominance filtering among `{sol k}` fails for `|ι| = 3`, whereas cross-sector value
comparison `16 / 15 < 5 / 3` discards `![5, 4, 1]`). -/
theorem exists_fin_three_pairwise_filter_fails :
    ∃ (S : Set (Fin 3 → ℝ)) (w : Fin 3 → ℝ) (sol : Fin 3 → Fin 3 → ℝ),
      w ∈ posSimplexSet (Fin 3) ∧
        (∀ k, IsShiftedWeightedConstraintOpt S w 0 id k (sol k)) ∧
        (∀ j, ¬ StronglyDominates (sol j) (sol 0)) ∧
        ¬ IsWeaklyEfficient S id (sol 0) ∧
        shiftedWeightedObj w 0 id 1 (sol 1) < shiftedWeightedObj w 0 id 0 (sol 0) := by
  let S : Set (Fin 3 → ℝ) := {![5, 4, 1], ![2, 7 / 2, 1 / 2], ![3, 16 / 5, 16 / 5]}
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let sol : Fin 3 → Fin 3 → ℝ := ![ ![5, 4, 1], ![3, 16 / 5, 16 / 5], ![3, 16 / 5, 16 / 5] ]
  refine ⟨S, w, sol, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ by norm_num [w], by norm_num [w, Fin.sum_univ_three]⟩
  · intro k
    fin_cases k
    · refine ⟨⟨by simp [S, sol], fun i ↦ by fin_cases i <;> norm_num [w, sol]⟩, ?_⟩
      rintro v ⟨(rfl | rfl | rfl), hsec⟩
      · exact le_rfl
      · have h0 := hsec 1; norm_num [w] at h0
      · have h0 := hsec 1; norm_num [w] at h0
    · refine ⟨⟨by simp [S, sol], fun i ↦ by fin_cases i <;> norm_num [w, sol]⟩, ?_⟩
      rintro v ⟨(rfl | rfl | rfl), hsec⟩
      · have h0 := hsec 0; norm_num [w] at h0
      · norm_num [w, sol, shiftedWeightedObj]
      · exact le_rfl
    · refine ⟨⟨by simp [S, sol], fun i ↦ by fin_cases i <;> norm_num [w, sol]⟩, ?_⟩
      rintro v ⟨(rfl | rfl | rfl), hsec⟩
      · have h0 := hsec 0; norm_num [w] at h0
      · have h0 := hsec 1; norm_num [w] at h0
      · exact le_rfl
  · intro j hdom
    fin_cases j
    · have h0 := hdom 0; norm_num [sol] at h0
    · have h2 := hdom 2; norm_num [sol] at h2
    · have h2 := hdom 2; norm_num [sol] at h2
  · intro hW
    refine hW.not_stronglyDominates (u := ![2, 7 / 2, 1 / 2]) (by simp [S]) fun i ↦ ?_
    fin_cases i <;> norm_num [sol]
  · norm_num [w, sol, shiftedWeightedObj]

/-- Weighted-constraint scalarization with `zStar = 0` strictly recovers the non-scalarizable
Pareto optimum `![4, 4]` on `{(1, 5), (5, 1), (4, 4)}` at `w = ![1 / 2, 1 / 2]`. -/
theorem isShiftedWeightedConstraintOpt_nonscalarizable_fin_two :
    ∃ w ∈ posSimplexSet (Fin 2), ∀ k : Fin 2,
      IsShiftedWeightedConstraintOpt
          ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) w 0 id k ![4, 4] ∧
        ∀ v ∈ weightedConstraintSector
            ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) w 0 id k,
          v ≠ ![4, 4] →
          shiftedWeightedObj w 0 id k ![4, 4] < shiftedWeightedObj w 0 id k v :=
  exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isEfficient
    isEfficient_nonscalarizable_fin_two fun u hu i ↦ by
      rcases hu with rfl | rfl | rfl <;> fin_cases i <;> norm_num

/-- Weighted-constraint scalarization with `zStar = ![-1, -1]` strictly captures every point
`t ∈ [0, 1]` on the continuous non-convex parabolic arc `s ↦ ![s, 1 - s ^ 2]`. -/
theorem isShiftedWeightedConstraintOpt_parabola_arc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w ∈ posSimplexSet (Fin 2), ∀ k : Fin 2,
      IsShiftedWeightedConstraintOpt (Set.Icc (0 : ℝ) 1) w ![-1, -1]
          (fun s : ℝ ↦ ![s, 1 - s ^ 2]) k t ∧
        ∀ s ∈ weightedConstraintSector (Set.Icc (0 : ℝ) 1) w ![-1, -1]
          (fun r : ℝ ↦ ![r, 1 - r ^ 2]) k, s ≠ t →
          shiftedWeightedObj w ![-1, -1] (fun r : ℝ ↦ ![r, 1 - r ^ 2]) k t <
            shiftedWeightedObj w ![-1, -1] (fun r : ℝ ↦ ![r, 1 - r ^ 2]) k s := by
  have hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 2, (![-1, -1] : Fin 2 → ℝ) i < ![s, 1 - s ^ 2] i :=
    fun s hs i ↦ by
      fin_cases i
      · simp; linarith [hs.1]
      · simp; nlinarith [hs.1, hs.2]
  obtain ⟨w, hw, hall⟩ := exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isEfficient
    (isEfficient_parabola_arc ht) hz
  refine ⟨w, hw, fun k ↦ ⟨(hall k).1, fun s hs hst ↦ (hall k).2 s hs ?_⟩⟩
  intro heq
  exact hst (congrFun heq 0)

end Counterexamples

end Multiobjective

section

open Multiobjective

namespace PaperLib.Multiobjective

/-- Weighted-constraint scalarization with `zStar = 0` strictly recovers every Pareto-efficient
point `u ∈ {(1, 5), (5, 1), (4, 4)}` across all sectors for explicit positive simplex weights. -/
theorem isShiftedWeightedConstraintOpt_nonscalarizable_fin_two_all :
    ∀ u ∈ ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)),
      IsEfficient ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id u ∧
        ∃ w ∈ posSimplexSet (Fin 2), ∀ k : Fin 2,
          IsShiftedWeightedConstraintOpt
              ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) w 0 id k u ∧
            ∀ v ∈ weightedConstraintSector
                ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) w 0 id k,
              v ≠ u → shiftedWeightedObj w 0 id k u < shiftedWeightedObj w 0 id k v := by
  let S : Set (Fin 2 → ℝ) := {![1, 5], ![5, 1], ![4, 4]}
  have hz : ∀ x ∈ S, ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < x i := fun x hx i ↦ by
    rcases hx with rfl | rfl | rfl <;> fin_cases i <;> norm_num
  have hEff_all : ∀ u ∈ S, IsEfficient S id u := by
    intro u hu
    refine isEfficient_iff_eq_of_le.mpr ⟨hu, fun v hv hle ↦ ?_⟩
    have h01 : v 0 ≤ u 0 ∧ v 1 ≤ u 1 := ⟨hle 0, hle 1⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | rfl | norm_num at h01
  intro u hu
  exact ⟨hEff_all u hu, exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isEfficient
    (hEff_all u hu) hz⟩

end PaperLib.Multiobjective

end
