/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.EpsilonConstraint
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Data.EReal.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Ehrgott's External Stability Theorem and Ideal Points on Compact Sets

This module develops Ehrgott's external stability (domination) theorem on compact feasible sets
with extended-real infimum invariance, together with ideal and anti-ideal (utopia) coordinate bounds
in `namespace Multiobjective` (part of PaperLib). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Ehrgott's external stability theorem and infimum invariance**: compact domination
  `Multiobjective.exists_isEfficient_le_of_isCompact`, Pareto-set nonemptiness
  `Multiobjective.nonempty_paretoSet_of_isCompact`, monotone complete-lattice infimum invariance
  `Multiobjective.iInf_paretoSet_eq_iInf_of_monotone`, nonnegative weighted-sum `EReal` infimum
  invariance `Multiobjective.iInf_weightedObj_paretoSet_eq`, and `ε`-constrained coordinate
  `EReal` infimum invariance `Multiobjective.iInf_epsilonConstraintSet_paretoSet_eq`.
- **Ideal and anti-ideal points**: `Multiobjective.idealPoint` and `Multiobjective.antiIdealPoint`
  on `Set (ι → ℝ)`, guarded coordinate bounds (`Multiobjective.idealPoint_le_of_mem`,
  `Multiobjective.le_antiIdealPoint_of_mem`, `Multiobjective.idealPoint_le_antiIdealPoint`),
  coordinatewise attainment on nonempty compact sets
  (`Multiobjective.exists_mem_eq_idealPoint_coord`,
  `Multiobjective.exists_mem_eq_antiIdealPoint_coord`), subset monotonicity
  (`Multiobjective.idealPoint_anti`, `Multiobjective.antiIdealPoint_mono`), the two-stage
  minimax-min sandwich inequality (`Multiobjective.idealPoint_le_iSup_iInf_and_le_antiIdealPoint`),
  compactness sharpness (`Multiobjective.paretoSet_Ioo_linear_eq_empty`,
  `Multiobjective.exists_not_externalStability_noncompact`), and planar segment benchmarks
  (`Multiobjective.planarSegment`, `Multiobjective.idealPoint_planarSegment`,
  `Multiobjective.antiIdealPoint_planarSegment`).

## Main definitions

* `Multiobjective.idealPoint`: coordinatewise infimum vector of a subset `A : Set (ι → ℝ)`.
* `Multiobjective.antiIdealPoint`: coordinatewise supremum vector of `A : Set (ι → ℝ)`.
* `Multiobjective.planarSegment`: compact planar trade-off segment
  `{(1 + t, 4 - 2 * t) | t ∈ [0, 1]}` in `Fin 2 → ℝ`.

## Main results

* `Multiobjective.exists_isEfficient_le_of_isCompact`,
  `Multiobjective.nonempty_paretoSet_of_isCompact`: Ehrgott's external stability (domination)
  theorem and Pareto-set nonemptiness on compact sets with finitely many continuous objectives.
* `Multiobjective.iInf_paretoSet_eq_iInf_of_monotone`,
  `Multiobjective.iInf_weightedObj_paretoSet_eq`,
  `Multiobjective.epsilonConstraintSet_paretoSet_eq`,
  `Multiobjective.iInf_epsilonConstraintSet_paretoSet_eq`: complete-lattice, nonnegative
  weighted-sum `EReal`, and `ε`-constraint infimum invariance under Pareto reduction.
* `Multiobjective.idealPoint_le_of_mem`, `Multiobjective.le_antiIdealPoint_of_mem`,
  `Multiobjective.idealPoint_le_antiIdealPoint`, `Multiobjective.idealPoint_le_of_isCompact`,
  `Multiobjective.le_antiIdealPoint_of_isCompact`,
  `Multiobjective.idealPoint_le_antiIdealPoint_of_isCompact`: guarded and compact coordinatewise
  bounds between ideal and anti-ideal points.
* `Multiobjective.exists_mem_eq_idealPoint_coord`,
  `Multiobjective.exists_mem_eq_antiIdealPoint_coord`, `Multiobjective.idealPoint_anti`,
  `Multiobjective.antiIdealPoint_mono`,
  `Multiobjective.idealPoint_le_iSup_iInf_and_le_antiIdealPoint`: coordinatewise compact
  attainment, subset monotonicity, and two-stage minimax-min sandwich bounds.
* `Multiobjective.paretoSet_Ioo_linear_eq_empty`,
  `Multiobjective.exists_not_externalStability_noncompact`,
  `Multiobjective.idealPoint_planarSegment`, `Multiobjective.antiIdealPoint_planarSegment`,
  `Multiobjective.idealPoint_notMem_and_antiIdealPoint_notMem_planarSegment`: compactness sharpness
  and planar segment separation witnesses.

## References

* M. Ehrgott, *Multicriteria Optimization*, 2nd ed., Springer, Berlin, 2005, Ch. 2 & Ch. 4.
* K. Miettinen, *Nonlinear Multiobjective Optimization*, Kluwer Academic Publishers, Boston, 1999,
  Ch. 2–3.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 4, Section 4.7, doi:10.1017/CBO9780511804441, ISBN 978-0-521-83378-3.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, Ch. 1–2, doi:10.1017/CBO9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Jan Schwientek, Katrin Teichert, et
  al., *Multicriteria Adjustable Robustness*, arXiv:2406.07959 (2024) (source licensed under CC
  BY 4.0).

## Tags

multiobjective optimization, external stability, Pareto efficiency, ideal point, anti-ideal point,
epsilon-constraint
-/

public section

namespace Multiobjective

open PaperLib.Optimization.Multiobjective (epsilonConstraintSet
  epsilonConstraintSet_mono_of_forall_ne isEfficient_epsilonConstraintSet_iff
  mem_epsilonConstraintSet_iff)

/-! ### Ehrgott's external stability theorem on compact sets -/

section ExternalStability

/-- Compactness of the lower objective section `{u ∈ S | J u ≤ z}` when `S` is compact and every
coordinate `J · i` is continuous on `S` (without separation assumptions on `U`). -/
private lemma isCompact_lowerSection {U ι : Type*} [TopologicalSpace U] {S : Set U}
    {J : U → ι → ℝ} (hS : IsCompact S) (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S)
    (z : ι → ℝ) : IsCompact {u ∈ S | J u ≤ z} := by
  have hsub : ∀ i : ι,
      ∃ C : Set U, IsClosed C ∧ (fun u ↦ J u i) ⁻¹' Set.Iic (z i) ∩ S = C ∩ S :=
    fun i ↦ continuousOn_iff_isClosed.mp (hJ i) (Set.Iic (z i)) isClosed_Iic
  choose C hC_closed hC_eq using hsub
  have heq : {u ∈ S | J u ≤ z} = S ∩ ⋂ i, C i := by
    ext u
    simp only [Set.mem_ofPred_eq, Pi.le_def, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨huS, hle⟩ ↦ ⟨huS, fun i ↦ ?_⟩, fun ⟨huS, hC⟩ ↦ ⟨huS, fun i ↦ ?_⟩⟩
    · have hmem : u ∈ (fun v ↦ J v i) ⁻¹' Set.Iic (z i) ∩ S := ⟨hle i, huS⟩
      rw [hC_eq i] at hmem
      exact hmem.1
    · have hmem : u ∈ C i ∩ S := ⟨hC i, huS⟩
      rw [← hC_eq i] at hmem
      exact hmem.1
  rw [heq]
  exact hS.inter_right (isClosed_iInter hC_closed)

private lemma continuousOn_finset_sum_fun {U ι : Type*} [TopologicalSpace U] {S : Set U}
    (s : Finset ι) {f : ι → U → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun u ↦ ∑ i ∈ s, f i u) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i t hi ih =>
    have hsum : (fun u ↦ ∑ j ∈ insert i t, f j u) = fun u ↦ f i u + ∑ j ∈ t, f j u := by
      ext u; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Ehrgott's external stability (domination) theorem**: if `S : Set U` is compact, `ι` is
finite, and each coordinate `J · i` is continuous on `S`, then for every feasible point `u₀ ∈ S`
there exists a Pareto-efficient point `uStar ∈ paretoSet S J` with `J uStar ≤ J u₀`. -/
theorem exists_isEfficient_le_of_isCompact {U ι : Type*} [TopologicalSpace U] [Finite ι]
    {S : Set U} {J : U → ι → ℝ} (hS : IsCompact S)
    (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) {u₀ : U} (hu₀ : u₀ ∈ S) :
    ∃ uStar ∈ paretoSet S J, J uStar ≤ J u₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let K : Set U := {u ∈ S | J u ≤ J u₀}
  have hK_compact : IsCompact K := isCompact_lowerSection hS hJ (J u₀)
  have hK_nonempty : K.Nonempty := ⟨u₀, hu₀, le_rfl⟩
  have hsum_cont : ContinuousOn (fun u ↦ ∑ i, J u i) K :=
    (continuousOn_finset_sum_fun Finset.univ fun i _ ↦ hJ i).mono fun _ hu ↦ hu.1
  obtain ⟨uStar, huStarK, hmin⟩ := hK_compact.exists_isMinOn hK_nonempty hsum_cont
  refine ⟨uStar, mem_paretoSet_iff.mpr ⟨huStarK.1, fun u huS hlt ↦ ?_⟩, huStarK.2⟩
  have huK : u ∈ K := ⟨huS, hlt.le.trans huStarK.2⟩
  obtain ⟨hle, i₁, hi₁⟩ := Pi.lt_def.mp hlt
  have hsum_lt : ∑ i, J u i < ∑ i, J uStar i :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₁, Finset.mem_univ i₁, hi₁⟩
  exact not_lt_of_ge (hmin huK) hsum_lt

/-- Nonemptiness of `paretoSet S J` on any nonempty compact feasible set `S` with finitely many
continuous coordinate objectives. -/
theorem nonempty_paretoSet_of_isCompact {U ι : Type*} [TopologicalSpace U] [Finite ι]
    {S : Set U} {J : U → ι → ℝ} (hS : IsCompact S) (hne : S.Nonempty)
    (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) :
    (paretoSet S J).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨uStar, huStar, -⟩ := exists_isEfficient_le_of_isCompact hS hJ hu₀
  exact ⟨uStar, huStar⟩

/-- Infimum invariance under external stability: on a compact feasible set `S` with finitely many
continuous coordinate objectives, the complete-lattice infimum of `φ (J u)` over `paretoSet S J`
equals its infimum over `S` for every monotone map `φ : (ι → ℝ) → β`. -/
theorem iInf_paretoSet_eq_iInf_of_monotone {U ι β : Type*} [TopologicalSpace U] [Finite ι]
    [CompleteLattice β] {S : Set U} {J : U → ι → ℝ} (hS : IsCompact S)
    (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) {φ : (ι → ℝ) → β} (hφ : Monotone φ) :
    (⨅ u ∈ paretoSet S J, φ (J u)) = (⨅ u ∈ S, φ (J u)) := by
  apply le_antisymm
  · refine le_iInf₂ fun u₀ hu₀ ↦ ?_
    obtain ⟨uStar, huStar, hle⟩ := exists_isEfficient_le_of_isCompact hS hJ hu₀
    exact iInf₂_le_of_le uStar huStar (hφ hle)
  · exact biInf_mono (paretoSet_subset S J)

/-- Extended-real weighted-sum infimum invariance: for nonnegative weights `w : ι → ℝ`, replacing a
compact feasible set `S` by `paretoSet S J` preserves the `EReal` infimum of `weightedObj w J`. -/
theorem iInf_weightedObj_paretoSet_eq {U ι : Type*} [TopologicalSpace U] [Fintype ι]
    {S : Set U} {J : U → ι → ℝ} (hS : IsCompact S)
    (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (⨅ u ∈ paretoSet S J, (weightedObj w J u : EReal)) =
      (⨅ u ∈ S, (weightedObj w J u : EReal)) := by
  have hmono : Monotone (fun y : ι → ℝ ↦ ((∑ i, w i * y i : ℝ) : EReal)) := fun y z hyz ↦
    EReal.coe_le_coe_iff.mpr
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hyz i) (hw i))
  simpa only [weightedObj_apply] using iInf_paretoSet_eq_iInf_of_monotone hS hJ hmono

/-- Commutation of `epsilonConstraintSet` and `paretoSet` for real-valued objectives: restricting
`paretoSet S J` by off-`i₀` upper thresholds `ε` coincides with the Pareto set of
`epsilonConstraintSet S J i₀ ε`. -/
theorem epsilonConstraintSet_paretoSet_eq {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (i₀ : ι)
    (ε : ι → ℝ) :
    epsilonConstraintSet (paretoSet S J) J i₀ ε =
      paretoSet (epsilonConstraintSet S J i₀ ε) J := by
  ext u
  simp only [mem_epsilonConstraintSet_iff, mem_paretoSet_iff]
  constructor
  · rintro ⟨heff, hε⟩
    exact (isEfficient_epsilonConstraintSet_iff ⟨heff.mem, hε⟩).mpr heff
  · intro heff
    exact ⟨(isEfficient_epsilonConstraintSet_iff heff.mem).mp heff, heff.mem.2⟩

/-- Extended-real `ε`-constrained coordinate infimum invariance: on a compact feasible set `S` with
finitely many continuous coordinate objectives, replacing `S` by `paretoSet S J` inside
`epsilonConstraintSet · J i₀ ε` preserves the `EReal` infimum of `J · i₀`. -/
theorem iInf_epsilonConstraintSet_paretoSet_eq {U ι : Type*} [TopologicalSpace U] [Finite ι]
    {S : Set U} {J : U → ι → ℝ} (hS : IsCompact S)
    (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) (i₀ : ι) (ε : ι → ℝ) :
    (⨅ u ∈ epsilonConstraintSet (paretoSet S J) J i₀ ε, (J u i₀ : EReal)) =
      (⨅ u ∈ epsilonConstraintSet S J i₀ ε, (J u i₀ : EReal)) := by
  apply le_antisymm
  · refine le_iInf₂ fun u₀ hu₀ ↦ ?_
    obtain ⟨uStar, huStar, hle⟩ := exists_isEfficient_le_of_isCompact hS hJ hu₀.1
    have huStar_eps : uStar ∈ epsilonConstraintSet (paretoSet S J) J i₀ ε :=
      ⟨huStar, fun i hi ↦ (hle i).trans (hu₀.2 i hi)⟩
    exact iInf₂_le_of_le uStar huStar_eps (EReal.coe_le_coe_iff.mpr (hle i₀))
  · exact biInf_mono
      (epsilonConstraintSet_mono_of_forall_ne (paretoSet_subset S J) fun _ _ ↦ le_rfl)

end ExternalStability

/-! ### Ideal and anti-ideal points -/

section IdealPoints

/-- The ideal (minimization utopia) point `(inf_{a ∈ A} a i)_{i ∈ ι}` of a subset
`A : Set (ι → ℝ)`. -/
@[expose] noncomputable def idealPoint {ι : Type*} (A : Set (ι → ℝ)) : ι → ℝ :=
  fun i ↦ sInf ((fun a : ι → ℝ ↦ a i) '' A)

/-- Definitional equality for `Multiobjective.idealPoint`. -/
theorem idealPoint_def {ι : Type*} (A : Set (ι → ℝ)) :
    idealPoint A = fun i ↦ sInf ((fun a : ι → ℝ ↦ a i) '' A) := rfl

@[simp, grind =]
theorem idealPoint_apply {ι : Type*} (A : Set (ι → ℝ)) (i : ι) :
    idealPoint A i = sInf ((fun a : ι → ℝ ↦ a i) '' A) := rfl

/-- The anti-ideal (maximization ideal) point `(sup_{a ∈ A} a i)_{i ∈ ι}` of a subset
`A : Set (ι → ℝ)`. -/
@[expose] noncomputable def antiIdealPoint {ι : Type*} (A : Set (ι → ℝ)) : ι → ℝ :=
  fun i ↦ sSup ((fun a : ι → ℝ ↦ a i) '' A)

/-- Definitional equality for `Multiobjective.antiIdealPoint`. -/
theorem antiIdealPoint_def {ι : Type*} (A : Set (ι → ℝ)) :
    antiIdealPoint A = fun i ↦ sSup ((fun a : ι → ℝ ↦ a i) '' A) := rfl

@[simp, grind =]
theorem antiIdealPoint_apply {ι : Type*} (A : Set (ι → ℝ)) (i : ι) :
    antiIdealPoint A i = sSup ((fun a : ι → ℝ ↦ a i) '' A) := rfl

/-- The ideal point of a singleton `{a}` equals `a`. -/
@[simp]
theorem idealPoint_singleton {ι : Type*} (a : ι → ℝ) :
    idealPoint ({a} : Set (ι → ℝ)) = a := by
  ext i
  simp

/-- The anti-ideal point of a singleton `{a}` equals `a`. -/
@[simp]
theorem antiIdealPoint_singleton {ι : Type*} (a : ι → ℝ) :
    antiIdealPoint ({a} : Set (ι → ℝ)) = a := by
  ext i
  simp

/-- When every coordinate projection of `A` is bounded below, `idealPoint A ≤ a` for all
`a ∈ A`. -/
theorem idealPoint_le_of_mem {ι : Type*} {A : Set (ι → ℝ)}
    (hbdd : ∀ i, BddBelow ((fun x : ι → ℝ ↦ x i) '' A)) {a : ι → ℝ} (ha : a ∈ A) :
    idealPoint A ≤ a := fun i ↦ csInf_le (hbdd i) ⟨a, ha, rfl⟩

/-- When every coordinate projection of `A` is bounded above, `a ≤ antiIdealPoint A` for all
`a ∈ A`. -/
theorem le_antiIdealPoint_of_mem {ι : Type*} {A : Set (ι → ℝ)}
    (hbdd : ∀ i, BddAbove ((fun x : ι → ℝ ↦ x i) '' A)) {a : ι → ℝ} (ha : a ∈ A) :
    a ≤ antiIdealPoint A := fun i ↦ le_csSup (hbdd i) ⟨a, ha, rfl⟩

/-- On any nonempty set `A` whose coordinate projections are bounded below and above,
`idealPoint A ≤ antiIdealPoint A`. -/
theorem idealPoint_le_antiIdealPoint {ι : Type*} {A : Set (ι → ℝ)} (hne : A.Nonempty)
    (hbdd_low : ∀ i, BddBelow ((fun x : ι → ℝ ↦ x i) '' A))
    (hbdd_high : ∀ i, BddAbove ((fun x : ι → ℝ ↦ x i) '' A)) :
    idealPoint A ≤ antiIdealPoint A := by
  obtain ⟨a, ha⟩ := hne
  exact (idealPoint_le_of_mem hbdd_low ha).trans (le_antiIdealPoint_of_mem hbdd_high ha)

/-- On a compact set `A : Set (ι → ℝ)`, `idealPoint A ≤ a` for every `a ∈ A`. -/
theorem idealPoint_le_of_isCompact {ι : Type*} {A : Set (ι → ℝ)} (hA : IsCompact A)
    {a : ι → ℝ} (ha : a ∈ A) : idealPoint A ≤ a :=
  idealPoint_le_of_mem (fun i ↦ (hA.image (continuous_apply i)).bddBelow) ha

/-- On a compact set `A : Set (ι → ℝ)`, `a ≤ antiIdealPoint A` for every `a ∈ A`. -/
theorem le_antiIdealPoint_of_isCompact {ι : Type*} {A : Set (ι → ℝ)} (hA : IsCompact A)
    {a : ι → ℝ} (ha : a ∈ A) : a ≤ antiIdealPoint A :=
  le_antiIdealPoint_of_mem (fun i ↦ (hA.image (continuous_apply i)).bddAbove) ha

/-- On a nonempty compact set `A : Set (ι → ℝ)`, `idealPoint A ≤ antiIdealPoint A`. -/
theorem idealPoint_le_antiIdealPoint_of_isCompact {ι : Type*} {A : Set (ι → ℝ)}
    (hA : IsCompact A) (hne : A.Nonempty) : idealPoint A ≤ antiIdealPoint A :=
  idealPoint_le_antiIdealPoint hne
    (fun i ↦ (hA.image (continuous_apply i)).bddBelow)
    (fun i ↦ (hA.image (continuous_apply i)).bddAbove)

/-- Coordinatewise attainment of `idealPoint A`: on a nonempty compact set `A : Set (ι → ℝ)`, for
every coordinate `i : ι` there exists `a ∈ A` with `a i = idealPoint A i`. -/
theorem exists_mem_eq_idealPoint_coord {ι : Type*} {A : Set (ι → ℝ)} (hA : IsCompact A)
    (hne : A.Nonempty) (i : ι) : ∃ a ∈ A, a i = idealPoint A i := by
  have hK : IsCompact ((fun a : ι → ℝ ↦ a i) '' A) := hA.image (continuous_apply i)
  exact hK.sInf_mem (hne.image _)

/-- Coordinatewise attainment of `antiIdealPoint A`: on a nonempty compact set `A : Set (ι → ℝ)`,
for every coordinate `i : ι` there exists `a ∈ A` with `a i = antiIdealPoint A i`. -/
theorem exists_mem_eq_antiIdealPoint_coord {ι : Type*} {A : Set (ι → ℝ)} (hA : IsCompact A)
    (hne : A.Nonempty) (i : ι) : ∃ a ∈ A, a i = antiIdealPoint A i := by
  have hK : IsCompact ((fun a : ι → ℝ ↦ a i) '' A) := hA.image (continuous_apply i)
  exact hK.sSup_mem (hne.image _)

/-- Subset antitonicity of `idealPoint`: if `∅ ≠ A ⊆ B` and `B` is coordinatewise bounded below,
then `idealPoint B ≤ idealPoint A`. -/
theorem idealPoint_anti {ι : Type*} {A B : Set (ι → ℝ)} (hAB : A ⊆ B) (hne : A.Nonempty)
    (hbdd : ∀ i, BddBelow ((fun x : ι → ℝ ↦ x i) '' B)) :
    idealPoint B ≤ idealPoint A :=
  fun i ↦ csInf_le_csInf (hbdd i) (hne.image _) (Set.image_mono hAB)

/-- Subset monotonicity of `antiIdealPoint`: if `∅ ≠ A ⊆ B` and `B` is coordinatewise bounded
above, then `antiIdealPoint A ≤ antiIdealPoint B`. -/
theorem antiIdealPoint_mono {ι : Type*} {A B : Set (ι → ℝ)} (hAB : A ⊆ B) (hne : A.Nonempty)
    (hbdd : ∀ i, BddAbove ((fun x : ι → ℝ ↦ x i) '' B)) :
    antiIdealPoint A ≤ antiIdealPoint B :=
  fun i ↦ csSup_le_csSup (hbdd i) (hne.image _) (Set.image_mono hAB)

/-- Two-stage minimax-min sandwich inequality: for `A = ⋃ ω ∈ Uset, g ω '' Y ω` with `Uset`
nonempty, each `Y ω` nonempty (`ω ∈ Uset`), and `A` coordinatewise bounded below and above, the
componentwise minimax-min vector `fun i ↦ sSup ((fun ω ↦ sInf ((fun y ↦ g ω y i) '' Y ω)) '' Uset)`
is sandwiched between `idealPoint A` and `antiIdealPoint A`. -/
theorem idealPoint_le_iSup_iInf_and_le_antiIdealPoint {Ω V ι : Type*} {Uset : Set Ω}
    {Y : Ω → Set V} {g : Ω → V → ι → ℝ} (hU : Uset.Nonempty)
    (hY : ∀ ω ∈ Uset, (Y ω).Nonempty)
    (hbdd_low : ∀ i, BddBelow ((fun x : ι → ℝ ↦ x i) '' (⋃ ω ∈ Uset, g ω '' Y ω)))
    (hbdd_high : ∀ i, BddAbove ((fun x : ι → ℝ ↦ x i) '' (⋃ ω ∈ Uset, g ω '' Y ω))) :
    idealPoint (⋃ ω ∈ Uset, g ω '' Y ω) ≤
        (fun i ↦ sSup ((fun ω ↦ sInf ((fun y ↦ g ω y i) '' Y ω)) '' Uset)) ∧
      (fun i ↦ sSup ((fun ω ↦ sInf ((fun y ↦ g ω y i) '' Y ω)) '' Uset)) ≤
        antiIdealPoint (⋃ ω ∈ Uset, g ω '' Y ω) := by
  let A : Set (ι → ℝ) := ⋃ ω ∈ Uset, g ω '' Y ω
  have hsub : ∀ ω ∈ Uset, ∀ i,
      (fun y ↦ g ω y i) '' Y ω ⊆ (fun x : ι → ℝ ↦ x i) '' A := by
    rintro ω hω i _ ⟨y, hy, rfl⟩
    exact ⟨g ω y, Set.mem_biUnion hω ⟨y, hy, rfl⟩, rfl⟩
  have hinf_ge : ∀ ω ∈ Uset, ∀ i,
      idealPoint A i ≤ sInf ((fun y ↦ g ω y i) '' Y ω) := by
    intro ω hω i
    exact csInf_le_csInf (hbdd_low i) ((hY ω hω).image _) (hsub ω hω i)
  have hinf_le : ∀ ω ∈ Uset, ∀ i,
      sInf ((fun y ↦ g ω y i) '' Y ω) ≤ antiIdealPoint A i := by
    intro ω hω i
    obtain ⟨y₀, hy₀⟩ := hY ω hω
    calc sInf ((fun y ↦ g ω y i) '' Y ω)
        ≤ g ω y₀ i := csInf_le ((hbdd_low i).mono (hsub ω hω i)) ⟨y₀, hy₀, rfl⟩
      _ ≤ antiIdealPoint A i :=
        le_csSup (hbdd_high i) ⟨g ω y₀, Set.mem_biUnion hω ⟨y₀, hy₀, rfl⟩, rfl⟩
  have hH_bdd : ∀ i, BddAbove ((fun ω ↦ sInf ((fun y ↦ g ω y i) '' Y ω)) '' Uset) := by
    intro i
    refine ⟨antiIdealPoint A i, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    exact hinf_le ω hω i
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨ω₀, hω₀⟩ := hU
    exact (hinf_ge ω₀ hω₀ i).trans (le_csSup (hH_bdd i) ⟨ω₀, hω₀, rfl⟩)
  · refine csSup_le (hU.image _) ?_
    rintro _ ⟨ω, hω, rfl⟩
    exact hinf_le ω hω i

end IdealPoints

/-! ### Separation witnesses, compactness sharpness, and planar segment evaluation -/

section Witnesses

/-- On the bounded noncompact open interval `Set.Ioo (0 : ℝ) 1`, the continuous objective
`t ↦ ![t, 2 * t]` has empty Pareto set. -/
theorem paretoSet_Ioo_linear_eq_empty :
    paretoSet (Set.Ioo (0 : ℝ) 1) (fun t : ℝ ↦ ![t, 2 * t]) = ∅ := by
  ext t
  simp only [mem_paretoSet_iff, Set.mem_empty_iff_false, iff_false]
  intro heff
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := heff.mem
  have hhalf : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine heff.not_lt hhalf (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)
  · fin_cases i <;> simp <;> linarith [ht.1]
  · simp; linarith [ht.1]

/-- Sharpness counterexample showing that compactness in `exists_isEfficient_le_of_isCompact`
cannot be relaxed to boundedness: on `Set.Ioo (0 : ℝ) 1` with continuous `t ↦ ![t, 2 * t]`, `1 / 2`
is feasible yet no Pareto-efficient point dominates it. -/
theorem exists_not_externalStability_noncompact :
    ∃ (S : Set ℝ) (J : ℝ → Fin 2 → ℝ) (u₀ : ℝ),
      Bornology.IsBounded S ∧ (∀ i, ContinuousOn (fun t ↦ J t i) S) ∧ u₀ ∈ S ∧
        ¬ ∃ uStar ∈ paretoSet S J, J uStar ≤ J u₀ := by
  refine ⟨Set.Ioo 0 1, fun t ↦ ![t, 2 * t], 1 / 2, Metric.isBounded_Ioo 0 1, fun i ↦ ?_,
    by norm_num, ?_⟩
  · fin_cases i
    · exact continuous_id.continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
  · rw [paretoSet_Ioo_linear_eq_empty]
    simp

/-- The planar trade-off segment `{(1 + t, 4 - 2 * t) | t ∈ [0, 1]}` in `Fin 2 → ℝ`. -/
@[expose] def planarSegment : Set (Fin 2 → ℝ) :=
  (fun t : ℝ ↦ ![1 + t, 4 - 2 * t]) '' Set.Icc 0 1

/-- Definitional equality for `Multiobjective.planarSegment`. -/
theorem planarSegment_def :
    planarSegment = (fun t : ℝ ↦ ![1 + t, 4 - 2 * t]) '' Set.Icc 0 1 := rfl

/-- Explicit evaluation of `idealPoint planarSegment = ![1, 2]`. -/
theorem idealPoint_planarSegment : idealPoint planarSegment = ![1, 2] := by
  ext i
  fin_cases i
  · simp only [idealPoint_apply, planarSegment_def, Fin.zero_eta, Matrix.cons_val_zero]
    refine IsLeast.csInf_eq ⟨⟨![1, 4], ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [Matrix.cons_val_zero]
    linarith [ht.1]
  · simp only [idealPoint_apply, planarSegment_def, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    refine IsLeast.csInf_eq ⟨⟨![2, 2], ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [ht.2]

/-- Explicit evaluation of `antiIdealPoint planarSegment = ![2, 4]`. -/
theorem antiIdealPoint_planarSegment : antiIdealPoint planarSegment = ![2, 4] := by
  ext i
  fin_cases i
  · simp only [antiIdealPoint_apply, planarSegment_def, Fin.zero_eta, Matrix.cons_val_zero]
    refine IsGreatest.csSup_eq ⟨⟨![2, 2], ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [Matrix.cons_val_zero]
    linarith [ht.2]
  · simp only [antiIdealPoint_apply, planarSegment_def, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    refine IsGreatest.csSup_eq ⟨⟨![1, 4], ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [ht.1]

/-- Neither `idealPoint planarSegment` nor `antiIdealPoint planarSegment` belongs to
`planarSegment`, witnessing that ideal and anti-ideal points need not be feasible even on compact
convex Pareto segments. -/
theorem idealPoint_notMem_and_antiIdealPoint_notMem_planarSegment :
    idealPoint planarSegment ∉ planarSegment ∧ antiIdealPoint planarSegment ∉ planarSegment := by
  rw [idealPoint_planarSegment, antiIdealPoint_planarSegment, planarSegment_def]
  constructor
  · rintro ⟨t, -, heq⟩
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  · rintro ⟨t, -, heq⟩
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith

end Witnesses

end Multiobjective
