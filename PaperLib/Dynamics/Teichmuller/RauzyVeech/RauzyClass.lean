module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyMeasure
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Combinatorial Rauzy Classes and Simplex Lebesgue Measure Equivalence

This module formalizes combinatorial Rauzy classes `Dynamics.rauzyClass`, minimal invariant subsets,
unit-period Type-0 vertices, canonical instances on `PermPair 𝒜`, probability/finiteness instances
for `rvConeMeasure` and `rvSimplexMeasure`, and the simplex Lebesgue measures
`Dynamics.rvSimplexLebesgue` and `Dynamics.rvSimplexCoordMeasure`, together with mutual absolute
continuity (`rvSimplexMeasure_ac_rvSimplexLebesgue`, `rvSimplexLebesgue_ac_rvSimplexMeasure`) and
exact proportionality `rvSimplexLebesgue 𝒜 = |𝒜|⁻¹ • rvSimplexCoordMeasure α₀`.

## Main declarations

* `Dynamics.instFinitePermPair`, `Dynamics.instMeasurableSpacePermPair`,
  `Dynamics.instTopologicalSpacePermPair`: finiteness, discrete measurable space, and discrete
  topology on `PermPair 𝒜`.
* `Dynamics.instIsProbabilityMeasureRvConeMeasure`,
  `Dynamics.instIsProbabilityMeasureRvSimplexMeasure`,
  `Dynamics.instIsFiniteMeasureRvSimplexLebesgue`,
  `Dynamics.instIsFiniteMeasureRvSimplexCoordMeasure`: canonical probability and finiteness
  instances on the cone and simplex measures.
* `Dynamics.rvNormStep`, `Dynamics.rvNormStep_smul`, `Dynamics.rvNormStep_iterate_rvProj`,
  `Dynamics.rvNormStep_iterate_of_isInfinitelyRauzyInducible`, `Dynamics.measurable_rvNormStep`,
  `Dynamics.rvNormStep_projAction`: normalized Rauzy–Veech induction `\tilde{R}`, homogeneity,
  iterated radial formula, measurability, and projective branch transition.
* `Dynamics.rauzyClass`, `Dynamics.rauzyClass_eq_of_mem`, `Dynamics.rauzyClass_minimal_invariant`,
  `Dynamics.exists_fvPathPerm_bot_topRight_eq`: combinatorial Rauzy classes and unit-period Type-0
  vertex in every irreducible Rauzy class (`2 ≤ |𝒜|`).
* `Dynamics.rvSimplexLebesgue`, `Dynamics.rvSimplexCoordMeasure`,
  `Dynamics.rvSimplexLebesgue_eq_smul_rvSimplexCoordMeasure`,
  `Dynamics.rvSimplexMeasure_ac_rvSimplexLebesgue`,
  `Dynamics.rvSimplexLebesgue_ac_rvSimplexMeasure`: simplex Lebesgue measures and mutual absolute
  continuity with `rvSimplexMeasure 𝒜`.

## References

* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Dynamics

/-! ### 1. Instances on `PermPair` and Normalized Rauzy–Veech Induction -/

section PermPairInstances

/-- A combinatorial permutation pair on a finite alphabet takes finitely many values. -/
instance instFinitePermPair {𝒜 : Type*} [Fintype 𝒜] : Finite (PermPair 𝒜) :=
  Finite.of_injective (fun σ : PermPair 𝒜 ↦ (σ.top, σ.bot))
    fun _ _ h ↦ PermPair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Discrete measurable space on `PermPair 𝒜`. -/
instance instMeasurableSpacePermPair {𝒜 : Type*} [Fintype 𝒜] : MeasurableSpace (PermPair 𝒜) := ⊤

/-- All sets of `PermPair 𝒜` are measurable. -/
instance instDiscreteMeasurableSpacePermPair {𝒜 : Type*} [Fintype 𝒜] :
    DiscreteMeasurableSpace (PermPair 𝒜) := ⟨fun _ ↦ trivial⟩

/-- Discrete topology on `PermPair 𝒜`. -/
instance instTopologicalSpacePermPair {𝒜 : Type*} [Fintype 𝒜] : TopologicalSpace (PermPair 𝒜) := ⊥

/-- `PermPair 𝒜` carries the discrete topology. -/
instance instDiscreteTopologyPermPair {𝒜 : Type*} [Fintype 𝒜] :
    DiscreteTopology (PermPair 𝒜) := ⟨rfl⟩

end PermPairInstances

section NormalizedInduction

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Normalized Rauzy–Veech induction `\tilde{R}(π, x) = (π', rvProj x')` on
`PermPair 𝒜 × (𝒜 → ℝ)`. -/
noncomputable def rvNormStep (p : PermPair 𝒜 × (𝒜 → ℝ)) : PermPair 𝒜 × (𝒜 → ℝ) :=
  ((rauzyVeechStep p.1 p.2).1, rvProj (rauzyVeechStep p.1 p.2).2)

/-- Definitional formula for `Dynamics.rvNormStep`. -/
lemma rvNormStep_def (p : PermPair 𝒜 × (𝒜 → ℝ)) :
    rvNormStep p = ((rauzyVeechStep p.1 p.2).1, rvProj (rauzyVeechStep p.1 p.2).2) := rfl

/-- First coordinate of `rvNormStep (π, x)`. -/
@[simp, grind =] lemma rvNormStep_fst (π : PermPair 𝒜) (x : 𝒜 → ℝ) :
    (rvNormStep (π, x)).1 = (rauzyVeechStep π x).1 := rfl

/-- Second coordinate of `rvNormStep (π, x)`. -/
@[simp, grind =] lemma rvNormStep_snd (π : PermPair 𝒜) (x : 𝒜 → ℝ) :
    (rvNormStep (π, x)).2 = rvProj (rauzyVeechStep π x).2 := rfl

private lemma rvZeroLen_smul (π : PermPair 𝒜) {c : ℝ} (x : 𝒜 → ℝ) :
    rvZeroLen π (c • x) = c • rvZeroLen π x := by
  ext α; by_cases hα : α = topRightLabel π
  · subst hα; simp [rvZeroLen_topRightLabel, mul_sub]
  · simp [rvZeroLen_of_ne π _ hα]

/-- Positive scalar homogeneity of one step of Rauzy–Veech induction. -/
lemma rauzyVeechStep_smul (π : PermPair 𝒜) (x : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) :
    rauzyVeechStep π (c • x) = ((rauzyVeechStep π x).1, c • (rauzyVeechStep π x).2) := by
  have hlt_iff : (c • x) (botRightLabel π) < (c • x) (topRightLabel π) ↔
      x (botRightLabel π) < x (topRightLabel π) := by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_lt_mul_iff_right₀ hc
  rw [rauzyVeechStep_def, rauzyVeechStep_def]; dsimp only
  by_cases h : x (botRightLabel π) < x (topRightLabel π)
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' (hlt_iff.mpr h)).elim,
      ite_eq_left_iff.mpr fun h' ↦ (h' h).elim, rvZeroLen_smul]
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h (hlt_iff.mp h')).elim,
      ite_eq_right_iff.mpr fun h' ↦ (h h').elim, rvZeroLen_smul]

/-- Positive scalar homogeneity of iterated Rauzy–Veech induction. -/
theorem rauzyVeechIter_pos_smul (n : ℕ) (π : PermPair 𝒜) (x : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) :
    rauzyVeechIter n π (c • x) = (rauzyVeechPermIter n π x, c • rauzyVeechLenIter n π x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [rauzyVeechIter_succ, ih, rauzyVeechPermIter_succ, rauzyVeechLenIter_succ,
      rauzyVeechStep_smul _ _ hc]

/-- Positive scalar invariance of `IsInfinitelyRauzyInducible`. -/
lemma isInfinitelyRauzyInducible_smul_iff {π : PermPair 𝒜} {x : 𝒜 → ℝ} {c : ℝ} (hc : 0 < c) :
    IsInfinitelyRauzyInducible π (c • x) ↔ IsInfinitelyRauzyInducible π x := by
  simp only [isInfinitelyRauzyInducible_iff, isPosLengthVec_iff, Pi.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun _ ↦ mul_pos_iff_of_pos_left hc) (forall_congr' fun k ↦ ?_)
  rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, rauzyVeechIter_pos_smul k π x hc]
  dsimp only; simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_mul_left_iff, hc.ne', or_false]

/-- Invariance of `rvNormStep` under positive scaling of the length vector. -/
lemma rvNormStep_smul (π : PermPair 𝒜) (x : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) :
    rvNormStep (π, c • x) = rvNormStep (π, x) := by
  rw [rvNormStep_def, rvNormStep_def, rauzyVeechStep_smul π x hc, rvProj_smul hc]

/-- Iterating `rvNormStep` on `(π, rvProj x)` agrees with projecting iterated Rauzy–Veech
induction whenever the first `n` total lengths remain strictly positive. -/
theorem rvNormStep_iterate_rvProj {n : ℕ} {π : PermPair 𝒜} {x : 𝒜 → ℝ}
    (htot : ∀ k < n, 0 < ietTotalLength (rauzyVeechLenIter k π x)) :
    rvNormStep^[n] (π, rvProj x) =
      (rauzyVeechPermIter n π x, rvProj (rauzyVeechLenIter n π x)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hpos : 0 < (ietTotalLength (rauzyVeechLenIter k π x))⁻¹ :=
      inv_pos.mpr (htot k (Nat.lt_succ_self k))
    rw [Function.iterate_succ_apply', ih fun j hj ↦ htot j (Nat.lt_succ_of_lt hj), rvNormStep_def]
    dsimp only
    rw [rvProj_def (rauzyVeechLenIter k π x), rauzyVeechStep_smul _ _ hpos, rvProj_smul hpos]
    rfl

/-- Along any infinitely Rauzy–Veech inducible orbit starting at `(π, rvProj x)` (for irreducible
`π` and `2 ≤ |𝒜|`), `rvNormStep^[n]` matches
`(rauzyVeechPermIter n π x, rvProj (rauzyVeechLenIter n π x))`. -/
theorem rvNormStep_iterate_of_isInfinitelyRauzyInducible {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {x : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π x) (n : ℕ) :
    rvNormStep^[n] (π, rvProj x) = (rauzyVeechPermIter n π x, rvProj (rauzyVeechLenIter n π x)) :=
  rvNormStep_iterate_rvProj fun k _ ↦ (hind.isPosLengthVec hπ hm k).ietTotalLength_pos

/-- For `x ∈ rvSimplex 𝒜` infinitely Rauzy–Veech inducible at `π`, `rvNormStep^[n] (π, x)` agrees
with `(rauzyVeechPermIter n π x, rvProj (rauzyVeechLenIter n π x))` for every `n : ℕ`. -/
theorem rvNormStep_iterate_eq_of_mem_rvSimplex {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {x : 𝒜 → ℝ}
    (hx : x ∈ rvSimplex 𝒜) (hind : IsInfinitelyRauzyInducible π x) (n : ℕ) :
    rvNormStep^[n] (π, x) = (rauzyVeechPermIter n π x, rvProj (rauzyVeechLenIter n π x)) := by
  simpa [rvProj_eq_self hx] using rvNormStep_iterate_of_isInfinitelyRauzyInducible hπ hm hind n

/-- Measurability of `rvNormStep` on `PermPair 𝒜 × (𝒜 → ℝ)`. -/
theorem measurable_rvNormStep : Measurable (rvNormStep (𝒜 := 𝒜)) := by
  classical
  have hfiber : ∀ π : PermPair 𝒜, Measurable fun x : 𝒜 → ℝ ↦ rvNormStep (π, x) := fun π ↦ by
    let S : Set (𝒜 → ℝ) := {x | x (botRightLabel π) < x (topRightLabel π)}
    have hzero : ∀ ρ : PermPair 𝒜, Measurable (rvZeroLen ρ) := fun ρ ↦
      measurable_pi_iff.mpr fun α ↦ by
        by_cases hα : α = topRightLabel ρ
        · subst hα; simp_rw [rvZeroLen_topRightLabel]
          exact (measurable_pi_apply _).sub (measurable_pi_apply _)
        · simp_rw [rvZeroLen_of_ne ρ _ hα]; exact measurable_pi_apply α
    have heq : (fun x : 𝒜 → ℝ ↦ rvNormStep (π, x)) =
        S.piecewise (fun x ↦ (rvZeroPerm π, rvProj (rvZeroLen π x)))
          (fun x ↦ ((rvZeroPerm π.swap).swap, rvProj (rvZeroLen π.swap x))) := by
      funext x; by_cases hx : x ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ hx, rvNormStep_def, rauzyVeechStep_of_typeZero hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx, rvNormStep_def, rauzyVeechStep_def]
        dsimp only
        have hnot : ¬ x (botRightLabel π) < x (topRightLabel π) := hx
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
    rw [heq]
    exact Measurable.piecewise
      (isOpen_lt (continuous_apply (botRightLabel π))
        (continuous_apply (topRightLabel π))).measurableSet
      (measurable_const.prodMk (measurable_rvProj.comp (hzero π)))
      (measurable_const.prodMk (measurable_rvProj.comp (hzero π.swap)))
  intro A hA
  have hpre : rvNormStep ⁻¹' A =
      ⋃ π : PermPair 𝒜, ({π} : Set (PermPair 𝒜)) ×ˢ ((fun x ↦ rvNormStep (π, x)) ⁻¹' A) := by
    ext ⟨π, x⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun π ↦ (MeasurableSet.singleton π).prod (hfiber π hA)

private lemma rvNormStep_stepMat {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (t : Bool) {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    rvNormStep (π, rvProj ((fvStepMat t π).map (Int.cast : ℤ → ℝ) *ᵥ x)) =
      (fvStepPerm t π, rvProj x) := by
  classical
  set y : 𝒜 → ℝ := (fvStepMat t π).map (Int.cast : ℤ → ℝ) *ᵥ x
  have hne := hπ.topRightLabel_ne_botRightLabel hm
  have hy_coord : ∀ α : 𝒜,
      y α = x α + if α = fvStepWinner t π then x (fvStepLoser t π) else 0 := fun α ↦ by
    rw [show y α = ((elemAddMat (fvStepWinner t π) (fvStepLoser t π)).map
        (Int.cast : ℤ → ℝ) *ᵥ x) α by simp [y, fvStepMat_def], elemAddMat_mulVec]
  have hy_pos : IsPosLengthVec y := fun α ↦ by
    rw [hy_coord α]; split_ifs <;> linarith [hx α, hx (fvStepLoser t π)]
  have hlt : y (fvStepLoser t π) < y (fvStepWinner t π) := by
    have hwl : fvStepWinner t π ≠ fvStepLoser t π := by cases t <;> [exact hne; exact hne.symm]
    rw [hy_coord (fvStepLoser t π), hy_coord (fvStepWinner t π)]
    simp [hwl.symm, hx (fvStepWinner t π)]
  have hlen_upd : rvZeroLen (if t then π.swap else π) y = x := by
    ext α; by_cases hα : α = fvStepWinner t π
    · subst hα; cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, fvStepWinner_false, rvZeroLen_topRightLabel]
        rw [hy_coord (topRightLabel π), hy_coord (botRightLabel π)]; simp [hne.symm]
      · simp only [↓reduceIte, fvStepWinner_true]
        have h0 := rvZeroLen_topRightLabel π.swap y
        simp only [topRightLabel_swap, botRightLabel_swap] at h0
        rw [h0, hy_coord (botRightLabel π), hy_coord (topRightLabel π)]; simp [hne]
    · cases t
      · simp only [fvStepWinner_false] at hα; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [rvZeroLen_of_ne π y hα, hy_coord α]; simp [fvStepWinner_false, hα]
      · simp only [fvStepWinner_true] at hα; simp only [↓reduceIte]
        rw [rvZeroLen_of_ne π.swap y (by simpa using hα), hy_coord α]; simp [fvStepWinner_true, hα]
  have hstep_eq : rauzyVeechStep π y = (fvStepPerm t π, x) := by
    cases t
    · rw [rauzyVeechStep_of_typeZero hlt, fvStepPerm_false]
      exact Prod.ext rfl (by simpa using hlen_upd)
    · rw [rauzyVeechStep_of_typeOne hlt, fvStepPerm_true]
      exact Prod.ext rfl (by simpa using hlen_upd)
  rw [rvProj_def y, rvNormStep_smul π y (inv_pos.mpr (ietTotalLength_pos_of_pos hy_pos)),
    rvNormStep_def, hstep_eq]

/-- Projective branch inversion under `rvNormStep`: following `γ.length` normalized steps from
`(π, rvProjAction (rvPathMatReal γ π) x)` lands at `(fvPathPerm γ π, rvProj x)`. -/
theorem rvNormStep_projAction {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    rvNormStep^[γ.length] (π, rvProjAction (rvPathMatReal γ π) x) =
      (fvPathPerm γ π, rvProj x) := by
  classical
  induction γ generalizing π with
  | nil =>
    have h1 : rvPathMatReal ([] : List Bool) π = 1 := by
      rw [rvPathMatReal_def, fvPathMat_nil]; ext i j; simp [Matrix.one_apply]
    simp [rvProjAction_def, h1]
  | cons t γ ih =>
    have hπ1 := isIrred_fvStepPerm hπ hm t
    set x₁ : 𝒜 → ℝ := rvPathMatReal γ (fvStepPerm t π) *ᵥ x
    have hx₁ : IsPosLengthVec x₁ := (rvIter_of_mulVec_rvPathMat hπ1 hm γ hx).1
    have hmat : rvPathMatReal (t :: γ) π =
        (fvStepMat t π).map (Int.cast : ℤ → ℝ) * rvPathMatReal γ (fvStepPerm t π) := by
      rw [rvPathMatReal_def, fvPathMat_cons]; ext i j; simp [rvPathMatReal_def, Matrix.mul_apply]
    have hproj_eq : rvProjAction (rvPathMatReal (t :: γ) π) x =
        rvProj ((fvStepMat t π).map (Int.cast : ℤ → ℝ) *ᵥ x₁) := by
      rw [rvProjAction_def, hmat, ← Matrix.mulVec_mulVec]
    rw [List.length_cons, Function.iterate_succ_apply, hproj_eq, rvNormStep_stepMat hπ hm t hx₁,
      show rvProj x₁ = rvProjAction (rvPathMatReal γ (fvStepPerm t π)) x from rfl, ih hπ1,
      fvPathPerm_cons]

end NormalizedInduction

/-! ### 2. Combinatorial Rauzy Classes -/

section RauzyClasses

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- The combinatorial Rauzy class of `π`, consisting of all permutation pairs reachable from `π`
along finite combinatorial Rauzy paths. -/
def rauzyClass (π : PermPair 𝒜) : Set (PermPair 𝒜) :=
  {π' : PermPair 𝒜 | ∃ γ : List Bool, fvPathPerm γ π = π'}

/-- Definitional characterization of `Dynamics.rauzyClass`. -/
lemma rauzyClass_def (π : PermPair 𝒜) :
    rauzyClass π = {π' : PermPair 𝒜 | ∃ γ : List Bool, fvPathPerm γ π = π'} := rfl

/-- Membership characterization for `Dynamics.rauzyClass`. -/
@[simp, grind =] lemma mem_rauzyClass_iff {π π' : PermPair 𝒜} :
    π' ∈ rauzyClass π ↔ ∃ γ : List Bool, fvPathPerm γ π = π' := Iff.rfl

/-- Every permutation pair lies in its own Rauzy class. -/
lemma mem_rauzyClass_self (π : PermPair 𝒜) : π ∈ rauzyClass π :=
  ⟨[], fvPathPerm_nil π⟩

/-- Every Rauzy class is nonempty. -/
lemma rauzyClass_nonempty (π : PermPair 𝒜) : (rauzyClass π).Nonempty := ⟨π, mem_rauzyClass_self π⟩

/-- Every permutation pair in the Rauzy class of an irreducible pair (`2 ≤ |𝒜|`) is
irreducible. -/
theorem isIrreduciblePermPair_of_mem_rauzyClass {π π' : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (hmem : π' ∈ rauzyClass π) :
    IsIrreduciblePermPair π' := by
  obtain ⟨γ, rfl⟩ := hmem; exact isIrred_fvPathPerm hπ hm γ

/-- A Rauzy class is closed under single combinatorial steps `fvStepPerm t`. -/
lemma fvStepPerm_mem_rauzyClass {π π' : PermPair 𝒜} (hmem : π' ∈ rauzyClass π) (t : Bool) :
    fvStepPerm t π' ∈ rauzyClass π := by
  obtain ⟨γ, rfl⟩ := hmem
  exact ⟨γ ++ [t], by rw [fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil]⟩

/-- A Rauzy class is closed under finite combinatorial paths `fvPathPerm γ`. -/
lemma fvPathPerm_mem_rauzyClass {π π' : PermPair 𝒜} (hmem : π' ∈ rauzyClass π)
    (γ : List Bool) : fvPathPerm γ π' ∈ rauzyClass π := by
  obtain ⟨η, rfl⟩ := hmem; exact ⟨η ++ γ, fvPathPerm_append η γ π⟩

/-- A Rauzy class is invariant under the permutation update of `rauzyVeechStep`. -/
lemma rauzyVeechStep_fst_mem_rauzyClass {π π' : PermPair 𝒜}
    (hmem : π' ∈ rauzyClass π) (x : 𝒜 → ℝ) : (rauzyVeechStep π' x).1 ∈ rauzyClass π := by
  classical
  rw [rauzyVeechStep_def]; dsimp only
  split_ifs
  · exact fvStepPerm_mem_rauzyClass hmem false
  · exact fvStepPerm_mem_rauzyClass hmem true

/-- A Rauzy class is invariant under the permutation update of `rvNormStep`. -/
lemma rvNormStep_fst_mem_rauzyClass {π π' : PermPair 𝒜}
    (hmem : π' ∈ rauzyClass π) (x : 𝒜 → ℝ) : (rvNormStep (π', x)).1 ∈ rauzyClass π :=
  rauzyVeechStep_fst_mem_rauzyClass hmem x

/-- Symmetry of reachability on irreducible Rauzy classes (`2 ≤ |𝒜|`): any `π' ∈ rauzyClass π`
returns to `π` along some finite path. -/
theorem exists_fvPathPerm_eq_of_mem_rauzyClass {π π' : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (hmem : π' ∈ rauzyClass π) :
    ∃ η : List Bool, fvPathPerm η π' = π := by
  obtain ⟨γ, rfl⟩ := hmem; obtain ⟨η, hη⟩ := exists_rvReturnPath hπ hm γ
  exact ⟨η, by rwa [← fvPathPerm_append]⟩

/-- Equivalence relation property: if `π' ∈ rauzyClass π` for irreducible `π` (`2 ≤ |𝒜|`), then
`rauzyClass π' = rauzyClass π`. -/
theorem rauzyClass_eq_of_mem {π π' : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (hmem : π' ∈ rauzyClass π) :
    rauzyClass π' = rauzyClass π := by
  refine Subset.antisymm (fun σ ⟨η, hη⟩ ↦ hη ▸ fvPathPerm_mem_rauzyClass hmem η) ?_
  obtain ⟨γ₁, hγ₁⟩ := exists_fvPathPerm_eq_of_mem_rauzyClass hπ hm hmem
  rintro σ ⟨γ₂, rfl⟩; exact ⟨γ₁ ++ γ₂, by rw [fvPathPerm_append, hγ₁]⟩

/-- Every Rauzy class is finite. -/
lemma finite_rauzyClass (π : PermPair 𝒜) : (rauzyClass π).Finite := Set.toFinite _

/-- Every Rauzy class is measurable. -/
lemma measurableSet_rauzyClass (π : PermPair 𝒜) : MeasurableSet (rauzyClass π) :=
  MeasurableSet.of_discrete

/-- **Minimality of Rauzy classes**: any nonempty `fvStepPerm`-invariant subset `S ⊆ rauzyClass π`
(for irreducible `π` with `2 ≤ |𝒜|`) equals `rauzyClass π`. -/
theorem rauzyClass_minimal_invariant {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {S : Set (PermPair 𝒜)} (hne : S.Nonempty)
    (hsub : S ⊆ rauzyClass π) (hinv : ∀ π' ∈ S, ∀ t : Bool, fvStepPerm t π' ∈ S) :
    S = rauzyClass π := by
  obtain ⟨π₁, hπ₁⟩ := hne
  have hpath : ∀ (γ : List Bool) (ρ : PermPair 𝒜), ρ ∈ S → fvPathPerm γ ρ ∈ S := fun γ ↦ by
    induction γ with
    | nil => exact fun _ h ↦ h
    | cons t γ ih => exact fun ρ hρ ↦ ih (fvStepPerm t ρ) (hinv ρ hρ t)
  refine Subset.antisymm hsub ?_
  rw [← rauzyClass_eq_of_mem hπ hm (hsub hπ₁)]
  rintro σ ⟨γ, rfl⟩; exact hpath γ π₁ hπ₁

/-- Every irreducible permutation pair `π` (`2 ≤ |𝒜|`) admits a finite path to some `π*` in its
Rauzy class whose rightmost top label sits at bottom position `|𝒜| - 2` (so Type-0 steps have
period `1` at `π*`). -/
theorem exists_fvPathPerm_bot_topRight_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    ∃ σ : List Bool,
      ((fvPathPerm σ π).bot (topRightLabel (fvPathPerm σ π)) : ℕ) = Fintype.card 𝒜 - 2 := by
  have hind : ∀ (m : ℕ) (ρ : PermPair 𝒜), IsIrreduciblePermPair ρ →
      (ρ.top (botRightLabel ρ) : ℕ) = m →
      ∃ σ : List Bool,
        ((fvPathPerm σ ρ).bot (topRightLabel (fvPathPerm σ ρ)) : ℕ) = Fintype.card 𝒜 - 2 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ρ hρ hm_eq
      set a := topRightLabel ρ; set b := botRightLabel ρ
      have ha_lt : (ρ.bot a : ℕ) < Fintype.card 𝒜 - 1 :=
        bot_lt_card_sub_one_iff.mpr (hρ.topRightLabel_ne_botRightLabel hm)
      by_cases ha_eq : (ρ.bot a : ℕ) = Fintype.card 𝒜 - 2
      · exact ⟨[], ha_eq⟩
      · have ha_lt2 : (ρ.bot a : ℕ) < Fintype.card 𝒜 - 2 := by omega
        let y : 𝒜 := ρ.bot.symm ⟨Fintype.card 𝒜 - 2, by omega⟩
        have hy_bot : (ρ.bot y : ℕ) = Fintype.card 𝒜 - 2 := by simp [y]
        have hya : y ≠ a := fun h ↦ by dsimp only [a] at ha_lt2; rw [h] at hy_bot; omega
        have hyb : y ≠ b := fun h ↦ by
          have hb_last : (ρ.bot b : ℕ) = Fintype.card 𝒜 - 1 := coe_bot_botRightLabel ρ
          rw [← h, hy_bot] at hb_last; omega
        have htop_ne : (ρ.top y : ℕ) ≠ (ρ.top b : ℕ) := fun h ↦ hyb (ρ.top.injective (Fin.ext h))
        rcases lt_or_gt_of_ne htop_ne with hlt | hgt
        · let ρ' := fvStepPerm false ρ
          have hy_bot' : (ρ'.bot y : ℕ) = Fintype.card 𝒜 - 1 := by
            change ((rvZeroPerm ρ).bot y : ℕ) = Fintype.card 𝒜 - 1
            have hlt_y : (ρ.bot (topRightLabel ρ) : ℕ) < (ρ.bot y : ℕ) := by
              change (ρ.bot a : ℕ) < (ρ.bot y : ℕ)
              omega
            rw [rvZeroPerm_bot_apply, coe_rvCycle_of_gt_of_lt hlt_y (by omega)]
            omega
          have hb' : botRightLabel ρ' = y := (bot_eq_botRightLabel_iff.mpr hy_bot').symm
          obtain ⟨σ', hσ'⟩ := ih (ρ.top y : ℕ) (by omega) ρ'
            (isIrred_fvStepPerm hρ hm false) (by rw [hb']; rfl)
          exact ⟨false :: σ', hσ'⟩
        · let k : ℕ := Fintype.card 𝒜 - 1 - (ρ.top y : ℕ)
          have hsw := rvPathPerm_swap (List.replicate k false) ρ.swap
          rw [PermPair.swap_swap, show (List.replicate k false).map (!·) = List.replicate k true by
            simp] at hsw
          have hbot_eq : (fvPathPerm (List.replicate k true) ρ).bot = ρ.bot := by
            rw [hsw]; exact (rvPathPerm_replicate_false_apply ρ.swap k).1
          have htop_y : ((fvPathPerm (List.replicate k true) ρ).top y : ℕ) =
              Fintype.card 𝒜 - 1 := by
            rw [show (fvPathPerm (List.replicate k true) ρ).top y =
              (fvPathPerm (List.replicate k false) ρ.swap).bot y from by rw [hsw]; rfl,
              (rvPathPerm_replicate_false_apply ρ.swap k).2, rvCycle_iterate_apply]
            have htopR_sw : (topRightLabel ρ.swap) = b := rfl
            have hbot_top_eq : (ρ.swap.bot (topRightLabel ρ.swap) : ℕ) = (ρ.top b : ℕ) := rfl
            have hbot_y_eq : (ρ.swap.bot y : ℕ) = (ρ.top y : ℕ) := rfl
            rw [hbot_y_eq, hbot_top_eq]
            have hy_top_lt : (ρ.top y : ℕ) < Fintype.card 𝒜 - 1 := top_lt_card_sub_one_iff.mpr hya
            have h1 : ¬ (ρ.top y : ℕ) ≤ (ρ.top b : ℕ) := not_le.mpr hgt
            have h2 : (ρ.top b : ℕ) + 1 < Fintype.card 𝒜 := by omega
            simp only [h1, h2, ↓reduceIte]
            rw [show (ρ.top y : ℕ) - ((ρ.top b : ℕ) + 1) + k =
              Fintype.card 𝒜 - 1 - (ρ.top b : ℕ) - 1 by dsimp only [k]; omega,
              Nat.mod_eq_of_lt (by omega)]
            omega
          refine ⟨List.replicate k true, ?_⟩
          rw [← (top_eq_topRightLabel_iff.mpr htop_y), hbot_eq, hy_bot]
  exact hind _ π hπ rfl

end RauzyClasses

/-! ### 3. Simplex Lebesgue Measures and Equivalence -/

section SimplexLebesgueMeasures

/-- Radial projection of Lebesgue volume on the open unit simplex cone
`{x : 𝒜 → ℝ | IsPosLengthVec x ∧ ietTotalLength x < 1}` onto `rvSimplex 𝒜`. -/
noncomputable def rvSimplexLebesgue (𝒜 : Type*) [Fintype 𝒜] : Measure (𝒜 → ℝ) :=
  (volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x ∧ ietTotalLength x < 1}).map rvProj

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Definitional formula for `Dynamics.rvSimplexLebesgue`. -/
lemma rvSimplexLebesgue_def :
    rvSimplexLebesgue 𝒜 =
      (volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x ∧ ietTotalLength x < 1}).map rvProj := rfl

private lemma rvSimplexLebesgue_apply {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    rvSimplexLebesgue 𝒜 S = volume (rvConeOver S ∩ {x : 𝒜 → ℝ | ietTotalLength x < 1}) := by
  rw [rvSimplexLebesgue_def, Measure.map_apply measurable_rvProj hS,
    Measure.restrict_apply (measurable_rvProj hS)]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, mem_rvConeOver_iff,
    Set.mem_ofPred_eq]; tauto

/-- The cone measure `rvConeMeasure 𝒜` is a probability measure for every finite alphabet `𝒜`. -/
instance instIsProbabilityMeasureRvConeMeasure : IsProbabilityMeasure (rvConeMeasure 𝒜) := by
  refine ⟨?_⟩
  have hcompl : rvConeMeasure 𝒜 {x : 𝒜 → ℝ | IsPosLengthVec x}ᶜ = 0 := by
    rw [rvConeMeasure_eq_zero_iff measurableSet_posLengthSet.compl,
      Measure.restrict_apply measurableSet_posLengthSet.compl, Set.compl_inter_self, measure_empty]
  have huniv : rvConeMeasure 𝒜 Set.univ = rvConeMeasure 𝒜 {x : 𝒜 → ℝ | IsPosLengthVec x} := by
    have hadd := measure_add_measure_compl measurableSet_posLengthSet (μ := rvConeMeasure 𝒜)
    rw [hcompl, add_zero] at hadd; exact hadd.symm
  rw [huniv, rvConeMeasure_apply_eq_lintegral measurableSet_posLengthSet Subset.rfl,
    posLengthSet_eq_pi, show (volume : Measure (𝒜 → ℝ)) =
      Measure.pi (fun _ : 𝒜 ↦ (volume : Measure ℝ)) from rfl, Measure.restrict_pi_pi]
  let μ : 𝒜 → Measure ℝ := fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let f : 𝒜 → ℝ → ℝ := fun _ t ↦ Real.exp (-t)
  simp_rw [show ∀ x : 𝒜 → ℝ, ENNReal.ofReal (Real.exp (-ietTotalLength x)) =
      ENNReal.ofReal (∏ β : 𝒜, f β (x β)) from fun x ↦ by
    rw [ietTotalLength_apply, ← Finset.sum_neg_distrib, Real.exp_sum]]
  have hfun : ∀ β : 𝒜, f β = fun t : ℝ ↦ Real.exp ((-1 : ℝ) * t) := fun _ ↦
    funext fun t ↦ by simp [f]
  have hf_int : ∀ β : 𝒜, Integrable (f β) (μ β) := fun β ↦ by
    rw [hfun β]; exact integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hf_val : ∀ β : 𝒜, ∫ t, f β t ∂(μ β) = 1 := fun β ↦ by
    rw [hfun β]; change ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * t) = 1
    rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]; simp
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf_int)
    (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun β _ ↦ (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod]
  simp [hf_val]

/-- The projected cone measure `rvSimplexMeasure 𝒜` is a probability measure. -/
instance instIsProbabilityMeasureRvSimplexMeasure : IsProbabilityMeasure (rvSimplexMeasure 𝒜) :=
  ⟨by rw [rvSimplexMeasure_def, Measure.map_apply measurable_rvProj MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- `rvSimplexLebesgue 𝒜` is a finite measure. -/
instance instIsFiniteMeasureRvSimplexLebesgue : IsFiniteMeasure (rvSimplexLebesgue 𝒜) := by
  refine ⟨?_⟩; rw [rvSimplexLebesgue_apply MeasurableSet.univ]
  have hsub : rvConeOver (Set.univ : Set (𝒜 → ℝ)) ∩ {x : 𝒜 → ℝ | ietTotalLength x < 1} ⊆
      Set.univ.pi fun _ : 𝒜 ↦ Set.Ioo (0 : ℝ) 1 := by
    rintro x ⟨⟨_, hpos⟩, hlt⟩ α _; have hlt' : ietTotalLength x < 1 := hlt
    refine ⟨hpos α, ?_⟩
    have hle : x α ≤ ietTotalLength x := by
      rw [ietTotalLength_apply]
      exact Finset.single_le_sum (fun β _ ↦ (hpos β).le) (Finset.mem_univ α)
    linarith
  have hbox : volume (Set.univ.pi fun _ : 𝒜 ↦ Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [volume_pi_pi]; simp [Real.volume_Ioo]
  exact (measure_mono hsub).trans_lt (by rw [hbox]; exact ENNReal.one_lt_top)

/-- A measurable set `S` is `rvSimplexMeasure 𝒜`-null if and only if its radial cone
`rvConeOver S` has Lebesgue measure zero. -/
theorem rvSimplexMeasure_eq_zero_iff_volume_cone {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    rvSimplexMeasure 𝒜 S = 0 ↔ volume (rvConeOver S) = 0 := by
  rw [rvSimplexMeasure_apply hS, rvConeMeasure_eq_zero_iff (measurableSet_rvConeOver hS),
    Measure.restrict_apply (measurableSet_rvConeOver hS)]
  have hsub : rvConeOver S ⊆ {x : 𝒜 → ℝ | IsPosLengthVec x} := fun x hx ↦ hx.2
  rw [Set.inter_eq_left.mpr hsub]

/-- A measurable set `S` is `rvSimplexMeasure 𝒜`-null if and only if it is
`rvSimplexLebesgue 𝒜`-null. -/
theorem rvSimplexMeasure_eq_zero_iff_rvSimplexLebesgue {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    rvSimplexMeasure 𝒜 S = 0 ↔ rvSimplexLebesgue 𝒜 S = 0 := by
  rw [rvSimplexMeasure_eq_zero_iff_volume_cone hS, rvSimplexLebesgue_apply hS]
  refine ⟨fun h0 ↦ measure_mono_null Set.inter_subset_left h0, fun h0 ↦ ?_⟩
  by_cases hne : Nonempty 𝒜
  · have hcov : rvConeOver S ⊆
        ⋃ m : ℕ, ((m + 1 : ℝ) • (rvConeOver S ∩ {x : 𝒜 → ℝ | ietTotalLength x < 1})) := by
      intro x hx; let m : ℕ := Nat.floor (ietTotalLength x)
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      refine Set.mem_iUnion.mpr ⟨m, ((m + 1 : ℝ)⁻¹) • x, ?_, smul_inv_smul₀ hm_pos.ne' x⟩
      refine ⟨⟨?_, fun α ↦ mul_pos (inv_pos.mpr hm_pos) (hx.2 α)⟩, ?_⟩
      · change rvProj ((m + 1 : ℝ)⁻¹ • x) ∈ S; rw [rvProj_smul (inv_pos.mpr hm_pos)]; exact hx.1
      · change ietTotalLength ((m + 1 : ℝ)⁻¹ • x) < 1
        rw [ietTotalLength_smul, inv_mul_lt_iff₀ hm_pos, mul_one]; exact Nat.lt_floor_add_one _
    refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
    rw [Measure.addHaar_smul_of_nonneg (volume : Measure (𝒜 → ℝ))
      (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ)), h0, mul_zero]
  · have hemp : IsEmpty 𝒜 := not_nonempty_iff.mp hne
    have hsub : rvConeOver S ⊆ rvConeOver S ∩ {x : 𝒜 → ℝ | ietTotalLength x < 1} := fun x hx ↦
      ⟨hx, show ietTotalLength x < 1 by simp [ietTotalLength_apply]⟩
    exact measure_mono_null hsub h0

private lemma ac_of_measurable_null_imp {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ S : Set α, MeasurableSet S → ν S = 0 → μ S = 0) : μ ≪ ν := fun S hS ↦
  measure_mono_null (subset_toMeasurable ν S)
    (h _ (measurableSet_toMeasurable ν S) (by rw [measure_toMeasurable]; exact hS))

/-- Mutual absolute continuity: `rvSimplexMeasure 𝒜 ≪ rvSimplexLebesgue 𝒜`. -/
theorem rvSimplexMeasure_ac_rvSimplexLebesgue : rvSimplexMeasure 𝒜 ≪ rvSimplexLebesgue 𝒜 :=
  ac_of_measurable_null_imp fun _ hS ↦ (rvSimplexMeasure_eq_zero_iff_rvSimplexLebesgue hS).mpr

/-- Mutual absolute continuity: `rvSimplexLebesgue 𝒜 ≪ rvSimplexMeasure 𝒜`. -/
theorem rvSimplexLebesgue_ac_rvSimplexMeasure : rvSimplexLebesgue 𝒜 ≪ rvSimplexMeasure 𝒜 :=
  ac_of_measurable_null_imp fun _ hS ↦ (rvSimplexMeasure_eq_zero_iff_rvSimplexLebesgue hS).mp

/-- Mutual absolute continuity with `(volume.restrict {x | IsPosLengthVec x}).map rvProj`. -/
theorem rvSimplexMeasure_ac_map_rvProj_volume :
    rvSimplexMeasure 𝒜 ≪ (volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}).map rvProj :=
  ac_of_measurable_null_imp fun S hS h0 ↦ by
    rw [Measure.map_apply measurable_rvProj hS, Measure.restrict_apply (measurable_rvProj hS)] at h0
    exact (rvSimplexMeasure_eq_zero_iff_volume_cone hS).mpr h0

/-- Converse absolute continuity with `(volume.restrict {x | IsPosLengthVec x}).map rvProj`. -/
theorem map_rvProj_volume_ac_rvSimplexMeasure :
    (volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}).map rvProj ≪ rvSimplexMeasure 𝒜 :=
  ac_of_measurable_null_imp fun S hS h0 ↦ by
    rw [Measure.map_apply measurable_rvProj hS, Measure.restrict_apply (measurable_rvProj hS)]
    exact (rvSimplexMeasure_eq_zero_iff_volume_cone hS).mp h0

/-- Every open set `U ⊆ 𝒜 → ℝ` meeting `rvSimplex 𝒜` has strictly positive `rvSimplexMeasure`. -/
theorem rvSimplexMeasure_pos_of_open_inter [Nonempty 𝒜] {U : Set (𝒜 → ℝ)} (hU : IsOpen U)
    (hne : (U ∩ rvSimplex 𝒜).Nonempty) : 0 < rvSimplexMeasure 𝒜 U := by
  have hopen_cone : IsOpen (rvConeOver U) := by
    rw [show rvConeOver U = {x : 𝒜 → ℝ | IsPosLengthVec x} ∩ rvProj ⁻¹' U by
      ext x; simp [mem_rvConeOver_iff, and_comm]]
    exact continuousOn_rvProj_posLength.isOpen_inter_preimage isOpen_posLengthSet hU
  obtain ⟨y, hyU, hyΔ⟩ := hne
  have hvol : 0 < volume (rvConeOver U) := hopen_cone.measure_pos volume
    ⟨y, ⟨by change rvProj y ∈ U; rwa [rvProj_eq_self hyΔ], hyΔ.1⟩⟩
  exact pos_iff_ne_zero.mpr fun h0 ↦
    hvol.ne' ((rvSimplexMeasure_eq_zero_iff_volume_cone hU.measurableSet).mp h0)

/-- Every open set `U ⊆ 𝒜 → ℝ` meeting `rvSimplex 𝒜` has strictly positive
`rvSimplexLebesgue`. -/
theorem rvSimplexLebesgue_pos_of_open_inter [Nonempty 𝒜] {U : Set (𝒜 → ℝ)} (hU : IsOpen U)
    (hne : (U ∩ rvSimplex 𝒜).Nonempty) : 0 < rvSimplexLebesgue 𝒜 U :=
  pos_iff_ne_zero.mpr fun h0 ↦
    (rvSimplexMeasure_pos_of_open_inter hU hne).ne' (rvSimplexMeasure_ac_rvSimplexLebesgue h0)

/-- Affine coordinate embedding of the `(d - 1)`-dimensional open simplex `{α : 𝒜 // α ≠ α₀} → ℝ`
into the hyperplane `{x : 𝒜 → ℝ | ietTotalLength x = 1}` by eliminating coordinate `α₀`. -/
def rvSimplexCoordEmbed [DecidableEq 𝒜] (α₀ : 𝒜) (u : {α : 𝒜 // α ≠ α₀} → ℝ) : 𝒜 → ℝ :=
  fun α ↦ if h : α = α₀ then 1 - ∑ β : {γ : 𝒜 // γ ≠ α₀}, u β else u ⟨α, h⟩

/-- Definitional evaluation formula for `Dynamics.rvSimplexCoordEmbed`. -/
lemma rvSimplexCoordEmbed_def [DecidableEq 𝒜] (α₀ : 𝒜) (u : {α : 𝒜 // α ≠ α₀} → ℝ) (α : 𝒜) :
    rvSimplexCoordEmbed α₀ u α =
      if h : α = α₀ then 1 - ∑ β : {γ : 𝒜 // γ ≠ α₀}, u β else u ⟨α, h⟩ := rfl

/-- `(d - 1)`-dimensional Lebesgue measure on the simplex `rvSimplex 𝒜`, obtained by pushing
forward Lebesgue volume on `{u : {α // α ≠ α₀} → ℝ | (∀ β, 0 < u β) ∧ ∑ β, u β < 1}` along
`rvSimplexCoordEmbed α₀`. -/
noncomputable def rvSimplexCoordMeasure [DecidableEq 𝒜] (α₀ : 𝒜) : Measure (𝒜 → ℝ) :=
  (volume.restrict {u : {γ : 𝒜 // γ ≠ α₀} → ℝ | (∀ β, 0 < u β) ∧ ∑ β, u β < 1}).map
    (rvSimplexCoordEmbed α₀)

/-- Definitional formula for `Dynamics.rvSimplexCoordMeasure`. -/
lemma rvSimplexCoordMeasure_def [DecidableEq 𝒜] (α₀ : 𝒜) :
    rvSimplexCoordMeasure α₀ =
      (volume.restrict {u : {γ : 𝒜 // γ ≠ α₀} → ℝ | (∀ β, 0 < u β) ∧ ∑ β, u β < 1}).map
        (rvSimplexCoordEmbed α₀) := rfl

private lemma measurable_rvSimplexCoordEmbed [DecidableEq 𝒜] (α₀ : 𝒜) :
    Measurable (rvSimplexCoordEmbed α₀) := by
  rw [measurable_pi_iff]; intro α; by_cases hα : α = α₀
  · subst hα
    rw [show (fun u : {γ : 𝒜 // γ ≠ α} → ℝ ↦ rvSimplexCoordEmbed α u α) =
        fun u ↦ 1 - ∑ β : {γ : 𝒜 // γ ≠ α}, u β from by ext u; simp [rvSimplexCoordEmbed_def]]
    exact measurable_const.sub (Finset.measurable_sum Finset.univ fun β _ ↦ measurable_pi_apply β)
  · have heq : (fun u : {γ : 𝒜 // γ ≠ α₀} → ℝ ↦ rvSimplexCoordEmbed α₀ u α) =
        fun u ↦ u ⟨α, hα⟩ := by ext u; simp [rvSimplexCoordEmbed_def, hα]
    rw [heq]; exact measurable_pi_apply (⟨α, hα⟩ : {γ : 𝒜 // γ ≠ α₀})

/-- `rvSimplexCoordMeasure α₀` is a finite measure. -/
instance instIsFiniteMeasureRvSimplexCoordMeasure [DecidableEq 𝒜] (α₀ : 𝒜) :
    IsFiniteMeasure (rvSimplexCoordMeasure α₀) := by
  refine ⟨?_⟩
  rw [rvSimplexCoordMeasure_def, Measure.map_apply (measurable_rvSimplexCoordEmbed α₀)
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
  have hsub : {u : {γ : 𝒜 // γ ≠ α₀} → ℝ | (∀ β, 0 < u β) ∧ ∑ β, u β < 1} ⊆
      Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 := by
    rintro u ⟨hu_pos, hu_sum⟩ β _
    refine ⟨hu_pos β, ?_⟩
    have hle : u β ≤ ∑ γ, u γ :=
      Finset.single_le_sum (fun γ _ ↦ (hu_pos γ).le) (Finset.mem_univ β)
    linarith
  have hbox : volume (Set.univ.pi fun _ : {γ : 𝒜 // γ ≠ α₀} ↦ Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [volume_pi_pi]; simp [Real.volume_Ioo]
  exact (measure_mono hsub).trans_lt (by rw [hbox]; exact ENNReal.one_lt_top)

/-- Exact proportionality between `rvSimplexLebesgue 𝒜` and `(d - 1)`-dimensional simplex
Lebesgue measure `rvSimplexCoordMeasure α₀`:
`rvSimplexLebesgue 𝒜 = |𝒜|⁻¹ • rvSimplexCoordMeasure α₀`. -/
theorem rvSimplexLebesgue_eq_smul_rvSimplexCoordMeasure [DecidableEq 𝒜] (α₀ : 𝒜) :
    rvSimplexLebesgue 𝒜 =
      ENNReal.ofReal ((Fintype.card 𝒜 : ℝ)⁻¹) • rvSimplexCoordMeasure α₀ := by
  let 𝒜' := {γ : 𝒜 // γ ≠ α₀}
  have h𝒜'_card : Fintype.card 𝒜' = Fintype.card 𝒜 - 1 :=
    (Fintype.card_subtype_compl (· = α₀)).trans (congr_arg _ (Fintype.card_subtype_eq α₀))
  have h𝒜_pos : 0 < Fintype.card 𝒜 := Fintype.card_pos_iff.mpr ⟨α₀⟩
  let Ψ : ℝ × (𝒜' → ℝ) → 𝒜 → ℝ := fun q α ↦
    if h : α = α₀ then q.1 - ∑ β : 𝒜', q.2 β else q.2 ⟨α, h⟩
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun α ↦ by
    by_cases hα : α = α₀
    · subst hα; rw [show (fun q : ℝ × (𝒜' → ℝ) ↦ Ψ q α) = fun q ↦ q.1 - ∑ β : 𝒜', q.2 β from by
        ext q; simp [Ψ]]
      exact measurable_fst.sub (Finset.measurable_sum Finset.univ fun β _ ↦
        (measurable_pi_apply β).comp measurable_snd)
    · have heq : (fun q : ℝ × (𝒜' → ℝ) ↦ Ψ q α) = fun q ↦ q.2 ⟨α, hα⟩ := by
        ext q; simp [Ψ, hα]
      rw [heq]; exact (measurable_pi_apply (⟨α, hα⟩ : 𝒜')).comp measurable_snd
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume := by
    refine ⟨hΨ_meas, Eq.symm ?_⟩
    change Measure.pi (fun _ : 𝒜 ↦ (volume : Measure ℝ)) = (volume.prod volume).map Ψ
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hΨ_meas (MeasurableSet.univ_pi hs)]
    have hpre : Ψ ⁻¹' (Set.univ.pi s) =
        {q : ℝ × (𝒜' → ℝ) | q.1 - ∑ β : 𝒜', q.2 β ∈ s α₀ ∧
          q.2 ∈ Set.univ.pi fun β : 𝒜' ↦ s β.val} := by
      ext ⟨t, z⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨by simpa [Ψ] using h α₀, fun β ↦ by simpa [Ψ, β.property] using h β.val⟩,
        fun ⟨h0, h1⟩ α ↦ by
          by_cases hα : α = α₀
          · subst hα; simpa [Ψ] using h0
          · simpa [Ψ, hα] using h1 ⟨α, hα⟩⟩
    rw [Measure.prod_apply_symm ((MeasurableSet.univ_pi hs).preimage hΨ_meas), hpre]
    have hfiber : ∀ z : 𝒜' → ℝ,
        volume ((·, z) ⁻¹' {q : ℝ × (𝒜' → ℝ) | q.1 - ∑ β : 𝒜', q.2 β ∈ s α₀ ∧
            q.2 ∈ Set.univ.pi fun β : 𝒜' ↦ s β.val}) =
          (Set.univ.pi fun β : 𝒜' ↦ s β.val).indicator (fun _ ↦ volume (s α₀)) z := fun z ↦ by
      by_cases hz : z ∈ Set.univ.pi fun β : 𝒜' ↦ s β.val
      · have hz' : ∀ β : 𝒜', z β ∈ s β.val := fun β ↦ hz β (Set.mem_univ β)
        rw [show (·, z) ⁻¹' {q : ℝ × (𝒜' → ℝ) | q.1 - ∑ β : 𝒜', q.2 β ∈ s α₀ ∧
            q.2 ∈ Set.univ.pi fun β : 𝒜' ↦ s β.val} = (· + (-∑ β : 𝒜', z β)) ⁻¹' s α₀ from by
          ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
            forall_const, sub_eq_add_neg]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz'⟩⟩,
          Set.indicator_of_mem hz, measure_preimage_add_right]
      · rw [show (·, z) ⁻¹' {q : ℝ × (𝒜' → ℝ) | q.1 - ∑ β : 𝒜', q.2 β ∈ s α₀ ∧
            q.2 ∈ Set.univ.pi fun β : 𝒜' ↦ s β.val} = ∅ from by
          ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; intro _; exact hz, measure_empty, Set.indicator_of_notMem hz]
    simp_rw [hfiber, lintegral_indicator (MeasurableSet.univ_pi fun β : 𝒜' ↦ hs β.val),
      setLIntegral_const, volume_pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun α ↦ volume (s α)) (Finset.mem_univ α₀)]
    congr 1
    have hprod_erase : ∏ α ∈ Finset.univ.erase α₀, volume (s α) = ∏ β : 𝒜', volume (s β.val) := by
      refine (Finset.prod_bij (fun (β : 𝒜') _ ↦ β.val)
        (fun (β : 𝒜') _ ↦ Finset.mem_erase.mpr ⟨β.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun α hα ↦ ⟨⟨α, (Finset.mem_erase.mp hα).1⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl).symm
    exact hprod_erase.symm
  have htot_Ψ : ∀ t : ℝ, ∀ z : 𝒜' → ℝ, ietTotalLength (Ψ (t, z)) = t := fun t z ↦ by
    rw [ietTotalLength_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀)]
    have h2 : ∑ α ∈ Finset.univ.erase α₀, Ψ (t, z) α = ∑ β : 𝒜', z β :=
      (Finset.sum_bij (fun (β : 𝒜') _ ↦ β.val)
        (fun (β : 𝒜') _ ↦ Finset.mem_erase.mpr ⟨β.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun α hα ↦ ⟨⟨α, (Finset.mem_erase.mp hα).1⟩, Finset.mem_univ _, rfl⟩)
        fun β _ ↦ by simp [Ψ, β.property]).symm
    rw [show Ψ (t, z) α₀ = t - ∑ β : 𝒜', z β by simp [Ψ], h2]; ring
  have hproj_Ψ : ∀ {t : ℝ} (_ : 0 < t) (z : 𝒜' → ℝ),
      rvProj (Ψ (t, z)) = rvSimplexCoordEmbed α₀ (t⁻¹ • z) := fun {t} ht z ↦ by
    ext α; rw [rvProj_def, htot_Ψ, Pi.smul_apply, smul_eq_mul, rvSimplexCoordEmbed_def]
    dsimp only [Ψ]; by_cases hα : α = α₀
    · subst hα; dsimp only [𝒜']
      simp only [↓reduceDIte, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      field_simp [ht.ne']
    · simp only [hα, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
  refine Measure.ext fun A hA ↦ ?_
  rw [rvSimplexLebesgue_apply hA, smul_apply, smul_eq_mul, rvSimplexCoordMeasure_def,
    Measure.map_apply (measurable_rvSimplexCoordEmbed α₀) hA,
    Measure.restrict_apply (measurable_rvSimplexCoordEmbed α₀ hA)]
  let U : Set (𝒜' → ℝ) :=
    {u : 𝒜' → ℝ | (∀ β, 0 < u β) ∧ ∑ β, u β < 1} ∩ rvSimplexCoordEmbed α₀ ⁻¹' A
  have hpre_Ψ : Ψ ⁻¹' (rvConeOver A ∩ {x : 𝒜 → ℝ | ietTotalLength x < 1}) =
      {q : ℝ × (𝒜' → ℝ) | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (q.1⁻¹ • q.2) ∈ U} := by
    ext ⟨t, z⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_rvConeOver_iff,
      Set.mem_ofPred_eq, Set.mem_Ioo, htot_Ψ, U]
    constructor
    · rintro ⟨⟨hA_proj, hpos⟩, ht1⟩
      have ht_pos : 0 < t := by
        have hpos' : IsPosLengthVec (Ψ (t, z)) := hpos
        rw [← htot_Ψ t z]; have : Nonempty 𝒜 := ⟨α₀⟩; exact ietTotalLength_pos_of_pos hpos'
      refine ⟨⟨ht_pos, ht1⟩, ⟨fun β ↦ mul_pos (inv_pos.mpr ht_pos)
        (by simpa [Ψ, β.property] using hpos β.val), ?_⟩, by rwa [← hproj_Ψ ht_pos z]⟩
      have ha₀ : 0 < t - ∑ β : 𝒜', z β := by simpa [Ψ] using hpos α₀
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_lt_iff₀ ht_pos, mul_one]
      linarith
    · rintro ⟨⟨ht_pos, ht1⟩, ⟨hz_pos, hz_sum⟩, hzA⟩
      refine ⟨⟨by rwa [hproj_Ψ ht_pos z], fun α ↦ ?_⟩, ht1⟩
      dsimp only [Ψ]; by_cases hα : α = α₀
      · subst hα; simp only [↓reduceDIte]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_lt_iff₀ ht_pos,
          mul_one] at hz_sum; linarith
      · simp only [hα, ↓reduceDIte]
        exact pos_of_mul_pos_right (by simpa using hz_pos ⟨α, hα⟩) (inv_pos.mpr ht_pos).le
  have htot_cont : Continuous (ietTotalLength (𝒜 := 𝒜)) := by
    rw [show (ietTotalLength (𝒜 := 𝒜)) = fun x ↦ ∑ α, x α from funext ietTotalLength_apply]
    fun_prop
  have hmeas_pre : MeasurableSet (rvConeOver A ∩ {x : 𝒜 → ℝ | ietTotalLength x < 1}) :=
    (measurableSet_rvConeOver hA).inter (isOpen_lt htot_cont continuous_const).measurableSet
  rw [← hΨ_mp.measure_preimage hmeas_pre.nullMeasurableSet, hpre_Ψ,
    Measure.prod_apply (hpre_Ψ ▸ hΨ_meas hmeas_pre)]
  have hcongr : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' {q : ℝ × (𝒜' → ℝ) | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (q.1⁻¹ • q.2) ∈ U}) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (Fintype.card 𝒜 - 1)) * volume U) t := fun t ↦ by
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [show Prod.mk t ⁻¹' {q : ℝ × (𝒜' → ℝ) | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (q.1⁻¹ • q.2) ∈ U} =
          (fun z : 𝒜' → ℝ ↦ t⁻¹ • z) ⁻¹' U from by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩,
        Set.indicator_of_mem ht, Measure.addHaar_preimage_smul volume (inv_ne_zero ht.1.ne'),
        Module.finrank_pi ℝ, h𝒜'_card, inv_pow, inv_inv,
        abs_of_pos (pow_pos ht.1 _)]
    · rw [show Prod.mk t ⁻¹' {q : ℝ × (𝒜' → ℝ) | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (q.1⁻¹ • q.2) ∈ U} =
          ∅ from by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]; intro h _; exact ht h,
        measure_empty, Set.indicator_of_notMem ht]
  simp_rw [hcongr]
  rw [lintegral_indicator measurableSet_Ioo,
    lintegral_mul_const (volume U) (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (Fintype.card 𝒜 - 1)))
      (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _)), Set.inter_comm]
  congr 1
  have hint_eq : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (Fintype.card 𝒜 - 1)) ∂volume =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, t ^ (Fintype.card 𝒜 - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (continuousOn_id.pow _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact pow_nonneg ht.1.le _
  have hcast : ((Fintype.card 𝒜 - 1 : ℕ) : ℝ) + 1 = (Fintype.card 𝒜 : ℝ) := by
    norm_cast; exact Nat.sub_add_cancel h𝒜_pos
  rw [hint_eq, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_pow, hcast, one_div]

/-- Mutual absolute continuity between `rvSimplexMeasure 𝒜` and `rvSimplexCoordMeasure α₀`. -/
theorem rvSimplexMeasure_ac_rvSimplexCoordMeasure [DecidableEq 𝒜] (α₀ : 𝒜) :
    rvSimplexMeasure 𝒜 ≪ rvSimplexCoordMeasure α₀ := by
  have : Nonempty 𝒜 := ⟨α₀⟩
  refine rvSimplexMeasure_ac_rvSimplexLebesgue.trans ?_
  rw [rvSimplexLebesgue_eq_smul_rvSimplexCoordMeasure α₀]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

/-- Converse absolute continuity between `rvSimplexCoordMeasure α₀` and `rvSimplexMeasure 𝒜`. -/
theorem rvSimplexCoordMeasure_ac_rvSimplexMeasure [DecidableEq 𝒜] (α₀ : 𝒜) :
    rvSimplexCoordMeasure α₀ ≪ rvSimplexMeasure 𝒜 := by
  have : Nonempty 𝒜 := ⟨α₀⟩
  have hpos : ENNReal.ofReal ((Fintype.card 𝒜 : ℝ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))).ne'
  refine Measure.AbsolutelyContinuous.trans (fun S hS ↦ ?_) rvSimplexLebesgue_ac_rvSimplexMeasure
  rw [rvSimplexLebesgue_eq_smul_rvSimplexCoordMeasure α₀, smul_apply, smul_eq_mul,
    mul_eq_zero] at hS
  exact hS.resolve_left hpos

end SimplexLebesgueMeasures

end Dynamics
