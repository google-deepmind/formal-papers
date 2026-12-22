/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.DenseUnits

/-!
# Topological Stable Rank One for Complex Numbers and Finite Products

This module proves bicontinuous isomorphism invariance (`Ring.hasTopStableRankOne_congr`),
topological stable rank one for the complex field $\mathbb{C}$ (`Ring.hasTopStableRankOne_complex`,
`Ring.topologicalStableRank_complex`), finite-product stability (`Ring.HasTopStableRankOne.pi`,
`Ring.hasTopStableRankOne_pi_complex`, `Ring.topologicalStableRank_pi_complex`), and the
`unitInterval` specialization (`Ring.hasTopStableRankOne_continuousMap_unitInterval_complex`,
`Ring.topologicalStableRank_continuousMap_unitInterval_complex`) derived from
`Ring.hasTopStableRankOne_continuousMap_Icc_complex` in
`PaperLib.Analysis.BanachAlgebra.DenseUnits`.

## Main declarations

* `Ring.hasTopStableRankOne_congr`: bicontinuous ring-isomorphism invariance of
  `Ring.HasTopStableRankOne`.
* `Ring.hasTopStableRankOne_complex`, `Ring.topologicalStableRank_complex`:
  `Ring.HasTopStableRankOne ℂ` and `Ring.topologicalStableRank ℂ = 1`.
* `Ring.HasTopStableRankOne.pi`, `Ring.hasTopStableRankOne_pi_complex`,
  `Ring.topologicalStableRank_pi_complex`: finite-product preservation of
  `Ring.HasTopStableRankOne` and specialization to `ι → ℂ`.
* `Ring.hasTopStableRankOne_continuousMap_unitInterval_complex`,
  `Ring.topologicalStableRank_continuousMap_unitInterval_complex`:
  `Ring.HasTopStableRankOne C(unitInterval, ℂ)` and
  `Ring.topologicalStableRank C(unitInterval, ℂ) = 1`.

## References

* K. Mahesh Krishna, *C*-algebraic Gauss-Lucas Theorem and C*-algebraic Sendov's Conjecture*,
  arXiv:2203.06916 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Ring

/-- Density of the unit group (`Ring.HasTopStableRankOne`) is invariant under bicontinuous ring
isomorphisms. -/
theorem hasTopStableRankOne_congr {A B : Type*} [NormedCommRing A] [NormedCommRing B]
    (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    HasTopStableRankOne A ↔ HasTopStableRankOne B := by
  let E : A ≃ₜ B :=
    { toEquiv := e.toEquiv
      continuous_toFun := he
      continuous_invFun := he' }
  have hpreA : {u : A | IsUnit u} = E ⁻¹' {u : B | IsUnit u} := by
    ext a
    exact ⟨fun h ↦ h.map e, fun h ↦ by simpa [E] using h.map e.symm⟩
  have hpreB : {u : B | IsUnit u} = E.symm ⁻¹' {u : A | IsUnit u} := by
    ext b
    exact ⟨fun h ↦ h.map e.symm, fun h ↦ by simpa [E] using h.map e⟩
  rw [hasTopStableRankOne_iff, hasTopStableRankOne_iff]
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · rw [hpreB]
    exact hA.preimage E.symm.isOpenMap
  · rw [hpreA]
    exact hB.preimage E.isOpenMap

/-- The complex field $\mathbb{C}$ has topological stable rank one. -/
theorem hasTopStableRankOne_complex : HasTopStableRankOne ℂ := by
  rw [hasTopStableRankOne_iff]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)),
      ?_⟩
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · exact subset_closure (isUnit_iff_ne_zero.mpr hz)

/-- The complex field has topological stable rank $\mathrm{tsr}(\mathbb{C}) = 1$. -/
theorem topologicalStableRank_complex : topologicalStableRank ℂ = 1 :=
  topologicalStableRank_eq_one_iff_hasTopStableRankOne.mpr hasTopStableRankOne_complex

/-- Finite products of normed commutative rings with dense unit groups (`Ring.HasTopStableRankOne`)
also have dense unit groups. -/
theorem HasTopStableRankOne.pi {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NormedCommRing (A i)] (hA : ∀ i, HasTopStableRankOne (A i)) :
    HasTopStableRankOne (∀ i, A i) := by
  rw [hasTopStableRankOne_iff]
  have hset : {u : ∀ i, A i | IsUnit u} = Set.univ.pi fun i ↦ {u : A i | IsUnit u} := by
    ext u
    simp [Pi.isUnit_iff]
  rw [hset]
  exact dense_pi Set.univ fun i _ ↦ hasTopStableRankOne_iff.mp (hA i)

/-- For every finite index type $\iota$, the unit group of $\mathbb{C}^{\iota}$ is dense
(`Ring.HasTopStableRankOne`). -/
theorem hasTopStableRankOne_pi_complex {ι : Type*} [Fintype ι] :
    HasTopStableRankOne (ι → ℂ) :=
  HasTopStableRankOne.pi fun _ ↦ hasTopStableRankOne_complex

/-- For every nonempty finite index type $\iota$, $\mathrm{tsr}(\mathbb{C}^{\iota}) = 1$. -/
theorem topologicalStableRank_pi_complex {ι : Type*} [Fintype ι] [Nonempty ι] :
    topologicalStableRank (ι → ℂ) = 1 :=
  topologicalStableRank_eq_one_iff_hasTopStableRankOne.mpr hasTopStableRankOne_pi_complex

/-- The Banach algebra $C([0, 1], \mathbb{C})$ has topological stable rank one. -/
theorem hasTopStableRankOne_continuousMap_unitInterval_complex :
    HasTopStableRankOne C(unitInterval, ℂ) :=
  hasTopStableRankOne_continuousMap_Icc_complex 0 1

/-- The Banach algebra $C([0, 1], \mathbb{C})$ has topological stable rank $1$. -/
theorem topologicalStableRank_continuousMap_unitInterval_complex :
    topologicalStableRank C(unitInterval, ℂ) = 1 :=
  topologicalStableRank_continuousMap_Icc_complex 0 1 zero_le_one

end Ring
