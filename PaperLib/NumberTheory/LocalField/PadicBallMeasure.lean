/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.LocalFieldHaar

import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Topological and Measurable Extensions for Local-Field Valuation Balls and Spheres

Let $K$ be a nonarchimedean local field with valuation ring $\mathcal{O}_K$, maximal ideal
$\mathfrak{m}_K$, and finite residue field $\kappa_K$ of cardinality $q = \lvert \kappa_K \rvert$.
Building on `UnitaryDoubling.valBall`, `UnitaryDoubling.valSphere`, and
`UnitaryDoubling.localFieldAddHaar` from
`PaperLib.RepresentationTheory.LapidRallisDoublingGamma.LocalFieldHaar`, this module proves
additional topological, measurability, neighborhood-basis, normalized absolute value, and
extended-real casting extension lemmas under standard Lean axioms.

## Main results

* `PaperLib.LocalField.ennreal_ofReal_nnrat_zpow_residueCard`: conversion of `q ^ c` from `ℚ≥0`
  via `ℝ` to `ℝ≥0∞`.
* `PaperLib.LocalField.valBall_antitone`,
  `PaperLib.LocalField.mem_valBall_iff_normalizedAbsoluteValue_le`: monotonicity and normalized
  absolute value characterization of `UnitaryDoubling.valBall K n`.
* `PaperLib.LocalField.isClosed_valBall`, `PaperLib.LocalField.isClopen_valBall`,
  `PaperLib.LocalField.measurableSet_valBall`,
  `PaperLib.LocalField.exists_valBall_subset_of_mem_nhds_zero`: closedness, clopenness, Borel
  measurability, and neighborhood-basis property at `0` for `UnitaryDoubling.valBall`.
* `PaperLib.LocalField.isOpen_valSphere`, `PaperLib.LocalField.measurableSet_valSphere`,
  `PaperLib.LocalField.pairwiseDisjoint_valSphere`: openness, Borel measurability, and pairwise
  disjointness for `UnitaryDoubling.valSphere`.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  I–II, MR354618.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 1–3, doi:10.1017/cbo9781139171885.
* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

namespace PaperLib.LocalField

open UnitaryDoubling

section ValuationBallsAndSpheres

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Conversion of `((q : ℚ≥0) ^ c : ℝ)` to `(q : ℝ≥0∞) ^ c` via `ENNReal.ofReal`, where
`q = Nat.card 𝓀[K]`. -/
theorem ennreal_ofReal_nnrat_zpow_residueCard (c : ℤ) :
    ENNReal.ofReal (((Nat.card 𝓀[K] : ℚ≥0) ^ c : ℚ≥0) : ℝ) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ c := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcast : (((Nat.card 𝓀[K] : ℚ≥0) ^ c : ℚ≥0) : ℝ) =
      (((Nat.card 𝓀[K] : ℝ≥0) ^ c : ℝ≥0) : ℝ) := by
    push_cast
    rfl
  rw [hcast, ENNReal.ofReal_coe_nnreal, ENNReal.coe_zpow hq0, ENNReal.coe_natCast]

/-- Valuation balls shrink monotonically as the valuation depth increases. -/
theorem valBall_antitone : Antitone (valBall K) :=
  fun _ _ hmn ↦ valBall_subset_of_le hmn

/-- Valuation balls in `K` are closed balls for the normalized absolute value `|·|_K`. -/
theorem mem_valBall_iff_normalizedAbsoluteValue_le {n : ℤ} {x : K} :
    x ∈ valBall K n ↔ TauCeti.normalizedAbsoluteValue K x ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [mem_valBall_iff_le_toAdd hx, TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx]
    have hq : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    exact neg_le_neg_iff.symm.trans (zpow_right_strictMono₀ hq).le_iff_le.symm

/-- Every valuation ball `UnitaryDoubling.valBall K n` is closed in $K$. -/
theorem isClosed_valBall (n : ℤ) : IsClosed (valBall K n) :=
  (isCompact_valBall n).isClosed

/-- Every valuation ball `UnitaryDoubling.valBall K n` is clopen in $K$. -/
theorem isClopen_valBall (n : ℤ) : IsClopen (valBall K n) :=
  ⟨isClosed_valBall n, isOpen_valBall n⟩

/-- Every valuation ball `UnitaryDoubling.valBall K n` is Borel measurable in $K$. -/
theorem measurableSet_valBall [MeasurableSpace K] [OpensMeasurableSpace K] (n : ℤ) :
    MeasurableSet (valBall K n) :=
  (isOpen_valBall n).measurableSet

/-- Valuation balls form a neighborhood basis at $0 \in K$. -/
theorem exists_valBall_subset_of_mem_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ n : ℤ, valBall K n ⊆ U := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp hU
  obtain ⟨k, hk⟩ :=
    exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation K) hϖ) γ
  refine ⟨k, fun x hx ↦ hγ ?_⟩
  rw [valBall_natCast_eq_image_maximalIdeal_pow k] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact ((hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) k).le hy).trans_lt hk

/-- Every valuation sphere `UnitaryDoubling.valSphere K n` is open in $K$. -/
theorem isOpen_valSphere (n : ℤ) : IsOpen (valSphere K n) := by
  rw [valSphere_eq_sdiff]
  exact (isOpen_valBall n).sdiff (isClosed_valBall (n + 1))

/-- Every valuation sphere `UnitaryDoubling.valSphere K n` is Borel measurable in $K$. -/
theorem measurableSet_valSphere [MeasurableSpace K] [OpensMeasurableSpace K] (n : ℤ) :
    MeasurableSet (valSphere K n) :=
  (isOpen_valSphere n).measurableSet

/-- Distinct valuation spheres are pairwise disjoint. -/
theorem pairwiseDisjoint_valSphere :
    Pairwise (Function.onFun Disjoint (valSphere K)) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦
    hmn (WithZero.exp_injective
      ((mem_valSphere_iff.mp hm).symm.trans (mem_valSphere_iff.mp hn)))

end ValuationBallsAndSpheres

end PaperLib.LocalField
