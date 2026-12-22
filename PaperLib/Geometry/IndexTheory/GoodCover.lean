/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv

/-!
# The De Rham–Morse Euler Characteristic Theorem

This module proves `TauCeti.deRhamEulerChar_eq_sum_morseIndex`: on a compact Hausdorff smooth
manifold `M` modelled on `𝓡 m`, the de Rham Euler characteristic agrees with the singular Euler
characteristic (via `TauCeti.deRhamEquiv` and `TopCat.finrank_singularCohomology`) and hence with
the signed critical-point count of any Morse function `f : M → ℝ`.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped ContDiff Manifold

namespace TauCeti

/-- **De Rham–Morse Euler characteristic theorem**: on a compact Hausdorff smooth manifold `M`
modelled on `𝓡 m`, the de Rham Euler characteristic equals the signed count of critical points
of any Morse function `f : M → ℝ`. -/
theorem deRhamEulerChar_eq_sum_morseIndex
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : IsMorse (𝓡 m) f) :
    deRhamEulerChar (𝓡 m) M =
      ∑ p ∈ hf.finite_criticalPoints.toFinset,
        (-1 : ℤ) ^ (manifoldMorseIndex (𝓡 m) f p) := by
  have hmorse := hf.finsum_neg_one_pow_mul_finrank_singularHomology (ModuleCat.of ℝ ℝ)
  rw [ModuleCat.finrank_of_self, Nat.cast_one, one_mul,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hf.finite_criticalPoints le_rfl] at hmorse
  rw [← hmorse, deRhamEulerChar_def]
  have hbetti : ∀ k : ℕ,
      finrank ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
          (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) = deRhamBetti (𝓡 m) M k := fun k ↦ by
    rw [deRhamBetti_def, (deRhamEquiv (𝓡 m) M k).finrank_eq,
      TopCat.finrank_singularCohomology (k := ℝ) (TopCat.of M) k]
  simp_rw [hbetti]
  refine (finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_).symm
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hle
  rw [not_lt, Nat.succ_le_iff] at hle
  simp [deRhamBetti_eq_zero_of_lt (𝓡 m) M hle] at hk

end TauCeti
