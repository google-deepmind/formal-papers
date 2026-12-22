module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow

/-!
# Hilbert-Space Fractional Power Order, Convexity, and Inversion Order

Order and convexity/concavity theory for matrix and Hilbert-space operator inversion `Ring.inverse`
and real continuous-functional-calculus powers `a ^ p` (`CFC.rpow`) beyond Mathlib's `[0, 1]`
C⋆-algebra regime:

1. **Unital C⋆-algebras (`CStarAlgebra`)**: Loewner convexity of `a ↦ a ^ p` on `Ici 0` for
   `p ∈ [1, 2]` (`CFC.convexOn_rpow_of_mem_Icc_one_two`), and Loewner antitonicity and convexity
   of `a ↦ a ^ p` on `{a | IsStrictlyPositive a}` for `p ∈ [-1, 0]`
   (`CFC.antitoneOn_rpow_of_mem_Icc_neg_one_zero`, `CFC.convexOn_rpow_of_mem_Icc_neg_one_zero`).
2. **Realification & Complexification Transfer**: order, strict-positivity, inversion, and power
   preservation/reflection along `ContinuousLinearMap.restrictScalars` (for any `RCLike 𝕜`) and
   `ContinuousLinearMap.complexifyL2`.
3. **Hilbert-Space Operators (`E →L[𝕜] E`, any `RCLike 𝕜`, arbitrary dimension)**: strict positivity
   closure, Loewner antitonicity and convexity of `Ring.inverse`, Loewner monotonicity and
   concavity of `A ↦ A ^ p` for `p ∈ [0, 1]`, convexity for `p ∈ [1, 2]`, antitonicity and convexity
   for `p ∈ [-1, 0]`, similarity uniqueness of positive-spectrum square roots,
   `Matrix.toEuclideanCLM` operator-bridge identities, an infinite-dimensional `ℓ²(ℕ, ℂ)`
   positive witness, and `2 × 2` sharpness counterexamples at `p = 2` and `p = 3`.

## Main declarations

* `CFC.convexOn_rpow_of_mem_Icc_one_two`, `CFC.antitoneOn_rpow_of_mem_Icc_neg_one_zero`,
  `CFC.convexOn_rpow_of_mem_Icc_neg_one_zero`: C⋆-algebra power order and convexity for
  `p ∈ [1, 2]` and `p ∈ [-1, 0]`.
* `ContinuousLinearMap.isStrictlyPositive_add_nonneg`,
  `ContinuousLinearMap.isStrictlyPositive_nonneg_add`,
  `ContinuousLinearMap.isStrictlyPositive_add`, `ContinuousLinearMap.isStrictlyPositive_of_le`:
  additive and upward Loewner closure of strict positivity on `E →L[𝕜] E`.
* `ContinuousLinearMap.restrictScalars_nonneg_iff`, `ContinuousLinearMap.restrictScalars_le_iff`,
  `ContinuousLinearMap.isUnit_restrictScalars_iff`,
  `ContinuousLinearMap.isStrictlyPositive_restrictScalars_iff`,
  `ContinuousLinearMap.restrictScalars_ringInverse`,
  `ContinuousLinearMap.restrictScalars_rpow_of_nonneg`, `ContinuousLinearMap.restrictScalars_rpow`,
  `ContinuousLinearMap.complexifyL2_nonneg_iff`, `ContinuousLinearMap.complexifyL2_le_iff`,
  `ContinuousLinearMap.isUnit_complexifyL2_iff`,
  `ContinuousLinearMap.isStrictlyPositive_complexifyL2_iff`,
  `ContinuousLinearMap.complexifyL2_ringInverse`,
  `ContinuousLinearMap.complexifyL2_rpow_of_nonneg`, `ContinuousLinearMap.complexifyL2_rpow`:
  realification and complexification order, inversion, and power transfer.
* `ContinuousLinearMap.real_smul_eq_coe_smul`, `ContinuousLinearMap.real_smul_nonneg_of_nonneg`,
  `ContinuousLinearMap.real_smul_le_real_smul`, `ContinuousLinearMap.isStrictlyPositive_real_smul`:
  real-scalar Loewner order and strict positivity preservation on `E →L[𝕜] E`.
* `ContinuousLinearMap.ringInverse_le_ringInverse`, `ContinuousLinearMap.antitoneOn_ringInverse`,
  `ContinuousLinearMap.convexOn_isStrictlyPositive_ringInverse`,
  `ContinuousLinearMap.ringInverse_one_sub_smul_add_smul_le`,
  `ContinuousLinearMap.monotone_rpow`, `ContinuousLinearMap.rpow_le_rpow_of_mem_Icc_zero_one`,
  `ContinuousLinearMap.concaveOn_rpow`, `ContinuousLinearMap.one_sub_smul_add_smul_rpow_ge`,
  `ContinuousLinearMap.convexOn_rpow`,
  `ContinuousLinearMap.rpow_one_sub_smul_add_smul_le_of_mem_Icc_one_two`,
  `ContinuousLinearMap.antitoneOn_rpow_neg_one_zero`,
  `ContinuousLinearMap.rpow_le_rpow_of_mem_Icc_neg_one_zero`,
  `ContinuousLinearMap.convexOn_rpow_neg_one_zero`,
  `ContinuousLinearMap.rpow_one_sub_smul_add_smul_le_of_mem_Icc_neg_one_zero`: Hilbert-space
  inversion and Löwner–Heinz / Löwner–Bendat–Sherman fractional power order and convexity theorems.
* `ContinuousLinearMap.eq_ringInverse_comp_cfcSqrt_comp_of_sq_eq`,
  `ContinuousLinearMap.sq_ringInverse_comp_cfcSqrt_comp`,
  `ContinuousLinearMap.spectrum_ringInverse_comp_cfcSqrt_comp_pos`,
  `ContinuousLinearMap.eq_ringInverse_comp_rpow_half_comp_of_sq_eq`,
  `ContinuousLinearMap.sq_ringInverse_comp_rpow_half_comp`,
  `ContinuousLinearMap.spectrum_ringInverse_comp_rpow_half_comp_pos`: existence and uniqueness of
  the square root of a bounded operator similar to a positive semidefinite operator.
* `Matrix.toEuclideanCLM_nonneg_iff`, `Matrix.toEuclideanCLM_le_iff`,
  `Matrix.toEuclideanCLM_isStrictlyPositive_iff`, `Matrix.toEuclideanCLM_ringInverse`,
  `Matrix.toEuclideanCLM_rpow`, `Matrix.toEuclideanCLM_rpow_half`:
  `StarAlgEquiv` matrix-to-operator transfer lemmas.
* `ContinuousLinearMap.exists_l2_rpow_order_witness`,
  `ContinuousLinearMap.not_sq_le_sq_euclideanFinTwo`,
  `ContinuousLinearMap.not_midpoint_cube_le_euclideanFinTwo`: infinite-dimensional and `2 × 2`
  sharpness witnesses.

## References

* Frank Hansen, *A note on the parallel sum*, arXiv:2107.07935 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder NNReal

section CStarPowerOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma cfc_inv_add_algebraMap {a : A} (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    cfc (fun r : ℝ ↦ (t + r)⁻¹) a = Ring.inverse (algebraMap ℝ A t + a) := by
  have ha_sa : IsSelfAdjoint a := ha.isSelfAdjoint
  have h1 : algebraMap ℝ A t + a = cfc (fun r : ℝ ↦ t + r) a := by
    rw [cfc_const_add t (fun r : ℝ ↦ r) a, cfc_id' ℝ a ha_sa]
  have hspec : ∀ r ∈ spectrum ℝ a, t + r ≠ 0 := fun r hr ↦ by
    linarith [spectrum_nonneg_of_nonneg ha hr]
  have hcont : ContinuousOn (fun r : ℝ ↦ t + r) (spectrum ℝ a) :=
    continuousOn_const.add continuousOn_id
  rw [h1, cfc_inv (fun r : ℝ ↦ t + r) a hspec hcont ha_sa]

private lemma cfcₙ_rpowIntegrand₁₂_eq_cstar {a : A} (ha : 0 ≤ a) {p t : ℝ} (ht : 0 < t) :
    cfcₙ (Real.rpowIntegrand₁₂ p t) a =
      t ^ (p - 1) • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1) := by
  have ha_sa : IsSelfAdjoint a := ha.isSelfAdjoint
  have hqsp : ∀ r ∈ quasispectrum ℝ a, t + r ≠ 0 := fun r hr ↦ by
    linarith [quasispectrum_nonneg_of_nonneg a ha r hr]
  have hcont : ContinuousOn (Real.rpowIntegrand₁₂ p t) (quasispectrum ℝ a) := by
    refine ContinuousOn.congr
      (f := fun r : ℝ ↦ t ^ (p - 1) * (t⁻¹ * r + t * (t + r)⁻¹ - 1)) ?_ fun r _ ↦ rfl
    refine ContinuousOn.const_mul ?_ _
    refine ContinuousOn.sub (ContinuousOn.add (continuousOn_id.const_mul _) ?_) continuousOn_const
    exact ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
      fun r hr h0 ↦ hqsp r hr h0) _
  have hsp : ∀ r ∈ spectrum ℝ a, t + r ≠ 0 := fun r hr ↦ by
    linarith [spectrum_nonneg_of_nonneg ha hr]
  have hfinv : ContinuousOn (fun r : ℝ ↦ (t + r)⁻¹) (spectrum ℝ a) :=
    ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun r hr h0 ↦ hsp r hr h0
  have hfrhs : ContinuousOn (fun r : ℝ ↦ t⁻¹ * r + t * (t + r)⁻¹ - 1) (spectrum ℝ a) :=
    ((continuousOn_id.const_mul _).add (hfinv.const_mul _)).sub continuousOn_const
  rw [cfcₙ_eq_cfc (hf := hcont) (hf0 := Real.rpowIntegrand₁₂_zero ht)]
  change cfc (fun r : ℝ ↦ t ^ (p - 1) * (t⁻¹ * r + t * (t + r)⁻¹ - 1)) a = _
  rw [cfc_const_mul (t ^ (p - 1)) (fun r : ℝ ↦ t⁻¹ * r + t * (t + r)⁻¹ - 1) a hfrhs]
  congr 1
  rw [cfc_sub (a := a) (f := fun r : ℝ ↦ t⁻¹ * r + t * (t + r)⁻¹) (g := fun _ : ℝ ↦ (1 : ℝ))
      ((continuousOn_id.const_mul _).add (hfinv.const_mul _)) continuousOn_const,
    cfc_add (a := a) (f := fun r : ℝ ↦ t⁻¹ * r) (g := fun r : ℝ ↦ t * (t + r)⁻¹)
      (continuousOn_id.const_mul _) (hfinv.const_mul _),
    cfc_const_mul t⁻¹ (fun r : ℝ ↦ r) a continuousOn_id,
    cfc_id' ℝ a ha_sa,
    cfc_const_mul t (fun r : ℝ ↦ (t + r)⁻¹) a hfinv,
    cfc_const_one ℝ a ha_sa, cfc_inv_add_algebraMap ha ht]

private lemma ringInverse_algebraMap_add_ringInverse {a : A} (ha : IsStrictlyPositive a)
    {t : ℝ} (ht : 0 < t) :
    Ring.inverse (algebraMap ℝ A t + Ring.inverse a) =
      t⁻¹ • (1 : A) - (t ^ 2)⁻¹ • Ring.inverse (algebraMap ℝ A t⁻¹ + a) := by
  have ha_unit : IsUnit a := ha.isUnit
  have h1 : IsStrictlyPositive (algebraMap ℝ A t⁻¹ + a) :=
    (isStrictlyPositive_algebraMap (inv_pos.mpr ht)).add_nonneg ha.nonneg
  have h2 : IsStrictlyPositive (algebraMap ℝ A t + Ring.inverse a) :=
    (isStrictlyPositive_algebraMap ht).add_nonneg ha.ringInverse.nonneg
  set R : A := Ring.inverse (algebraMap ℝ A t⁻¹ + a)
  have hR_mul : (algebraMap ℝ A t⁻¹ + a) * R = 1 := Ring.mul_inverse_cancel _ h1.isUnit
  have h_mul : (algebraMap ℝ A t + Ring.inverse a) * (t⁻¹ • (a * R)) = 1 := by
    calc (algebraMap ℝ A t + Ring.inverse a) * (t⁻¹ • (a * R))
        = (t • (1 : A) + Ring.inverse a) * (t⁻¹ • a * R) := by
            rw [← Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
      _ = ((t • (1 : A) + Ring.inverse a) * (t⁻¹ • a)) * R := by rw [mul_assoc]
      _ = (a + t⁻¹ • (1 : A)) * R := by
            rw [add_mul, smul_mul_smul_comm, mul_inv_cancel₀ ht.ne', one_smul, one_mul,
              mul_smul_comm, Ring.inverse_mul_cancel a ha_unit]
      _ = 1 := by rwa [add_comm a, ← Algebra.algebraMap_eq_smul_one]
  have h_inv_eq : Ring.inverse (algebraMap ℝ A t + Ring.inverse a) = t⁻¹ • (a * R) := by
    calc Ring.inverse (algebraMap ℝ A t + Ring.inverse a)
        = Ring.inverse (algebraMap ℝ A t + Ring.inverse a) *
            ((algebraMap ℝ A t + Ring.inverse a) * (t⁻¹ • (a * R))) := by rw [h_mul, mul_one]
      _ = (Ring.inverse (algebraMap ℝ A t + Ring.inverse a) *
            (algebraMap ℝ A t + Ring.inverse a)) * (t⁻¹ • (a * R)) := by rw [← mul_assoc]
      _ = t⁻¹ • (a * R) := by rw [Ring.inverse_mul_cancel _ h2.isUnit, one_mul]
  have haR : t⁻¹ • (a * R) = t⁻¹ • ((1 : A) - t⁻¹ • R) := by
    have ha_split : a * R = (algebraMap ℝ A t⁻¹ + a) * R - (t⁻¹ • R) := by
      rw [add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_sub_cancel_left]
    rw [ha_split, hR_mul, smul_sub]
  rw [h_inv_eq, haR, smul_sub, smul_smul, ← sq, ← inv_pow]

private lemma isStrictlyPositive_rpow_neg {a : A} (ha : IsStrictlyPositive a) (q : ℝ) :
    a ^ (-q) = (Ring.inverse a) ^ q := by
  let u : Aˣ := ha.isUnit.unit
  have hu : (u : A) = a := IsUnit.unit_spec ha.isUnit
  have hu_inv : ((u⁻¹ : Aˣ) : A) = Ring.inverse a := by
    rw [← Ring.inverse_unit u, hu]
  simpa [hu, hu_inv] using CFC.rpow_neg u q (by rw [hu]; exact ha.nonneg)

namespace CFC

private lemma convexOn_cfcₙ_rpowIntegrand₁₂ {p t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (Ici (0 : A)) (cfcₙ (Real.rpowIntegrand₁₂ p t)) := by
  have hsub : (Ici (0 : A)).EqOn (cfcₙ (Real.rpowIntegrand₁₂ p t))
      (fun a : A ↦ t ^ (p - 1) • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1)) :=
    fun a ha ↦ cfcₙ_rpowIntegrand₁₂_eq_cstar ha ht
  refine ConvexOn.congr ?_ hsub.symm
  refine ⟨convex_Ici 0, fun a ha b hb u v hu hv huv ↦ ?_⟩
  dsimp only
  have hinv := (CStarAlgebra.convexOn_ringInverse_algebraMap_add (A := A) ht).2 ha hb hu hv huv
  dsimp only at hinv
  have hcomb : t⁻¹ • (u • a + v • b) + t • Ring.inverse (algebraMap ℝ A t + (u • a + v • b)) - 1 ≤
      u • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1) +
        v • (t⁻¹ • b + t • Ring.inverse (algebraMap ℝ A t + b) - 1) := by
    have hlin : u • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1) +
          v • (t⁻¹ • b + t • Ring.inverse (algebraMap ℝ A t + b) - 1) =
        t⁻¹ • (u • a + v • b) +
          t • (u • Ring.inverse (algebraMap ℝ A t + a) + v • Ring.inverse (algebraMap ℝ A t + b)) -
          (u + v) • (1 : A) := by
      simp only [smul_sub, smul_add, smul_smul, add_smul]
      abel_nf
      simp only [mul_comm u t, mul_comm v t, mul_comm u t⁻¹, mul_comm v t⁻¹]
      abel
    rw [hlin, huv, one_smul]
    exact sub_le_sub_right (add_le_add le_rfl (smul_le_smul_of_nonneg_left hinv ht.le)) 1
  have hscaled := smul_le_smul_of_nonneg_left hcomb (Real.rpow_nonneg ht.le (p - 1))
  have hrhs : t ^ (p - 1) • (u • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1) +
        v • (t⁻¹ • b + t • Ring.inverse (algebraMap ℝ A t + b) - 1)) =
      u • t ^ (p - 1) • (t⁻¹ • a + t • Ring.inverse (algebraMap ℝ A t + a) - 1) +
        v • t ^ (p - 1) • (t⁻¹ • b + t • Ring.inverse (algebraMap ℝ A t + b) - 1) := by
    rw [smul_add, smul_comm u, smul_comm v]
  rwa [hrhs] at hscaled

/-- Operator convexity of `a ↦ a ^ p` for `p ∈ [1, 2]` on `Ici (0 : A)` in any unital
C⋆-algebra. -/
theorem convexOn_rpow_of_mem_Icc_one_two {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    ConvexOn ℝ (Ici (0 : A)) (fun a : A ↦ a ^ p) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp1
  · exact (convexOn_id (convex_Ici (0 : A))).congr fun a ha ↦ (CFC.rpow_one a ha).symm
  rcases eq_or_lt_of_le hp.2 with rfl | hp2
  · refine ⟨convex_Ici 0, fun a ha b hb u v hu hv huv ↦ ?_⟩
    dsimp only
    have hcomb : 0 ≤ u • a + v • b := add_nonneg (smul_nonneg hu ha) (smul_nonneg hv hb)
    have hsq (m : A) (hm : 0 ≤ m) : m ^ (2 : ℝ) = m * m := by
      simpa [sq] using (CFC.rpow_natCast m 2 hm : m ^ ((2 : ℕ) : ℝ) = m ^ (2 : ℕ))
    rw [hsq a ha, hsq b hb, hsq _ hcomb]
    obtain rfl : u = 1 - v := eq_sub_of_add_eq huv
    have hexp : (1 - v) • (a * a) + v • (b * b) - ((1 - v) • a + v • b) * ((1 - v) • a + v • b) =
        (v - v * v) • (star (a - b) * (a - b)) := by
      have hdiff_sa : IsSelfAdjoint (a - b) := ha.isSelfAdjoint.sub hb.isSelfAdjoint
      rw [hdiff_sa.star_eq]
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, sub_smul,
        one_smul, smul_sub, smul_add, smul_smul]
      abel
    have hvcoeff : (1 - v) * v = v - v * v := by ring
    exact sub_nonneg.mp
      (hexp ▸ hvcoeff ▸ smul_nonneg (mul_nonneg hu hv) (star_mul_self_nonneg (a - b)))
  · let pnn : ℝ≥0 := ⟨p, by linarith⟩
    have hpnn_pos : 0 < pnn := by exact_mod_cast (by linarith : (0 : ℝ) < p)
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂ A
      (⟨hp1, hp2⟩ : pnn ∈ Ioo (1 : ℝ≥0) 2)
    have hcongr : (Ici (0 : A)).EqOn (fun a : A ↦ a ^ p)
        (fun a : A ↦ ∫ t in Ioi 0, cfcₙ (Real.rpowIntegrand₁₂ p t) a ∂μ) := fun a ha ↦ by
      change a ^ (pnn : ℝ) = _
      rw [← CFC.nnrpow_eq_rpow hpnn_pos]
      exact (hμ a ha).2
    refine ConvexOn.congr ?_ hcongr.symm
    refine integral_convexOn_of_integrand_ae (convex_Ici 0) ?_ fun a ha ↦ (hμ a ha).1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact convexOn_cfcₙ_rpowIntegrand₁₂ ht

/-- Operator antitonicity of `a ↦ a ^ p` for `p ∈ [-1, 0]` on strictly positive elements of any
unital C⋆-algebra. -/
theorem antitoneOn_rpow_of_mem_Icc_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0) :
    AntitoneOn (fun a : A ↦ a ^ p) {a | IsStrictlyPositive a} := by
  intro a ha b _ hab
  dsimp only
  have hAp : a ^ p = (Ring.inverse a) ^ (-p) := by
    simpa only [neg_neg] using isStrictlyPositive_rpow_neg ha (-p)
  have hBp : b ^ p = (Ring.inverse b) ^ (-p) := by
    simpa only [neg_neg] using isStrictlyPositive_rpow_neg ‹IsStrictlyPositive b› (-p)
  rw [hAp, hBp]
  exact CFC.rpow_le_rpow ⟨by linarith [hp.2], by linarith [hp.1]⟩
    (CStarAlgebra.ringInverse_le_ringInverse hab ha)

/-- Operator convexity of `a ↦ a ^ p` for `p ∈ [-1, 0]` on `{a | IsStrictlyPositive a}` in any
unital C⋆-algebra. -/
theorem convexOn_rpow_of_mem_Icc_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0) :
    ConvexOn ℝ {a : A | IsStrictlyPositive a} (fun a : A ↦ a ^ p) := by
  have hconv : Convex ℝ {a : A | IsStrictlyPositive a} :=
    CStarAlgebra.convexOn_ringInverse.1
  have hq : -p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rcases eq_or_lt_of_le hq.1 with hq0 | hq0
  · obtain rfl : p = 0 := by linarith
    exact (convexOn_const (1 : A) hconv).congr fun a ha ↦ (CFC.rpow_zero a ha.nonneg).symm
  rcases eq_or_lt_of_le hq.2 with hq1 | hq1
  · obtain rfl : p = -1 := by linarith
    exact CStarAlgebra.convexOn_ringInverse.congr fun a ha ↦ CFC.inverse_eq_rpow_neg_one ha
  · set q := -p
    let qnn : ℝ≥0 := ⟨q, hq0.le⟩
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ A
      (⟨hq0, hq1⟩ : qnn ∈ Ioo (0 : ℝ≥0) 1)
    have hterm_eq : ∀ {t : ℝ}, 0 < t → ∀ {m : A}, IsStrictlyPositive m →
        cfcₙ (Real.rpowIntegrand₀₁ q t) (Ring.inverse m) =
          t ^ (q - 2) • Ring.inverse (algebraMap ℝ A t⁻¹ + m) := by
      intro t ht m hm
      have hminv : 0 ≤ Ring.inverse m := hm.ringInverse.nonneg
      have hminv_sa : IsSelfAdjoint (Ring.inverse m) := hminv.isSelfAdjoint
      have hcont : ContinuousOn (Real.rpowIntegrand₀₁ q t) (quasispectrum ℝ (Ring.inverse m)) :=
        (Real.continuousOn_rpowIntegrand₀₁_Ici ⟨hq0, hq1⟩ ht).mono
          (quasispectrum_nonneg_of_nonneg _ hminv)
      have hsp : ∀ r ∈ spectrum ℝ (Ring.inverse m), t + r ≠ 0 := fun r hr ↦ by
        linarith [spectrum_nonneg_of_nonneg hminv hr]
      have hfinv : ContinuousOn (fun r : ℝ ↦ (t + r)⁻¹) (spectrum ℝ (Ring.inverse m)) :=
        ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun r hr h0 ↦ hsp r hr h0
      rw [cfcₙ_eq_cfc (hf := hcont) (hf0 := Real.rpowIntegrand₀₁_zero_right),
        Real.rpowIntegrand₀₁_eq_sub hq1.ne ht,
        cfc_sub (a := Ring.inverse m) (fun _ : ℝ ↦ t ^ (q - 1)) (fun r : ℝ ↦ t ^ q * (t + r)⁻¹)
          continuousOn_const (hfinv.const_mul _),
        cfc_const (t ^ (q - 1)) (Ring.inverse m) hminv_sa,
        cfc_const_mul (t ^ q) (fun r : ℝ ↦ (t + r)⁻¹) (Ring.inverse m) hfinv,
        cfc_inv_add_algebraMap hminv ht, ringInverse_algebraMap_add_ringInverse hm ht,
        Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, smul_smul]
      have hpow1 : t ^ q * t⁻¹ = t ^ (q - 1) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, sub_eq_add_neg]
      have hpow2 : t ^ q * (t ^ 2)⁻¹ = t ^ (q - 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
        norm_num
        ring_nf
      rw [hpow1, hpow2]
      abel
    have hcongr : ({a : A | IsStrictlyPositive a}).EqOn (fun a : A ↦ a ^ p)
        (fun a : A ↦ ∫ t in Ioi 0, cfcₙ (Real.rpowIntegrand₀₁ q t) (Ring.inverse a) ∂μ) := by
      intro a ha
      have hAp : a ^ p = (Ring.inverse a) ^ q := by
        simpa only [q, neg_neg] using isStrictlyPositive_rpow_neg ha (-p)
      dsimp only
      rw [hAp]
      change (Ring.inverse a) ^ (qnn : ℝ) = _
      rw [← CFC.nnrpow_eq_rpow (hq0 : 0 < qnn)]
      exact (hμ (Ring.inverse a) ha.ringInverse.nonneg).2
    refine ConvexOn.congr ?_ hcongr.symm
    refine ⟨hconv, fun a ha b hb u v hu hv huv ↦ ?_⟩
    have hcomb : IsStrictlyPositive (u • a + v • b) := hconv ha hb hu hv huv
    have hintA : IntegrableOn (fun t ↦ u • cfcₙ (Real.rpowIntegrand₀₁ q t) (Ring.inverse a))
        (Ioi 0) μ :=
      (hμ (Ring.inverse a) ha.ringInverse.nonneg).1.smul u
    have hintB : IntegrableOn (fun t ↦ v • cfcₙ (Real.rpowIntegrand₀₁ q t) (Ring.inverse b))
        (Ioi 0) μ :=
      (hμ (Ring.inverse b) hb.ringInverse.nonneg).1.smul v
    dsimp only
    rw [← integral_smul, ← integral_smul, ← integral_add hintA hintB]
    refine integral_mono_ae (hμ (Ring.inverse (u • a + v • b)) hcomb.ringInverse.nonneg).1
      (hintA.add hintB) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    rw [hterm_eq ht_pos hcomb, hterm_eq ht_pos ha, hterm_eq ht_pos hb]
    have hstep := (CStarAlgebra.convexOn_ringInverse_algebraMap_add (A := A)
      (inv_pos.mpr ht_pos)).2 ha.nonneg hb.nonneg hu hv huv
    have hscaled := smul_le_smul_of_nonneg_left hstep (Real.rpow_nonneg ht_pos.le (q - 2))
    have hrhs : t ^ (q - 2) • (u • Ring.inverse (algebraMap ℝ A t⁻¹ + a) +
          v • Ring.inverse (algebraMap ℝ A t⁻¹ + b)) =
        u • t ^ (q - 2) • Ring.inverse (algebraMap ℝ A t⁻¹ + a) +
          v • t ^ (q - 2) • Ring.inverse (algebraMap ℝ A t⁻¹ + b) := by
      rw [smul_add, smul_comm u, smul_comm v]
    rwa [hrhs] at hscaled

end CFC

end CStarPowerOrder

namespace ContinuousLinearMap

section StrictPositivityAdd

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Adding a positive semidefinite operator to a strictly positive operator preserves strict
positivity over any `RCLike` scalar field. -/
theorem isStrictlyPositive_add_nonneg {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A)
    (hB : 0 ≤ B) : IsStrictlyPositive (A + B) := by
  obtain ⟨hAsa, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hA
  have hBp := nonneg_iff_isPositive.mp hB
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hAsa.add hBp.isSelfAdjoint, c, hc, fun x ↦ ?_⟩
  rw [add_apply, inner_add_right, map_add]
  exact le_add_of_le_of_nonneg (hcoer x) (hBp.re_inner_nonneg_right x)

/-- Adding a strictly positive operator to a positive semidefinite operator preserves strict
positivity over any `RCLike` scalar field. -/
theorem isStrictlyPositive_nonneg_add {A B : E →L[𝕜] E} (hA : 0 ≤ A)
    (hB : IsStrictlyPositive B) : IsStrictlyPositive (A + B) :=
  add_comm A B ▸ isStrictlyPositive_add_nonneg hB hA

/-- The sum of two strictly positive operators is strictly positive over any `RCLike` scalar field.
-/
theorem isStrictlyPositive_add {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) : IsStrictlyPositive (A + B) :=
  isStrictlyPositive_add_nonneg hA hB.nonneg

/-- Any operator Loewner above a strictly positive operator is strictly positive over any
`RCLike` scalar field. -/
theorem isStrictlyPositive_of_le {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hAB : A ≤ B) :
    IsStrictlyPositive B := by
  simpa only [add_sub_cancel] using isStrictlyPositive_add_nonneg hA (sub_nonneg.mpr hAB)

end StrictPositivityAdd

section RealifyComplexifyTransfer

section Realify
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Realification preserves and reflects operator nonnegativity in the Loewner order. -/
theorem restrictScalars_nonneg_iff (T : E →L[𝕜] E) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    0 ≤ T.restrictScalars ℝ ↔ 0 ≤ T := by
  intro _
  simp only [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_restrictScalars_iff,
    reApplyInnerSelf_apply, real_inner_eq_re_inner 𝕜, coe_restrictScalars', RCLike.re_to_real]

/-- Realification preserves and reflects Loewner ordering `S ≤ T`. -/
theorem restrictScalars_le_iff (S T : E →L[𝕜] E) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    S.restrictScalars ℝ ≤ T.restrictScalars ℝ ↔ S ≤ T := by
  intro _
  have hnn : 0 ≤ (T - S).restrictScalars ℝ ↔ 0 ≤ T - S := restrictScalars_nonneg_iff (T - S)
  rw [le_def, le_def, ← nonneg_iff_isPositive, ← nonneg_iff_isPositive, ← hnn, restrictScalars_sub]

/-- Realification preserves and reflects invertibility for every bounded linear operator. -/
theorem isUnit_restrictScalars_iff (T : E →L[𝕜] E) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    IsUnit (T.restrictScalars ℝ) ↔ IsUnit T := by
  intro _
  simp only [isUnit_iff_bijective, coe_restrictScalars']

/-- Realification preserves and reflects strict positivity. -/
theorem isStrictlyPositive_restrictScalars_iff (T : E →L[𝕜] E) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    IsStrictlyPositive (T.restrictScalars ℝ) ↔ IsStrictlyPositive T := by
  intro _
  have hnn : 0 ≤ T.restrictScalars ℝ ↔ 0 ≤ T := restrictScalars_nonneg_iff T
  have hunit : IsUnit (T.restrictScalars ℝ) ↔ IsUnit T := isUnit_restrictScalars_iff T
  simp only [IsStrictlyPositive.iff_of_unital, hnn, hunit]

/-- Realification commutes unconditionally with `Ring.inverse`. -/
theorem restrictScalars_ringInverse (T : E →L[𝕜] E) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    (Ring.inverse T).restrictScalars ℝ = Ring.inverse (T.restrictScalars ℝ) := by
  intro _
  have hunit : IsUnit (T.restrictScalars ℝ) ↔ IsUnit T := isUnit_restrictScalars_iff T
  by_cases hT : IsUnit T
  · have hmul : T.restrictScalars ℝ * (Ring.inverse T).restrictScalars ℝ = 1 := by
      ext x; simpa using DFunLike.congr_fun (Ring.mul_inverse_cancel T hT) x
    have hinv : (Ring.inverse T).restrictScalars ℝ * T.restrictScalars ℝ = 1 := by
      ext x; simpa using DFunLike.congr_fun (Ring.inverse_mul_cancel T hT) x
    let u : (E →L[ℝ] E)ˣ := ⟨T.restrictScalars ℝ, (Ring.inverse T).restrictScalars ℝ, hmul, hinv⟩
    exact (Ring.inverse_unit u).symm
  · have hTr : ¬ IsUnit (T.restrictScalars ℝ) := hunit.not.mpr hT
    rw [Ring.inverse_non_unit T hT, Ring.inverse_non_unit _ hTr, restrictScalars_zero]

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Realification commutes with nonnegative real powers `T ^ p` (`0 ≤ p`). -/
theorem restrictScalars_rpow_of_nonneg (T : E →L[𝕜] E) {p : ℝ} (hp : 0 ≤ p) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    (T ^ p).restrictScalars ℝ = (T.restrictScalars ℝ) ^ p := by
  intro _
  have hnn : 0 ≤ T.restrictScalars ℝ ↔ 0 ≤ T := restrictScalars_nonneg_iff T
  by_cases hT : 0 ≤ T
  · have hTr : 0 ≤ T.restrictScalars ℝ := hnn.mpr hT
    rcases eq_or_lt_of_le hp with rfl | hp0
    · rw [CFC.rpow_zero T hT, CFC.rpow_zero _ hTr]
      rfl
    · rw [CFC.rpow_eq_cfc_real hT, CFC.rpow_eq_cfc_real hTr,
        restrictScalars_cfc (fun r ↦ r ^ p) T]
  · have hTr : ¬ 0 ≤ T.restrictScalars ℝ := hnn.not.mpr hT
    rw [CFC.rpow_def, cfc_apply_of_not_predicate T hT, restrictScalars_zero,
      CFC.rpow_def, cfc_apply_of_not_predicate _ hTr]

/-- Realification commutes with arbitrary real powers `T ^ p` of a strictly positive operator. -/
theorem restrictScalars_rpow {T : E →L[𝕜] E} (hT : IsStrictlyPositive T) (p : ℝ) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    (T ^ p).restrictScalars ℝ = (T.restrictScalars ℝ) ^ p := by
  intro _
  have hsp_iff : IsStrictlyPositive (T.restrictScalars ℝ) ↔ IsStrictlyPositive T :=
    isStrictlyPositive_restrictScalars_iff T
  have hTr : IsStrictlyPositive (T.restrictScalars ℝ) := hsp_iff.mpr hT
  rw [CFC.rpow_eq_cfc_real hT.nonneg, CFC.rpow_eq_cfc_real hTr.nonneg,
    restrictScalars_cfc (fun r ↦ r ^ p) T]

end Realify

section Complexify

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Complexification preserves and reflects operator nonnegativity in the Loewner order. -/
theorem complexifyL2_nonneg_iff (T : X →L[ℝ] X) :
    0 ≤ T.complexifyL2 ↔ 0 ≤ T := by
  simp only [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_complexifyL2_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have hx := h (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
    simpa [reApplyInnerSelf_apply] using hx
  · have hz_re := h z.ofLp.re
    have hz_im := h z.ofLp.im
    have hre : RCLike.re ⟪z, T.complexifyL2 z⟫_ℂ =
        ⟪z.ofLp.re, T z.ofLp.re⟫_ℝ + ⟪z.ofLp.im, T z.ofLp.im⟫_ℝ := by
      simp [WithLp.complexification_re_inner]
    rw [reApplyInnerSelf_apply, inner_re_symm, hre]
    simpa [reApplyInnerSelf_apply, real_inner_comm] using add_nonneg hz_re hz_im

/-- Complexification preserves and reflects Loewner ordering `S ≤ T`. -/
theorem complexifyL2_le_iff (S T : X →L[ℝ] X) :
    S.complexifyL2 ≤ T.complexifyL2 ↔ S ≤ T := by
  have hsub : (T - S).complexifyL2 = T.complexifyL2 - S.complexifyL2 := by
    rw [← complexifyL2StarAlgHom_apply T, ← complexifyL2StarAlgHom_apply S,
      ← complexifyL2StarAlgHom_apply (T - S), map_sub]
  rw [le_def, le_def, ← nonneg_iff_isPositive, ← nonneg_iff_isPositive, ← hsub,
    complexifyL2_nonneg_iff]

/-- Complexification preserves and reflects invertibility for every bounded real operator. -/
theorem isUnit_complexifyL2_iff (T : X →L[ℝ] X) :
    IsUnit T.complexifyL2 ↔ IsUnit T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isUnit_iff_bijective] at h ⊢
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have hinj : T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x₁)) =
          T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x₂)) := by
        simp [hx]
      have hweq := congrArg (fun z : WithLp 2 (TauCeti.Complexification X) ↦ z.ofLp.re) (h.1 hinj)
      simpa using hweq
    · obtain ⟨z, hz⟩ := h.2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal y))
      refine ⟨z.ofLp.re, ?_⟩
      have hzeq := congrArg (fun w : WithLp 2 (TauCeti.Complexification X) ↦ w.ofLp.re) hz
      simpa using hzeq
  · rw [← complexifyL2StarAlgHom_apply]
    exact h.map (complexifyL2StarAlgHom X)

/-- Complexification preserves and reflects strict positivity. -/
theorem isStrictlyPositive_complexifyL2_iff (T : X →L[ℝ] X) :
    IsStrictlyPositive T.complexifyL2 ↔ IsStrictlyPositive T := by
  simp only [IsStrictlyPositive.iff_of_unital, complexifyL2_nonneg_iff, isUnit_complexifyL2_iff]

/-- Complexification commutes unconditionally with `Ring.inverse`. -/
theorem complexifyL2_ringInverse (T : X →L[ℝ] X) :
    (Ring.inverse T).complexifyL2 = Ring.inverse T.complexifyL2 := by
  by_cases hT : IsUnit T
  · have hmul : T.complexifyL2 * (Ring.inverse T).complexifyL2 = 1 := by
      rw [← complexifyL2StarAlgHom_apply T, ← complexifyL2StarAlgHom_apply (Ring.inverse T),
        ← map_mul, Ring.mul_inverse_cancel T hT, map_one]
    have hinv : (Ring.inverse T).complexifyL2 * T.complexifyL2 = 1 := by
      rw [← complexifyL2StarAlgHom_apply T, ← complexifyL2StarAlgHom_apply (Ring.inverse T),
        ← map_mul, Ring.inverse_mul_cancel T hT, map_one]
    exact (Ring.inverse_unit ⟨T.complexifyL2, (Ring.inverse T).complexifyL2, hmul, hinv⟩).symm
  · have hTc : ¬ IsUnit T.complexifyL2 := (isUnit_complexifyL2_iff T).not.mpr hT
    rw [Ring.inverse_non_unit T hT, Ring.inverse_non_unit _ hTc, complexifyL2_zero]

/-- Complexification commutes with nonnegative real powers `T ^ p` (`0 ≤ p`). -/
theorem complexifyL2_rpow_of_nonneg (T : X →L[ℝ] X) {p : ℝ} (hp : 0 ≤ p) :
    (T ^ p).complexifyL2 = T.complexifyL2 ^ p := by
  by_cases hT : 0 ≤ T
  · rcases eq_or_lt_of_le hp with rfl | hp0
    · rw [CFC.rpow_zero T hT, CFC.rpow_zero _ ((complexifyL2_nonneg_iff T).mpr hT),
        ← complexifyL2StarAlgHom_apply]
      exact map_one (complexifyL2StarAlgHom X)
    · have hTc : 0 ≤ T.complexifyL2 := (complexifyL2_nonneg_iff T).mpr hT
      rw [CFC.rpow_eq_cfc_real hT, CFC.rpow_eq_cfc_real hTc,
        complexifyL2_cfc (fun r ↦ r ^ p) T]
  · have hTc : ¬ 0 ≤ T.complexifyL2 := (complexifyL2_nonneg_iff T).not.mpr hT
    rw [CFC.rpow_def, cfc_apply_of_not_predicate T hT, complexifyL2_zero,
      CFC.rpow_def, cfc_apply_of_not_predicate _ hTc]

/-- Complexification commutes with arbitrary real powers `T ^ p` of a strictly positive operator. -/
theorem complexifyL2_rpow {T : X →L[ℝ] X} (hT : IsStrictlyPositive T) (p : ℝ) :
    (T ^ p).complexifyL2 = T.complexifyL2 ^ p := by
  have hTc : IsStrictlyPositive T.complexifyL2 := (isStrictlyPositive_complexifyL2_iff T).mpr hT
  rw [CFC.rpow_eq_cfc_real hT.nonneg, CFC.rpow_eq_cfc_real hTc.nonneg,
    complexifyL2_cfc (fun r ↦ r ^ p) T]

end Complexify

end RealifyComplexifyTransfer

/-! ### Hilbert-Space Operator Inversion Order, Löwner–Heinz, and Power Convexity -/

section RealSMulHelpers

section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma restrictScalars_ofReal_smul (r : ℝ) (T : E →L[𝕜] E) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    ((r : 𝕜) • T).restrictScalars ℝ = r • (T.restrictScalars ℝ) := by
  intro _
  ext x
  simp only [coe_restrictScalars', smul_apply]
  exact (RCLike.real_smul_eq_coe_smul r (T x)).symm

private lemma complexify_restrict_linComb (a b : ℝ) (A B : E →L[𝕜] E) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    ((((a : 𝕜) • A + (b : 𝕜) • B).restrictScalars ℝ)).complexifyL2 =
      a • (A.restrictScalars ℝ).complexifyL2 + b • (B.restrictScalars ℝ).complexifyL2 := by
  intro _
  rw [restrictScalars_add, restrictScalars_ofReal_smul, restrictScalars_ofReal_smul,
    complexifyL2_add, complexifyL2_smul, complexifyL2_smul]

end

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Real scalar multiplication on `E →L[𝕜] E` equals `(c : 𝕜) • T` under `IsScalarTower ℝ 𝕜`. -/
theorem real_smul_eq_coe_smul (c : ℝ) (T : E →L[𝕜] E) :
    c • T = (c : 𝕜) • T := by
  rw [Algebra.smul_def (R := ℝ), IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
    RCLike.algebraMap_eq_ofReal, ← Algebra.smul_def (R := 𝕜)]

variable [CompleteSpace E]

/-- Nonnegative real scalar multiples preserve Loewner nonnegativity on `E →L[𝕜] E`. -/
theorem real_smul_nonneg_of_nonneg {c : ℝ} {T : E →L[𝕜] E} (hc : 0 ≤ c) (hT : 0 ≤ T) :
    0 ≤ c • T := by
  rw [real_smul_eq_coe_smul, nonneg_iff_isPositive, isPositive_def']
  have hTp := nonneg_iff_isPositive.mp hT
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, hTp.isSelfAdjoint.star_eq]
  · rw [reApplyInnerSelf_apply, inner_re_symm, smul_apply, inner_smul_right,
      RCLike.re_ofReal_mul]
    exact mul_nonneg hc (by simpa [reApplyInnerSelf_apply, inner_re_symm] using
      hTp.re_inner_nonneg_right x)

/-- Nonnegative real scalar multiplication is monotone in the Loewner order on `E →L[𝕜] E`. -/
theorem real_smul_le_real_smul {c : ℝ} {S T : E →L[𝕜] E} (hc : 0 ≤ c) (hST : S ≤ T) :
    c • S ≤ c • T := by
  rw [← sub_nonneg, ← smul_sub]
  exact real_smul_nonneg_of_nonneg hc (sub_nonneg.mpr hST)

/-- Strictly positive real scalar multiples preserve `IsStrictlyPositive` on `E →L[𝕜] E`. -/
theorem isStrictlyPositive_real_smul {c : ℝ} {T : E →L[𝕜] E} (hc : 0 < c)
    (hT : IsStrictlyPositive T) : IsStrictlyPositive (c • T) := by
  refine IsStrictlyPositive.iff_of_unital.mpr ⟨real_smul_nonneg_of_nonneg hc.le hT.nonneg, ?_⟩
  rw [real_smul_eq_coe_smul]
  let u : (E →L[𝕜] E)ˣ :=
    { val := (c : 𝕜) • T
      inv := (c⁻¹ : 𝕜) • Ring.inverse T
      val_inv := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (by exact_mod_cast hc.ne'), one_smul,
          Ring.mul_inverse_cancel T hT.isUnit]
      inv_val := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_smul,
          Ring.inverse_mul_cancel T hT.isUnit] }
  exact u.isUnit

private lemma convex_Ici_zero_op : Convex ℝ (Ici (0 : E →L[𝕜] E)) := by
  refine convex_iff_forall_pos.mpr fun A hA B hB a b ha hb _ ↦ ?_
  exact add_nonneg (real_smul_nonneg_of_nonneg ha.le hA) (real_smul_nonneg_of_nonneg hb.le hB)

end RealSMulHelpers

section ComplexifyRestrictHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma complexify_restrict_le {S T : E →L[𝕜] E}
    (h : let := InnerProductSpace.rclikeToReal 𝕜 E
      (S.restrictScalars ℝ).complexifyL2 ≤ (T.restrictScalars ℝ).complexifyL2) :
    S ≤ T := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  have hle : S.restrictScalars ℝ ≤ T.restrictScalars ℝ ↔ S ≤ T := restrictScalars_le_iff S T
  exact hle.mp ((complexifyL2_le_iff _ _).mp h)

private lemma complexify_restrict_nonneg {S : E →L[𝕜] E} (hS : 0 ≤ S) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    0 ≤ (S.restrictScalars ℝ).complexifyL2 := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  have hnn : 0 ≤ S.restrictScalars ℝ ↔ 0 ≤ S := restrictScalars_nonneg_iff S
  exact (complexifyL2_nonneg_iff _).mpr (hnn.mpr hS)

private lemma complexify_restrict_isStrictlyPositive {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    IsStrictlyPositive (S.restrictScalars ℝ).complexifyL2 := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  have hsp : IsStrictlyPositive (S.restrictScalars ℝ) ↔ IsStrictlyPositive S :=
    isStrictlyPositive_restrictScalars_iff S
  exact (isStrictlyPositive_complexifyL2_iff _).mpr (hsp.mpr hS)

end ComplexifyRestrictHelpers

section HilbertInversionOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Operator inversion is Loewner antitone on strictly positive bounded Hilbert-space operators
in arbitrary dimension over any `RCLike` field: `0 < A ≤ B → Ring.inverse B ≤ Ring.inverse A`. -/
theorem ringInverse_le_ringInverse {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hAB : A ≤ B) :
    Ring.inverse B ≤ Ring.inverse A := by
  refine complexify_restrict_le ?_
  intro _
  have hA' : IsStrictlyPositive (A.restrictScalars ℝ).complexifyL2 :=
    complexify_restrict_isStrictlyPositive hA
  have hle : A.restrictScalars ℝ ≤ B.restrictScalars ℝ ↔ A ≤ B := restrictScalars_le_iff A B
  have hAB' : (A.restrictScalars ℝ).complexifyL2 ≤ (B.restrictScalars ℝ).complexifyL2 :=
    (complexifyL2_le_iff _ _).mpr (hle.mpr hAB)
  have hinvA : (Ring.inverse A).restrictScalars ℝ = Ring.inverse (A.restrictScalars ℝ) :=
    restrictScalars_ringInverse A
  have hinvB : (Ring.inverse B).restrictScalars ℝ = Ring.inverse (B.restrictScalars ℝ) :=
    restrictScalars_ringInverse B
  rw [hinvB, hinvA, complexifyL2_ringInverse, complexifyL2_ringInverse]
  exact CStarAlgebra.ringInverse_le_ringInverse hAB' hA'

/-- `Ring.inverse` is `AntitoneOn` `{A : E →L[𝕜] E | IsStrictlyPositive A}`. -/
theorem antitoneOn_ringInverse :
    AntitoneOn (Ring.inverse : (E →L[𝕜] E) → (E →L[𝕜] E)) {A | IsStrictlyPositive A} :=
  fun _ hA _ _ hAB ↦ ringInverse_le_ringInverse hA hAB

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Operator inversion is Loewner convex on strictly positive bounded Hilbert-space operators
in arbitrary dimension: `Ring.inverse` is `ConvexOn ℝ {A | IsStrictlyPositive A}`. -/
theorem convexOn_isStrictlyPositive_ringInverse :
    ConvexOn ℝ {A : E →L[𝕜] E | IsStrictlyPositive A} Ring.inverse := by
  have hconv : Convex ℝ {A : E →L[𝕜] E | IsStrictlyPositive A} := by
    refine convex_iff_forall_pos.mpr fun A hA B hB a b ha hb _ ↦ ?_
    exact isStrictlyPositive_add (isStrictlyPositive_real_smul ha hA)
      (isStrictlyPositive_real_smul hb hB)
  refine ⟨hconv, fun A hA B hB a b ha hb hab ↦ ?_⟩
  simp_rw [real_smul_eq_coe_smul]
  refine complexify_restrict_le ?_
  intro _
  have hcomb : ((Ring.inverse ((a : 𝕜) • A + (b : 𝕜) • B)).restrictScalars ℝ).complexifyL2 =
      Ring.inverse (a • (A.restrictScalars ℝ).complexifyL2 +
        b • (B.restrictScalars ℝ).complexifyL2) := by
    rw [restrictScalars_ringInverse, complexifyL2_ringInverse, complexify_restrict_linComb]
  have hinvA : ((Ring.inverse A).restrictScalars ℝ) = Ring.inverse (A.restrictScalars ℝ) :=
    restrictScalars_ringInverse A
  have hinvB : ((Ring.inverse B).restrictScalars ℝ) = Ring.inverse (B.restrictScalars ℝ) :=
    restrictScalars_ringInverse B
  have hrhs :
      ((((a : 𝕜) • Ring.inverse A + (b : 𝕜) • Ring.inverse B).restrictScalars ℝ)).complexifyL2 =
      a • Ring.inverse (A.restrictScalars ℝ).complexifyL2 +
        b • Ring.inverse (B.restrictScalars ℝ).complexifyL2 := by
    rw [complexify_restrict_linComb, hinvA, hinvB,
      complexifyL2_ringInverse, complexifyL2_ringInverse]
  rw [hcomb, hrhs]
  exact CStarAlgebra.convexOn_ringInverse.2
    (complexify_restrict_isStrictlyPositive hA) (complexify_restrict_isStrictlyPositive hB)
    ha hb hab

/-- Pointwise convex combination inequality for operator inversion: for strictly positive
`A, B` and `t ∈ [0, 1]`,
`Ring.inverse ((1 - t) • A + t • B) ≤ (1 - t) • Ring.inverse A + t • Ring.inverse B`. -/
theorem ringInverse_one_sub_smul_add_smul_le {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Ring.inverse ((1 - t) • A + t • B) ≤ (1 - t) • Ring.inverse A + t • Ring.inverse B :=
  convexOn_isStrictlyPositive_ringInverse.2 hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end HilbertInversionOrder

section HilbertRpowOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Löwner–Heinz theorem on Hilbert spaces**: for `p ∈ [0, 1]`, `A ↦ A ^ p` is operator
monotone on `E →L[𝕜] E` in arbitrary dimension. -/
theorem monotone_rpow {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Monotone (fun A : E →L[𝕜] E ↦ A ^ p) := by
  intro A B hAB
  refine complexify_restrict_le ?_
  intro _
  have hrA : (A ^ p).restrictScalars ℝ = (A.restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg A hp.1
  have hrB : (B ^ p).restrictScalars ℝ = (B.restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg B hp.1
  have hle : A.restrictScalars ℝ ≤ B.restrictScalars ℝ ↔ A ≤ B := restrictScalars_le_iff A B
  rw [hrA, hrB, complexifyL2_rpow_of_nonneg _ hp.1, complexifyL2_rpow_of_nonneg _ hp.1]
  exact CFC.monotone_rpow hp ((complexifyL2_le_iff _ _).mpr (hle.mpr hAB))

/-- Explicit Löwner–Heinz inequality on `E →L[𝕜] E`: `A ≤ B → A ^ p ≤ B ^ p` for `p ∈ [0, 1]`. -/
theorem rpow_le_rpow_of_mem_Icc_zero_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {A B : E →L[𝕜] E}
    (hAB : A ≤ B) : A ^ p ≤ B ^ p :=
  monotone_rpow hp hAB

/-- For `p ∈ [0, 1]`, `A ↦ A ^ p` is operator concave on `Ici (0 : E →L[𝕜] E)` in arbitrary
dimension. -/
theorem concaveOn_rpow {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Ici (0 : E →L[𝕜] E)) (fun A ↦ A ^ p) := by
  refine ⟨convex_Ici_zero_op, fun A hA B hB a b ha hb hab ↦ ?_⟩
  dsimp only
  simp_rw [real_smul_eq_coe_smul]
  refine complexify_restrict_le ?_
  intro _
  have hrA : (A ^ p).restrictScalars ℝ = (A.restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg A hp.1
  have hrB : (B ^ p).restrictScalars ℝ = (B.restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg B hp.1
  have hrC : (((a : 𝕜) • A + (b : 𝕜) • B) ^ p).restrictScalars ℝ =
      (((a : 𝕜) • A + (b : 𝕜) • B).restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg _ hp.1
  have hlhs : ((((a : 𝕜) • A ^ p + (b : 𝕜) • B ^ p).restrictScalars ℝ)).complexifyL2 =
      a • (A.restrictScalars ℝ).complexifyL2 ^ p +
        b • (B.restrictScalars ℝ).complexifyL2 ^ p := by
    rw [complexify_restrict_linComb, hrA, hrB,
      complexifyL2_rpow_of_nonneg _ hp.1, complexifyL2_rpow_of_nonneg _ hp.1]
  have hrhs : (((((a : 𝕜) • A + (b : 𝕜) • B) ^ p).restrictScalars ℝ)).complexifyL2 =
      (a • (A.restrictScalars ℝ).complexifyL2 + b • (B.restrictScalars ℝ).complexifyL2) ^ p := by
    rw [hrC, complexifyL2_rpow_of_nonneg _ hp.1, complexify_restrict_linComb]
  rw [hlhs, hrhs]
  exact (CFC.concaveOn_rpow hp).2
    (complexify_restrict_nonneg hA) (complexify_restrict_nonneg hB) ha hb hab

/-- Pointwise operator concavity inequality for `p ∈ [0, 1]` on `0 ≤ A, B : E →L[𝕜] E`. -/
theorem one_sub_smul_add_smul_rpow_ge {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • A ^ p + t • B ^ p ≤ ((1 - t) • A + t • B) ^ p :=
  (concaveOn_rpow hp).2 hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- **Löwner–Bendat–Sherman theorem on `[1, 2]`**: for `p ∈ [1, 2]`, `A ↦ A ^ p` is operator
convex on `Ici (0 : E →L[𝕜] E)` in arbitrary dimension. -/
theorem convexOn_rpow {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    ConvexOn ℝ (Ici (0 : E →L[𝕜] E)) (fun A ↦ A ^ p) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp.1
  refine ⟨convex_Ici_zero_op, fun A hA B hB a b ha hb hab ↦ ?_⟩
  dsimp only
  simp_rw [real_smul_eq_coe_smul]
  refine complexify_restrict_le ?_
  intro _
  have hrA : (A ^ p).restrictScalars ℝ = (A.restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg A hp0
  have hrB : (B ^ p).restrictScalars ℝ = (B.restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg B hp0
  have hrC : (((a : 𝕜) • A + (b : 𝕜) • B) ^ p).restrictScalars ℝ =
      (((a : 𝕜) • A + (b : 𝕜) • B).restrictScalars ℝ) ^ p :=
    restrictScalars_rpow_of_nonneg _ hp0
  have hlhs : (((((a : 𝕜) • A + (b : 𝕜) • B) ^ p).restrictScalars ℝ)).complexifyL2 =
      (a • (A.restrictScalars ℝ).complexifyL2 + b • (B.restrictScalars ℝ).complexifyL2) ^ p := by
    rw [hrC, complexifyL2_rpow_of_nonneg _ hp0, complexify_restrict_linComb]
  have hrhs : ((((a : 𝕜) • A ^ p + (b : 𝕜) • B ^ p).restrictScalars ℝ)).complexifyL2 =
      a • (A.restrictScalars ℝ).complexifyL2 ^ p +
        b • (B.restrictScalars ℝ).complexifyL2 ^ p := by
    rw [complexify_restrict_linComb, hrA, hrB,
      complexifyL2_rpow_of_nonneg _ hp0, complexifyL2_rpow_of_nonneg _ hp0]
  rw [hlhs, hrhs]
  exact (CFC.convexOn_rpow_of_mem_Icc_one_two hp).2
    (complexify_restrict_nonneg hA) (complexify_restrict_nonneg hB) ha hb hab

/-- Pointwise operator convexity inequality for `p ∈ [1, 2]` on `0 ≤ A, B : E →L[𝕜] E`. -/
theorem rpow_one_sub_smul_add_smul_le_of_mem_Icc_one_two {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B) ^ p ≤ (1 - t) • A ^ p + t • B ^ p :=
  (convexOn_rpow hp).2 hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- For `p ∈ [-1, 0]`, `A ↦ A ^ p` is operator antitone on `{A : E →L[𝕜] E | IsStrictlyPositive A}`
in arbitrary dimension. -/
theorem antitoneOn_rpow_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0) :
    AntitoneOn (fun A : E →L[𝕜] E ↦ A ^ p) {A | IsStrictlyPositive A} := by
  intro A hA B hB hAB
  refine complexify_restrict_le ?_
  intro _
  have hspA : IsStrictlyPositive (A.restrictScalars ℝ) :=
    (isStrictlyPositive_restrictScalars_iff A).mpr hA
  have hspB : IsStrictlyPositive (B.restrictScalars ℝ) :=
    (isStrictlyPositive_restrictScalars_iff B).mpr hB
  have hrA : (A ^ p).restrictScalars ℝ = (A.restrictScalars ℝ) ^ p := restrictScalars_rpow hA p
  have hrB : (B ^ p).restrictScalars ℝ = (B.restrictScalars ℝ) ^ p := restrictScalars_rpow hB p
  have hle : A.restrictScalars ℝ ≤ B.restrictScalars ℝ ↔ A ≤ B := restrictScalars_le_iff A B
  rw [hrB, hrA, complexifyL2_rpow hspB p, complexifyL2_rpow hspA p]
  exact CFC.antitoneOn_rpow_of_mem_Icc_neg_one_zero hp
    (complexify_restrict_isStrictlyPositive hA) (complexify_restrict_isStrictlyPositive hB)
    ((complexifyL2_le_iff _ _).mpr (hle.mpr hAB))

/-- Explicit operator antitonicity of `A ↦ A ^ p` for `p ∈ [-1, 0]` and `0 < A ≤ B` on
`E →L[𝕜] E`. -/
theorem rpow_le_rpow_of_mem_Icc_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hAB : A ≤ B) : B ^ p ≤ A ^ p :=
  antitoneOn_rpow_neg_one_zero hp hA (isStrictlyPositive_of_le hA hAB) hAB

/-- For `p ∈ [-1, 0]`, `A ↦ A ^ p` is operator convex on `{A : E →L[𝕜] E | IsStrictlyPositive A}`
in arbitrary dimension. -/
theorem convexOn_rpow_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0) :
    ConvexOn ℝ {A : E →L[𝕜] E | IsStrictlyPositive A} (fun A ↦ A ^ p) := by
  have hconv : Convex ℝ {A : E →L[𝕜] E | IsStrictlyPositive A} :=
    convexOn_isStrictlyPositive_ringInverse.1
  refine ⟨hconv, fun A hA B hB a b ha hb hab ↦ ?_⟩
  dsimp only
  have hcomb : IsStrictlyPositive ((a : 𝕜) • A + (b : 𝕜) • B) := by
    simpa only [real_smul_eq_coe_smul] using
      (show IsStrictlyPositive (a • A + b • B) from hconv hA hB ha hb hab)
  simp_rw [real_smul_eq_coe_smul]
  refine complexify_restrict_le ?_
  intro _
  have hspA : IsStrictlyPositive (A.restrictScalars ℝ) :=
    (isStrictlyPositive_restrictScalars_iff A).mpr hA
  have hspB : IsStrictlyPositive (B.restrictScalars ℝ) :=
    (isStrictlyPositive_restrictScalars_iff B).mpr hB
  have hspC : IsStrictlyPositive (((a : 𝕜) • A + (b : 𝕜) • B).restrictScalars ℝ) :=
    (isStrictlyPositive_restrictScalars_iff _).mpr hcomb
  have hrA : (A ^ p).restrictScalars ℝ = (A.restrictScalars ℝ) ^ p := restrictScalars_rpow hA p
  have hrB : (B ^ p).restrictScalars ℝ = (B.restrictScalars ℝ) ^ p := restrictScalars_rpow hB p
  have hrC : (((a : 𝕜) • A + (b : 𝕜) • B) ^ p).restrictScalars ℝ =
      (((a : 𝕜) • A + (b : 𝕜) • B).restrictScalars ℝ) ^ p :=
    restrictScalars_rpow hcomb p
  have hlhs : (((((a : 𝕜) • A + (b : 𝕜) • B) ^ p).restrictScalars ℝ)).complexifyL2 =
      (a • (A.restrictScalars ℝ).complexifyL2 + b • (B.restrictScalars ℝ).complexifyL2) ^ p := by
    rw [hrC, complexifyL2_rpow hspC p, complexify_restrict_linComb]
  have hrhs : ((((a : 𝕜) • A ^ p + (b : 𝕜) • B ^ p).restrictScalars ℝ)).complexifyL2 =
      a • (A.restrictScalars ℝ).complexifyL2 ^ p +
        b • (B.restrictScalars ℝ).complexifyL2 ^ p := by
    rw [complexify_restrict_linComb, hrA, hrB, complexifyL2_rpow hspA p, complexifyL2_rpow hspB p]
  rw [hlhs, hrhs]
  exact (CFC.convexOn_rpow_of_mem_Icc_neg_one_zero hp).2
    (complexify_restrict_isStrictlyPositive hA) (complexify_restrict_isStrictlyPositive hB)
    ha hb hab

/-- Pointwise operator convexity inequality for `p ∈ [-1, 0]` on strictly positive
`A, B : E →L[𝕜] E`. -/
theorem rpow_one_sub_smul_add_smul_le_of_mem_Icc_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B) ^ p ≤ (1 - t) • A ^ p + t • B ^ p :=
  (convexOn_rpow_neg_one_zero hp).2 hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end HilbertRpowOrder

/-! ### Similarity Uniqueness of Positive-Spectrum Square Roots -/

section SimilarSqrt

section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)]

private lemma spectrum_ringInverse_comp_subset {S R : E →L[𝕜] E} (hS : IsUnit S) :
    spectrum ℝ (Ring.inverse S ∘L R ∘L S) ⊆ spectrum ℝ R := by
  intro r hr hu
  apply hr
  change IsUnit (algebraMap ℝ (E →L[𝕜] E) r - Ring.inverse S * R * S)
  have hconj : algebraMap ℝ (E →L[𝕜] E) r - Ring.inverse S * R * S =
      Ring.inverse S * (algebraMap ℝ (E →L[𝕜] E) r - R) * S := by
    rw [mul_sub, sub_mul, ← Algebra.commutes r (Ring.inverse S),
      mul_assoc (algebraMap ℝ (E →L[𝕜] E) r), Ring.inverse_mul_cancel S hS, mul_one]
  rw [hconj]
  exact (hS.ringInverse.mul hu).mul hS

end

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Similarity square-root uniqueness**: if `S` is invertible, `S ∘L Y ∘L Ring.inverse S` is
positive semidefinite, and `X` satisfies `X ∘L X = Y` with `0 ≤ S ∘L X ∘L Ring.inverse S`, then `X`
is uniquely given by `Ring.inverse S ∘L CFC.sqrt (S ∘L Y ∘L Ring.inverse S) ∘L S`. Moreover, that
canonical root has nonnegative real spectrum (and strictly positive real spectrum when
`S ∘L Y ∘L Ring.inverse S` is strictly positive). -/
theorem eq_ringInverse_comp_cfcSqrt_comp_of_sq_eq {S X Y : E →L[𝕜] E} (hS : IsUnit S)
    (hXX : X ∘L X = Y) (hXconj : 0 ≤ S ∘L X ∘L Ring.inverse S) :
    X = Ring.inverse S ∘L CFC.sqrt (S ∘L Y ∘L Ring.inverse S) ∘L S := by
  have hsq :
      (S ∘L X ∘L Ring.inverse S) * (S ∘L X ∘L Ring.inverse S) = S ∘L Y ∘L Ring.inverse S := by
    calc (S ∘L X ∘L Ring.inverse S) * (S ∘L X ∘L Ring.inverse S)
        = S * (X * ((Ring.inverse S * S) * (X * Ring.inverse S))) := by
            simp only [← mul_def, mul_assoc]
      _ = S * ((X * X) * Ring.inverse S) := by
            rw [Ring.inverse_mul_cancel S hS, one_mul, mul_assoc]
      _ = S ∘L Y ∘L Ring.inverse S := by rw [mul_def X X, hXX]; rfl
  have hsqrt := CFC.sqrt_unique hsq hXconj
  calc X = 1 * X * 1 := by simp
    _ = (Ring.inverse S * S) * X * (Ring.inverse S * S) := by rw [Ring.inverse_mul_cancel S hS]
    _ = Ring.inverse S * (S * X * Ring.inverse S) * S := by simp only [mul_assoc]
    _ = Ring.inverse S ∘L CFC.sqrt (S ∘L Y ∘L Ring.inverse S) ∘L S := by
          rw [show S * X * Ring.inverse S = S ∘L X ∘L Ring.inverse S from rfl, ← hsqrt]
          rfl

/-- The canonical positive-similar square root `X₀ := S⁻¹ ∘L CFC.sqrt (S Y S⁻¹) ∘L S` squares
to `Y` and has real spectrum contained in `Set.Ici 0` (and in `Set.Ioi 0` when
`S ∘L Y ∘L Ring.inverse S` is strictly positive). -/
theorem sq_ringInverse_comp_cfcSqrt_comp {S Y : E →L[𝕜] E} (hS : IsUnit S)
    (hY : 0 ≤ S ∘L Y ∘L Ring.inverse S) :
    let X₀ := Ring.inverse S ∘L CFC.sqrt (S ∘L Y ∘L Ring.inverse S) ∘L S
    0 ≤ S ∘L X₀ ∘L Ring.inverse S ∧ X₀ ∘L X₀ = Y ∧ spectrum ℝ X₀ ⊆ Ici 0 := by
  intro X₀
  set R := CFC.sqrt (S ∘L Y ∘L Ring.inverse S)
  have hconj : S ∘L X₀ ∘L Ring.inverse S = R := by
    calc S ∘L (Ring.inverse S ∘L R ∘L S) ∘L Ring.inverse S
        = (S * Ring.inverse S) * R * (S * Ring.inverse S) := by
            simp only [← mul_def, mul_assoc]
      _ = R := by rw [Ring.mul_inverse_cancel S hS, one_mul, mul_one]
  have hsq : X₀ ∘L X₀ = Y := by
    calc X₀ ∘L X₀
        = Ring.inverse S * (R * (S * Ring.inverse S) * R) * S := by
            simp only [X₀, R, ← mul_def, mul_assoc]
      _ = Ring.inverse S * (R * R) * S := by
            rw [Ring.mul_inverse_cancel S hS, mul_one]
      _ = Ring.inverse S * (S * Y * Ring.inverse S) * S := by
            rw [CFC.sqrt_mul_sqrt_self _ hY]; rfl
      _ = (Ring.inverse S * S) * Y * (Ring.inverse S * S) := by simp only [mul_assoc]
      _ = Y := by rw [Ring.inverse_mul_cancel S hS, one_mul, mul_one]
  have hspec : spectrum ℝ X₀ ⊆ Ici 0 :=
    (spectrum_ringInverse_comp_subset hS).trans fun r hr ↦
      spectrum_nonneg_of_nonneg (CFC.sqrt_nonneg _) hr
  exact ⟨hconj.symm ▸ CFC.sqrt_nonneg _, hsq, hspec⟩

/-- When `S ∘L Y ∘L Ring.inverse S` is strictly positive, the canonical positive-similar square
root `S⁻¹ ∘L CFC.sqrt (S Y S⁻¹) ∘L S` has strictly positive real spectrum. -/
theorem spectrum_ringInverse_comp_cfcSqrt_comp_pos {S Y : E →L[𝕜] E} (hS : IsUnit S)
    (hY : IsStrictlyPositive (S ∘L Y ∘L Ring.inverse S)) :
    spectrum ℝ (Ring.inverse S ∘L CFC.sqrt (S ∘L Y ∘L Ring.inverse S) ∘L S) ⊆ Ioi 0 := by
  intro r hr
  exact hY.sqrt.spectrum_pos (spectrum_ringInverse_comp_subset hS hr)

/-- Uniqueness of the positive-similar `(1 / 2 : ℝ)`-power square root
`Ring.inverse S ∘L ((S ∘L Y ∘L Ring.inverse S) ^ (1 / 2 : ℝ)) ∘L S`. -/
theorem eq_ringInverse_comp_rpow_half_comp_of_sq_eq {S X Y : E →L[𝕜] E} (hS : IsUnit S)
    (hXX : X ∘L X = Y) (hXconj : 0 ≤ S ∘L X ∘L Ring.inverse S) :
    X = Ring.inverse S ∘L ((S ∘L Y ∘L Ring.inverse S) ^ (1 / 2 : ℝ)) ∘L S := by
  simpa only [CFC.sqrt_eq_rpow] using
    eq_ringInverse_comp_cfcSqrt_comp_of_sq_eq hS hXX hXconj

/-- Existence, conjugation positivity, squaring identity, and nonnegative real spectrum of
`X₀ := Ring.inverse S ∘L ((S ∘L Y ∘L Ring.inverse S) ^ (1 / 2 : ℝ)) ∘L S`. -/
theorem sq_ringInverse_comp_rpow_half_comp {S Y : E →L[𝕜] E} (hS : IsUnit S)
    (hY : 0 ≤ S ∘L Y ∘L Ring.inverse S) :
    let X₀ := Ring.inverse S ∘L ((S ∘L Y ∘L Ring.inverse S) ^ (1 / 2 : ℝ)) ∘L S
    0 ≤ S ∘L X₀ ∘L Ring.inverse S ∧ X₀ ∘L X₀ = Y ∧ spectrum ℝ X₀ ⊆ Ici 0 := by
  simpa only [CFC.sqrt_eq_rpow] using sq_ringInverse_comp_cfcSqrt_comp hS hY

/-- When `S ∘L Y ∘L Ring.inverse S` is strictly positive, the canonical positive-similar
`(1 / 2 : ℝ)`-power square root has strictly positive real spectrum. -/
theorem spectrum_ringInverse_comp_rpow_half_comp_pos {S Y : E →L[𝕜] E} (hS : IsUnit S)
    (hY : IsStrictlyPositive (S ∘L Y ∘L Ring.inverse S)) :
    spectrum ℝ
        (Ring.inverse S ∘L ((S ∘L Y ∘L Ring.inverse S) ^ (1 / 2 : ℝ)) ∘L S) ⊆
      Ioi 0 := by
  simpa only [CFC.sqrt_eq_rpow] using spectrum_ringInverse_comp_cfcSqrt_comp_pos hS hY

end SimilarSqrt

end ContinuousLinearMap

/-! ### Matrix-to-Operator Bridges via `Matrix.toEuclideanCLM` -/

namespace Matrix

section EuclideanCLMBridge

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `Matrix.toEuclideanCLM` preserves and reflects nonnegativity: `0 ≤ toEuclideanCLM A ↔ 0 ≤ A`.
-/
theorem toEuclideanCLM_nonneg_iff (A : Matrix n n 𝕜) :
    0 ≤ toEuclideanCLM (𝕜 := 𝕜) A ↔ 0 ≤ A := by
  rw [Matrix.nonneg_iff_posSemidef, ContinuousLinearMap.nonneg_iff_isPositive,
    ← Matrix.isPositive_toEuclideanLin_iff, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

/-- `Matrix.toEuclideanCLM` preserves and reflects Loewner ordering:
`toEuclideanCLM A ≤ toEuclideanCLM B ↔ A ≤ B`. -/
theorem toEuclideanCLM_le_iff (A B : Matrix n n 𝕜) :
    toEuclideanCLM (𝕜 := 𝕜) A ≤ toEuclideanCLM (𝕜 := 𝕜) B ↔ A ≤ B := by
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive,
    Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef, ← map_sub, toEuclideanCLM_nonneg_iff]

private lemma isUnit_toEuclideanCLM_iff (A : Matrix n n 𝕜) :
    IsUnit (toEuclideanCLM (𝕜 := 𝕜) A) ↔ IsUnit A :=
  ⟨fun h ↦ by simpa using h.map (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm.toRingHom,
    fun h ↦ h.map (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toRingHom⟩

/-- `Matrix.toEuclideanCLM` preserves and reflects strict positivity / positive definiteness. -/
theorem toEuclideanCLM_isStrictlyPositive_iff (A : Matrix n n 𝕜) :
    IsStrictlyPositive (toEuclideanCLM (𝕜 := 𝕜) A) ↔ A.PosDef := by
  rw [IsStrictlyPositive.iff_of_unital, toEuclideanCLM_nonneg_iff, isUnit_toEuclideanCLM_iff,
    ← Matrix.isStrictlyPositive_iff_posDef, IsStrictlyPositive.iff_of_unital]

/-- `Matrix.toEuclideanCLM` intertwines matrix inversion with `Ring.inverse`. -/
theorem toEuclideanCLM_ringInverse (A : Matrix n n 𝕜) :
    Ring.inverse (toEuclideanCLM (𝕜 := 𝕜) A) = toEuclideanCLM (𝕜 := 𝕜) A⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  by_cases hA : IsUnit A
  · have hmul : toEuclideanCLM (𝕜 := 𝕜) A * toEuclideanCLM (𝕜 := 𝕜) (Ring.inverse A) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel A hA, map_one]
    have hinv : toEuclideanCLM (𝕜 := 𝕜) (Ring.inverse A) * toEuclideanCLM (𝕜 := 𝕜) A = 1 := by
      rw [← map_mul, Ring.inverse_mul_cancel A hA, map_one]
    exact Ring.inverse_unit
      ⟨toEuclideanCLM (𝕜 := 𝕜) A, toEuclideanCLM (𝕜 := 𝕜) (Ring.inverse A), hmul, hinv⟩
  · have heA : ¬ IsUnit (toEuclideanCLM (𝕜 := 𝕜) A) :=
      (isUnit_toEuclideanCLM_iff A).not.mpr hA
    rw [Ring.inverse_non_unit _ heA, Ring.inverse_non_unit A hA, map_zero]

/-- `Matrix.toEuclideanCLM` intertwines `CFC.rpow` on positive definite matrices. -/
theorem toEuclideanCLM_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) (p : ℝ) :
    (toEuclideanCLM (𝕜 := 𝕜) A) ^ p = toEuclideanCLM (𝕜 := 𝕜) (A ^ p) := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  have hAe : IsStrictlyPositive (e A) := (toEuclideanCLM_isStrictlyPositive_iff A).mpr hA
  have he_cont : Continuous e := Matrix.continuous_toEuclideanCLM
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun r hr ↦
      Or.inl ((Matrix.isStrictlyPositive_iff_posDef.mpr hA).spectrum_pos hr).ne'
  change (e A) ^ p = e (A ^ p)
  rw [CFC.rpow_eq_cfc_real hAe.nonneg, CFC.rpow_eq_cfc_real hA.posSemidef.nonneg]
  exact (e.toStarAlgHom.map_cfc (fun r : ℝ ↦ r ^ p) A hcont he_cont hA.isHermitian.isSelfAdjoint
    hAe.isSelfAdjoint).symm

/-- `Matrix.toEuclideanCLM` intertwines `(1 / 2)`-powers with matrix `CFC.sqrt`. -/
theorem toEuclideanCLM_rpow_half {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (toEuclideanCLM (𝕜 := 𝕜) A) ^ (1 / 2 : ℝ) = toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) := by
  rw [toEuclideanCLM_rpow hA, CFC.sqrt_eq_rpow]

end EuclideanCLMBridge

end Matrix

/-! ### Infinite-Dimensional Positive and `2 × 2` Sharpness Witnesses -/

namespace ContinuousLinearMap

section PowerOrderWitnesses

private lemma inv_succ_ofReal_norm_le_one (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma l2_summable_norm_sq {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hrp2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simpa only [hrp2, Real.rpow_natCast] using (memℓp_gen_iff hp2).mp (lp.memℓp x)

private lemma diagInvSucc_memℓp (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) * x n) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hrp2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  rw [memℓp_gen_iff hp2]
  simp only [hrp2, Real.rpow_natCast]
  refine (l2_summable_norm_sq x).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  simpa [norm_mul] using pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (inv_succ_ofReal_norm_le_one 𝕜 n)) 2

private def diagInvSuccLp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) * x n, diagInvSucc_memℓp 𝕜 x⟩
      map_add' x y := by
        ext n
        simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk, mul_add]
      map_smul' c x := by
        ext n
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, lp.coe_mk, smul_eq_mul,
          mul_left_comm] }
    1 fun x ↦ by
      let y : lp (fun _ : ℕ ↦ 𝕜) 2 :=
        ⟨fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) * x n, diagInvSucc_memℓp 𝕜 x⟩
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hrp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hnorm : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 2, ‖z‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖z n‖ ^ 2 := fun z ↦ by
        have hz := lp.norm_rpow_eq_tsum hp2 z
        simpa only [hrp2, Real.rpow_two] using hz
      change ‖y‖ ≤ 1 * ‖x‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Real.rpow_two ‖y‖, ← Real.rpow_two ‖x‖, hnorm y, hnorm x]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (l2_summable_norm_sq y) (l2_summable_norm_sq x)
      change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) * x n‖ ^ 2 ≤ ‖x n‖ ^ 2
      simpa [norm_mul] using pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (inv_succ_ofReal_norm_le_one 𝕜 n)) 2

/-- Infinite-dimensional positive-order witness on `ℓ²(ℕ, ℂ)`: the shifted compact-multiplier pair
`1 + diag(1 / (n + 1))` and `2 • 1 + diag(1 / (n + 1))` are strictly positive on `ℓ²(ℕ, ℂ)` and
satisfy both `(1 + D) ^ (1 / 2) ≤ (2 • 1 + D) ^ (1 / 2)` and
`(2 • 1 + D) ^ (-1 / 2) ≤ (1 + D) ^ (-1 / 2)`. -/
theorem exists_l2_rpow_order_witness :
    ∃ A B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ≤ B ∧
        A ^ (1 / 2 : ℝ) ≤ B ^ (1 / 2 : ℝ) ∧ B ^ (-1 / 2 : ℝ) ≤ A ^ (-1 / 2 : ℝ) := by
  let D := diagInvSuccLp ℂ
  have hD_sa : IsSelfAdjoint D := by
    rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • x n, y n⟫_ℂ =
      ⟪x n, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • y n⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hD_nonneg : 0 ≤ D := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hD_sa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm, lp.inner_eq_tsum]
    have hsum : Summable fun n : ℕ ↦ ⟪x n, (D x) n⟫_ℂ := lp.summable_inner x (D x)
    have hre : RCLike.re (∑' n : ℕ, ⟪x n, (D x) n⟫_ℂ) =
        ∑' n : ℕ, RCLike.re ⟪x n, (D x) n⟫_ℂ := by
      simpa using RCLike.reCLM.map_tsum hsum
    rw [hre]
    refine tsum_nonneg fun n ↦ ?_
    change 0 ≤ RCLike.re ⟪x n, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • x n⟫_ℂ
    rw [inner_smul_right]
    change 0 ≤ (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ⟪x n, x n⟫_ℂ).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)
      (by simpa using inner_self_nonneg (𝕜 := ℂ) (x := x n))
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1 + D
  let B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (2 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) + D
  have hA : IsStrictlyPositive A := isStrictlyPositive_add_nonneg isStrictlyPositive_one hD_nonneg
  have hAB : A ≤ B := by
    rw [le_def, ← nonneg_iff_isPositive]
    have hsub : B - A = 1 := by
      change (2 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) + D - (1 + D) = 1
      have h2 : (2 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = 1 + 1 :=
        two_smul ℝ (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      rw [h2]
      abel
    rw [hsub]
    exact zero_le_one
  have hB : IsStrictlyPositive B := isStrictlyPositive_of_le hA hAB
  refine ⟨A, B, hA, hB, hAB,
    rpow_le_rpow_of_mem_Icc_zero_one (p := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ hAB,
    rpow_le_rpow_of_mem_Icc_neg_one_zero (p := (-1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ hA hAB⟩

/-- Sharp `2 × 2` failure of Loewner monotonicity at `p = 2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_sq_le_sq_euclideanFinTwo :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ≤ B ∧ ¬ (A ^ (2 : ℝ) ≤ B ^ (2 : ℝ)) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have h := Matrix.not_sq_le_sq_fin_two (𝕜 := ℝ)
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) A₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B₀,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff A₀).mpr h.1,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff B₀).mpr h.2.1,
    (Matrix.toEuclideanCLM_le_iff A₀ B₀).mpr h.2.2.1, ?_⟩
  rw [Matrix.toEuclideanCLM_rpow h.1 2, Matrix.toEuclideanCLM_rpow h.2.1 2,
    Matrix.toEuclideanCLM_le_iff]
  exact h.2.2.2.2

/-- Sharp `2 × 2` failure of Loewner midpoint convexity at `p = 3` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_midpoint_cube_le_euclideanFinTwo :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧
        ¬ (((1 / 2 : ℝ) • (A + B)) ^ (3 : ℝ) ≤ (1 / 2 : ℝ) • (A ^ (3 : ℝ) + B ^ (3 : ℝ))) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 30]]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 1], ![1, 30]]
  have h := Matrix.not_midpoint_cube_le_fin_two (𝕜 := ℝ)
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (A₀ + B₀)
  have hM₀ : M₀.PosDef := (h.1.add h.2.1).smul (by positivity)
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) A₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B₀,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff A₀).mpr h.1,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff B₀).mpr h.2.1, ?_⟩
  have he : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (X + Y) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) X + Matrix.toEuclideanCLM (𝕜 := ℝ) Y :=
    fun X Y ↦ map_add _ X Y
  have hsm : ∀ (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (c • X) = c • Matrix.toEuclideanCLM (𝕜 := ℝ) X :=
    fun c X ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c X
  rw [← he A₀ B₀, ← hsm (1 / 2 : ℝ) (A₀ + B₀), Matrix.toEuclideanCLM_rpow hM₀ 3,
    Matrix.toEuclideanCLM_rpow h.1 3, Matrix.toEuclideanCLM_rpow h.2.1 3,
    ← he (A₀ ^ (3 : ℝ)) (B₀ ^ (3 : ℝ)), ← hsm (1 / 2 : ℝ) _, Matrix.toEuclideanCLM_le_iff]
  exact h.2.2.2

end PowerOrderWitnesses

end ContinuousLinearMap
