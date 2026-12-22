/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Closed Ranges, Invertibility, and Douglas Factorization on Hilbert `C*`-Modules

This module develops closed-range and invertibility theory for adjointable operators on complete
Hilbert `C*`-modules (`CStarModule A E`) on top of
`PaperLib.Analysis.KasparovAssembly.Adjointable.Basic` and Mathlib's continuous functional
calculus:

* Vector positivity and scalar spectral-order bounds on `AdjointableEnd A E`
  (`AdjointableEnd.nonneg_iff_inner_nonneg`, `AdjointableEnd.algebraMap_le_iff_inner`,
  `AdjointableEnd.le_algebraMap_iff_inner`).
* Invertibility of `T.symm.comp T` whenever `T : AdjointableMap A E F` is bounded below, via
  continuous functional calculus on `AdjointableEnd A E`
  (`AdjointableMap.isUnit_symm_comp_self_of_boundedBelow`).
* Equivalence between surjectivity of `T.adjoint`, two-sided norm bounds, and two-sided
  `A`-valued inner-product bounds (`AdjointableMap.surjective_adjoint_tfae`), together with the
  self-adjoint specialization (`AdjointableEnd.surjective_tfae_of_isSelfAdjoint`).
* Injective closed-range and surjective invertibility criteria for `T.symm.comp T` and
  `T.comp T.symm` (`AdjointableMap.isUnit_symm_comp_self_of_injective_isClosed_range`,
  `AdjointableMap.isUnit_comp_symm_of_surjective`).
* Lance's orthogonal complementation of closed ranges of adjointable operators
  (`AdjointableMap.exists_isStarProjection_range_eq_of_isClosed_range`) and Douglas's
  factorization criterion (`AdjointableMap.range_subset_range_iff_exists_mul_le`).
* Concrete positive and sharpness witnesses on `ℂ` and `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `CStarModule.AdjointableEnd.nonneg_iff_inner_nonneg`,
  `CStarModule.AdjointableEnd.algebraMap_le_iff_inner`,
  `CStarModule.AdjointableEnd.le_algebraMap_iff_inner`
* `CStarModule.AdjointableMap.isUnit_symm_comp_self_of_boundedBelow`,
  `CStarModule.AdjointableMap.symm_comp_self_bounds_of_isUnit`,
  `CStarModule.AdjointableMap.surjective_adjoint_tfae`,
  `CStarModule.AdjointableEnd.surjective_tfae_of_isSelfAdjoint`
* `CStarModule.AdjointableMap.isUnit_symm_comp_self_of_injective_isClosed_range`,
  `CStarModule.AdjointableMap.isUnit_comp_symm_of_surjective`
* `CStarModule.AdjointableMap.exists_isStarProjection_range_eq_of_isClosed_range`,
  `CStarModule.AdjointableMap.range_subset_range_iff_exists_mul_le`
* `CStarModule.embedFirstC2`, `CStarModule.projFirstC2`,
  `CStarModule.not_surjective_of_twoSided_norm_bounds_witness`,
  `CStarModule.not_boundedBelow_of_surjective_witness`,
  `CStarModule.range_subset_range_witness`

## References

* Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, Nadia Assila, *Integral Operator Frames on
  Hilbert C*-modules*, arXiv:2301.07217 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology

namespace CStarModule

/-! ### Vector Positivity and Scalar Spectral-Order Bounds on `AdjointableEnd` -/

namespace AdjointableEnd

section SpectralOrder

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Scoped spectral `PartialOrder` on `AdjointableEnd A E`. -/
@[instance_reducible]
noncomputable scoped instance instPartialOrderSpectral : PartialOrder (AdjointableEnd A E) :=
  CStarAlgebra.spectralOrder _

/-- Scoped `StarOrderedRing` on `AdjointableEnd A E`. -/
scoped instance instStarOrderedRingSpectral : StarOrderedRing (AdjointableEnd A E) :=
  CStarAlgebra.spectralOrderedRing _

end SpectralOrder

open scoped AdjointableEnd

section Positivity

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- **Vector positivity criterion** on `AdjointableEnd A E`: under `CStarAlgebra.spectralOrder`,
`0 ≤ T` holds if and only if `0 ≤ ⟪x, T x⟫_A` for every `x : E`. -/
theorem nonneg_iff_inner_nonneg (T : AdjointableEnd A E) :
    0 ≤ T ↔ ∀ x : E, 0 ≤ ⟪x, T x⟫_A := by
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨fun ⟨S, hS⟩ x ↦ ?_, fun hpos ↦ ?_⟩
  · rw [hS, AdjointableMap.mul_apply, AdjointableMap.star_apply, ← S.inner_map_left]
    exact inner_self_nonneg
  · suffices hnonneg : 0 ≤ T by rwa [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hnonneg
    have hsa : IsSelfAdjoint T := by
      ext x
      let D : E →L[ℂ] E := T.toContinuousLinearMap - T.adjoint
      have hD0 : ∀ w : E, ⟪w, D w⟫_A = 0 := fun w ↦ by
        simp only [D, sub_apply, AdjointableMap.toContinuousLinearMap_apply,
          inner_sub_right, ← T.inner_map_left]
        rw [← star_inner w (T w)]
        exact sub_eq_zero.mpr (IsSelfAdjoint.of_nonneg (hpos w)).star_eq.symm
      have hpol : (4 : ℂ) • ⟪D x, D x⟫_A = ⟪D x + x, D (D x + x)⟫_A -
          ⟪D x - x, D (D x - x)⟫_A - Complex.I • (⟪D x + Complex.I • x, D (D x + Complex.I • x)⟫_A -
            ⟪D x - Complex.I • x, D (D x - Complex.I • x)⟫_A) := by
        simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
          inner_smul_left_complex, inner_add_right, inner_sub_right, inner_smul_right_complex,
          Complex.star_def, Complex.conj_I, smul_add, smul_sub, smul_smul, mul_neg,
          neg_neg, Complex.I_mul_I]
        module
      simp only [hD0, sub_zero, smul_zero] at hpol
      have hDx : ⟪D x, D x⟫_A = 0 := by
        simpa [smul_smul] using congrArg ((4 : ℂ)⁻¹ • ·) hpol
      have hDx0 : D x = 0 := inner_self.mp hDx
      exact (sub_eq_zero.mp hDx0).symm
    have hdecomp : T = T⁺ - T⁻ := (CFC.posPart_sub_negPart T hsa).symm
    have hneg0 : T⁻ = 0 := by
      let r : AdjointableEnd A E := CFC.sqrt T⁻
      have hrsq : r * r = T⁻ := CFC.sqrt_mul_sqrt_self T⁻ (CFC.negPart_nonneg (a := T))
      have hrsa : star r = r := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
      have hamsa : star T⁻ = T⁻ :=
        (IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg (a := T))).star_eq
      have hrt : r * T⁻ = 0 := by
        ext x
        rw [AdjointableMap.zero_apply]
        refine inner_self.mp <| le_antisymm ?_ (inner_self_nonneg (A := A))
        have h1 : ⟪(r * T⁻) x, (r * T⁻) x⟫_A = ⟪T⁻ x, T⁻ (T⁻ x)⟫_A := by
          rw [AdjointableMap.mul_apply, r.inner_map_left]
          change ⟪T⁻ x, (star r * r * T⁻) x⟫_A = _
          rw [hrsa, hrsq, AdjointableMap.mul_apply]
        have h2 : ⟪T⁻ x, T⁺ (T⁻ x)⟫_A = 0 := by
          rw [AdjointableMap.inner_map_left (A := A) T⁻ x (T⁺ (T⁻ x)),
            ← AdjointableMap.star_apply, ← AdjointableMap.mul_apply]
          have hmul : star T⁻ * T⁺ = 0 := by rw [hamsa]; exact CFC.negPart_mul_posPart T
          rw [hmul, AdjointableMap.zero_apply, inner_zero_right]
        have h3 : 0 ≤ ⟪T⁻ x, (T⁺ - T⁻) (T⁻ x)⟫_A := by
          simpa [← hdecomp] using hpos (T⁻ x)
        rw [AdjointableMap.sub_apply', inner_sub_right, h2, zero_sub, neg_nonneg] at h3
        rwa [h1]
      have hamsq : star T⁻ * T⁻ = 0 := by
        rw [hamsa]
        nth_rw 1 [← hrsq]
        rw [mul_assoc, hrt, mul_zero]
      rw [← norm_eq_zero, ← sq_eq_zero_iff, sq, ← CStarRing.norm_star_mul_self, hamsq, norm_zero]
    rw [hdecomp, hneg0, sub_zero]
    exact CFC.posPart_nonneg (a := T)

/-- Scalar lower bound `r ≤ T` in `AdjointableEnd A E` holds if and only if
`r • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A` for all `x : E`. -/
theorem algebraMap_le_iff_inner (T : AdjointableEnd A E) (r : ℝ) :
    algebraMap ℝ (AdjointableEnd A E) r ≤ T ↔ ∀ x : E, r • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A := by
  rw [← sub_nonneg, nonneg_iff_inner_nonneg]
  refine forall_congr' fun x ↦ ?_
  have halg : (algebraMap ℝ (AdjointableEnd A E) r) x = r • x := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
      AdjointableMap.one_apply, Complex.coe_smul]
  rw [AdjointableMap.sub_apply', inner_sub_right, halg, inner_smul_right_real, sub_nonneg]

/-- Scalar upper bound `T ≤ r` in `AdjointableEnd A E` holds if and only if
`⟪x, T x⟫_A ≤ r • ⟪x, x⟫_A` for all `x : E`. -/
theorem le_algebraMap_iff_inner (T : AdjointableEnd A E) (r : ℝ) :
    T ≤ algebraMap ℝ (AdjointableEnd A E) r ↔ ∀ x : E, ⟪x, T x⟫_A ≤ r • ⟪x, x⟫_A := by
  rw [← sub_nonneg, nonneg_iff_inner_nonneg]
  refine forall_congr' fun x ↦ ?_
  have halg : (algebraMap ℝ (AdjointableEnd A E) r) x = r • x := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
      AdjointableMap.one_apply, Complex.coe_smul]
  rw [AdjointableMap.sub_apply', inner_sub_right, halg, inner_smul_right_real, sub_nonneg]

end Positivity

end AdjointableEnd

/-! ### Bounded-Below Operators, Surjectivity of the Adjoint, and Closed-Range Criteria -/

namespace AdjointableMap

open scoped AdjointableEnd

section Helpers

private lemma isSelfAdjoint_unit_inv {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {T : AdjointableEnd A E} (hu : IsUnit T) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (↑hu.unit⁻¹ : AdjointableEnd A E) := by
  have h0 := congrArg star hu.mul_val_inv
  rw [star_mul, star_one, hT.star_eq] at h0
  change star (↑hu.unit⁻¹ : AdjointableEnd A E) = ↑hu.unit⁻¹
  rw [← mul_one (star (↑hu.unit⁻¹ : AdjointableEnd A E)), ← hu.mul_val_inv, ← mul_assoc,
    h0, one_mul]

end Helpers

section BoundedBelow

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- If `T : AdjointableMap A E F` is bounded below (`c * ‖x‖ ≤ ‖T x‖` for some `c > 0`), then
`T.symm.comp T : AdjointableEnd A E` is invertible (`IsUnit`) in `AdjointableEnd A E`. -/
theorem isUnit_symm_comp_self_of_boundedBelow [CompleteSpace E] (T : AdjointableMap A E F)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ x : E, c * ‖x‖ ≤ ‖T x‖) :
    IsUnit (T.symm.comp T : AdjointableEnd A E) := by
  by_cases hsub : Subsingleton E
  · have hzero : (T.symm.comp T : AdjointableEnd A E) = 1 :=
      AdjointableMap.ext fun x ↦ Subsingleton.elim _ _
    rw [hzero]
    exact isUnit_one
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  let B : AdjointableEnd A E := T.symm.comp T
  have hBsa : IsSelfAdjoint B := by
    ext x
    change T.adjoint (T x) = (T.symm.comp T).adjoint x
    rfl
  rw [← spectrum.zero_notMem_iff ℝ]
  intro hzero
  let ε : ℝ := c ^ 2 / 4
  have hε : 0 < ε := by positivity
  let f : ℝ → ℝ := fun t ↦ max 0 (1 - |t| / ε)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_abs.div_const ε))
  let S : AdjointableEnd A E := cfc f B
  have hS_norm_le : ‖S‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg t) hε.le))
  have hS_norm_ge : 1 ≤ ‖S‖ := by
    have := norm_apply_le_norm_cfc (𝕜 := ℝ) f B hzero hf_cont.continuousOn
    simpa [f, S] using this
  have hS_norm : ‖S‖ = 1 := le_antisymm hS_norm_le hS_norm_ge
  have hBS_norm : ‖B * S‖ ≤ ε := by
    have hmul : B * S = cfc (fun t : ℝ ↦ t * f t) B := by
      have hid : cfc (fun t : ℝ ↦ t) B = B := cfc_id' ℝ B
      have hcm := cfc_mul (fun t : ℝ ↦ t) f B continuousOn_id hf_cont.continuousOn
      rw [hid] at hcm
      exact hcm.symm
    rw [hmul]
    refine norm_cfc_le hε.le fun t _ ↦ ?_
    rw [norm_mul, Real.norm_eq_abs t, Real.norm_of_nonneg (le_max_left _ _)]
    by_cases ht : |t| ≤ ε
    · calc |t| * max 0 (1 - |t| / ε) ≤ ε * 1 :=
          mul_le_mul ht (max_le zero_le_one (sub_le_self _ (by positivity))) (le_max_left _ _)
            hε.le
        _ = ε := mul_one ε
    · have ht' : ε < |t| := lt_of_not_ge ht
      have hle0 : 1 - |t| / ε ≤ 0 := sub_nonpos.mpr ((one_le_div hε).mpr ht'.le)
      simp [max_eq_left hle0, hε.le]
  by_contra!
  have hle : ‖S‖ ≤ 1 / 2 := by
    refine S.opNorm_le_bound (by norm_num) fun x ↦ ?_
    by_contra! hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hcs : ‖T (S x)‖ ^ 2 ≤ ‖S x‖ * (‖B * S‖ * ‖x‖) := by
      calc ‖T (S x)‖ ^ 2 = ‖⟪T (S x), T (S x)⟫_A‖ := norm_sq_eq A
        _ = ‖⟪S x, (B * S) x⟫_A‖ := by
            rw [T.inner_map_left]
            rfl
        _ ≤ ‖S x‖ * ‖(B * S) x‖ := norm_inner_le E
        _ ≤ ‖S x‖ * (‖B * S‖ * ‖x‖) := by gcongr; exact (B * S).le_opNorm x
    have hSx_le : ‖S x‖ ≤ ‖x‖ := by
      simpa [hS_norm] using S.le_opNorm x
    have hchain : c ^ 2 * ((1 / 2) * ‖x‖) ^ 2 < ε * ‖x‖ ^ 2 := by
      calc c ^ 2 * ((1 / 2) * ‖x‖) ^ 2
          < c ^ 2 * ‖S x‖ ^ 2 := by gcongr
        _ = (c * ‖S x‖) ^ 2 := by ring
        _ ≤ ‖T (S x)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hbound (S x)) 2
        _ ≤ ‖S x‖ * (‖B * S‖ * ‖x‖) := hcs
        _ ≤ ‖x‖ * (ε * ‖x‖) := by gcongr
        _ = ε * ‖x‖ ^ 2 := by ring
    have hconst : c ^ 2 / 4 < ε := by
      have hsq : 0 < ‖x‖ ^ 2 := pow_pos hx_pos 2
      have h1 : c ^ 2 * ((1 / 2) * ‖x‖) ^ 2 = (c ^ 2 / 4) * ‖x‖ ^ 2 := by ring
      rw [h1] at hchain
      exact (mul_lt_mul_iff_left₀ hsq).mp hchain
    linarith [show ε = c ^ 2 / 4 from rfl]
  linarith [hS_norm]

/-- Spectral-order lower and upper bounds for any invertible `T.symm.comp T`:
`‖u⁻¹‖⁻¹ ≤ T.symm.comp T ≤ ‖T‖ ^ 2`. -/
theorem symm_comp_self_bounds_of_isUnit [CompleteSpace E] (T : AdjointableMap A E F)
    (hu : IsUnit (T.symm.comp T : AdjointableEnd A E)) :
    algebraMap ℝ (AdjointableEnd A E) (‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖⁻¹) ≤
        (T.symm.comp T : AdjointableEnd A E) ∧
      (T.symm.comp T : AdjointableEnd A E) ≤ algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) := by
  let B : AdjointableEnd A E := T.symm.comp T
  have hBsa : IsSelfAdjoint B := by ext x; rfl
  have hB_nn : 0 ≤ B :=
    (AdjointableEnd.nonneg_iff_inner_nonneg B).mpr fun x ↦ by
      change 0 ≤ ⟪x, T.adjoint (T x)⟫_A
      rw [← T.inner_map_left]
      exact inner_self_nonneg
  have hB_upper : B ≤ algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) := by
    have hnorm : ‖B‖ ≤ ‖T‖ ^ 2 := by
      calc ‖B‖ ≤ ‖T.symm‖ * ‖T‖ := T.symm.norm_comp_le T
        _ = ‖T‖ ^ 2 := by rw [norm_symm, sq]
    calc B ≤ algebraMap ℝ (AdjointableEnd A E) ‖B‖ := hB_nn.isSelfAdjoint.le_algebraMap_norm_self
      _ ≤ algebraMap ℝ (AdjointableEnd A E) (‖T‖ ^ 2) := by
          rw [AdjointableEnd.le_algebraMap_iff_inner]
          intro x
          have halg : (algebraMap ℝ (AdjointableEnd A E) ‖B‖) x = ‖B‖ • x := by
            rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
              AdjointableMap.one_apply, Complex.coe_smul]
          rw [halg, inner_smul_right_real]
          exact smul_le_smul_of_nonneg_right hnorm inner_self_nonneg
  refine ⟨?_, hB_upper⟩
  by_cases hsub : Subsingleton (AdjointableEnd A E)
  · exact le_of_eq (Subsingleton.elim _ _)
  have : Nontrivial (AdjointableEnd A E) := not_subsingleton_iff_nontrivial.mp hsub
  have hinv_ne : (↑hu.unit⁻¹ : AdjointableEnd A E) ≠ 0 := Units.ne_zero _
  have hinv_pos : 0 < ‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖ := norm_pos_iff.mpr hinv_ne
  have hinv_sa : IsSelfAdjoint (↑hu.unit⁻¹ : AdjointableEnd A E) :=
    isSelfAdjoint_unit_inv hu hBsa
  have hinv_nn : (0 : AdjointableEnd A E) ≤ ↑hu.unit⁻¹ :=
    (AdjointableEnd.nonneg_iff_inner_nonneg _).mpr fun x ↦ by
      let uinv : AdjointableEnd A E := ↑hu.unit⁻¹
      have h1 : B (uinv x) = x := by
        change ((↑hu.unit : AdjointableEnd A E) * ↑hu.unit⁻¹) x = x
        rw [Units.mul_inv, AdjointableMap.one_apply]
      have h2 : ⟪x, uinv x⟫_A = ⟪T (uinv x), T (uinv x)⟫_A := by
        calc ⟪x, uinv x⟫_A = ⟪B (uinv x), uinv x⟫_A := by rw [h1]
          _ = ⟪T.adjoint (T (uinv x)), uinv x⟫_A := rfl
          _ = ⟪T (uinv x), T (uinv x)⟫_A := by rw [← T.inner_map_right]
      rw [h2]
      exact inner_self_nonneg
  have hinv_le : (↑hu.unit⁻¹ : AdjointableEnd A E) ≤
      algebraMap ℝ (AdjointableEnd A E) ‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖ :=
    hinv_nn.isSelfAdjoint.le_algebraMap_norm_self
  let s : (AdjointableEnd A E)ˣ :=
    ⟨algebraMap ℝ (AdjointableEnd A E) ‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖,
      algebraMap ℝ (AdjointableEnd A E) ‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hinv_pos.ne', map_one],
      by rw [← map_mul, inv_mul_cancel₀ hinv_pos.ne', map_one]⟩
  have hs_le : (↑hu.unit⁻¹ : AdjointableEnd A E) ≤ (s : AdjointableEnd A E) := hinv_le
  have hinv_inv := CStarAlgebra.inv_le_inv (a := hu.unit⁻¹) (b := s) hinv_nn hs_le
  simpa [s, hu.unit_spec] using hinv_inv

/-- Inner-product lower and upper bounds for any invertible `T.symm.comp T`. -/
theorem inner_bounds_of_isUnit_symm_comp_self [CompleteSpace E] (T : AdjointableMap A E F)
    (hu : IsUnit (T.symm.comp T : AdjointableEnd A E)) (x : E) :
    ‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖⁻¹ • ⟪x, x⟫_A ≤ ⟪T x, T x⟫_A ∧
      ⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A := by
  obtain ⟨hlo, hhi⟩ := T.symm_comp_self_bounds_of_isUnit hu
  rw [AdjointableEnd.algebraMap_le_iff_inner] at hlo
  rw [AdjointableEnd.le_algebraMap_iff_inner] at hhi
  have heq : ⟪x, (T.symm.comp T) x⟫_A = ⟪T x, T x⟫_A := (T.inner_map_left x (T x)).symm
  exact ⟨heq ▸ hlo x, heq ▸ hhi x⟩

end BoundedBelow

section Equivalences

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]

private lemma boundedBelow_of_surjective_adjoint (T : AdjointableMap A E F)
    (hsurj : Function.Surjective T.adjoint) :
    ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨C, hC, hpre⟩ := T.adjoint.exists_preimage_norm_le hsurj
  refine ⟨C⁻¹, inv_pos.mpr hC, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let w : E := ‖x‖⁻¹ • x
  have hw_norm : ‖w‖ = 1 := by
    simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨z, hz_eq, hz_le⟩ := hpre w
  have hnorm_x : ‖x‖ ≤ C * ‖T x‖ := by
    calc ‖x‖ = ‖w‖ * ‖x‖ := by rw [hw_norm, one_mul]
      _ = ‖⟪w, x⟫_A‖ := by
          simp only [w, inner_smul_left_real, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
          rw [← norm_sq_eq A, sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      _ = ‖⟪T.adjoint z, x⟫_A‖ := by rw [hz_eq]
      _ = ‖⟪z, T x⟫_A‖ := by rw [T.inner_map_right]
      _ ≤ ‖z‖ * ‖T x‖ := norm_inner_le F
      _ ≤ (C * ‖w‖) * ‖T x‖ := by gcongr
      _ = C * ‖T x‖ := by rw [hw_norm, mul_one]
  rwa [inv_mul_le_iff₀ hC]

/-- **Repaired Arambašić criterion** for adjointable maps between complete Hilbert `C*`-modules:
for `T : AdjointableMap A E F`, the following are equivalent:
1. `T.adjoint : F → E` is surjective;
2. `T` satisfies two-sided norm bounds `m * ‖x‖ ≤ ‖T x‖ ≤ M * ‖x‖` (`m, M > 0`);
3. `T` satisfies two-sided `A`-inner-product bounds `m' • ⟪x, x⟫_A ≤ ⟪T x, T x⟫_A ≤ M' • ⟪x, x⟫_A`
   (`m', M' > 0`). -/
theorem surjective_adjoint_tfae (T : AdjointableMap A E F) :
    List.TFAE
      [ Function.Surjective T.adjoint,
        ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : E, m * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ M * ‖x‖,
        ∃ m' M' : ℝ, 0 < m' ∧ 0 < M' ∧
          ∀ x : E, m' • ⟪x, x⟫_A ≤ ⟪T x, T x⟫_A ∧ ⟪T x, T x⟫_A ≤ M' • ⟪x, x⟫_A ] := by
  tfae_have 1 → 2 := fun hsurj ↦ by
    obtain ⟨m, hm, hlo⟩ := boundedBelow_of_surjective_adjoint T hsurj
    refine ⟨m, max ‖T‖ 1, hm, by positivity, fun x ↦ ⟨hlo x, ?_⟩⟩
    exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
  tfae_have 2 → 3 := fun ⟨m, M, hm, hM, hnorm⟩ ↦ by
    have hu := T.isUnit_symm_comp_self_of_boundedBelow hm fun x ↦ (hnorm x).1
    by_cases hsub : Subsingleton (AdjointableEnd A E)
    · have hE : Subsingleton E := ⟨fun x y ↦ by
        let _ := hsub
        have h0 : (1 : AdjointableEnd A E) = 0 := Subsingleton.elim _ _
        have hxy : ∀ z : E, z = 0 := fun z ↦ by
          simpa using congrArg (fun f : AdjointableEnd A E ↦ f z) h0
        rw [hxy x, hxy y]⟩
      refine ⟨1, 1, one_pos, one_pos, fun x ↦ ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    have : Nontrivial (AdjointableEnd A E) := not_subsingleton_iff_nontrivial.mp hsub
    have hinv_ne : (↑hu.unit⁻¹ : AdjointableEnd A E) ≠ 0 := Units.ne_zero _
    have hm'_pos : 0 < ‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr hinv_ne)
    refine ⟨‖(↑hu.unit⁻¹ : AdjointableEnd A E)‖⁻¹, max (‖T‖ ^ 2) 1, hm'_pos, by positivity,
      fun x ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := T.inner_bounds_of_isUnit_symm_comp_self hu x
    refine ⟨hlo, hhi.trans ?_⟩
    exact smul_le_smul_of_nonneg_right (le_max_left _ _) inner_self_nonneg
  tfae_have 3 → 2 := fun ⟨m', M', hm', hM', hinner⟩ ↦ by
    refine ⟨√m', √M', Real.sqrt_pos.mpr hm', Real.sqrt_pos.mpr hM', fun x ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hinner x
    have hlo_norm : m' * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hlo
        (smul_nonneg hm'.le inner_self_nonneg)
      simpa [norm_smul, Real.norm_of_nonneg hm'.le, norm_sq_eq A] using h1
    have hhi_norm : ‖T x‖ ^ 2 ≤ M' * ‖x‖ ^ 2 := by
      have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hhi inner_self_nonneg
      simpa [norm_smul, Real.norm_of_nonneg hM'.le, norm_sq_eq A] using h1
    constructor
    · refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
      rwa [mul_pow, Real.sq_sqrt hm'.le]
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rwa [mul_pow, Real.sq_sqrt hM'.le]
  tfae_have 2 → 1 := fun ⟨m, _, hm, _, hnorm⟩ ↦ by
    have hu := T.isUnit_symm_comp_self_of_boundedBelow hm fun x ↦ (hnorm x).1
    intro y
    refine ⟨T ((↑hu.unit⁻¹ : AdjointableEnd A E) y), ?_⟩
    change (T.symm.comp T) ((↑hu.unit⁻¹ : AdjointableEnd A E) y) = y
    rw [← AdjointableMap.mul_apply, hu.mul_val_inv, AdjointableMap.one_apply]
  tfae_finish

/-- If `T : AdjointableMap A E F` is injective and has closed range, then `T.symm.comp T` is
invertible (`IsUnit`) in `AdjointableEnd A E` and satisfies the two-sided spectral-order and
inner-product bounds. -/
theorem isUnit_symm_comp_self_of_injective_isClosed_range (T : AdjointableMap A E F)
    (hinj : Function.Injective T) (hclosed : IsClosed (Set.range T)) :
    IsUnit (T.symm.comp T : AdjointableEnd A E) := by
  let M : Submodule ℂ F := LinearMap.range T.toContinuousLinearMap.toLinearMap
  have hM_closed : IsClosed (M : Set F) := by
    simpa [M, LinearMap.coe_range] using hclosed
  let _ : CompleteSpace M := hM_closed.completeSpace_coe
  let T₀ : E →L[ℂ] M := T.toContinuousLinearMap.codRestrict M fun x ↦ ⟨x, rfl⟩
  have hT₀_surj : Function.Surjective T₀ := fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  obtain ⟨C, hC, hpre⟩ := T₀.exists_preimage_norm_le hT₀_surj
  refine T.isUnit_symm_comp_self_of_boundedBelow (c := C⁻¹) (inv_pos.mpr hC) fun x ↦ ?_
  obtain ⟨x', hx', hx'_le⟩ := hpre (T₀ x)
  have hx_eq : x' = x := hinj (by
    have hval : (T₀ x' : F) = (T₀ x : F) := congrArg Subtype.val hx'
    exact hval)
  rw [hx_eq] at hx'_le
  rw [inv_mul_le_iff₀ hC]
  exact hx'_le

/-- If `T : AdjointableMap A E F` is surjective, then `T.comp T.symm : AdjointableEnd A F` is
invertible (`IsUnit`) in `AdjointableEnd A F`. -/
theorem isUnit_comp_symm_of_surjective (T : AdjointableMap A E F)
    (hsurj : Function.Surjective T) : IsUnit (T.comp T.symm : AdjointableEnd A F) := by
  have hsurj' : Function.Surjective T.symm.adjoint := fun y ↦ hsurj y
  obtain ⟨m, _, hm, _, hnorm⟩ := ((T.symm.surjective_adjoint_tfae).out 1 2).mp hsurj'
  exact T.symm.isUnit_symm_comp_self_of_boundedBelow hm fun y ↦ (hnorm y).1

omit [CompleteSpace E] in
/-- Spectral-order bounds for `T.comp T.symm` when `T` is surjective. -/
theorem comp_symm_bounds_of_isUnit (T : AdjointableMap A E F)
    (hu : IsUnit (T.comp T.symm : AdjointableEnd A F)) :
    algebraMap ℝ (AdjointableEnd A F) (‖(↑hu.unit⁻¹ : AdjointableEnd A F)‖⁻¹) ≤
        (T.comp T.symm : AdjointableEnd A F) ∧
      (T.comp T.symm : AdjointableEnd A F) ≤ algebraMap ℝ (AdjointableEnd A F) (‖T‖ ^ 2) := by
  have hu' : IsUnit (T.symm.symm.comp T.symm : AdjointableEnd A F) := by simpa using hu
  simpa using T.symm.symm_comp_self_bounds_of_isUnit hu'

end Equivalences

end AdjointableMap

namespace AdjointableEnd

open scoped AdjointableEnd

section SelfAdjoint

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Specialization of `AdjointableMap.surjective_adjoint_tfae` to self-adjoint endomorphisms
`T : AdjointableEnd A E`: `Function.Surjective T` is equivalent to two-sided norm bounds and
two-sided `A`-inner-product bounds. -/
theorem surjective_tfae_of_isSelfAdjoint {T : AdjointableEnd A E} (hsa : IsSelfAdjoint T) :
    List.TFAE
      [ Function.Surjective T,
        ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : E, m * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ M * ‖x‖,
        ∃ m' M' : ℝ, 0 < m' ∧ 0 < M' ∧
          ∀ x : E, m' • ⟪x, x⟫_A ≤ ⟪T x, T x⟫_A ∧ ⟪T x, T x⟫_A ≤ M' • ⟪x, x⟫_A ] := by
  have hadj : T.adjoint = T.toContinuousLinearMap :=
    congrArg AdjointableMap.toContinuousLinearMap hsa.star_eq
  simpa [hadj] using AdjointableMap.surjective_adjoint_tfae T

end SelfAdjoint

end AdjointableEnd

/-! ### Lance's Closed-Range Projection and Douglas's Factorization Lemma -/

namespace AdjointableMap

open scoped AdjointableEnd

section RangeSpaceDefs

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Subtype of `F` representing the range of `S : AdjointableMap A E F`, equipped with the
induced Hilbert `C*`-module structure (complete whenever `Set.range S` is closed). -/
@[ext]
structure RangeSpace (S : AdjointableMap A E F) : Type _ where
  /-- Underlying vector in `F`. -/
  val : F
  /-- Membership witness in `Set.range S`. -/
  mem : val ∈ Set.range S

namespace RangeSpace

variable {S : AdjointableMap A E F}

/-- Zero element in `RangeSpace S`. -/
instance instZero : Zero (RangeSpace S) where zero := ⟨0, 0, map_zero S⟩

/-- Addition in `RangeSpace S`. -/
instance instAdd : Add (RangeSpace S) where
  add x y := ⟨x.val + y.val, by
    obtain ⟨u, hu⟩ := x.mem; obtain ⟨v, hv⟩ := y.mem; exact ⟨u + v, by rw [map_add, hu, hv]⟩⟩

/-- Negation in `RangeSpace S`. -/
instance instNeg : Neg (RangeSpace S) where
  neg x := ⟨-x.val, by obtain ⟨u, hu⟩ := x.mem; exact ⟨-u, by rw [map_neg, hu]⟩⟩

/-- Subtraction in `RangeSpace S`. -/
instance instSub : Sub (RangeSpace S) where
  sub x y := ⟨x.val - y.val, by
    obtain ⟨u, hu⟩ := x.mem; obtain ⟨v, hv⟩ := y.mem; exact ⟨u - v, by rw [map_sub, hu, hv]⟩⟩

/-- Natural-number scalar multiplication in `RangeSpace S`. -/
instance instSMulNat : SMul ℕ (RangeSpace S) where
  smul n x := ⟨n • x.val, by obtain ⟨u, hu⟩ := x.mem; exact ⟨n • u, by rw [map_nsmul, hu]⟩⟩

/-- Integer scalar multiplication in `RangeSpace S`. -/
instance instSMulInt : SMul ℤ (RangeSpace S) where
  smul n x := ⟨n • x.val, by obtain ⟨u, hu⟩ := x.mem; exact ⟨n • u, by rw [map_zsmul, hu]⟩⟩

/-- Complex scalar multiplication in `RangeSpace S`. -/
instance instSMulComplex : SMul ℂ (RangeSpace S) where
  smul c x := ⟨c • x.val, by obtain ⟨u, hu⟩ := x.mem; exact ⟨c • u, by rw [map_smul, hu]⟩⟩

/-- Left `A`-module action in `RangeSpace S`. -/
instance instSMulA : SMul A (RangeSpace S) where
  smul a x := ⟨a • x.val, by
    obtain ⟨u, hu⟩ := x.mem; exact ⟨a • u, by rw [S.map_op_smul, hu]⟩⟩

omit [StarOrderedRing A] in
private lemma val_injective : Function.Injective (RangeSpace.val (S := S)) :=
  fun _ _ h ↦ RangeSpace.ext h

omit [StarOrderedRing A] in
@[simp, grind =] lemma val_zero : ((0 : RangeSpace S).val) = 0 := rfl

omit [StarOrderedRing A] in
@[simp, grind =] lemma val_add (x y : RangeSpace S) : (x + y).val = x.val + y.val := rfl

omit [StarOrderedRing A] in
@[simp, grind =] lemma val_neg (x : RangeSpace S) : (-x).val = -x.val := rfl

omit [StarOrderedRing A] in
@[simp, grind =] lemma val_sub (x y : RangeSpace S) : (x - y).val = x.val - y.val := rfl

omit [StarOrderedRing A] in
@[simp, grind =] lemma val_smul_complex (c : ℂ) (x : RangeSpace S) :
    (c • x).val = c • x.val := rfl

omit [StarOrderedRing A] in
@[simp, grind =] lemma val_smul_op (a : A) (x : RangeSpace S) : (a • x).val = a • x.val := rfl

/-- Additive commutative group structure on `RangeSpace S`. -/
instance instAddCommGroup : AddCommGroup (RangeSpace S) where
  add_assoc _ _ _ := RangeSpace.ext (add_assoc _ _ _)
  zero_add _ := RangeSpace.ext (zero_add _)
  add_zero _ := RangeSpace.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := RangeSpace.ext (zero_smul ℕ _)
  nsmul_succ _ _ := RangeSpace.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := RangeSpace.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := RangeSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := RangeSpace.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := RangeSpace.ext (neg_add_cancel _)
  add_comm _ _ := RangeSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := RangeSpace.ext (sub_eq_add_neg _ _)

/-- Forgetful additive homomorphism `RangeSpace S →+ F`. -/
def valAddHom : RangeSpace S →+ F := ⟨⟨RangeSpace.val, rfl⟩, fun _ _ ↦ rfl⟩

omit [StarOrderedRing A] in
@[simp, grind =] lemma valAddHom_apply (x : RangeSpace S) : valAddHom x = x.val := rfl

/-- Complex vector space structure on `RangeSpace S`. -/
instance instModuleComplex : Module ℂ (RangeSpace S) where
  one_smul _ := RangeSpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := RangeSpace.ext (mul_smul _ _ _)
  smul_zero _ := RangeSpace.ext (smul_zero _)
  smul_add _ _ _ := RangeSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := RangeSpace.ext (add_smul _ _ _)
  zero_smul _ := RangeSpace.ext (zero_smul ℂ _)

omit [StarOrderedRing A] in
/-- Injectivity of `valAddHom`. -/
lemma valAddHom_injective : Function.Injective (valAddHom (S := S)) :=
  fun _ _ h ↦ RangeSpace.ext h

/-- Induced normed additive commutative group structure on `RangeSpace S`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RangeSpace S) :=
  NormedAddCommGroup.induced (RangeSpace S) F valAddHom valAddHom_injective

/-- Induced complex normed space structure on `RangeSpace S`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (RangeSpace S) where
  norm_smul_le c x := norm_smul_le c x.val

/-- Restricted `A`-valued inner product on `RangeSpace S`. -/
noncomputable instance instInner : Inner A (RangeSpace S) where
  inner x y := ⟪x.val, y.val⟫_A

omit [StarOrderedRing A] in
@[simp, grind =] lemma inner_def (x y : RangeSpace S) : ⟪x, y⟫_A = ⟪x.val, y.val⟫_A := rfl

omit [StarOrderedRing A] in
@[simp, grind =] lemma norm_def (x : RangeSpace S) : ‖x‖ = ‖x.val‖ := rfl

/-- Induced Hilbert `C*`-module axioms on `RangeSpace S`. -/
noncomputable instance instCStarModule : CStarModule A (RangeSpace S) where
  inner_add_right {x y z} := inner_add_right (x := x.val) (y := y.val) (z := z.val)
  inner_self_nonneg {x} := inner_self_nonneg (x := x.val)
  inner_self {x} := by
    change ⟪x.val, x.val⟫_A = 0 ↔ x = 0
    rw [inner_self, RangeSpace.ext_iff]
    rfl
  inner_smul_right {a x y} := inner_smul_right (a := a) (x := x.val) (y := y.val)
  inner_smul_right_complex {z x y} :=
    inner_smul_right_complex (z := z) (x := x.val) (y := y.val)
  star_inner x y := star_inner x.val y.val
  norm_eq_sqrt_norm_inner_self x := norm_eq_sqrt_norm_inner_self x.val

omit [StarOrderedRing A] in
/-- The coercion `RangeSpace.val : RangeSpace S → F` is an isometry. -/
lemma isometry_val : Isometry (RangeSpace.val : RangeSpace S → F) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

omit [StarOrderedRing A] in
/-- A map into `RangeSpace S` is continuous if and only if its composition with `.val` is. -/
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RangeSpace S} :
    Continuous f ↔ Continuous (fun x ↦ (f x).val) :=
  isometry_val.isUniformInducing.isInducing.continuous_iff

omit [StarOrderedRing A] in
/-- `RangeSpace S` is complete whenever `Set.range S` is closed in a complete space `F`. -/
lemma completeSpace_of_isClosed [CompleteSpace F] (hclosed : IsClosed (Set.range S)) :
    CompleteSpace (RangeSpace S) := by
  rw [completeSpace_iff_isComplete_range isometry_val.isUniformInducing]
  have hrng : Set.range (RangeSpace.val : RangeSpace S → F) = Set.range S := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.mem, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [hrng]
  exact hclosed.isComplete

end RangeSpace

end RangeSpaceDefs

section ClosedRangeLance

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]

/-- **Lance's closed-range orthogonal complementation**: if `S : AdjointableMap A E F` has closed
range, there exists an adjointable orthogonal projection `P : AdjointableEnd A F` (`P * P = P`,
`star P = P`) with `Set.range P = Set.range S`. -/
theorem exists_isStarProjection_range_eq_of_isClosed_range (S : AdjointableMap A E F)
    (hclosed : IsClosed (Set.range S)) :
    ∃ P : AdjointableEnd A F, P * P = P ∧ star P = P ∧ Set.range P = Set.range S := by
  let _ : CompleteSpace (RangeSpace S) := RangeSpace.completeSpace_of_isClosed hclosed
  let toRange : AdjointableMap A E (RangeSpace S) :=
    { toContinuousLinearMap :=
        { toFun := fun x ↦ ⟨S x, x, rfl⟩
          map_add' := fun x y ↦ RangeSpace.ext (map_add S x y)
          map_smul' := fun c x ↦ RangeSpace.ext (map_smul S c x)
          cont := RangeSpace.continuous_iff.mpr (map_continuous S) }
      adjoint :=
        { toFun := fun m ↦ S.adjoint m.val
          map_add' := fun _ _ ↦ map_add S.adjoint _ _
          map_smul' := fun _ _ ↦ map_smul S.adjoint _ _
          cont := S.adjoint.continuous.comp RangeSpace.isometry_val.continuous }
      inner_map_left' := fun x m ↦ S.inner_map_left x m.val }
  have htoRange_surj : Function.Surjective toRange := fun ⟨y, x, hx⟩ ↦ ⟨x, RangeSpace.ext hx⟩
  have hu := toRange.isUnit_comp_symm_of_surjective htoRange_surj
  let Q : AdjointableEnd A (RangeSpace S) := ↑hu.unit⁻¹
  have hQsa : IsSelfAdjoint Q :=
    isSelfAdjoint_unit_inv hu (by ext z; rfl)
  have hQadj : Q.adjoint = Q.toContinuousLinearMap :=
    congrArg AdjointableMap.toContinuousLinearMap hQsa.star_eq
  let π : AdjointableMap A F (RangeSpace S) := Q.comp (toRange.comp S.symm)
  have hπ_symm_val : ∀ m : RangeSpace S, π.symm m = m.val := fun m ↦ by
    change S (S.adjoint (Q.adjoint m).val) = m.val
    have h1 : S (S.adjoint (Q.adjoint m).val) = ((toRange.comp toRange.symm) (Q m)).val := by
      rw [hQadj]; rfl
    rw [h1, ← AdjointableMap.mul_apply, hu.mul_val_inv, AdjointableMap.one_apply]
  have hπ_comp_symm : π.comp π.symm = 1 := by
    ext m
    change (Q (toRange (S.adjoint (π.symm m)))).val = m.val
    rw [hπ_symm_val m]
    change ((Q * (toRange.comp toRange.symm)) m).val = m.val
    rw [hu.val_inv_mul, AdjointableMap.one_apply]
  let P : AdjointableEnd A F := π.symm.comp π
  refine ⟨P, ?_, ?_, ?_⟩
  · change π.symm.comp (π.comp (π.symm.comp π)) = π.symm.comp π
    rw [← AdjointableMap.comp_assoc π π.symm π, hπ_comp_symm]
    ext f
    rfl
  · ext y; rfl
  · ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨f, rfl⟩
      change π.symm (π f) ∈ Set.range S
      rw [hπ_symm_val]
      exact (π f).mem
    · rintro ⟨e, rfl⟩
      let m : RangeSpace S := ⟨S e, e, rfl⟩
      refine ⟨S e, ?_⟩
      change π.symm (π m.val) = m.val
      rw [← hπ_symm_val m, ← AdjointableMap.comp_apply π π.symm m, hπ_comp_symm,
        AdjointableMap.one_apply, hπ_symm_val m]

end ClosedRangeLance

section ClosedRangeDouglas

variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- **Douglas's factorization lemma** on complete Hilbert `C*`-modules: if
`S : AdjointableMap A E F` has closed range and `T : AdjointableMap A G F`, then
`Set.range T ⊆ Set.range S` if and only if `T.comp T.symm ≤ lam • (S.comp S.symm)` for some
`lam > 0`. -/
theorem range_subset_range_iff_exists_mul_le (S : AdjointableMap A E F)
    (hclosed : IsClosed (Set.range S)) (T : AdjointableMap A G F) :
    Set.range T ⊆ Set.range S ↔
      ∃ lam : ℝ, 0 < lam ∧
        (T.comp T.symm : AdjointableEnd A F) ≤
          algebraMap ℝ (AdjointableEnd A F) lam * (S.comp S.symm) := by
  let _ : CompleteSpace (RangeSpace S) := RangeSpace.completeSpace_of_isClosed hclosed
  let toRange : AdjointableMap A E (RangeSpace S) :=
    { toContinuousLinearMap :=
        { toFun := fun x ↦ ⟨S x, x, rfl⟩
          map_add' := fun x y ↦ RangeSpace.ext (map_add S x y)
          map_smul' := fun c x ↦ RangeSpace.ext (map_smul S c x)
          cont := RangeSpace.continuous_iff.mpr (map_continuous S) }
      adjoint :=
        { toFun := fun m ↦ S.adjoint m.val
          map_add' := fun _ _ ↦ map_add S.adjoint _ _
          map_smul' := fun _ _ ↦ map_smul S.adjoint _ _
          cont := S.adjoint.continuous.comp RangeSpace.isometry_val.continuous }
      inner_map_left' := fun x m ↦ S.inner_map_left x m.val }
  have htoRange_surj : Function.Surjective toRange := fun ⟨y, x, hx⟩ ↦ ⟨x, RangeSpace.ext hx⟩
  have hu := toRange.isUnit_comp_symm_of_surjective htoRange_surj
  let Q : AdjointableEnd A (RangeSpace S) := ↑hu.unit⁻¹
  have hQsa : IsSelfAdjoint Q :=
    isSelfAdjoint_unit_inv hu (by ext z; rfl)
  have hQadj : Q.adjoint = Q.toContinuousLinearMap :=
    congrArg AdjointableMap.toContinuousLinearMap hQsa.star_eq
  let π : AdjointableMap A F (RangeSpace S) := Q.comp (toRange.comp S.symm)
  have hπ_symm_val : ∀ m : RangeSpace S, π.symm m = m.val := fun m ↦ by
    change S (S.adjoint (Q.adjoint m).val) = m.val
    have h1 : S (S.adjoint (Q.adjoint m).val) = ((toRange.comp toRange.symm) (Q m)).val := by
      rw [hQadj]; rfl
    rw [h1, ← AdjointableMap.mul_apply, hu.mul_val_inv, AdjointableMap.one_apply]
  have hπ_comp_symm : π.comp π.symm = 1 := by
    ext m
    change (Q (toRange (S.adjoint (π.symm m)))).val = m.val
    rw [hπ_symm_val m]
    change ((Q * (toRange.comp toRange.symm)) m).val = m.val
    rw [hu.val_inv_mul, AdjointableMap.one_apply]
  let P : AdjointableEnd A F := π.symm.comp π
  have hP_proj : P * P = P ∧ star P = P := by
    refine ⟨?_, ?_⟩
    · change π.symm.comp (π.comp (π.symm.comp π)) = π.symm.comp π
      rw [← AdjointableMap.comp_assoc π π.symm π, hπ_comp_symm]
      ext f
      rfl
    · ext y; rfl
  have hP_fix : ∀ y ∈ Set.range S, P y = y := by
    rintro y ⟨e, rfl⟩
    let m : RangeSpace S := ⟨S e, e, rfl⟩
    change π.symm (π m.val) = m.val
    rw [← hπ_symm_val m, ← AdjointableMap.comp_apply π π.symm m, hπ_comp_symm,
      AdjointableMap.one_apply, hπ_symm_val m]
  have hP_range : Set.range P = Set.range S := by
    ext y
    refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ (hπ_symm_val (π f) ▸ (π f).mem),
      fun hy ↦ ⟨y, hP_fix y hy⟩⟩
  constructor
  · intro hsub
    let X : AdjointableMap A G E := toRange.symm.comp (Q.comp (π.comp T))
    have hSX : S.comp X = T := by
      ext g
      change S (toRange.adjoint (Q (π (T g)))) = T g
      have h1 : S (toRange.adjoint (Q (π (T g)))) = π.symm (π (T g)) := by
        change S (S.adjoint (Q (π (T g))).val) = S (S.adjoint (Q.adjoint (π (T g))).val)
        rw [hQadj]; rfl
      rw [h1]
      exact hP_fix (T g) (hsub ⟨g, rfl⟩)
    refine ⟨‖X‖ ^ 2 + 1, by positivity, ?_⟩
    rw [← hSX, ← sub_nonneg, AdjointableEnd.nonneg_iff_inner_nonneg]
    intro y
    have hZ_nn : 0 ≤ (X.comp X.symm : AdjointableEnd A E) :=
      (AdjointableEnd.nonneg_iff_inner_nonneg _).mpr fun e ↦ by
        change 0 ≤ ⟪e, X (X.adjoint e)⟫_A
        rw [X.inner_map_right]
        exact inner_self_nonneg
    have hZ_le : (X.comp X.symm : AdjointableEnd A E) ≤
        algebraMap ℝ (AdjointableEnd A E) (‖X‖ ^ 2 + 1) := by
      have hnorm : ‖(X.comp X.symm : AdjointableEnd A E)‖ ≤ ‖X‖ ^ 2 + 1 := by
        calc ‖X.comp X.symm‖ ≤ ‖X‖ * ‖X.symm‖ := X.norm_comp_le X.symm
          _ = ‖X‖ ^ 2 := by rw [norm_symm, sq]
          _ ≤ ‖X‖ ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
      rw [AdjointableEnd.le_algebraMap_iff_inner]
      intro e
      have hself := (AdjointableEnd.le_algebraMap_iff_inner _ _).mp
        hZ_nn.isSelfAdjoint.le_algebraMap_norm_self e
      exact hself.trans (smul_le_smul_of_nonneg_right hnorm inner_self_nonneg)
    have hZ_inner := (AdjointableEnd.le_algebraMap_iff_inner _ _).mp hZ_le (S.adjoint y)
    have hlhs : ⟪y, ((S.comp X).comp (S.comp X).symm) y⟫_A =
        ⟪S.adjoint y, (X.comp X.symm) (S.adjoint y)⟫_A := by
      change ⟪y, S (X (X.adjoint (S.adjoint y)))⟫_A = _
      rw [S.inner_map_right]
      rfl
    have hrhs : ⟪y, (algebraMap ℝ (AdjointableEnd A F) (‖X‖ ^ 2 + 1) * (S.comp S.symm)) y⟫_A =
        (‖X‖ ^ 2 + 1) • ⟪S.adjoint y, S.adjoint y⟫_A := by
      have halg : (algebraMap ℝ (AdjointableEnd A F) (‖X‖ ^ 2 + 1) * (S.comp S.symm)) y =
          (‖X‖ ^ 2 + 1) • S (S.adjoint y) := by
        rw [AdjointableMap.mul_apply, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
          AdjointableMap.smul_apply', AdjointableMap.one_apply, Complex.coe_smul]
        rfl
      rw [halg, inner_smul_right_real, S.inner_map_right]
    rw [AdjointableMap.sub_apply', inner_sub_right, hlhs, hrhs, sub_nonneg]
    exact hZ_inner
  · rintro ⟨lam, _, hle⟩
    have hS_adj_comp : ∀ y : F, S.adjoint ((1 - P) y) = 0 := fun y ↦ by
      refine eq_zero_of_forall_inner_left A fun e ↦ ?_
      rw [← S.inner_map_left, show (1 - P) y = y - P y from rfl, inner_sub_right]
      have hPsa : P.adjoint = P.toContinuousLinearMap :=
        congrArg AdjointableMap.toContinuousLinearMap hP_proj.2
      rw [P.inner_map_right, hPsa]
      simp [hP_fix (S e) ⟨e, rfl⟩]
    have hT_adj_comp : ∀ y : F, T.adjoint ((1 - P) y) = 0 := fun y ↦ by
      have hdiff := (AdjointableEnd.nonneg_iff_inner_nonneg _).mp (sub_nonneg.mpr hle) ((1 - P) y)
      change 0 ≤ ⟪(1 - P) y,
        (algebraMap ℝ (AdjointableEnd A F) lam * (S.comp S.symm)) ((1 - P) y) -
          (T.comp T.symm) ((1 - P) y)⟫_A at hdiff
      rw [inner_sub_right] at hdiff
      have hrhs : ⟪(1 - P) y, (algebraMap ℝ (AdjointableEnd A F) lam * (S.comp S.symm))
          ((1 - P) y)⟫_A = 0 := by
        have halg : (algebraMap ℝ (AdjointableEnd A F) lam * (S.comp S.symm)) ((1 - P) y) =
            lam • S (S.adjoint ((1 - P) y)) := by
          rw [AdjointableMap.mul_apply, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
            AdjointableMap.smul_apply', AdjointableMap.one_apply, Complex.coe_smul]
          rfl
        rw [halg, hS_adj_comp y, map_zero, smul_zero, inner_zero_right]
      have hlhs : ⟪(1 - P) y, (T.comp T.symm) ((1 - P) y)⟫_A =
          ⟪T.adjoint ((1 - P) y), T.adjoint ((1 - P) y)⟫_A := by
        change ⟪(1 - P) y, T (T.adjoint ((1 - P) y))⟫_A = _
        rw [T.inner_map_right]
      rw [hrhs, hlhs, zero_sub, neg_nonneg] at hdiff
      exact inner_self.mp (le_antisymm hdiff inner_self_nonneg)
    rintro _ ⟨g, rfl⟩
    have h1PT : (1 - P) (T g) = 0 := by
      refine eq_zero_of_forall_inner_left A fun y ↦ ?_
      have h1Psa : (1 - P).adjoint = (1 - P).toContinuousLinearMap := by
        have hPsa : P.adjoint = P.toContinuousLinearMap :=
          congrArg AdjointableMap.toContinuousLinearMap hP_proj.2
        rw [AdjointableMap.adjoint_sub, AdjointableMap.adjoint_one, hPsa]; rfl
      have : ⟪y, (1 - P) (T g)⟫_A = ⟪(1 - P).adjoint y, T g⟫_A :=
        (1 - P).inner_map_right y (T g)
      rw [this, h1Psa, AdjointableMap.toContinuousLinearMap_apply, T.inner_map_right,
        hT_adj_comp y, inner_zero_left]
    have hPT : P (T g) = T g := (sub_eq_zero.mp h1PT).symm
    rw [← hP_range]
    exact ⟨T g, hPT⟩

end ClosedRangeDouglas

end AdjointableMap

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped WithCStarModule

/-- Isometric embedding `z ↦ (z, 0)` from `ℂ` into `EuclideanSpace ℂ (Fin 2)` as an adjointable
map. -/
noncomputable def embedFirstC2 : AdjointableMap ℂ ℂ (EuclideanSpace ℂ (Fin 2)) where
  toContinuousLinearMap :=
    { toFun := fun z ↦ (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![z, 0]
      map_add' := fun z₁ z₂ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp
      cont := by
        refine (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.continuous_of_finiteDimensional.comp ?_
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_id
        · exact continuous_const }
  adjoint :=
    { toFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0) }
  inner_map_left' := fun z v ↦ by
    change ⟪(WithLp.equiv 2 (Fin 2 → ℂ)).symm ![z, 0], v⟫_ℂ = ⟪z, v 0⟫_ℂ
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp

@[simp] lemma embedFirstC2_apply (z : ℂ) (i : Fin 2) :
    embedFirstC2 z i = if i = 0 then z else 0 := by
  fin_cases i <;> rfl

@[simp] lemma embedFirstC2_adjoint_apply (v : EuclideanSpace ℂ (Fin 2)) :
    embedFirstC2.adjoint v = v 0 := rfl

/-- Coordinate projection `(z₁, z₂) ↦ z₁` from `EuclideanSpace ℂ (Fin 2)` onto `ℂ` as an
adjointable map. -/
noncomputable def projFirstC2 : AdjointableMap ℂ (EuclideanSpace ℂ (Fin 2)) ℂ := embedFirstC2.symm

@[simp] lemma projFirstC2_apply (v : EuclideanSpace ℂ (Fin 2)) :
    projFirstC2 v = v 0 := rfl

/-- **Sharpness witness for the Arambašić criterion**: the isometric embedding
`z ↦ (z, 0)` from `ℂ` into `EuclideanSpace ℂ (Fin 2)` satisfies two-sided norm and inner-product
bounds with `m = M = 1`, yet is not surjective. -/
theorem not_surjective_of_twoSided_norm_bounds_witness :
    (∀ z : ℂ, 1 * ‖z‖ ≤ ‖embedFirstC2 z‖ ∧ ‖embedFirstC2 z‖ ≤ 1 * ‖z‖) ∧
      ¬ Function.Surjective embedFirstC2 := by
  refine ⟨fun z ↦ ?_, fun hsurj ↦ ?_⟩
  · have hnorm : ‖embedFirstC2 z‖ = ‖z‖ := by
      change ‖(WithLp.equiv 2 (Fin 2 → ℂ)).symm ![z, 0]‖ = ‖z‖
      rw [PiLp.norm_eq_of_L2]
      simp [Fin.sum_univ_two]
    rw [hnorm, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨z, hz⟩ := hsurj ((WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1])
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hz
    simp at h1

/-- **Sharpness witness for surjectivity vs boundedness below**: the coordinate projection
`(z₁, z₂) ↦ z₁` from `EuclideanSpace ℂ (Fin 2)` onto `ℂ` is surjective, yet is not bounded below. -/
theorem not_boundedBelow_of_surjective_witness :
    Function.Surjective projFirstC2 ∧
      ¬ ∃ m : ℝ, 0 < m ∧ ∀ v : EuclideanSpace ℂ (Fin 2), m * ‖v‖ ≤ ‖projFirstC2 v‖ := by
  refine ⟨fun z ↦ ⟨embedFirstC2 z, by simp⟩, ?_⟩
  rintro ⟨m, hm, hbound⟩
  let v : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1]
  have hv_norm : ‖v‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [v, Fin.sum_univ_two]
  have hpv : projFirstC2 v = 0 := by simp [v]
  have hbad := hbound v
  rw [hv_norm, hpv, norm_zero, mul_one] at hbad
  linarith

open scoped AdjointableEnd in
/-- **Non-vacuity witness for Douglas factorization**: on `EuclideanSpace ℂ (Fin 2)`, the scaled
first-coordinate projection satisfies `range ⊆ range` and the explicit operator-order inequality. -/
theorem range_subset_range_witness :
    let S : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2)) := embedFirstC2.comp projFirstC2
    let T : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2)) := (2 : ℂ) • S
    IsClosed (Set.range S) ∧ Set.range T ⊆ Set.range S ∧
      ∃ lam : ℝ, 0 < lam ∧
        T.comp T.symm ≤
          algebraMap ℝ (AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2))) lam * (S.comp S.symm) := by
  let S : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2)) := embedFirstC2.comp projFirstC2
  let T : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2)) := (2 : ℂ) • S
  have hS_idem : S * S = S := by
    ext v i
    fin_cases i <;> simp [S]
  have hclosed : IsClosed (Set.range S) := by
    have hrng : Set.range S = ((1 : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2))) - S) ⁻¹' {0} := by
      ext v
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨v, ?_⟩⟩
      · rintro ⟨w, rfl⟩
        have : S (S w) = S w := by
          change (S * S) w = S w
          rw [hS_idem]
        change (1 : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2))) (S w) - S (S w) = 0
        rw [AdjointableMap.one_apply, this, sub_self]
      · have h0 : v - S v = 0 := h
        exact (sub_eq_zero.mp h0).symm
    rw [hrng]
    exact isClosed_singleton.preimage
      ((1 : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2))) - S).toContinuousLinearMap.continuous
  have hsub : Set.range T ⊆ Set.range S := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(2 : ℂ) • v, by simp [T]⟩
  exact ⟨hclosed, hsub, (AdjointableMap.range_subset_range_iff_exists_mul_le S hclosed T).mp hsub⟩

end Witnesses

end CStarModule
