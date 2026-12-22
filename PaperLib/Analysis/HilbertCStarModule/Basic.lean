/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# Order Detection, Conjugation Domination, and Commuting Square Roots on Hilbert `C*`-Modules

This module develops foundational $C^*$-algebraic order and spectral tools for unital $C^*$-algebras
and adjointable operators `CStarModule.AdjointableEnd A E` on complete Hilbert $C^*$-modules:

* Conjugation monotonicity and conjugation-norm domination (`CStarAlgebra.conjugate_le_conjugate`,
  `CStarAlgebra.le_of_forall_norm_conjugate_le`).
* Spectral-order instances on `CStarModule.AdjointableEnd A E` (`instPartialOrder`,
  `instStarOrderedRing`) and pointwise inner-product characterization of positivity and Loewner
  order (`CStarModule.AdjointableEnd.nonneg_iff_forall_inner_self_nonneg`,
  `CStarModule.AdjointableEnd.le_iff_forall_inner_self_le`).
* Commutativity, invertibility, and square-root preservation for commuting positive adjointable
  operators (`CStarModule.AdjointableEnd.mul_nonneg_of_commute`,
  `CStarModule.AdjointableEnd.isUnit_cfcSqrt_of_isUnit`,
  `CStarModule.AdjointableEnd.commute_cfcSqrt_of_commute`).
* Dense-range implies adjoint-injectivity
  (`CStarModule.AdjointableMap.injective_adjoint_of_denseRange`).

## Main declarations

* `CStarAlgebra.conjugate_nonneg_of_nonneg'`, `CStarAlgebra.conjugate_le_conjugate`,
  `CStarAlgebra.le_of_forall_norm_conjugate_le`.
* `CStarModule.AdjointableEnd.nonneg_iff_forall_inner_self_nonneg`,
  `CStarModule.AdjointableEnd.le_iff_forall_inner_self_le`.
* `CStarModule.AdjointableEnd.mul_nonneg_of_commute`,
  `CStarModule.AdjointableEnd.isUnit_cfcSqrt_of_isUnit`,
  `CStarModule.AdjointableEnd.commute_cfcSqrt_of_commute`.
* `CStarModule.AdjointableMap.injective_adjoint_of_denseRange`.

## References

* Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, Nadia Assila, *Controlled $\ast$-K-operator
  frame for $End_\mathcal{A}^\ast (\mathcal{H})$*, arXiv:2302.07847 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace NNReal
open Filter Topology

namespace CStarAlgebra

section ConjugationOrder

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Conjugation by an arbitrary element `a : A` preserves positivity in a `C*`-algebra. -/
lemma conjugate_nonneg_of_nonneg' (a : A) {x : A} (hx : 0 ≤ x) : 0 ≤ a * x * star a := by
  have hx' : x = CFC.sqrt x * star (CFC.sqrt x) := by
    rw [(CFC.sqrt_nonneg x).star_eq, CFC.sqrt_mul_sqrt_self x hx]
  have hmul : a * (CFC.sqrt x * star (CFC.sqrt x)) * star a =
      (a * CFC.sqrt x) * star (a * CFC.sqrt x) := by
    simp only [star_mul, mul_assoc]
  rw [hx', hmul]
  exact mul_star_self_nonneg _

/-- Conjugation by an arbitrary element `a : A` is monotone in the spectral order of a
`C*`-algebra. -/
lemma conjugate_le_conjugate (a : A) {y z : A} (hyz : y ≤ z) :
    a * y * star a ≤ a * z * star a := by
  rw [← sub_nonneg] at hyz ⊢
  have hsub : a * z * star a - a * y * star a = a * (z - y) * star a := by
    rw [mul_sub, sub_mul]
  rw [hsub]
  exact conjugate_nonneg_of_nonneg' a hyz

end ConjugationOrder

section ConjugateDomination

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Conjugation-norm domination implies spectral-order domination.** If `0 ≤ u`, `0 ≤ v`,
`0 ≤ μ`, and `‖a * u * star a‖ ≤ μ * ‖a * v * star a‖` for all `a : A`, then `u ≤ μ • v`. -/
theorem le_of_forall_norm_conjugate_le {u v : A} (hu : 0 ≤ u) (hv : 0 ≤ v) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ a : A, ‖a * u * star a‖ ≤ μ * ‖a * v * star a‖) : u ≤ μ • v := by
  nontriviality A
  have hε : ∀ ε : ℝ, 0 < ε → u ≤ μ • (v + ε • (1 : A)) := by
    intro ε hε_pos
    let b : A := v + ε • (1 : A)
    have hb_sp : IsStrictlyPositive b := by
      have h1 : IsStrictlyPositive (ε • (1 : A)) := by
        simpa [Algebra.smul_def] using
          (isUnit_one.isStrictlyPositive zero_le_one).smul hε_pos
      exact IsStrictlyPositive.nonneg_add hv h1
    have hb_nn : 0 ≤ b := hb_sp.nonneg
    let a : A := b ^ (-(1 / 2) : ℝ)
    have ha_nn : 0 ≤ a := CFC.rpow_nonneg
    have ha_sa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha_nn
    have ha_conj_b : a * b * a = 1 := CFC.conjugate_rpow_neg_one_half b hb_sp
    have ha_conj_v_nn : 0 ≤ a * v * star a := conjugate_nonneg_of_nonneg' a hv
    have ha_conj_v_le : a * v * star a ≤ 1 := by
      rw [ha_sa.star_eq, ← ha_conj_b, ← sub_nonneg]
      have hdiff : a * b * a - a * v * a = a * (ε • (1 : A)) * a := by
        dsimp [b]
        rw [mul_add, add_mul]
        abel
      rw [hdiff]
      simpa [ha_sa.star_eq] using conjugate_nonneg_of_nonneg' a (by positivity : 0 ≤ ε • (1 : A))
    have hv_norm : ‖a * v * star a‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ ha_conj_v_nn).mpr ha_conj_v_le
    have hu_nn : 0 ≤ a * u * star a := conjugate_nonneg_of_nonneg' a hu
    have hu_norm : ‖a * u * star a‖ ≤ μ :=
      (h a).trans (mul_le_of_le_one_right hμ hv_norm)
    have hu_le : a * u * star a ≤ μ • (1 : A) := by
      have := (CStarAlgebra.norm_le_iff_le_algebraMap _ hμ hu_nn).mp hu_norm
      simpa [Algebra.algebraMap_eq_smul_one] using this
    let s : A := CFC.sqrt b
    have hs_nn : 0 ≤ s := CFC.sqrt_nonneg b
    have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg hs_nn
    have hsb_mul : s * a = 1 := by
      have hb_unit : IsUnit b := hb_sp.isUnit
      dsimp [s, a]
      rw [CFC.sqrt_eq_rpow (a := b), ← CFC.rpow_add hb_unit]
      norm_num
      exact CFC.rpow_zero b
    have has_mul : a * s = 1 := by
      have := congrArg star hsb_mul
      simpa [star_mul, hs_sa.star_eq, ha_sa.star_eq] using this
    have hconj := conjugate_le_conjugate s hu_le
    have hlhs : s * (a * u * star a) * star s = u := by
      rw [ha_sa.star_eq, hs_sa.star_eq]
      calc s * (a * u * a) * s = (s * a) * u * (a * s) := by simp only [mul_assoc]
        _ = u := by rw [hsb_mul, has_mul, one_mul, mul_one]
    have hrhs : s * (μ • (1 : A)) * star s = μ • b := by
      rw [hs_sa.star_eq, mul_smul_comm, mul_one, smul_mul_assoc, CFC.sqrt_mul_sqrt_self b hb_nn]
    rwa [hlhs, hrhs] at hconj
  have hlim : Tendsto (fun n : ℕ ↦ μ • (v + ((n : ℝ) + 1)⁻¹ • (1 : A)) - u)
      atTop (𝓝 (μ • v - u)) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using ht0
    have ht1 : Tendsto (fun n : ℕ ↦ v + ((n : ℝ) + 1)⁻¹ • (1 : A)) atTop (𝓝 v) := by
      have := (tendsto_const_nhds (x := v)).add (ht.smul (tendsto_const_nhds (x := (1 : A))))
      simpa using this
    have ht2 : Tendsto (fun n : ℕ ↦ μ • (v + ((n : ℝ) + 1)⁻¹ • (1 : A))) atTop (𝓝 (μ • v)) :=
      (tendsto_const_nhds (x := μ)).smul ht1
    exact ht2.sub (tendsto_const_nhds (x := u))
  rw [← sub_nonneg]
  exact isClosed_nonneg.mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ sub_nonneg.mpr (hε _ (by positivity)))

end ConjugateDomination

end CStarAlgebra

namespace CStarModule

namespace AdjointableMap

section DenseRange

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- An adjointable map `T : AdjointableMap A E F` with dense range has injective adjoint
`T.adjoint : F →L[ℂ] E`. -/
theorem injective_adjoint_of_denseRange {T : AdjointableMap A E F} (hdense : DenseRange T) :
    Function.Injective T.adjoint := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  refine eq_zero_of_forall_inner_left A fun z ↦ ?_
  have hvan : ∀ x : E, ⟪T x, y⟫_A = 0 := fun x ↦ by
    rw [T.inner_map_left, hy, inner_zero_right]
  have hcont : Continuous (fun w : F ↦ ⟪w, y⟫_A) :=
    CStarModule.continuous_inner.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed {w : F | ⟪w, y⟫_A = 0} := isClosed_eq hcont continuous_const
  have hsub : Set.range T ⊆ {w : F | ⟪w, y⟫_A = 0} := by
    rintro _ ⟨x, rfl⟩
    exact hvan x
  exact hclosed.closure_subset_iff.mpr hsub (hdense z)

end DenseRange

end AdjointableMap

namespace AdjointableEnd

section SpectralOrder

section PointwiseAux

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

private lemma eq_zero_of_forall_inner_apply_self_eq_zero (S : AdjointableEnd A E)
    (h : ∀ x : E, ⟪x, S x⟫_A = 0) : S = 0 := by
  have hpol : ∀ x y : E, ⟪x, S y⟫_A = 0 := by
    intro x y
    have h1 := h (x + y)
    have h2 := h (x - y)
    have h3 := h (x + Complex.I • y)
    have h4 := h (x - Complex.I • y)
    have hreal : ⟪x + y, S (x + y)⟫_A - ⟪x - y, S (x - y)⟫_A =
        (2 : ℂ) • ⟪x, S y⟫_A + (2 : ℂ) • ⟪y, S x⟫_A := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      module
    have himag : ⟪x + Complex.I • y, S (x + Complex.I • y)⟫_A -
          ⟪x - Complex.I • y, S (x - Complex.I • y)⟫_A =
        (2 * Complex.I) • ⟪x, S y⟫_A - (2 * Complex.I) • ⟪y, S x⟫_A := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left_complex, inner_smul_right_complex, Complex.star_def,
        Complex.conj_I]
      module
    have hII : Complex.I * (2 * Complex.I) = -2 := by linear_combination 2 * Complex.I_mul_I
    have hadd : (4 : ℂ) • ⟪x, S y⟫_A =
        (⟪x + y, S (x + y)⟫_A - ⟪x - y, S (x - y)⟫_A) -
          Complex.I • (⟪x + Complex.I • y, S (x + Complex.I • y)⟫_A -
            ⟪x - Complex.I • y, S (x - Complex.I • y)⟫_A) := by
      simp only [hreal, himag, smul_sub, smul_smul, hII]
      module
    rw [h1, h2, h3, h4] at hadd
    simp only [sub_self, smul_zero] at hadd
    exact (smul_eq_zero_iff_right (by norm_num : (4 : ℂ) ≠ 0)).mp hadd
  ext y
  exact eq_zero_of_forall_inner_left A fun x ↦ hpol x y

private lemma isSelfAdjoint_of_forall_inner_self_nonneg [StarOrderedRing A]
    (T : AdjointableEnd A E) (h : ∀ x : E, 0 ≤ ⟪x, T x⟫_A) : IsSelfAdjoint T := by
  have hzero : ∀ x : E, ⟪x, (T - star T) x⟫_A = 0 := by
    intro x
    have hsa : IsSelfAdjoint ⟪x, T x⟫_A := IsSelfAdjoint.of_nonneg (h x)
    have hstar : ⟪x, (star T) x⟫_A = ⟪x, T x⟫_A := by
      calc ⟪x, (star T) x⟫_A = ⟪T x, x⟫_A := by rw [AdjointableMap.star_apply, ← T.inner_map_left]
        _ = star ⟪x, T x⟫_A := by rw [star_inner]
        _ = ⟪x, T x⟫_A := hsa.star_eq
    rw [AdjointableMap.sub_apply', inner_sub_right, hstar, sub_self]
  have hdiff : T - star T = 0 := eq_zero_of_forall_inner_apply_self_eq_zero (T - star T) hzero
  exact (sub_eq_zero.mp hdiff).symm

end PointwiseAux

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Spectral partial order on the unital `C*`-algebra `AdjointableEnd A E`. -/
noncomputable instance instPartialOrder : PartialOrder (AdjointableEnd A E) :=
  CStarAlgebra.spectralOrder (AdjointableEnd A E)

/-- Spectral `StarOrderedRing` structure on `AdjointableEnd A E`. -/
noncomputable instance instStarOrderedRing : StarOrderedRing (AdjointableEnd A E) :=
  CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)

/-- **Pointwise positivity criterion on `AdjointableEnd A E`**: `0 ≤ T` in the spectral order
if and only if `0 ≤ ⟪x, T x⟫_A` for all `x : E`. -/
theorem nonneg_iff_forall_inner_self_nonneg (T : AdjointableEnd A E) :
    0 ≤ T ↔ ∀ x : E, 0 ≤ ⟪x, T x⟫_A := by
  constructor
  · intro hT x
    have hsq : T = star (CFC.sqrt T) * CFC.sqrt T := by
      rw [(CFC.sqrt_nonneg T).star_eq, CFC.sqrt_mul_sqrt_self T hT]
    rw [hsq, AdjointableMap.mul_apply, AdjointableMap.star_apply,
      ← (CFC.sqrt T).inner_map_left]
    exact inner_self_nonneg
  · intro h
    have hsa : IsSelfAdjoint T := isSelfAdjoint_of_forall_inner_self_nonneg T h
    have hdecomp : T = T⁺ - T⁻ := (CFC.posPart_sub_negPart T hsa).symm
    have hTminus_zero : T⁻ = 0 := by
      have hpart : ∀ x : E, ⟪T⁻ x, T (T⁻ x)⟫_A =
          -⟪CFC.sqrt (T⁻) (T⁻ x), CFC.sqrt (T⁻) (T⁻ x)⟫_A := by
        intro x
        have hpos_neg : T⁺ * T⁻ = 0 := CFC.posPart_mul_negPart T
        have hT_Tm : T * T⁻ = -(T⁻ * T⁻) := by
          calc T * T⁻ = (T⁺ - T⁻) * T⁻ := by rw [← hdecomp]
            _ = T⁺ * T⁻ - T⁻ * T⁻ := sub_mul _ _ _
            _ = -(T⁻ * T⁻) := by rw [hpos_neg, zero_sub]
        have hsq : T⁻ = star (CFC.sqrt (T⁻)) * CFC.sqrt (T⁻) := by
          rw [(CFC.sqrt_nonneg (T⁻)).star_eq, CFC.sqrt_mul_sqrt_self _ (CFC.negPart_nonneg T)]
        calc ⟪T⁻ x, T (T⁻ x)⟫_A = ⟪T⁻ x, (T * T⁻) x⟫_A := rfl
          _ = ⟪T⁻ x, (-(T⁻ * T⁻)) x⟫_A := by rw [hT_Tm]
          _ = -⟪T⁻ x, T⁻ (T⁻ x)⟫_A := by rw [AdjointableMap.neg_apply, inner_neg_right]; rfl
          _ = -⟪T⁻ x, (star (CFC.sqrt (T⁻)) * CFC.sqrt (T⁻)) (T⁻ x)⟫_A := by nth_rw 2 [hsq]
          _ = -⟪CFC.sqrt (T⁻) (T⁻ x), CFC.sqrt (T⁻) (T⁻ x)⟫_A := by
                rw [AdjointableMap.mul_apply, AdjointableMap.star_apply,
                  ← (CFC.sqrt (T⁻)).inner_map_left]
      have hsq_zero : ∀ x : E, T⁻ (T⁻ x) = 0 := by
        intro x
        have hle0 : ⟪CFC.sqrt (T⁻) (T⁻ x), CFC.sqrt (T⁻) (T⁻ x)⟫_A ≤ 0 := by
          rw [← neg_nonneg, ← hpart x]
          exact h (T⁻ x)
        have h0 : ⟪CFC.sqrt (T⁻) (T⁻ x), CFC.sqrt (T⁻) (T⁻ x)⟫_A = 0 :=
          le_antisymm hle0 inner_self_nonneg
        have hvec0 : CFC.sqrt (T⁻) (T⁻ x) = 0 := inner_self.mp h0
        have hmul := congrArg (fun v : E ↦ CFC.sqrt (T⁻) v) hvec0
        rw [map_zero] at hmul
        calc T⁻ (T⁻ x) = (CFC.sqrt (T⁻) * CFC.sqrt (T⁻)) (T⁻ x) := by
              rw [CFC.sqrt_mul_sqrt_self _ (CFC.negPart_nonneg T)]
          _ = CFC.sqrt (T⁻) (CFC.sqrt (T⁻) (T⁻ x)) := rfl
          _ = 0 := hmul
      ext x
      have hsa_m : IsSelfAdjoint (T⁻) := IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg T)
      have h0 : ⟪T⁻ x, T⁻ x⟫_A = 0 := by
        calc ⟪T⁻ x, T⁻ x⟫_A = ⟪x, (star (T⁻)) (T⁻ x)⟫_A := by
              rw [AdjointableMap.star_apply, (T⁻).inner_map_left]
          _ = ⟪x, T⁻ (T⁻ x)⟫_A := by rw [hsa_m.star_eq]
          _ = 0 := by rw [hsq_zero x, inner_zero_right]
      exact inner_self.mp h0
    rw [hdecomp, hTminus_zero, sub_zero]
    exact CFC.posPart_nonneg T

/-- **Pointwise Loewner order characterization on `AdjointableEnd A E`**: `S ≤ T` if and only
if `⟪x, S x⟫_A ≤ ⟪x, T x⟫_A` for all `x : E`. -/
theorem le_iff_forall_inner_self_le (S T : AdjointableEnd A E) :
    S ≤ T ↔ ∀ x : E, ⟪x, S x⟫_A ≤ ⟪x, T x⟫_A := by
  rw [← sub_nonneg, nonneg_iff_forall_inner_self_nonneg]
  refine forall_congr' fun x ↦ ?_
  rw [AdjointableMap.sub_apply', inner_sub_right, sub_nonneg]

/-- Product of two commuting positive elements in `AdjointableEnd A E` is positive. -/
theorem mul_nonneg_of_commute {C C' : AdjointableEnd A E} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hcomm : C * C' = C' * C) : 0 ≤ C * C' := by
  have hsC : IsSelfAdjoint (CFC.sqrt C) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C)
  have hcomm_sqrt : Commute (CFC.sqrt C) C' := by
    have hc : Commute C C' := hcomm
    rw [CFC.sqrt_eq_cfc]
    exact hc.cfc_nnreal _
  have hC_sq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC
  have hprod : C * C' = star (CFC.sqrt C) * C' * CFC.sqrt C := by
    rw [hsC.star_eq, mul_assoc, ← hcomm_sqrt.eq, ← mul_assoc, hC_sq]
  rw [hprod]
  exact CStarAlgebra.conjugate_nonneg_of_nonneg' _ hC'

/-- If `C : AdjointableEnd A E` is positive and invertible, then `CFC.sqrt C` is a unit. -/
theorem isUnit_cfcSqrt_of_isUnit {C : AdjointableEnd A E} (hC : 0 ≤ C) (hunit : IsUnit C) :
    IsUnit (CFC.sqrt C) := by
  have hmul : CFC.sqrt C * C ^ (-(1 / 2) : ℝ) = 1 := by
    rw [CFC.sqrt_eq_rpow (a := C), ← CFC.rpow_add hunit]
    norm_num
    exact CFC.rpow_zero C
  have hmul2 : C ^ (-(1 / 2) : ℝ) * CFC.sqrt C = 1 := by
    rw [CFC.sqrt_eq_rpow (a := C), ← CFC.rpow_add hunit]
    norm_num
    exact CFC.rpow_zero C
  exact ⟨⟨CFC.sqrt C, C ^ (-(1 / 2) : ℝ), hmul, hmul2⟩, rfl⟩

/-- Any `X : AdjointableEnd A E` commuting with `C` and `C'` commutes with `CFC.sqrt (C * C')`. -/
theorem commute_cfcSqrt_of_commute {C C' X : AdjointableEnd A E} (hC_comm : C * X = X * C)
    (hC'_comm : C' * X = X * C') :
    Commute (CFC.sqrt (C * C')) X := by
  have hmul : Commute (C * C') X := by
    change C * C' * X = X * (C * C')
    rw [mul_assoc, hC'_comm, ← mul_assoc, hC_comm, mul_assoc]
  rw [CFC.sqrt_eq_cfc]
  exact hmul.cfc_nnreal _

end SpectralOrder

end AdjointableEnd

end CStarModule
