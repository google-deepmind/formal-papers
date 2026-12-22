/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Fourier.Hardy.Compact
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Dual Hankel Operators and Finite-Rank Rational Hankel Theory

Develops dual Toeplitz and dual Hankel operators on the orthogonal complement
$H^2(\mathbb{T})^\perp \subseteq L^2(\mathbb{T})$, the `⋆`-subalgebra
`CircleHardy.circleRationalSubalgebra` of essentially bounded rational circle symbols with no
poles on the unit circle, finite-rank theorems for Hankel and dual-Hankel operators with rational
symbols, compactness and finite-rank criteria on $H^\infty + C(\mathbb{T})$,
$H^\infty + \mathcal{R}$, $\overline{H^\infty} + C(\mathbb{T})$, and
$\overline{H^\infty} + \mathcal{R}$, and concrete positive and negative witnesses.

## Main declarations

- `CircleHardy.dualToeplitz`, `CircleHardy.dualToeplitz_def`,
  `CircleHardy.coe_dualToeplitz_apply`, `CircleHardy.norm_dualToeplitz_le`,
  `CircleHardy.adjoint_dualToeplitz`, `CircleHardy.dualToeplitz_const`:
  compression of $L^\infty(\mathbb{T})$ multiplication to $H^2(\mathbb{T})^\perp$.
- `CircleHardy.dualHankel`, `CircleHardy.dualHankel_def`,
  `CircleHardy.coe_dualHankel_apply`, `CircleHardy.norm_dualHankel_le`,
  `CircleHardy.dualHankel_const`, `CircleHardy.adjoint_hankel_eq_dualHankel`,
  `CircleHardy.adjoint_dualHankel_eq_hankel`, `CircleHardy.dualHankel_eq_zero_iff`,
  `CircleHardy.hasFiniteRange_dualHankel_fourierLp`,
  `CircleHardy.isCompactOperator_dualHankel_toLp`:
  the dual Hankel operator $H^2(\mathbb{T})^\perp \to H^2(\mathbb{T})$, its adjoint pairing with
  `TauCeti.hankel`, vanishing criterion, monomial finite rank, and continuous-symbol compactness.
- `CircleHardy.circleRationalSubalgebra`, `CircleHardy.mem_circleRationalSubalgebra_iff`,
  `CircleHardy.circleRationalSymbol`, `CircleHardy.fourierLp_mem_circleRationalSubalgebra`,
  `CircleHardy.exists_continuousMap_eq_of_mem_circleRationalSubalgebra`: the `⋆`-subalgebra of
  rational circle symbols without unit-circle poles, containing all Fourier monomials and
  continuous representatives.
- `CircleHardy.hasFiniteRange_adjoint`,
  `CircleHardy.hasFiniteRange_hankel_of_mem_circleRationalSubalgebra`,
  `CircleHardy.hasFiniteRange_dualHankel_of_mem_circleRationalSubalgebra`: Kronecker-type
  finite-rank theorems for Hankel and dual-Hankel operators of rational symbols.
- `CircleHardy.isCompactOperator_hankel_add_continuous`,
  `CircleHardy.hasFiniteRange_hankel_add_rational`,
  `CircleHardy.isCompactOperator_dualHankel_add_continuous`,
  `CircleHardy.hasFiniteRange_dualHankel_add_rational`: compactness and finite-rank criteria on
  $H^\infty + C(\mathbb{T})$, $H^\infty + \mathcal{R}$, and their conjugate counterparts, with
  Toeplitz semicommutator corollaries.
- `CircleHardy.fourierLp_neg_one_mem_circleRationalSubalgebra`,
  `CircleHardy.hankel_fourierLp_neg_one_ne_zero_and_hasFiniteRange`,
  `CircleHardy.rational_pole_inside_disk_witness`,
  `CircleHardy.hankel_one_eq_zero_and_dualHankel_one_eq_zero`,
  `CircleHardy.exists_continuous_isCompactOperator_hankel_not_hasFiniteRange`,
  `CircleHardy.not_isCompactOperator_hankel_star_atomicSingularInner`: positive and negative
  witnesses.

## References

- N. K. Nikolski, *Operators, Functions, and Systems: An Easy Reading*, Vol. 1, AMS (2002).
- V. V. Peller, *Hankel Operators and Their Applications*, Springer (2003).
- A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006).
* M. Cristina Câmara, Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  arXiv:2408.14120 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial

open TauCeti

namespace CircleHardy

/-! ### Private circle and polynomial helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma toC_pow_eq_fourier (k : ℕ) (t : UnitAddCircle) :
    (AddCircle.toCircle t : ℂ) ^ k = AddCircle.fourier (T := 1) (k : ℤ) t := by
  rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

private lemma star_eq_inv_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    star z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [RCLike.star_def, Complex.conj_mul', mem_sphere_zero_iff_norm.mp hz]
  norm_num

private lemma toLp_mul (f g : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp (E := ℂ) ∞ μT ℂ (f * g) =
      ContinuousMap.toLp (E := ℂ) ∞ μT ℂ f * ContinuousMap.toLp (E := ℂ) ∞ μT ℂ g := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT (f * g),
    Lp.coeFn_mul (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ f)
      (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ g),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT f,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT g] with t hfg hmul hf hg
  rw [hfg, hmul, Pi.mul_apply, hf, hg, mul_apply]

private lemma toLp_star (f : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp (E := ℂ) ∞ μT ℂ (star f) =
      star (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ f) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT (star f),
    Lp.coeFn_star (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ f),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT f] with t h1 h2 h3
  rw [h1, h2, Pi.star_apply, h3, ContinuousMap.star_apply]

private def polyCircle (p : Polynomial ℂ) : C(UnitAddCircle, ℂ) :=
  ⟨fun t ↦ p.eval (AddCircle.toCircle t : ℂ),
    p.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)⟩

private def polyLinf (p : Polynomial ℂ) : LinfT :=
  ContinuousMap.toLp (E := ℂ) ∞ μT ℂ (polyCircle p)

private lemma polyCircle_eq_sum (p : Polynomial ℂ) :
    polyCircle p = ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k • AddCircle.fourier (T := 1) (k : ℤ) := by
  ext t
  simp only [polyCircle, ContinuousMap.coe_mk, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, ← toC_pow_eq_fourier]
  exact p.eval_eq_sum_range (AddCircle.toCircle t : ℂ)

private lemma polyLinf_eq_sum (p : Polynomial ℂ) :
    polyLinf p = ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k • AddCircle.fourierLp (T := 1) ∞ (k : ℤ) := by
  rw [polyLinf, polyCircle_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]

private lemma polyLinf_mem_hardyMultiplierAlgebra (p : Polynomial ℂ) :
    polyLinf p ∈ hardyMultiplierAlgebra := by
  rw [polyLinf_eq_sum]
  exact Subalgebra.sum_mem hardyMultiplierAlgebra fun k _ ↦
    Subalgebra.smul_mem hardyMultiplierAlgebra
      ((fourierLp_mem_hardyMultiplierAlgebra_iff k).mpr (Int.natCast_nonneg k)) (p.coeff k)

private lemma ae_polyLinf (p : Polynomial ℂ) :
    ∀ᵐ t : UnitAddCircle ∂μT, polyLinf p t = p.eval (AddCircle.toCircle t : ℂ) :=
  ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT (polyCircle p)

private lemma smul_mem_hardySubmodule_of_mem_hardyMultiplierAlgebra {a : LinfT}
    (ha : a ∈ hardyMultiplierAlgebra) {f : L2T} (hf : f ∈ hardySubmodule) :
    a • f ∈ hardySubmodule := by
  rw [← Lp.multiplicationOperator_apply]
  exact (mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
    ((mem_hardyMultiplierAlgebra_iff a).mp ha) hf

/-! ### Section 1: Dual Toeplitz and dual Hankel operators on $(H^2)^\perp$ -/

section DualOperators

private theorem norm_compress_dualToeplitz_le (a : LinfT) :
    ‖hardySubmoduleᗮ.orthogonalProjectionOnto ∘L Lp.multiplicationOperator a ∘L
      hardySubmoduleᗮ.subtypeL‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  exact (hardySubmoduleᗮ.norm_orthogonalProjectionOnto_apply_le _).trans
    (Lp.norm_multiplicationOperator_apply_le a f.val)

private theorem norm_compress_dualHankel_le (a : LinfT) :
    ‖hardySubmodule.orthogonalProjectionOnto ∘L Lp.multiplicationOperator a ∘L
      hardySubmoduleᗮ.subtypeL‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  exact (hardySubmodule.norm_orthogonalProjectionOnto_apply_le _).trans
    (Lp.norm_multiplicationOperator_apply_le a f.val)

/-- The **dual Toeplitz operator** $T_a^\perp = P_{(H^2)^\perp} M_a |_{(H^2)^\perp}$ compressing
multiplication by an essentially bounded circle symbol $a \in L^\infty(\mathbb{T})$ to the
orthogonal complement $H^2(\mathbb{T})^\perp$. -/
def dualToeplitz : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
    (↥hardySubmoduleᗮ →L[ℂ] ↥hardySubmoduleᗮ) :=
  LinearMap.mkContinuous
    { toFun a := hardySubmoduleᗮ.orthogonalProjectionOnto ∘L Lp.multiplicationOperator a ∘L
        hardySubmoduleᗮ.subtypeL
      map_add' a b := by
        simp only [Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      map_smul' c a := by
        simp only [Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 fun a ↦ (one_mul ‖a‖).symm ▸ norm_compress_dualToeplitz_le a

/-- Definitional formula for `CircleHardy.dualToeplitz`. -/
theorem dualToeplitz_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualToeplitz a = hardySubmoduleᗮ.orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator a ∘L hardySubmoduleᗮ.subtypeL :=
  (rfl)

/-- The ambient `L²` value of `CircleHardy.dualToeplitz a f` is the orthogonal-complement projection
of `a • f`. -/
theorem coe_dualToeplitz_apply (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : ↥hardySubmoduleᗮ) :
    (dualToeplitz a f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      hardySubmoduleᗮ.starProjection
        (a • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  rw [dualToeplitz_def, Submodule.starProjection_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]

/-- The operator norm of `CircleHardy.dualToeplitz a` is bounded above by `‖a‖`. -/
theorem norm_dualToeplitz_le (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖dualToeplitz a‖ ≤ ‖a‖ :=
  norm_compress_dualToeplitz_le a

/-- The Hilbert-space adjoint of `CircleHardy.dualToeplitz a` is
`CircleHardy.dualToeplitz (star a)`. -/
@[simp]
theorem adjoint_dualToeplitz (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (dualToeplitz a) = dualToeplitz (star a) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [dualToeplitz_def, dualToeplitz_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.subtypeL_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right g,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left f,
    ← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_left]

/-- A constant symbol acts on `↥hardySubmoduleᗮ` under `CircleHardy.dualToeplitz` by scalar
multiplication. -/
@[simp]
theorem dualToeplitz_const (c : ℂ) :
    dualToeplitz (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) =
      c • ContinuousLinearMap.id ℂ ↥hardySubmoduleᗮ := by
  ext f : 2
  rw [coe_dualToeplitz_apply, ← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_const]
  simp [Submodule.starProjection_eq_self_iff.mpr (hardySubmoduleᗮ.smul_mem c f.property)]

/-- The **dual Hankel operator** $\widetilde{H}_a = P_{H^2} M_a |_{(H^2)^\perp}$ compressing
multiplication by $a \in L^\infty(\mathbb{T})$ from $H^2(\mathbb{T})^\perp$ into
$H^2(\mathbb{T})$. -/
def dualHankel : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
    (↥hardySubmoduleᗮ →L[ℂ] HardySpace) :=
  LinearMap.mkContinuous
    { toFun a := hardySubmodule.orthogonalProjectionOnto ∘L Lp.multiplicationOperator a ∘L
        hardySubmoduleᗮ.subtypeL
      map_add' a b := by
        simp only [Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      map_smul' c a := by
        simp only [Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 fun a ↦ (one_mul ‖a‖).symm ▸ norm_compress_dualHankel_le a

/-- Definitional formula for `CircleHardy.dualHankel`. -/
theorem dualHankel_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualHankel a = hardySubmodule.orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator a ∘L hardySubmoduleᗮ.subtypeL :=
  (rfl)

/-- The ambient `L²` value of `CircleHardy.dualHankel a f` is the Hardy projection of `a • f`. -/
theorem coe_dualHankel_apply (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : ↥hardySubmoduleᗮ) :
    (dualHankel a f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      hardySubmodule.starProjection
        (a • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  rw [dualHankel_def, Submodule.starProjection_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]

/-- Multiplication on $H^2(\mathbb{T})^\perp$ splits into its dual Toeplitz and dual Hankel
parts. -/
theorem coe_dualToeplitz_add_coe_dualHankel
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : ↥hardySubmoduleᗮ) :
    (dualToeplitz a f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) +
      (dualHankel a f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
        a • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  rw [coe_dualToeplitz_apply, coe_dualHankel_apply, add_comm]
  exact hardySubmodule.starProjection_add_starProjection_orthogonal _

/-- The operator norm of `CircleHardy.dualHankel a` is bounded above by `‖a‖`. -/
theorem norm_dualHankel_le (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖dualHankel a‖ ≤ ‖a‖ :=
  norm_compress_dualHankel_le a

/-- A constant symbol has zero dual Hankel operator. -/
@[simp]
theorem dualHankel_const (c : ℂ) :
    dualHankel (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) = 0 := by
  ext f : 1
  rw [dualHankel_def]
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Lp.multiplicationOperator_const, smul_apply, ContinuousLinearMap.id_apply, zero_apply]
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hardySubmoduleᗮ.smul_mem c f.property)

/-- The Hilbert-space adjoint of the Hankel operator `TauCeti.hankel a` is the dual Hankel
operator `CircleHardy.dualHankel (star a)`. -/
theorem adjoint_hankel_eq_dualHankel (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (hankel a) = dualHankel (star a) :=
  adjoint_hankel a

/-- The Hilbert-space adjoint of `CircleHardy.dualHankel a` is `TauCeti.hankel (star a)`. -/
theorem adjoint_dualHankel_eq_hankel (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (dualHankel a) = hankel (star a) := by
  have h := congrArg ContinuousLinearMap.adjoint (adjoint_hankel_eq_dualHankel (star a))
  rw [ContinuousLinearMap.adjoint_adjoint, star_star] at h
  exact h.symm

/-- A dual Hankel operator vanishes if and only if its symbol has no strictly positive Fourier
coefficients. -/
theorem dualHankel_eq_zero_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualHankel a = 0 ↔ ∀ n : ℤ, 0 < n → AddCircle.fourierCoeff a n = 0 := by
  constructor
  · intro h n hn
    have h1 : hankel (star a) = 0 := by
      rw [← adjoint_dualHankel_eq_hankel, h, map_zero]
    have h2 := (hankel_eq_zero_iff (star a)).mp h1 (-n) (by omega)
    rwa [Lp.fourierCoeff_star, neg_neg, star_eq_zero] at h2
  · intro ha
    have h1 : hankel (star a) = 0 := (hankel_eq_zero_iff (star a)).mpr fun m hm ↦ by
      rw [Lp.fourierCoeff_star, ha (-m) (by omega), star_zero]
    rw [← star_star a, ← adjoint_hankel_eq_dualHankel, h1, map_zero]

/-- A dual Hankel operator vanishes if and only if the conjugate symbol belongs to
`TauCeti.hardyMultiplierAlgebra`. -/
theorem dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualHankel a = 0 ↔ star a ∈ hardyMultiplierAlgebra := by
  rw [dualHankel_eq_zero_iff, mem_hardyMultiplierAlgebra_iff]
  constructor
  · intro h n hn; rw [Lp.fourierCoeff_star, h (-n) (by omega), star_zero]
  · intro h n hn
    have := h (-n) (by omega)
    rwa [Lp.fourierCoeff_star, neg_neg, star_eq_zero] at this

/-- The Hilbert-space adjoint of any finite-rank continuous linear map between Hilbert spaces has
finite rank. -/
theorem hasFiniteRange_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hT : (T : E →ₗ[ℂ] F).HasFiniteRange) :
    (ContinuousLinearMap.adjoint T : F →ₗ[ℂ] E).HasFiniteRange := by
  have hfin : FiniteDimensional ℂ (LinearMap.range (T : E →ₗ[ℂ] F)) := .of_fg hT
  have hclosed : IsClosed (LinearMap.range (T : E →ₗ[ℂ] F) : Set F) :=
    Submodule.isClosed_of_finiteDimensional _
  have hrange : LinearMap.range (ContinuousLinearMap.adjoint T : F →ₗ[ℂ] E) =
      (LinearMap.ker (T : E →ₗ[ℂ] F))ᗮ :=
    ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range T hclosed
  have hfin_orth : FiniteDimensional ℂ ((LinearMap.ker (T : E →ₗ[ℂ] F))ᗮ) :=
    (ContinuousLinearMap.orthogonalKerEquivRange T hclosed).toLinearEquiv.symm.finiteDimensional
  rw [LinearMap.hasFiniteRange_iff_range, hrange]
  exact (Submodule.fg_iff_finiteDimensional _).mpr hfin_orth

/-- The dual Hankel operator of every Fourier monomial `fourierLp ∞ n` has finite rank. -/
theorem hasFiniteRange_dualHankel_fourierLp (n : ℤ) :
    (dualHankel (AddCircle.fourierLp (T :=
        1) ∞ n) : ↥hardySubmoduleᗮ →ₗ[ℂ] HardySpace).HasFiniteRange := by
  have h := hasFiniteRange_adjoint (hasFiniteRange_hankel_fourierLp (-n))
  rwa [adjoint_hankel_eq_dualHankel, star_fourierLp, neg_neg] at h

/-- **Compactness of continuous-symbol dual Hankel operators.** The dual Hankel operator of any
continuous circle symbol is compact. -/
theorem isCompactOperator_dualHankel_toLp (f : C(UnitAddCircle, ℂ)) :
    IsCompactOperator
      (dualHankel (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f)) := by
  have hc := (isCompactOperator_hankel_toLp (star f)).adjoint
  rwa [adjoint_hankel_eq_dualHankel, toLp_star, star_star] at hc

end DualOperators

/-! ### Section 2: Rational circle symbol `⋆`-subalgebra -/

section RationalSubalgebra

private lemma eval_reflect_conj_mul_pow (f : Polynomial ℂ) (N : ℕ) (hf : f.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) :
    ((f.map (starRingEnd ℂ)).reflect N).eval z =
      (f.map (starRingEnd ℂ)).eval z⁻¹ * z ^ N := by
  let : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz)
  have hdeg : (f.map (starRingEnd ℂ)).natDegree ≤ N := f.natDegree_map_le.trans hf
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) (z⁻¹) N (f.map (starRingEnd ℂ)) hdeg
  have hinv : ⅟(z⁻¹) = z := by rw [invOf_eq_inv, inv_inv]
  rw [hinv] at h
  change ((f.map (starRingEnd ℂ)).reflect N).eval z * (z⁻¹) ^ N =
    (f.map (starRingEnd ℂ)).eval (z⁻¹) at h
  calc ((f.map (starRingEnd ℂ)).reflect N).eval z
      = ((f.map (starRingEnd ℂ)).reflect N).eval z * ((z⁻¹) ^ N * z ^ N) := by
        rw [← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]
    _ = (((f.map (starRingEnd ℂ)).reflect N).eval z * (z⁻¹) ^ N) * z ^ N := by ring
    _ = (f.map (starRingEnd ℂ)).eval z⁻¹ * z ^ N := by rw [h]

private lemma eval_map_conj_eq_star_eval (f : Polynomial ℂ) (z : ℂ) :
    (f.map (starRingEnd ℂ)).eval (star z) = star (f.eval z) := by
  rw [Polynomial.eval_map, RCLike.star_def]
  exact (Polynomial.hom_eval₂ f (RingHom.id ℂ) (starRingEnd ℂ) z).symm

/-- The `⋆`-subalgebra of essentially bounded circle symbols represented almost everywhere by a
quotient `p / q` of complex polynomials with `q` nonvanishing on the unit circle. -/
def circleRationalSubalgebra :
    StarSubalgebra ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) where
  carrier := {r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) |
    ∃ p q : Polynomial ℂ, (∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0) ∧
      ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
        r t = p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ)}
  mul_mem' {r₁ r₂} hr₁ hr₂ := by
    obtain ⟨p₁, q₁, hq₁, hae₁⟩ := hr₁
    obtain ⟨p₂, q₂, hq₂, hae₂⟩ := hr₂
    refine ⟨p₁ * p₂, q₁ * q₂, fun z hz ↦ ?_, ?_⟩
    · rw [Polynomial.eval_mul]
      exact mul_ne_zero (hq₁ z hz) (hq₂ z hz)
    · filter_upwards [Lp.coeFn_mul r₁ r₂, hae₁, hae₂] with t hmul ht₁ ht₂
      rw [hmul, Pi.mul_apply, ht₁, ht₂, Polynomial.eval_mul, Polynomial.eval_mul,
        div_mul_div_comm]
  add_mem' {r₁ r₂} hr₁ hr₂ := by
    obtain ⟨p₁, q₁, hq₁, hae₁⟩ := hr₁
    obtain ⟨p₂, q₂, hq₂, hae₂⟩ := hr₂
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, fun z hz ↦ ?_, ?_⟩
    · rw [Polynomial.eval_mul]
      exact mul_ne_zero (hq₁ z hz) (hq₂ z hz)
    · filter_upwards [Lp.coeFn_add r₁ r₂, hae₁, hae₂] with t hadd ht₁ ht₂
      have hq1 : q₁.eval (AddCircle.toCircle t : ℂ) ≠ 0 :=
        hq₁ (AddCircle.toCircle t : ℂ) (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
      have hq2 : q₂.eval (AddCircle.toCircle t : ℂ) ≠ 0 :=
        hq₂ (AddCircle.toCircle t : ℂ) (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
      set z : ℂ := (AddCircle.toCircle t : ℂ)
      rw [hadd, Pi.add_apply, ht₁, ht₂, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_mul, div_add_div _ _ hq1 hq2,
        mul_comm (q₁.eval z) (p₂.eval z)]
  algebraMap_mem' c := by
    refine ⟨Polynomial.C c, 1, fun _ _ ↦ by simp, ?_⟩
    filter_upwards [Lp.coeFn_algebraMap (R := ℂ) (μ := μT) c] with t ht
    rw [ht, Algebra.algebraMap_self_apply, Polynomial.eval_C, Polynomial.eval_one, div_one]
  star_mem' {r} hr := by
    obtain ⟨p, q, hq, hae⟩ := hr
    let N := max p.natDegree q.natDegree
    let pS := (p.map (starRingEnd ℂ)).reflect N
    let qS := (q.map (starRingEnd ℂ)).reflect N
    have hqS : ∀ z ∈ Metric.sphere (0 : ℂ) 1, qS.eval z ≠ 0 := fun z hz ↦ by
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)
      rw [show qS.eval z = star (q.eval z) * z ^ N by
        rw [eval_reflect_conj_mul_pow q N (le_max_right _ _) hz0,
          ← star_eq_inv_of_mem_sphere hz, eval_map_conj_eq_star_eval]]
      exact mul_ne_zero (star_ne_zero.mpr (hq z hz)) (pow_ne_zero N hz0)
    refine ⟨pS, qS, hqS, ?_⟩
    filter_upwards [Lp.coeFn_star r, hae] with t hstar ht
    have hz : (AddCircle.toCircle t : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
    have hz0 : (AddCircle.toCircle t : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hp_eval : pS.eval (AddCircle.toCircle t : ℂ) =
        star (p.eval (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ N := by
      rw [eval_reflect_conj_mul_pow p N (le_max_left _ _) hz0,
        ← star_eq_inv_of_mem_sphere hz, eval_map_conj_eq_star_eval]
    have hq_eval : qS.eval (AddCircle.toCircle t : ℂ) =
        star (q.eval (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ N := by
      rw [eval_reflect_conj_mul_pow q N (le_max_right _ _) hz0,
        ← star_eq_inv_of_mem_sphere hz, eval_map_conj_eq_star_eval]
    rw [hstar, Pi.star_apply, ht, hp_eval, hq_eval, show star (p.eval (AddCircle.toCircle t : ℂ) /
        q.eval (AddCircle.toCircle t : ℂ)) =
        star (p.eval (AddCircle.toCircle t : ℂ)) /
          star (q.eval (AddCircle.toCircle t : ℂ)) from
        map_div₀ (starRingEnd ℂ) _ _,
      mul_div_mul_right _ _ (pow_ne_zero N hz0)]

/-- Membership characterization for `CircleHardy.circleRationalSubalgebra`. -/
theorem mem_circleRationalSubalgebra_iff
    {r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    r ∈ circleRationalSubalgebra ↔
      ∃ p q : Polynomial ℂ, (∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0) ∧
        ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
          r t = p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ) :=
  Iff.rfl

/-- Construct the `L∞` rational circle symbol `p / q` from complex polynomials `p, q` where `q`
does not vanish on the unit circle. -/
def circleRationalSymbol (p q : Polynomial ℂ)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
    ⟨fun t ↦ p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ),
      (p.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).div
        (q.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
        fun _ ↦ hq _ (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))⟩

/-- Definitional formula for `CircleHardy.circleRationalSymbol`. -/
theorem circleRationalSymbol_def (p q : Polynomial ℂ)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0) :
    circleRationalSymbol p q hq =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        ⟨fun t ↦ p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ),
          (p.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).div
            (q.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
            fun _ ↦ hq _ (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))⟩ :=
  (rfl)

/-- Almost-everywhere evaluation formula for `CircleHardy.circleRationalSymbol`. -/
theorem ae_circleRationalSymbol (p q : Polynomial ℂ)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      circleRationalSymbol p q hq t =
        p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ) :=
  ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT _

/-- Every `CircleHardy.circleRationalSymbol` lies in `CircleHardy.circleRationalSubalgebra`. -/
theorem circleRationalSymbol_mem_circleRationalSubalgebra (p q : Polynomial ℂ)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0) :
    circleRationalSymbol p q hq ∈ circleRationalSubalgebra :=
  ⟨p, q, hq, ae_circleRationalSymbol p q hq⟩

/-- Every Fourier monomial `fourierLp ∞ n` belongs to `CircleHardy.circleRationalSubalgebra`. -/
theorem fourierLp_mem_circleRationalSubalgebra (n : ℤ) :
    AddCircle.fourierLp (T := 1) ∞ n ∈ circleRationalSubalgebra := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · refine ⟨Polynomial.X ^ k, 1, fun _ _ ↦ by simp, ?_⟩
    filter_upwards [AddCircle.coeFn_fourierLp (T := 1) ∞ (k : ℤ)] with t ht
    rw [ht, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, div_one,
      toC_pow_eq_fourier]
  · refine ⟨1, Polynomial.X ^ k, fun z hz ↦ ?_, ?_⟩
    · rw [Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_ne_zero k (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num))
    · filter_upwards [AddCircle.coeFn_fourierLp (T := 1) ∞ (-(k : ℤ))] with t ht
      have hmul : star ((AddCircle.toCircle t : ℂ) ^ k) * (AddCircle.toCircle t : ℂ) ^ k = 1 := by
        rw [Complex.star_def, map_pow, ← mul_pow,
          show (starRingEnd ℂ) (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ) = 1 by
            rw [Complex.conj_mul', Circle.norm_coe]; norm_num,
          one_pow]
      set z : ℂ := (AddCircle.toCircle t : ℂ)
      rw [ht, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, one_div,
          AddCircle.fourier_neg,
        ← toC_pow_eq_fourier]
      exact eq_inv_of_mul_eq_one_left hmul

/-- Every symbol in `CircleHardy.circleRationalSubalgebra` agrees in `L∞` with a continuous circle
function `C(UnitAddCircle, ℂ)`. -/
theorem exists_continuousMap_eq_of_mem_circleRationalSubalgebra
    {r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hr : r ∈ circleRationalSubalgebra) :
    ∃ f : C(UnitAddCircle, ℂ),
      r = ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f := by
  obtain ⟨p, q, hq, hae⟩ := hr
  let f : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ),
      (p.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).div
        (q.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
        fun _ ↦ hq _ (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))⟩
  refine ⟨f, Lp.ext ?_⟩
  filter_upwards [hae, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT f] with t ht hf
  exact ht.trans hf.symm

end RationalSubalgebra

/-! ### Section 3: Finite-rank Hankel and dual-Hankel theorems for rational symbols -/

section RationalFiniteRank

private lemma splits_inside_outside_unitSphere (q : Polynomial ℂ)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0) :
    ∃ qPlus qMinus : Polynomial ℂ,
      q = qPlus * qMinus ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, qPlus.eval z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, qMinus.eval z ≠ 0) := by
  classical
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hq 1 (by simp)
    simp [h0] at h1
  have hsplit : q = Polynomial.C q.leadingCoeff *
      (q.roots.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  let rootsIn := q.roots.filter (fun a : ℂ ↦ ‖a‖ < 1)
  let rootsOut := q.roots.filter (fun a : ℂ ↦ ¬ (‖a‖ < 1))
  have hroots : rootsIn + rootsOut = q.roots := Multiset.filter_add_not _ _
  let qPlus : Polynomial ℂ := (rootsIn.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod
  let qMinus : Polynomial ℂ :=
    Polynomial.C q.leadingCoeff * (rootsOut.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod
  refine ⟨qPlus, qMinus, ?_, fun z hz h0 ↦ ?_, fun z hz h0 ↦ ?_⟩
  · conv_lhs => rw [hsplit, ← hroots, Multiset.map_add, Multiset.prod_add]
    dsimp only [qPlus, qMinus]; ring
  · rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨p₀, hp₀, hp₀0⟩ := h0
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp₀
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp₀0
    have ha_lt : ‖a‖ < 1 := (Multiset.mem_filter.mp ha).2
    rw [← hp₀0, mem_sphere_zero_iff_norm.mp hz] at ha_lt
    exact lt_irrefl 1 ha_lt
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at h0
    rcases mul_eq_zero.mp h0 with hlead | hprod
    · exact (Polynomial.leadingCoeff_ne_zero.mpr hq0) hlead
    · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
      obtain ⟨p₀, hp₀, hp₀0⟩ := hprod
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp₀
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp₀0
      have ha_mem : a ∈ q.roots := (Multiset.mem_filter.mp ha).1
      have ha_nlt : ¬ (‖a‖ < 1) := (Multiset.mem_filter.mp ha).2
      have ha_ne1 : ‖a‖ ≠ 1 := fun h1 ↦
        hq a (mem_sphere_zero_iff_norm.mpr h1) (Polynomial.isRoot_of_mem_roots ha_mem)
      have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      rw [hp₀0] at hz_le
      exact ha_nlt (lt_of_le_of_ne hz_le ha_ne1)

private lemma polyLinf_inv_mem_hardyMultiplierAlgebra (qMinus : Polynomial ℂ)
    (hq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, qMinus.eval z ≠ 0) :
    ContinuousMap.toLp (E := ℂ) ∞ μT ℂ
      ⟨fun t ↦ (qMinus.eval (AddCircle.toCircle t : ℂ))⁻¹,
        (qMinus.continuous.comp
          (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).inv₀
          fun _ ↦ hq _ (sphere_subset_closedBall
            (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))⟩ ∈
      hardyMultiplierAlgebra := by
  let F : ℂ → ℂ := fun z ↦ (qMinus.eval z)⁻¹
  have hF_cont : ContinuousOn F (Metric.closedBall 0 1) :=
    qMinus.continuous.continuousOn.inv₀ hq
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF_cont
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    qMinus.differentiable.differentiableOn.inv fun z hz ↦ hq z (ball_subset_closedBall hz)
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 (n : ℕ) : 0 < rSeq n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rSeq]; linarith
  have hr1 (n : ℕ) : rSeq n < 1 := sub_lt_self 1 (by positivity)
  have hr_lim : Tendsto rSeq atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  let fInv : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ (qMinus.eval (AddCircle.toCircle t : ℂ))⁻¹,
      (qMinus.continuous.comp
        (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).inv₀
        fun _ ↦ hq _ (sphere_subset_closedBall
          (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))⟩
  refine (mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae (M := M) hF_diff
    (fun z hz ↦ hM z (ball_subset_closedBall hz)) hr0 hr1 hr_lim ?_).1
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT fInv] with t ht
  rw [ht]
  have hmem : (AddCircle.toCircle t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
  have hcontAt : ContinuousAt F (AddCircle.toCircle t : ℂ) :=
    qMinus.continuous.continuousAt.inv₀ (hq _ hmem)
  exact hcontAt.tendsto.comp (by
    simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const
      (AddCircle.toCircle t : ℂ))

private lemma fourierCoeff_polyLinf_smul (p : Polynomial ℂ) (v : L2T) (m : ℕ) :
    AddCircle.fourierCoeff (polyLinf p • v : L2T) (m : ℤ) =
      ∑ j ∈ Finset.range (p.natDegree +
          1), p.coeff j * AddCircle.fourierCoeff v ((m : ℤ) - (j : ℤ)) := by
  have hsum_op (s : Finset ℕ) :
      Lp.multiplicationOperator (E := ℂ) (p := 2) (∑ j ∈ s, p.coeff j • AddCircle.fourierLp (T :=
          1) ∞ (j : ℤ)) =
        ∑ j ∈ s,
          p.coeff j • Lp.multiplicationOperator (E := ℂ) (p := 2) (AddCircle.fourierLp (T :=
              1) ∞ (j : ℤ)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext1 w
      rw [zero_apply]
      apply Lp.ext
      filter_upwards [Lp.multiplicationOperator_ae (0 : LinfT) w, Lp.coeFn_zero ℂ ∞ μT,
        Lp.coeFn_zero ℂ 2 μT] with t hmul hz1 hz2
      rw [hmul, hz1, hz2]
      simp only [Pi.zero_apply, smul_eq_mul, zero_mul]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Lp.multiplicationOperator_add, Lp.multiplicationOperator_smul, ih,
        Finset.sum_insert ha]
  have hmul : (polyLinf p • v : L2T) = ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff j • (AddCircle.fourierLp (T := 1) ∞ (j : ℤ) • v) := by
    rw [← Lp.multiplicationOperator_apply, polyLinf_eq_sum, hsum_op, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, Lp.multiplicationOperator_apply]
  rw [hmul, ← AddCircle.fourierBasis_repr, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, AddCircle.fourierBasis_repr,
    fourierCoeff_fourierLp_smul]

/-- **Finite-rank rational Hankel theorem.** The Hankel operator `TauCeti.hankel r` of every
rational circle symbol `r ∈ CircleHardy.circleRationalSubalgebra` has finite rank. -/
theorem hasFiniteRange_hankel_of_mem_circleRationalSubalgebra
    {r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hr : r ∈ circleRationalSubalgebra) :
    (hankel r : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange := by
  obtain ⟨p, q, hq, hr_ae⟩ := hr
  obtain ⟨qPlus, qMinus, rfl, hqPlus, hqMinus⟩ := splits_inside_outside_unitSphere q hq
  let fInv : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ (qMinus.eval (AddCircle.toCircle t : ℂ))⁻¹,
      (qMinus.continuous.comp
        (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).inv₀
        fun _ ↦ hqMinus _ (sphere_subset_closedBall
          (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))⟩
  let qInv : LinfT := ContinuousMap.toLp (E := ℂ) ∞ μT ℂ fInv
  have hqInv_alg : qInv ∈ hardyMultiplierAlgebra :=
    polyLinf_inv_mem_hardyMultiplierAlgebra qMinus hqMinus
  have hprod_eq : polyLinf qPlus * r = polyLinf p * qInv := Lp.ext <| by
    filter_upwards [Lp.coeFn_mul (polyLinf qPlus) r, ae_polyLinf qPlus, hr_ae,
      Lp.coeFn_mul (polyLinf p) qInv, ae_polyLinf p,
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT fInv] with t h1 hqP hr_t h2 hp_t hqi
    rw [h1, Pi.mul_apply, hqP, hr_t, h2, Pi.mul_apply, hp_t, hqi]
    dsimp only [fInv, ContinuousMap.coe_mk]
    rw [Polynomial.eval_mul]
    set z : ℂ := (AddCircle.toCircle t : ℂ)
    have hqp : qPlus.eval z ≠ 0 :=
      hqPlus z (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (AddCircle.toCircle t)))
    rw [div_eq_mul_inv, mul_inv, mul_left_comm, mul_inv_cancel_left₀ hqp]
  have hprod_alg : polyLinf qPlus * r ∈ hardyMultiplierAlgebra := by
    rw [hprod_eq]; exact mul_mem (polyLinf_mem_hardyMultiplierAlgebra p) hqInv_alg
  have hqPlus_alg : polyLinf qPlus ∈ hardyMultiplierAlgebra :=
    polyLinf_mem_hardyMultiplierAlgebra qPlus
  let M : L2T →L[ℂ] L2T := Lp.multiplicationOperator (polyLinf qPlus)
  let L : ↥hardySubmoduleᗮ →ₗ[ℂ] L2T := (M ∘L hardySubmoduleᗮ.subtypeL).toLinearMap
  have hL_apply (x : ↥hardySubmoduleᗮ) : L x = polyLinf qPlus • (x : L2T) :=
    Lp.multiplicationOperator_apply _ _
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Lp.ext
    filter_upwards [Lp.multiplicationOperator_ae (polyLinf qPlus) v, ae_polyLinf qPlus,
      Lp.coeFn_zero ℂ 2 μT] with t hmv hqt hz0
    have h0 : (M v) t = 0 := by rw [hv, hz0, Pi.zero_apply]
    rw [hmv, hqt, smul_eq_mul] at h0
    rw [hz0, Pi.zero_apply]
    exact (mul_eq_zero.mp h0).resolve_left
      (hqPlus _ (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))
  have hL_inj : Function.Injective L := hM_inj.comp Subtype.val_injective
  let S : Submodule ℂ L2T := Submodule.span ℂ
    ((fun k : ℕ ↦ AddCircle.fourierBasis (T :=
        1) (k : ℤ)) '' (Finset.range qPlus.natDegree : Set ℕ))
  have hS_fin : FiniteDimensional ℂ S := by
    rw [← Submodule.fg_iff_finiteDimensional]
    exact Submodule.fg_span ((Finset.range qPlus.natDegree).finite_toSet.image _)
  have hmem_S : ∀ f : HardySpace, L (hankel r f) ∈ S := fun f ↦ by
    have hsplit := coe_toeplitz_add_coe_hankel r f
    have hL_eq : L (hankel r f) = (polyLinf qPlus * r) • (f : L2T) -
        polyLinf qPlus • (toeplitz r f : L2T) := by
      change M (hankel r f : L2T) = _
      rw [eq_sub_iff_add_eq, add_comm, ← Lp.multiplicationOperator_apply (polyLinf qPlus),
        ← map_add M, hsplit, ← Lp.multiplicationOperator_apply r,
        ← ContinuousLinearMap.comp_apply,
        Lp.multiplicationOperator_comp_multiplicationOperator, Lp.multiplicationOperator_apply]
    have hhardy : L (hankel r f) ∈ hardySubmodule := by
      rw [hL_eq]
      exact hardySubmodule.sub_mem
        (smul_mem_hardySubmodule_of_mem_hardyMultiplierAlgebra hprod_alg f.property)
        (smul_mem_hardySubmodule_of_mem_hardyMultiplierAlgebra hqPlus_alg (toeplitz r f).property)
    have hneg_zero : ∀ m : ℤ, m < 0 → AddCircle.fourierCoeff (L (hankel r f)) m = 0 :=
      (mem_hardySubmodule_iff _).mp hhardy
    have hhigh_zero : ∀ m : ℕ, qPlus.natDegree ≤ m →
        AddCircle.fourierCoeff (L (hankel r f)) (m : ℤ) = 0 := fun m hm ↦ by
      rw [hL_apply, fourierCoeff_polyLinf_smul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ qPlus.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdiff : (m : ℤ) - (j : ℤ) = ((m - j : ℕ) : ℤ) := by omega
      rw [hdiff, (mem_hardySubmodule_orthogonal_iff _).mp (hankel r f).property (m - j), mul_zero]
    have hsum_eq : (∑ k ∈ Finset.range qPlus.natDegree,
        AddCircle.fourierCoeff (L (hankel r f)) (k : ℤ) • AddCircle.fourierBasis (T := 1) (k : ℤ)) =
        ∑ n ∈ (Finset.range qPlus.natDegree).image Int.ofNat,
          (AddCircle.fourierBasis (T :=
              1)).repr (L (hankel r f)) n • AddCircle.fourierBasis (T := 1) n := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [AddCircle.fourierBasis_repr]; rfl
    have hsum : L (hankel r f) = ∑ k ∈ Finset.range qPlus.natDegree,
        AddCircle.fourierCoeff (L (hankel r f)) (k : ℤ) • AddCircle.fourierBasis (T :=
            1) (k : ℤ) := by
      rw [hsum_eq]
      refine ((AddCircle.fourierBasis (T := 1)).hasSum_repr (L (hankel r f))).unique ?_
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      rw [AddCircle.fourierBasis_repr]
      by_cases hn0 : n < 0
      · rw [hneg_zero n hn0, zero_smul]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn0)
        have hm : qPlus.natDegree ≤ m := by
          by_contra hlt
          exact hn (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩)
        rw [hhigh_zero m hm, zero_smul]
    rw [hsum]
    exact Submodule.sum_mem S fun k hk ↦ Submodule.smul_mem S _
      (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)
  have hmap_le : (S.comap L).map L ≤ S := Submodule.map_comap_le L S
  have : FiniteDimensional ℂ ((S.comap L).map L) := Submodule.finiteDimensional_of_le hmap_le
  have : FiniteDimensional ℂ (S.comap L) :=
    (Submodule.equivMapOfInjective L hL_inj (S.comap L)).symm.finiteDimensional
  have hrange_le : LinearMap.range (hankel r : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ) ≤ S.comap L := by
    rintro _ ⟨f, rfl⟩; exact hmem_S f
  have hfin_range :
      FiniteDimensional ℂ (LinearMap.range (hankel r : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ)) :=
    Submodule.finiteDimensional_of_le hrange_le
  rw [LinearMap.hasFiniteRange_iff_range]
  exact (Submodule.fg_iff_finiteDimensional _).mpr hfin_range

/-- **Finite-rank rational dual Hankel theorem.** The dual Hankel operator
`CircleHardy.dualHankel r` of every rational circle symbol
`r ∈ CircleHardy.circleRationalSubalgebra` has finite rank. -/
theorem hasFiniteRange_dualHankel_of_mem_circleRationalSubalgebra
    {r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hr : r ∈ circleRationalSubalgebra) :
    (dualHankel r : ↥hardySubmoduleᗮ →ₗ[ℂ] HardySpace).HasFiniteRange := by
  have h := hasFiniteRange_adjoint
    (hasFiniteRange_hankel_of_mem_circleRationalSubalgebra (star_mem hr))
  rwa [adjoint_hankel_eq_dualHankel, star_star] at h

end RationalFiniteRank

/-! ### Section 4: Compactness and finite rank on $H^\infty + C$, $H^\infty + \mathcal{R}$, and
conjugate counterparts -/

section SumCriteria

/-- Every rational-symbol Hankel operator is compact. -/
theorem isCompactOperator_hankel_of_mem_circleRationalSubalgebra
    {r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hr : r ∈ circleRationalSubalgebra) :
    IsCompactOperator (hankel r) :=
  (hasFiniteRange_hankel_of_mem_circleRationalSubalgebra hr).isCompactOperator

/-- Every rational-symbol dual Hankel operator is compact. -/
theorem isCompactOperator_dualHankel_of_mem_circleRationalSubalgebra
    {r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hr : r ∈ circleRationalSubalgebra) :
    IsCompactOperator (dualHankel r) :=
  (hasFiniteRange_dualHankel_of_mem_circleRationalSubalgebra hr).isCompactOperator

/-- For any symbol $a = h + c$ in $H^\infty(\mathbb{T}) + C(\mathbb{T})$, the Hankel operator
`TauCeti.hankel a` is compact. -/
theorem isCompactOperator_hankel_add_continuous
    {a h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    {c : C(UnitAddCircle, ℂ)}
    (ha : a = h + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) :
    IsCompactOperator (hankel a) := by
  have hh0 : hankel h = 0 := (hankel_eq_zero_iff h).mpr ((mem_hardyMultiplierAlgebra_iff h).mp hh)
  rw [ha, map_add, hh0, zero_add]
  exact isCompactOperator_hankel_toLp c

/-- For any symbol $a = h + r$ in $H^\infty(\mathbb{T}) + \mathcal{R}$, the Hankel operator
`TauCeti.hankel a` has finite rank. -/
theorem hasFiniteRange_hankel_add_rational
    {a h r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    (hr : r ∈ circleRationalSubalgebra) (ha : a = h + r) :
    (hankel a : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange := by
  have hh0 : hankel h = 0 := (hankel_eq_zero_iff h).mpr ((mem_hardyMultiplierAlgebra_iff h).mp hh)
  rw [ha, map_add, hh0, zero_add]
  exact hasFiniteRange_hankel_of_mem_circleRationalSubalgebra hr

/-- For any symbol $a$ with $\overline{a} \in H^\infty(\mathbb{T}) + C(\mathbb{T})$, the dual
Hankel operator `CircleHardy.dualHankel a` is compact. -/
theorem isCompactOperator_dualHankel_add_continuous
    {a h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    {c : C(UnitAddCircle, ℂ)}
    (ha : star a = h + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) :
    IsCompactOperator (dualHankel a) := by
  have hc := (isCompactOperator_hankel_add_continuous hh ha).adjoint
  rwa [adjoint_hankel_eq_dualHankel, star_star] at hc

/-- For any symbol $a$ with $\overline{a} \in H^\infty(\mathbb{T}) + \mathcal{R}$, the dual
Hankel operator `CircleHardy.dualHankel a` has finite rank. -/
theorem hasFiniteRange_dualHankel_add_rational
    {a h r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    (hr : r ∈ circleRationalSubalgebra) (ha : star a = h + r) :
    (dualHankel a : ↥hardySubmoduleᗮ →ₗ[ℂ] HardySpace).HasFiniteRange := by
  have hfin := hasFiniteRange_adjoint (hasFiniteRange_hankel_add_rational hh hr ha)
  rwa [adjoint_hankel_eq_dualHankel, star_star] at hfin

/-- The Toeplitz semicommutator $T_a T_b - T_{a b}$ is compact whenever
$b \in H^\infty(\mathbb{T}) + C(\mathbb{T})$. -/
theorem isCompactOperator_toeplitz_comp_sub_toeplitz_add_continuous
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    {c : C(UnitAddCircle, ℂ)}
    (hb : b = h + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) :
    IsCompactOperator (toeplitz a ∘L toeplitz b - toeplitz (a * b)) := by
  rw [toeplitz_comp_sub_toeplitz, FunLike.coe_neg, ContinuousLinearMap.coe_comp]
  exact ((isCompactOperator_hankel_add_continuous hh hb).clm_comp _).neg

/-- The Toeplitz semicommutator $T_a T_b - T_{a b}$ has finite rank whenever
$b \in H^\infty(\mathbb{T}) + \mathcal{R}$. -/
theorem hasFiniteRange_toeplitz_comp_sub_toeplitz_add_rational
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b h r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    (hr : r ∈ circleRationalSubalgebra) (hb : b = h + r) :
    ((toeplitz a ∘L toeplitz b - toeplitz (a * b) : HardySpace →L[ℂ] HardySpace) :
      HardySpace →ₗ[ℂ] HardySpace).HasFiniteRange := by
  rw [toeplitz_comp_sub_toeplitz, ContinuousLinearMap.toLinearMap_neg,
    ContinuousLinearMap.toLinearMap_comp]
  exact ((hasFiniteRange_hankel_add_rational hh hr hb).comp_left _).neg

/-- The Toeplitz semicommutator $T_a T_b - T_{a b}$ is compact whenever
$\overline{a} \in H^\infty(\mathbb{T}) + C(\mathbb{T})$. -/
theorem isCompactOperator_toeplitz_comp_sub_toeplitz_left_star_add_continuous
    {a h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    {c : C(UnitAddCircle, ℂ)}
    (ha : star a = h + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c)
    (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCompactOperator (toeplitz a ∘L toeplitz b - toeplitz (a * b)) := by
  rw [toeplitz_comp_sub_toeplitz, FunLike.coe_neg, ContinuousLinearMap.coe_comp]
  exact ((isCompactOperator_hankel_add_continuous hh ha).adjoint.comp_clm _).neg

/-- The Toeplitz semicommutator $T_a T_b - T_{a b}$ has finite rank whenever
$\overline{a} \in H^\infty(\mathbb{T}) + \mathcal{R}$. -/
theorem hasFiniteRange_toeplitz_comp_sub_toeplitz_left_star_add_rational
    {a h r : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    (hr : r ∈ circleRationalSubalgebra) (ha : star a = h + r)
    (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ((toeplitz a ∘L toeplitz b - toeplitz (a * b) : HardySpace →L[ℂ] HardySpace) :
      HardySpace →ₗ[ℂ] HardySpace).HasFiniteRange := by
  rw [toeplitz_comp_sub_toeplitz, ContinuousLinearMap.toLinearMap_neg,
    ContinuousLinearMap.toLinearMap_comp]
  exact ((hasFiniteRange_adjoint (hasFiniteRange_hankel_add_rational hh hr ha)).comp_right _).neg

end SumCriteria

/-! ### Section 5: Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: `fourierLp ∞ (-1)` lies in `CircleHardy.circleRationalSubalgebra`. -/
theorem fourierLp_neg_one_mem_circleRationalSubalgebra :
    AddCircle.fourierLp (T := 1) ∞ (-1) ∈ circleRationalSubalgebra :=
  fourierLp_mem_circleRationalSubalgebra (-1)

/-- Positive witness: `TauCeti.hankel (fourierLp ∞ (-1))` is nonzero and has finite rank. -/
theorem hankel_fourierLp_neg_one_ne_zero_and_hasFiniteRange :
    hankel (AddCircle.fourierLp (T := 1) ∞ (-1)) ≠ 0 ∧
      (hankel (AddCircle.fourierLp (T :=
          1) ∞ (-1)) : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange := by
  refine ⟨?_, hasFiniteRange_hankel_of_mem_circleRationalSubalgebra
    fourierLp_neg_one_mem_circleRationalSubalgebra⟩
  intro h0
  have h1 := (hankel_eq_zero_iff (AddCircle.fourierLp (T := 1) ∞ (-1))).mp h0 (-1) (by omega)
  rw [fourierCoeff_fourierLp, ite_eq_left rfl] at h1
  exact one_ne_zero h1

private lemma polyLinf_hardyBasis_zero_diskFunction (p : Polynomial ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    (toeplitz (polyLinf p) (hardyBasis 0)).diskFunction w = p.eval w := by
  have hsum_op : toeplitz (polyLinf p) (hardyBasis 0) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • hardyBasis k := by
    rw [polyLinf_eq_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_apply, toeplitz_fourierLp_natCast_hardyBasis, add_zero]
  have hsum_disk (s : Finset ℕ) (f : ℕ → HardySpace) :
      (∑ k ∈ s, f k).diskFunction w = ∑ k ∈ s, (f k).diskFunction w := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hw, ih, Finset.sum_insert ha]
  rw [hsum_op, hsum_disk]
  simp_rw [HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis]
  exact (p.eval_eq_sum_range w).symm

/-- Positive non-monomial witness: the rational symbol $r(t) = (e^{2\pi i t} - 1/2)^{-1}$ belongs
to `CircleHardy.circleRationalSubalgebra`, has a nonzero finite-rank Hankel operator, and its
conjugate `star r` has a nonzero finite-rank dual Hankel operator. -/
theorem rational_pole_inside_disk_witness :
    let q : Polynomial ℂ := Polynomial.X - Polynomial.C (2⁻¹ : ℂ)
    have hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0 := fun z hz h0 ↦ by
      simp only [q, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
      have hz1 := mem_sphere_zero_iff_norm.mp hz
      rw [h0, norm_inv] at hz1
      norm_num at hz1
    let r := circleRationalSymbol 1 q hq
    r ∈ circleRationalSubalgebra ∧
      hankel r ≠ 0 ∧
      (hankel r : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange ∧
      star r ∈ circleRationalSubalgebra ∧
      dualHankel (star r) ≠ 0 ∧
      (dualHankel (star r) : ↥hardySubmoduleᗮ →ₗ[ℂ] HardySpace).HasFiniteRange := by
  intro q hq r
  have hr_mem : r ∈ circleRationalSubalgebra :=
    circleRationalSymbol_mem_circleRationalSubalgebra 1 q hq
  have hr_ne : hankel r ≠ 0 := by
    intro h0
    have hr_alg : r ∈ hardyMultiplierAlgebra :=
      (mem_hardyMultiplierAlgebra_iff r).mpr ((hankel_eq_zero_iff r).mp h0)
    have hqr : polyLinf q * r = 1 := Lp.ext <| by
      filter_upwards [Lp.coeFn_mul (polyLinf q) r, ae_polyLinf q, ae_circleRationalSymbol 1 q hq,
        Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hqt hrt h1
      rw [hmul, Pi.mul_apply, hqt, hrt, Polynomial.eval_one, h1, Pi.one_apply,
        mul_one_div_cancel (hq _ (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))]
    have htp : toeplitz (polyLinf q) (toeplitz r (hardyBasis 0)) = hardyBasis 0 := by
      rw [← ContinuousLinearMap.comp_apply,
        toeplitz_comp_of_analytic (polyLinf q) r ((mem_hardyMultiplierAlgebra_iff r).mp hr_alg),
        hqr]
      have h1 : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
      rw [h1, toeplitz_algebraMap, one_smul]; rfl
    have hdisk := congrArg (fun f : HardySpace ↦ f.diskFunction (2⁻¹ : ℂ)) htp
    have hball : ‖(2⁻¹ : ℂ)‖ < 1 := by rw [norm_inv]; norm_num
    rw [diskFunction_toeplitz_apply (polyLinf_mem_hardyMultiplierAlgebra q) _ hball,
      HardySpace.diskFunction_hardyBasis, pow_zero, polyLinf_hardyBasis_zero_diskFunction q hball]
      at hdisk
    simp only [q, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_mul] at hdisk
    exact zero_ne_one hdisk
  refine ⟨hr_mem, hr_ne, hasFiniteRange_hankel_of_mem_circleRationalSubalgebra hr_mem,
    star_mem hr_mem, ?_,
    hasFiniteRange_dualHankel_of_mem_circleRationalSubalgebra (star_mem hr_mem)⟩
  intro h0
  apply hr_ne
  have hadj := congrArg ContinuousLinearMap.adjoint h0
  rw [adjoint_dualHankel_eq_hankel, star_star, map_zero] at hadj
  exact hadj

/-- Negative vanishing witness: `1` lies in both `TauCeti.hardyMultiplierAlgebra` and its
conjugate, so both `TauCeti.hankel 1` and `CircleHardy.dualHankel 1` vanish. -/
theorem hankel_one_eq_zero_and_dualHankel_one_eq_zero :
    hankel (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 0 ∧
      dualHankel (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 0 := by
  have h1 : (1 : LinfT) = Lp.const ∞ μT 1 := Lp.ext <| by
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT), Lp.coeFn_const ∞ μT (1 : ℂ)] with t h1 hc
    rw [h1, hc]; rfl
  rw [h1]
  exact ⟨hankel_const 1, dualHankel_const 1⟩

/-- Negative finite-rank sharpness witness: the continuous lacunary symbol
$\sum_{m \ge 0} 2^{-m} e_{-(m+1)^2}$ has a compact Hankel operator that does not have finite rank
(and consequently does not lie in `CircleHardy.circleRationalSubalgebra`). -/
theorem exists_continuous_isCompactOperator_hankel_not_hasFiniteRange :
    ∃ c : C(UnitAddCircle, ℂ),
      IsCompactOperator
          (hankel (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c)) ∧
        ¬ (hankel (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) :
            HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange ∧
        ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c ∉
          circleRationalSubalgebra := by
  let g : ℕ → C(UnitAddCircle, ℂ) :=
    fun m ↦ ((2 : ℂ)⁻¹ ^ m) • AddCircle.fourier (T := 1) (-(((m + 1 : ℕ) ^ 2 : ℕ) : ℤ))
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)) fun m ↦ ?_
    rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_pow, norm_inv, Complex.norm_ofNat]
  let c : C(UnitAddCircle, ℂ) := ∑' m : ℕ, g m
  have hfc (n : ℤ) : AddCircle.fourierCoeff (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) n =
      ∑' m : ℕ, if n = -(((m + 1 : ℕ) ^ 2 : ℕ) : ℤ) then (2 : ℂ)⁻¹ ^ m else 0 := by
    let L : C(UnitAddCircle, ℂ) →L[ℂ] ℂ :=
      (innerSL ℂ (AddCircle.fourierBasis (T := 1) n)) ∘L ContinuousMap.toLp (E := ℂ) 2 μT ℂ
    have hL (f : C(UnitAddCircle, ℂ)) :
        L f = AddCircle.fourierCoeff (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ f) n := by
      change ⟪AddCircle.fourierBasis (T := 1) n, ContinuousMap.toLp (E := ℂ) 2 μT ℂ f⟫_ℂ = _
      rw [← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr,
        AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT f),
        ← AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT f)]
    rw [← hL c, L.map_tsum hg_sum]
    refine tsum_congr fun m ↦ ?_
    dsimp only [g]
    rw [map_smul, hL, smul_eq_mul,
      AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT _),
      congrFun (AddCircle.fourierCoeff_fourier (T := 1) _) n, Pi.single_apply]
    split_ifs <;> simp
  have hfc_sq (m : ℕ) :
      AddCircle.fourierCoeff (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) (-(((m + 1 : ℕ) ^ 2 : ℕ) : ℤ)) =
        (2 : ℂ)⁻¹ ^ m := by
    rw [hfc, tsum_eq_single m]
    · simp
    · intro k hk
      rw [ite_eq_right]
      intro heq
      have hsq : (m + 1) ^ 2 = (k + 1) ^ 2 := by omega
      have hle : m + 1 = k + 1 := Nat.pow_left_injective (by norm_num) hsq
      exact hk (by omega)
  have hfc_zero {k : ℤ} (hk : ∀ m : ℕ, k ≠ -(((m + 1 : ℕ) ^ 2 : ℕ) : ℤ)) :
      AddCircle.fourierCoeff (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) k = 0 := by
    have h0 : (fun m : ℕ ↦ if k = -(((m + 1 : ℕ) ^ 2 : ℕ) : ℤ) then (2 : ℂ)⁻¹ ^ m else 0) =
        fun _ ↦ 0 := funext fun m ↦ ite_eq_right (hk m)
    rw [hfc, h0, tsum_zero]
  have hnot_fin : ¬ (hankel (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) :
      HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ).HasFiniteRange := by
    intro hfin
    let H := hankel (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c)
    have : FiniteDimensional ℂ (LinearMap.range (H : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ)) :=
      .of_fg hfin
    let d := Module.finrank ℂ (LinearMap.range (H : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ))
    let v : Fin (d + 1) → LinearMap.range (H : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ) :=
      fun j ↦ ⟨H (hardyBasis j.val), LinearMap.mem_range_self _ _⟩
    have hnot_indep : ¬ LinearIndependent ℂ v := fun hli ↦ by
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at hle
      omega
    obtain ⟨u, hu_sum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_indep
    have hH_sum : H (∑ j : Fin (d + 1), u j • hardyBasis j.val) = 0 := by
      rw [map_sum]
      simp_rw [map_smul]
      simpa [v] using congrArg Subtype.val hu_sum
    let m : ℕ := d + 1
    let k : ℕ := (m + 1) ^ 2 - j₀.val
    have hk_pos : 0 < k := by
      have hj_le : j₀.val ≤ d := Nat.lt_succ_iff.mp j₀.isLt
      have hsq : d + 1 ≤ (m + 1) ^ 2 := by dsimp only [m]; nlinarith
      dsimp only [k]; omega
    have hinner0 : ⟪negativeHardyBasis (k - 1),
        H (∑ j : Fin (d + 1), u j • hardyBasis j.val)⟫_ℂ = 0 := by
      rw [hH_sum, inner_zero_right]
    rw [map_sum, inner_sum] at hinner0
    have hterm (j : Fin (d + 1)) :
        ⟪negativeHardyBasis (k - 1), H (u j • hardyBasis j.val)⟫_ℂ =
          u j * AddCircle.fourierCoeff (ContinuousMap.toLp (E :=
              ℂ) ∞ μT ℂ c) (-(((k + j.val : ℕ) : ℤ))) := by
      dsimp only [H]
      rw [map_smul, inner_smul_right, inner_negativeHardyBasis_hankel_hardyBasis]
      congr 2
      omega
    simp_rw [hterm] at hinner0
    have hsum_single : (∑ j : Fin (d + 1), u j *
        AddCircle.fourierCoeff (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) (-(((k + j.val : ℕ) : ℤ)))) =
        u j₀ * (2 : ℂ)⁻¹ ^ m := by
      rw [Finset.sum_eq_single j₀]
      · have hkj : k + j₀.val = (m + 1) ^ 2 := by
          have hj_le : j₀.val ≤ d := Nat.lt_succ_iff.mp j₀.isLt
          have hsq : d ≤ (m + 1) ^ 2 := by dsimp only [m]; nlinarith
          dsimp only [k]; omega
        rw [hkj, hfc_sq m]
      · intro j _ hjne
        have hnot : ∀ m' : ℕ, -(((k + j.val : ℕ) : ℤ)) ≠ -(((m' + 1 : ℕ) : ℤ) ^ 2) := by
          intro m' heq
          have heq' : k + j.val = (m' + 1) ^ 2 := Int.ofNat.inj (neg_inj.mp heq)
          have hj_le : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
          have hj₀_le : j₀.val ≤ d := Nat.lt_succ_iff.mp j₀.isLt
          have hkj_ge : (m + 1) ^ 2 ≤ k + j₀.val := by
            have hsq : d ≤ (m + 1) ^ 2 := by dsimp only [m]; nlinarith
            dsimp only [k]; omega
          have h1 : (m + 1) ^ 2 ≤ k + j.val + d := by dsimp only [k]; omega
          have h2 : k + j.val ≤ (m + 1) ^ 2 + d := by dsimp only [k]; omega
          rcases lt_trichotomy m' m with hlt | rfl | hgt
          · have hm'_le : m' + 1 ≤ m := hlt
            have hsq_le : (m' + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm'_le 2
            dsimp only [m] at hsq_le h1 ⊢; nlinarith
          · have : j.val = j₀.val := by dsimp only [k] at heq'; omega
            exact hjne (Fin.ext this)
          · have hm'_ge : m + 2 ≤ m' + 1 := by omega
            have hsq_ge : (m + 2) ^ 2 ≤ (m' + 1) ^ 2 := Nat.pow_le_pow_left hm'_ge 2
            dsimp only [m] at hsq_ge h2 ⊢; nlinarith
        rw [hfc_zero hnot, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum_single] at hinner0
    exact (mul_ne_zero hj₀ (pow_ne_zero m (by norm_num))) hinner0
  exact ⟨c, isCompactOperator_hankel_toLp c, hnot_fin,
    fun hrat ↦ hnot_fin (hasFiniteRange_hankel_of_mem_circleRationalSubalgebra hrat)⟩

/-- Negative compactness sharpness witness: the conjugate of the atomic singular inner multiplier
$S_1$ has a non-compact Hankel operator `TauCeti.hankel (star (atomicSingularInner 1))`. -/
theorem not_isCompactOperator_hankel_star_atomicSingularInner :
    ¬ IsCompactOperator (hankel (star (atomicSingularInner 1))) := by
  intro hc
  let θ := atomicSingularInner 1
  have hθ : IsInnerMultiplier θ := isInnerMultiplier_atomicSingularInner 1 zero_le_one
  let R : Submodule ℂ HardySpace := LinearMap.range (toeplitz θ).toLinearMap
  let K : Submodule ℂ HardySpace := Rᗮ
  have : CompleteSpace K := R.isClosed_orthogonal.completeSpace_coe
  let T : K →L[ℂ] ↥hardySubmoduleᗮ := (hankel (star θ)).comp K.subtypeL
  have hT_comp : IsCompactOperator T := hc.comp_clm K.subtypeL
  have hT_norm (x : K) : ‖T x‖ = ‖x‖ := by
    have htoep : toeplitz (star θ) x.val = 0 := by
      apply ext_inner_left ℂ fun y ↦ ?_
      rw [← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).mp x.property _ ⟨y, rfl⟩
    have hcoe : (T x : L2T) = star θ • (x.val : L2T) := by
      change (hankel (star θ) x.val : L2T) = _
      have hsp := coe_toeplitz_add_coe_hankel (star θ) x.val
      rw [htoep, Submodule.coe_zero, zero_add] at hsp
      exact hsp
    have hnorm_ae : ∀ᵐ t ∂μT, ‖(star θ) t‖ = 1 := by
      filter_upwards [Lp.coeFn_star θ, hθ.ae_norm_eq_one] with t hst ht
      rw [hst, Pi.star_apply, norm_star, ht]
    rw [← Submodule.norm_coe (T x), hcoe, ← Lp.multiplicationOperator_apply,
      Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hnorm_ae, Submodule.norm_coe]
    rfl
  have hT_isom : Isometry T := AddMonoidHomClass.isometry_of_norm T hT_norm
  have hT_emb : IsClosedEmbedding T := hT_isom.isClosedEmbedding
  have hclosed_img : IsClosed (T '' Metric.closedBall (0 : K) 1) :=
    hT_emb.isClosed_iff_image_isClosed.mp Metric.isClosed_closedBall
  have hcomp_img : IsCompact (T '' Metric.closedBall (0 : K) 1) := by
    rw [← hclosed_img.closure_eq]
    exact hT_comp.isCompact_closure_image_closedBall 1
  have hcomp_ball : IsCompact (Metric.closedBall (0 : K) 1) := hT_emb.isCompact_iff.mpr hcomp_img
  have : FiniteDimensional ℂ K :=
    FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one hcomp_ball
  have : CompleteSpace R := (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
  have : FiniteDimensional ℂ (HardySpace ⧸ R) :=
    R.quotientEquivOrthogonal.toLinearEquiv.symm.finiteDimensional
  let d := Module.finrank ℂ (HardySpace ⧸ R)
  let v : Fin (d + 1) → HardySpace ⧸ R := fun j ↦ Submodule.Quotient.mk (hardyBasis j.val)
  have hnot_indep : ¬ LinearIndependent ℂ v := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨u, hu_sum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_indep
  let p₀ : HardySpace := ∑ j : Fin (d + 1), u j • hardyBasis j.val
  have hp₀_mem : p₀ ∈ R := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change R.mkQ p₀ = 0
    dsimp only [p₀]
    rw [map_sum]
    simp_rw [map_smul]
    exact hu_sum
  obtain ⟨g, hg⟩ := hp₀_mem
  change toeplitz θ g = p₀ at hg
  let P : Polynomial ℂ := ∑ j : Fin (d + 1), Polynomial.C (u j) * Polynomial.X ^ j.val
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (Polynomial.lcoeff ℂ j₀.val) h0
    rw [map_sum, map_zero] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · simp only [ite_true] at hcoeff; exact hj₀ hcoeff
    · intro j _ hjne
      rw [ite_eq_right (fun h ↦ absurd (Fin.ext h.symm) hjne)]
    · intro hm; exact absurd (Finset.mem_univ j₀) hm
  let m : ℕ := P.rootMultiplicity 1
  obtain ⟨Q, hPQ, hQ_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne 1
  have hQ1 : Q.eval 1 ≠ 0 := by
    intro h0
    exact hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 (n : ℕ) : 0 < rSeq n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rSeq]; linarith
  have hr1 (n : ℕ) : rSeq n < 1 := sub_lt_self 1 (by positivity)
  have hr_lim : Tendsto rSeq atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hp₀_disk {w : ℂ} (hw : ‖w‖ < 1) : p₀.diskFunction w = P.eval w := by
    have hsum_disk (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → HardySpace) :
        (∑ j ∈ s, f j).diskFunction w = ∑ j ∈ s, (f j).diskFunction w := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hw, ih, Finset.sum_insert ha]
    dsimp only [p₀, P]
    rw [hsum_disk, ← Polynomial.coe_evalRingHom w, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  have hQ_bound (n : ℕ) : ‖Q.eval (rSeq n : ℂ)‖ ≤
      ((m + 1).factorial : ℝ) * ‖g‖ * Real.sqrt (1 - rSeq n) := by
    have hr_norm : ‖(rSeq n : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hr0 n).le]; exact hr1 n
    have h1r : 0 < 1 - rSeq n := sub_pos.mpr (hr1 n)
    have hP_eval : P.eval (rSeq n : ℂ) =
        Complex.exp (-(1 : ℝ) * (1 + (rSeq n : ℂ)) / (1 - (rSeq n : ℂ))) *
          g.diskFunction (rSeq n : ℂ) := by
      rw [← hp₀_disk hr_norm, ← hg,
        diskFunction_toeplitz_atomicSingularInner 1 zero_le_one g hr_norm]
    have hP_norm : (1 - rSeq n) ^ m * ‖Q.eval (rSeq n : ℂ)‖ = ‖P.eval (rSeq n : ℂ)‖ := by
      rw [hPQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, norm_mul, norm_pow, show ((rSeq n : ℂ) - 1) = -((1 - rSeq n : ℝ) : ℂ) by
          push_cast; ring, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1r.le]
    have hexp : ‖Complex.exp (-(1 : ℝ) * (1 + (rSeq n : ℂ)) / (1 - (rSeq n : ℂ)))‖ ≤
        ((m + 1).factorial : ℝ) * (1 - rSeq n) ^ (m + 1) := by
      have hre : (-(1 : ℝ) * (1 + (rSeq n : ℂ)) / (1 - (rSeq n : ℂ))).re =
          -(1 + rSeq n) / (1 - rSeq n) := by
        rw [show -(1 : ℝ) * (1 + (rSeq n : ℂ)) / (1 - (rSeq n : ℂ)) =
            (((-(1 + rSeq n) / (1 - rSeq n)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      rw [Complex.norm_exp, hre, neg_div, Real.exp_neg]
      have harg_le : (1 - rSeq n)⁻¹ ≤ (1 + rSeq n) / (1 - rSeq n) := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (inv_nonneg.mpr h1r.le) (by linarith [hr0 n])
      have hpow_le : (1 - rSeq n)⁻¹ ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
          Real.exp ((1 + rSeq n) / (1 - rSeq n)) :=
        (Real.pow_div_factorial_le_exp _ (inv_nonneg.mpr h1r.le) (m + 1)).trans
          (Real.exp_le_exp.mpr harg_le)
      have hpos_lhs : 0 < (1 - rSeq n)⁻¹ ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
      calc (Real.exp ((1 + rSeq n) / (1 - rSeq n)))⁻¹
          ≤ ((1 - rSeq n)⁻¹ ^ (m + 1) / ((m + 1).factorial : ℝ))⁻¹ :=
            inv_anti₀ hpos_lhs hpow_le
        _ = ((m + 1).factorial : ℝ) * (1 - rSeq n) ^ (m + 1) := by
            rw [inv_div, inv_pow, div_inv_eq_mul]
    have hdisk_g : ‖g.diskFunction (rSeq n : ℂ)‖ ≤ ‖g‖ / Real.sqrt (1 - rSeq n) := by
      refine (g.norm_diskFunction_le hr_norm).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hr0 n).le]
      have hsq_ge : 1 - rSeq n ≤ 1 - rSeq n ^ 2 := by
        have h1 : 1 - rSeq n ^ 2 = (1 - rSeq n) * (1 + rSeq n) := by ring
        rw [h1]
        exact le_mul_of_one_le_right h1r.le (by linarith [hr0 n])
      exact div_le_div_of_nonneg_left (norm_nonneg g) (Real.sqrt_pos.mpr h1r)
        (Real.sqrt_le_sqrt hsq_ge)
    have hcomb : (1 - rSeq n) ^ m * ‖Q.eval (rSeq n : ℂ)‖ ≤
        (1 - rSeq n) ^ m * (((m + 1).factorial : ℝ) * ‖g‖ * Real.sqrt (1 - rSeq n)) := by
      calc (1 - rSeq n) ^ m * ‖Q.eval (rSeq n : ℂ)‖
          = ‖Complex.exp (-(1 : ℝ) * (1 + (rSeq n : ℂ)) / (1 - (rSeq n : ℂ)))‖ *
              ‖g.diskFunction (rSeq n : ℂ)‖ := by rw [hP_norm, hP_eval, norm_mul]
        _ ≤ (((m + 1).factorial : ℝ) * (1 - rSeq n) ^ (m + 1)) *
              (‖g‖ / Real.sqrt (1 - rSeq n)) :=
            mul_le_mul hexp hdisk_g (norm_nonneg _) (by positivity)
        _ = (1 - rSeq n) ^ m * (((m + 1).factorial : ℝ) * ‖g‖ * Real.sqrt (1 - rSeq n)) := by
            have hsqrt : (1 - rSeq n) / Real.sqrt (1 - rSeq n) = Real.sqrt (1 - rSeq n) := by
              rw [div_eq_iff (Real.sqrt_pos.mpr h1r).ne', Real.mul_self_sqrt h1r.le]
            rw [pow_succ, show ((m + 1).factorial : ℝ) * ((1 - rSeq n) ^ m * (1 - rSeq n)) *
                (‖g‖ / Real.sqrt (1 - rSeq n)) =
                (1 - rSeq n) ^ m * (((m + 1).factorial : ℝ) * ‖g‖ *
                  ((1 - rSeq n) / Real.sqrt (1 - rSeq n))) by ring, hsqrt]
    exact le_of_mul_le_mul_left hcomb (pow_pos h1r m)
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ‖Q.eval (rSeq n : ℂ)‖) atTop (𝓝 ‖Q.eval 1‖) :=
    ((Q.continuous.continuousAt.comp (Complex.continuous_ofReal.continuousAt)).norm.tendsto).comp
      hr_lim
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ((m + 1).factorial : ℝ) * ‖g‖ * Real.sqrt (1 - rSeq n)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - rSeq n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim
    have h0 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - rSeq n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsub
    simpa using tendsto_const_nhds.mul h0
  have hle0 : ‖Q.eval 1‖ ≤ 0 := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hQ_bound
  exact hQ1 (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

end Witnesses

end CircleHardy
