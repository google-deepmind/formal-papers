module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Jacobi and Gegenbauer `L²` Hilbert Bases and Reflected Hypergeometric Representation

Establishes the complete `L²` Hilbert basis of orthonormal Jacobi polynomials
`Polynomial.jacobiHilbertBasis` on `MeasureTheory.Lp 𝕜 2 (Polynomial.jacobiMeasure α β)` for
`-1 < α`, `-1 < β` over any `[RCLike 𝕜]`, derives the corresponding `L²` completeness criteria on
`jacobiMeasure α β` and on `(-1, 1)`, constructs the orthonormal Gegenbauer family
`Polynomial.orthonormalGegenbauerPoly` and its Hilbert basis `Polynomial.gegenbauerHilbertBasis`
for `0 < lam`, proves the reflected terminating Gauss hypergeometric representation
`Polynomial.ordinaryHypergeometric_neg_nat_eq_jacobiPoly`, and establishes the transformed
second-order differential equations for `P_m^{(a, b)}(2 X^2 - 1)` and
`X^ℓ P_m^{(a, b)}(2 X^2 - 1)`.

## Main declarations

* `Polynomial.degree_orthonormalJacobiPoly`,
  `Polynomial.integrable_exp_mul_abs_jacobiMeasure`,
  `Polynomial.ae_jacobiMeasure_iff_ae_Ioo`,
  `Polynomial.memLp_two_jacobiMeasure_iff`,
  `Polynomial.jacobiHilbertBasis`, `Polynomial.coeFn_jacobiHilbertBasis`,
  `Polynomial.ae_eq_zero_of_forall_integral_jacobiPoly_mul_eq_zero`,
  `Polynomial.ae_eq_zero_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero`,
  `Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero`.
* `Polynomial.gegenbauerNormSq`, `Polynomial.gegenbauerNormSq_def`,
  `Polynomial.gegenbauerNormSq_eq`, `Polynomial.gegenbauerNormSq_pos`,
  `Polynomial.orthonormalGegenbauerPoly`, `Polynomial.orthonormalGegenbauerPoly_def`,
  `Polynomial.orthonormalGegenbauerPoly_zero`,
  `Polynomial.orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly`,
  `Polynomial.degree_orthonormalGegenbauerPoly`,
  `Polynomial.natDegree_orthonormalGegenbauerPoly`,
  `Polynomial.integral_orthonormalGegenbauerPoly_mul_jacobiMeasure`,
  `Polynomial.gegenbauerHilbertBasis`, `Polynomial.coeFn_gegenbauerHilbertBasis`,
  `Polynomial.ae_eq_zero_of_forall_integral_gegenbauerPoly_mul_eq_zero`,
  `Polynomial.ae_eq_zero_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero`,
  `Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero`.
* `Polynomial.ordinaryHypergeometric_neg_nat_eq_jacobiPoly`,
  `Polynomial.jacobiPoly_comp_two_mul_sq_sub_one_ode`,
  `Polynomial.X_pow_mul_jacobiPoly_comp_two_mul_sq_sub_one_ode`,
  `Polynomial.deriv_X_pow_mul_jacobiPoly_comp_two_mul_sq_sub_one_ode`.
* `Polynomial.orthonormalJacobiPoly_legendre_zero`,
  `Polynomial.orthonormalGegenbauerPoly_half_zero`,
  `Polynomial.ordinaryHypergeometric_neg_one_witness`.

## References

* María Ángeles García-Ferrero, David Gómez-Ullate, Robert Milson, James Munday, *Exceptional
  Gegenbauer polynomials via isospectral deformation*, arXiv:2110.04059 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Nat

namespace Polynomial

section JacobiHilbertBasis

private lemma measurable_jacobiWeight (α β : ℝ) : Measurable (jacobiWeight α β) := by
  have hfun : jacobiWeight α β = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β := by
    ext x; exact jacobiWeight_def α β x
  rw [hfun]
  exact ((continuous_const.sub continuous_id).measurable.pow_const α).mul
    ((continuous_const.add continuous_id).measurable.pow_const β)

/-- Exact degree of `orthonormalJacobiPoly α β n` in `WithBot ℕ` for `-1 < α` and `-1 < β`. -/
theorem degree_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (orthonormalJacobiPoly α β n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (orthonormalJacobiPoly_ne_zero hα hβ n),
    natDegree_orthonormalJacobiPoly hα hβ n]

/-- Every exponential function `x ↦ Real.exp (a * |x|)` is integrable with respect to
`jacobiMeasure α β` for `-1 < α` and `-1 < β`. -/
theorem integrable_exp_mul_abs_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) (jacobiMeasure α β) :=
  integrable_of_continuousOn_jacobiMeasure hα hβ
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn

/-- Almost-everywhere equivalence between `jacobiMeasure α β` and Lebesgue measure restricted to
the open interval `(-1, 1)`. -/
theorem ae_jacobiMeasure_iff_ae_Ioo (α β : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂(jacobiMeasure α β), p x) ↔ ∀ᵐ x ∂(volume.restrict (Ioo (-1 : ℝ) 1)), p x := by
  rw [jacobiMeasure_def, ae_withDensity_iff (measurable_jacobiWeight α β).ennreal_ofReal,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    exact hx (ENNReal.ofReal_pos.mpr (jacobiWeight_pos α β hxIoo)).ne'
  · intro h
    filter_upwards [h] with x hx _
    exact hx

/-- Characterization of `MemLp f 2 (jacobiMeasure α β)` in terms of weighted square-integrability
on the open interval `(-1, 1)`. -/
theorem memLp_two_jacobiMeasure_iff (α β : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1 : ℝ) 1))) :
    MemLp f 2 (jacobiMeasure α β) ↔
      IntegrableOn (fun x : ℝ ↦ jacobiWeight α β x * f x ^ 2) (Ioo (-1 : ℝ) 1) volume := by
  have hmeas : AEStronglyMeasurable f (jacobiMeasure α β) := by
    rw [jacobiMeasure_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq hmeas, jacobiMeasure_def,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hcoe : (fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight α β x)) =
      fun x : ℝ ↦ ((Real.toNNReal (jacobiWeight α β x) : NNReal) : ENNReal) := rfl
  rw [hcoe,
    integrable_withDensity_iff_integrable_smul₀
      (measurable_jacobiWeight α β).real_toNNReal.aemeasurable]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (jacobiWeight_pos α β hx).le, smul_eq_mul]

private theorem exp_moment_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      ((volume.restrict (Ioc (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (jacobiWeight α β x)) :=
  ⟨1, one_pos, (jacobiMeasure_def α β) ▸ integrable_exp_mul_abs_jacobiMeasure hα hβ 1⟩

private theorem memLp_orthonormalJacobiPoly (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (algebraMap ℝ 𝕜)
        ((orthonormalJacobiPoly α β n).eval x / Real.sqrt (1 : ℝ))) 2
      ((volume.restrict (Ioc (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (jacobiWeight α β x)) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜) (exp_moment_jacobiMeasure hα hβ)
    (orthonormalJacobiPoly α β) (fun _ ↦ (1 : ℝ)) n

private theorem integral_orthonormalJacobiPoly_mul_jacobiWeight_Ioc {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (m n : ℕ) :
    (∫ x in Ioc (-1 : ℝ) 1,
        (orthonormalJacobiPoly α β m).eval x * (orthonormalJacobiPoly α β n).eval x *
          jacobiWeight α β x) =
      if m = n then 1 else 0 := by
  rw [← integral_orthonormalJacobiPoly_mul_intervalIntegral hα hβ m n,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring

private noncomputable def jacobiHilbertBasisAux (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    HilbertBasis ℕ 𝕜
      (Lp 𝕜 2 ((volume.restrict (Ioc (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (jacobiWeight α β x))) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := 𝕜)
    (fun n x ↦ (orthonormalJacobiPoly α β n).eval x)
    (jacobiWeight α β) (fun _ ↦ (1 : ℝ))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact jacobiWeight_nonneg α β (Ioc_subset_Icc_self hx))
    (measurable_jacobiWeight α β).aemeasurable
    (fun _ ↦ one_pos)
    (integral_orthonormalJacobiPoly_mul_jacobiWeight_Ioc hα hβ)
    (memLp_orthonormalJacobiPoly 𝕜 hα hβ)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜)
      (orthonormalJacobiPoly α β) (jacobiWeight α β) (fun _ ↦ (1 : ℝ))
      (degree_orthonormalJacobiPoly hα hβ) (fun _ ↦ one_pos)
      (exp_moment_jacobiMeasure hα hβ) (memLp_orthonormalJacobiPoly 𝕜 hα hβ))

/-- **The orthonormal Jacobi polynomials form a Hilbert basis of `L²(jacobiMeasure α β)`** for
`-1 < α`, `-1 < β`, and any scalar field `[RCLike 𝕜]`. Orthonormality follows from
`Polynomial.integral_orthonormalJacobiPoly_mul_jacobiMeasure` and completeness from moment
determinacy on the compactly supported Jacobi measure. -/
noncomputable def jacobiHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (jacobiMeasure α β)) :=
  (jacobiMeasure_def α β).symm ▸ jacobiHilbertBasisAux 𝕜 hα hβ

private theorem coeFn_jacobiHilbertBasisAux (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {μ : Measure ℝ}
    (hμ : μ = (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (jacobiWeight α β x)) (n : ℕ) :
    ⇑((hμ.symm ▸ jacobiHilbertBasisAux 𝕜 hα hβ : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 μ)) n) =ᵐ[μ]
      fun x ↦ (algebraMap ℝ 𝕜) ((orthonormalJacobiPoly α β n).eval x) := by
  subst hμ
  have hcoe : ⇑(jacobiHilbertBasisAux 𝕜 hα hβ) =
      TauCeti.bareNormalizedLp (𝕜 := 𝕜)
        (fun n x ↦ (orthonormalJacobiPoly α β n).eval x)
        (jacobiWeight α β) (fun _ ↦ (1 : ℝ))
        (memLp_orthonormalJacobiPoly 𝕜 hα hβ) :=
    TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
  rw [hcoe]
  filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := 𝕜)
    (fun n x ↦ (orthonormalJacobiPoly α β n).eval x)
    (jacobiWeight α β) (fun _ ↦ (1 : ℝ))
    (memLp_orthonormalJacobiPoly 𝕜 hα hβ) n] with x hx
  rw [Real.sqrt_one, div_one] at hx
  exact hx

/-- **Element-level characterization of `jacobiHilbertBasis`**: the `n`-th basis vector is
represented almost everywhere under `jacobiMeasure α β` by
`x ↦ algebraMap ℝ 𝕜 ((orthonormalJacobiPoly α β n).eval x)`. -/
theorem coeFn_jacobiHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ⇑(jacobiHilbertBasis 𝕜 hα hβ n) =ᵐ[jacobiMeasure α β]
      fun x ↦ (algebraMap ℝ 𝕜) ((orthonormalJacobiPoly α β n).eval x) :=
  coeFn_jacobiHilbertBasisAux 𝕜 hα hβ (jacobiMeasure_def α β) n

/-- **Jacobi `L²` completeness (`jacobiMeasure` form)**: if `f ∈ L²(jacobiMeasure α β)` is
orthogonal to every Jacobi polynomial `P_n^{(α, β)}`, then `f = 0` almost everywhere with respect
to `jacobiMeasure α β`. -/
theorem ae_eq_zero_of_forall_integral_jacobiPoly_mul_eq_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {f : ℝ → ℝ} (hf : MemLp f 2 (jacobiMeasure α β))
    (hzero : ∀ n : ℕ, ∫ x, f x * (jacobiPoly ℝ α β n).eval x ∂(jacobiMeasure α β) = 0) :
    f =ᵐ[jacobiMeasure α β] 0 := by
  let b := jacobiHilbertBasis ℝ hα hβ
  let F : Lp ℝ 2 (jacobiMeasure α β) := hf.toLp f
  have hrepr : b.repr F = 0 := by
    ext n
    rw [b.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply, MeasureTheory.L2.inner_def]
    have hcongr : ∫ x, inner ℝ (b n x) (F x) ∂(jacobiMeasure α β) =
        (Real.sqrt (jacobiNormSq α β n))⁻¹ *
          ∫ x, f x * (jacobiPoly ℝ α β n).eval x ∂(jacobiMeasure α β) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_jacobiHilbertBasis ℝ hα hβ n, hf.coeFn_toLp] with x hbn hF
      rw [hbn, hF, RCLike.inner_apply, RCLike.conj_to_real, Algebra.algebraMap_self,
        RingHom.id_apply, orthonormalJacobiPoly_def, eval_mul, eval_C]
      ring
    rw [hcongr, hzero n, mul_zero]
  have hF0 : F = 0 := b.repr.injective (hrepr.trans (map_zero b.repr).symm)
  have hFae : (⇑F : ℝ → ℝ) =ᵐ[jacobiMeasure α β] 0 := Lp.eq_zero_iff_ae_eq_zero.mp hF0
  exact hf.coeFn_toLp.symm.trans hFae

/-- **Jacobi `L²` completeness (interval-integral form)**: if `f ∈ L²(jacobiMeasure α β)` satisfies
`∫ x in -1..1, f x * P_n^{(α, β)}(x) * w_{α, β}(x) = 0` for all `n : ℕ`, then `f = 0` almost
everywhere with respect to `jacobiMeasure α β`. -/
theorem ae_eq_zero_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {f : ℝ → ℝ} (hf : MemLp f 2 (jacobiMeasure α β))
    (hzero : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1, f x * (jacobiPoly ℝ α β n).eval x * jacobiWeight α β x = 0) :
    f =ᵐ[jacobiMeasure α β] 0 := by
  refine ae_eq_zero_of_forall_integral_jacobiPoly_mul_eq_zero hα hβ hf fun n ↦ ?_
  rw [integral_jacobiMeasure_eq_intervalIntegral]
  have hfun : (fun x : ℝ ↦ jacobiWeight α β x * (f x * (jacobiPoly ℝ α β n).eval x)) =
      fun x : ℝ ↦ f x * (jacobiPoly ℝ α β n).eval x * jacobiWeight α β x := by
    ext x; ring
  rw [hfun, hzero n]

/-- **Jacobi `L²` completeness on `(-1, 1)`**: if `f ∈ L²(jacobiMeasure α β)` has vanishing
weighted Jacobi inner products on `[-1, 1]` for all `n : ℕ`, then `f = 0` Lebesgue-almost
everywhere on `(-1, 1)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {f : ℝ → ℝ} (hf : MemLp f 2 (jacobiMeasure α β))
    (hzero : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1, f x * (jacobiPoly ℝ α β n).eval x * jacobiWeight α β x = 0) :
    f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 :=
  (ae_jacobiMeasure_iff_ae_Ioo α β).mp
    (ae_eq_zero_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero hα hβ hf hzero)

end JacobiHilbertBasis

section GegenbauerHilbertBasis

private lemma choose_add_sub_one_pos_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 < Ring.choose ((n : ℝ) + s - 1) n := by
  have hpoch : 0 < (ascPochhammer ℝ n).eval s := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h1 : (n ! : ℝ) * Ring.choose ((n : ℝ) + s - 1) n = (ascPochhammer ℝ n).eval s := by
    have h : (n ! : ℝ) * Ring.multichoose s n = (ascPochhammer ℕ n).smeval s := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  exact pos_of_mul_pos_right (h1.symm ▸ hpoch) (Nat.cast_pos.mpr n.factorial_pos).le

private lemma one_sub_sq_rpow_eq_jacobiWeight (lam : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ (lam - 1 / 2) = jacobiWeight (lam - 1 / 2) (lam - 1 / 2) x := by
  rw [jacobiWeight_def, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
    Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1])]

/-- Squared `L²([-1, 1], (1 - t^2) ^ (lam - 1/2))` norm of the `n`-th classical Gegenbauer
polynomial `gegenbauerPoly ℝ lam n`. -/
def gegenbauerNormSq (lam : ℝ) (n : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam n).eval t ^ 2

/-- Definitional expansion of `gegenbauerNormSq`. -/
theorem gegenbauerNormSq_def (lam : ℝ) (n : ℕ) :
    gegenbauerNormSq lam n =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam n).eval t ^ 2 :=
  (rfl)

/-- Closed-form Gamma expression for `gegenbauerNormSq lam n` when `0 < lam`. -/
theorem gegenbauerNormSq_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    gegenbauerNormSq lam n =
      Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
        ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2) :=
  integral_gegenbauerPoly_sq hlam n

/-- Strict positivity of `gegenbauerNormSq lam n` for `0 < lam`. -/
theorem gegenbauerNormSq_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < gegenbauerNormSq lam n := by
  rw [gegenbauerNormSq_eq hlam n]
  exact div_pos
    (mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    (mul_pos (mul_pos (Nat.cast_pos.mpr n.factorial_pos)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (pow_pos (Real.Gamma_pos_of_pos hlam) 2))

/-- The `n`-th orthonormal classical Gegenbauer polynomial
`C (√(gegenbauerNormSq lam n))⁻¹ * C_n^λ(X)` for the ultraspherical weight
`(1 - x^2) ^ (lam - 1/2)` on `[-1, 1]`. -/
def orthonormalGegenbauerPoly (lam : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (gegenbauerNormSq lam n))⁻¹ * gegenbauerPoly ℝ lam n

/-- Definitional expansion of `orthonormalGegenbauerPoly`. -/
theorem orthonormalGegenbauerPoly_def (lam : ℝ) (n : ℕ) :
    orthonormalGegenbauerPoly lam n =
      C (Real.sqrt (gegenbauerNormSq lam n))⁻¹ * gegenbauerPoly ℝ lam n :=
  (rfl)

/-- Degree-zero orthonormal Gegenbauer polynomial is constant `(√(gegenbauerNormSq lam 0))⁻¹`. -/
@[simp]
theorem orthonormalGegenbauerPoly_zero (lam : ℝ) :
    orthonormalGegenbauerPoly lam 0 = C (Real.sqrt (gegenbauerNormSq lam 0))⁻¹ := by
  rw [orthonormalGegenbauerPoly_def, gegenbauerPoly_zero, mul_one]

/-- Identification of orthonormal Gegenbauer polynomials with symmetric orthonormal Jacobi
polynomials for `0 < lam`. -/
theorem orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    orthonormalGegenbauerPoly lam n =
      orthonormalJacobiPoly (lam - 1 / 2) (lam - 1 / 2) n := by
  set c : ℝ := Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n
  have hc_pos : 0 < c := by
    refine div_pos (choose_add_sub_one_pos_of_pos (by linarith) n) ?_
    rw [show (n : ℝ) + lam - 1 / 2 = (n : ℝ) + (lam + 1 / 2) - 1 by ring]
    exact choose_add_sub_one_pos_of_pos (by linarith) n
  have hnorm : gegenbauerNormSq lam n = c ^ 2 * jacobiNormSq (lam - 1 / 2) (lam - 1 / 2) n := by
    rw [gegenbauerNormSq_def, jacobiNormSq_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [one_sub_sq_rpow_eq_jacobiWeight lam hx, gegenbauerPoly_eq_C_mul_jacobiPoly hlam n]
    simp only [eval_mul, eval_C]
    ring
  have hsqrt : Real.sqrt (gegenbauerNormSq lam n) =
      c * Real.sqrt (jacobiNormSq (lam - 1 / 2) (lam - 1 / 2) n) := by
    rw [hnorm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  rw [orthonormalGegenbauerPoly_def, orthonormalJacobiPoly_def,
    gegenbauerPoly_eq_C_mul_jacobiPoly hlam n, hsqrt, ← mul_assoc, ← map_mul]
  congr 2
  change (c * Real.sqrt (jacobiNormSq (lam - 1 / 2) (lam - 1 / 2) n))⁻¹ * c = _
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc_pos.ne', one_mul]

/-- Exact degree of `orthonormalGegenbauerPoly lam n` in `WithBot ℕ` for `0 < lam`. -/
theorem degree_orthonormalGegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (orthonormalGegenbauerPoly lam n).degree = (n : WithBot ℕ) := by
  rw [orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly hlam n]
  exact degree_orthonormalJacobiPoly (by linarith) (by linarith) n

/-- Exact natural degree of `orthonormalGegenbauerPoly lam n` for `0 < lam`. -/
theorem natDegree_orthonormalGegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (orthonormalGegenbauerPoly lam n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_orthonormalGegenbauerPoly hlam n)

/-- Orthonormality of `orthonormalGegenbauerPoly lam` with respect to
`jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)` for `0 < lam`. -/
theorem integral_orthonormalGegenbauerPoly_mul_jacobiMeasure {lam : ℝ} (hlam : 0 < lam)
    (m n : ℕ) :
    ∫ x, (orthonormalGegenbauerPoly lam m).eval x * (orthonormalGegenbauerPoly lam n).eval x
        ∂(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)) =
      if m = n then 1 else 0 := by
  simp_rw [orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly hlam]
  exact integral_orthonormalJacobiPoly_mul_jacobiMeasure (by linarith) (by linarith) m n

/-- **The orthonormal Gegenbauer polynomials form a Hilbert basis of
`L²(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))`** for `0 < lam` and any `[RCLike 𝕜]`. -/
noncomputable def gegenbauerHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ} (hlam : 0 < lam) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))) :=
  jacobiHilbertBasis 𝕜 (by linarith : -1 < lam - 1 / 2) (by linarith : -1 < lam - 1 / 2)

/-- **Element-level characterization of `gegenbauerHilbertBasis`**: the `n`-th basis vector is
represented almost everywhere by
`x ↦ algebraMap ℝ 𝕜 ((orthonormalGegenbauerPoly lam n).eval x)`. -/
theorem coeFn_gegenbauerHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ⇑(gegenbauerHilbertBasis 𝕜 hlam n) =ᵐ[jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)]
      fun x ↦ (algebraMap ℝ 𝕜) ((orthonormalGegenbauerPoly lam n).eval x) := by
  rw [orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly hlam n]
  exact coeFn_jacobiHilbertBasis 𝕜 (by linarith) (by linarith) n

/-- **Gegenbauer `L²` completeness (`jacobiMeasure` form)**: for `0 < lam`, if
`f ∈ L²(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))` is orthogonal to every `C_n^λ`, then `f = 0`
almost everywhere with respect to `jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)`. -/
theorem ae_eq_zero_of_forall_integral_gegenbauerPoly_mul_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : MemLp f 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)))
    (hzero : ∀ n : ℕ,
      ∫ x, f x * (gegenbauerPoly ℝ lam n).eval x
        ∂(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)) = 0) :
    f =ᵐ[jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)] 0 := by
  refine ae_eq_zero_of_forall_integral_jacobiPoly_mul_eq_zero
    (by linarith) (by linarith) hf fun n ↦ ?_
  set c : ℝ := Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n
  have hc_pos : 0 < c := by
    refine div_pos (choose_add_sub_one_pos_of_pos (by linarith) n) ?_
    rw [show (n : ℝ) + lam - 1 / 2 = (n : ℝ) + (lam + 1 / 2) - 1 by ring]
    exact choose_add_sub_one_pos_of_pos (by linarith) n
  have hmul : c * ∫ x, f x * (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval x
      ∂(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)) = 0 := by
    rw [← integral_const_mul]
    have hfun : (fun x : ℝ ↦ c * (f x * (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval x)) =
        fun x : ℝ ↦ f x * (gegenbauerPoly ℝ lam n).eval x := by
      ext x
      rw [gegenbauerPoly_eq_C_mul_jacobiPoly hlam n]
      simp only [eval_mul, eval_C]
      ring
    rw [hfun, hzero n]
  exact (mul_eq_zero.mp hmul).resolve_left hc_pos.ne'

/-- **Gegenbauer `L²` completeness (interval-integral form)**: for `0 < lam`, if
`f ∈ L²(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))` satisfies
`∫ x in -1..1, f x * C_n^λ(x) * (1 - x^2)^(lam - 1/2) = 0` for all `n : ℕ`, then `f = 0` almost
everywhere with respect to `jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)`. -/
theorem ae_eq_zero_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : MemLp f 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)))
    (hzero : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1,
        f x * (gegenbauerPoly ℝ lam n).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) = 0) :
    f =ᵐ[jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)] 0 := by
  refine ae_eq_zero_of_forall_integral_gegenbauerPoly_mul_eq_zero hlam hf fun n ↦ ?_
  rw [integral_jacobiMeasure_eq_intervalIntegral]
  have hcongr : ∫ x in (-1 : ℝ)..1,
      jacobiWeight (lam - 1 / 2) (lam - 1 / 2) x * (f x * (gegenbauerPoly ℝ lam n).eval x) =
      ∫ x in (-1 : ℝ)..1,
        f x * (gegenbauerPoly ℝ lam n).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [one_sub_sq_rpow_eq_jacobiWeight lam hx]
    ring
  rw [hcongr, hzero n]

/-- **Gegenbauer `L²` completeness on `(-1, 1)`**: for `0 < lam`, if
`f ∈ L²(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))` has vanishing weighted Gegenbauer inner
products on `[-1, 1]` for all `n : ℕ`, then `f = 0` Lebesgue-almost everywhere on `(-1, 1)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero {lam : ℝ}
    (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : MemLp f 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)))
    (hzero : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1,
        f x * (gegenbauerPoly ℝ lam n).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) = 0) :
    f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 :=
  (ae_jacobiMeasure_iff_ae_Ioo (lam - 1 / 2) (lam - 1 / 2)).mp
    (ae_eq_zero_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero hlam hf hzero)

end GegenbauerHilbertBasis

section ReflectedHypergeometricAndODE

/-- **Reflected terminating Gauss hypergeometric to Jacobi identity**: over any topological field
`K` of characteristic zero, if `γ` avoids `{0, -1, ..., -(m - 1)}`, then
`₂F₁(-m, p + m; γ; t) = (m! / (γ)_m) * (-1)^m * P_m^{(p - γ, γ - 1)}(2t - 1)`. -/
theorem ordinaryHypergeometric_neg_nat_eq_jacobiPoly {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (p γ : K)
    (hγ : ∀ k < m, γ + k ≠ 0) (t : K) :
    ordinaryHypergeometric (-(m : K)) (p + m) γ t =
      ((m ! : K) / (ascPochhammer K m).eval γ) * (-1 : K) ^ m *
        (jacobiPoly K (p - γ) (γ - 1) m).eval (2 * t - 1) := by
  have hγ' : ∀ k < m, (γ - 1) + 1 + (k : K) ≠ 0 := fun k hk ↦ by
    rw [sub_add_cancel]; exact hγ k hk
  have hhyp := jacobiPoly_eval_eq_ordinaryHypergeometric (K := K) (γ - 1) (p - γ) m hγ' (1 - 2 * t)
  have harg_b : (m : K) + (γ - 1) + (p - γ) + 1 = p + m := by ring
  have harg_c : γ - 1 + 1 = γ := by ring
  have harg_z : (1 - (1 - 2 * t)) / 2 = t := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]; ring
  rw [harg_b, harg_c, harg_z] at hhyp
  have hrefl : (jacobiPoly K (p - γ) (γ - 1) m).eval (2 * t - 1) =
      (-1 : K) ^ m * (jacobiPoly K (γ - 1) (p - γ) m).eval (1 - 2 * t) := by
    rw [show (2 * t - 1 : K) = -(1 - 2 * t) by ring]
    exact jacobiPoly_eval_neg K (p - γ) (γ - 1) m (1 - 2 * t)
  have hpoch : (m ! : K) * Ring.choose (γ - 1 + m) m = (ascPochhammer K m).eval γ := by
    have h1 : (m ! : K) * Ring.multichoose γ m = (ascPochhammer ℕ m).smeval γ := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ m
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
    rwa [show γ - 1 + (m : K) = γ + (m : K) - 1 by ring]
  have hpoch_ne : (ascPochhammer K m).eval γ ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkc⟩
    exact hγ k hk (by linear_combination hkc)
  have hsign : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hrefl, hhyp]
  field_simp [hpoch_ne]
  calc ordinaryHypergeometric (-(m : K)) (p + m) γ t * (ascPochhammer K m).eval γ
      = ((m ! : K) * Ring.choose (γ - 1 + m) m) *
          ordinaryHypergeometric (-(m : K)) (p + m) γ t := by rw [hpoch]; ring
    _ = (m ! : K) * ((-1 : K) ^ m * (-1 : K) ^ m) *
          (Ring.choose (γ - 1 + m) m * ordinaryHypergeometric (-(m : K)) (p + m) γ t) := by
        rw [hsign]; ring
    _ = _ := by ring

/-- **Transformed Jacobi polynomial ODE under `Y = 2 X^2 - 1`**: over any field `K` of
characteristic zero, `R(X) = P_m^{(a, b)}(2 X^2 - 1)` satisfies
`X (1 - X^2) R'' + ((2b + 1) - (2a + 2b + 3) X^2) R' + 4 m (m + a + b + 1) X R = 0`. -/
theorem jacobiPoly_comp_two_mul_sq_sub_one_ode {K : Type*} [Field K] [CharZero K]
    (a b : K) (m : ℕ) :
    let R : K[X] := (jacobiPoly K a b m).comp (C 2 * X ^ 2 - 1)
    X * (1 - X ^ 2) * R.derivative.derivative +
      (C (2 * b + 1) - C (2 * a + 2 * b + 3) * X ^ 2) * R.derivative +
      C (4 * (m : K) * ((m : K) + a + b + 1)) * X * R = 0 := by
  intro R
  set Y : K[X] := C 2 * X ^ 2 - 1
  set P : K[X] := jacobiPoly K a b m
  have hY' : Y.derivative = C 4 * X := by
    dsimp only [Y]
    rw [derivative_sub, derivative_C_mul, derivative_X_pow, derivative_one, sub_zero,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    simp only [Nat.cast_ofNat, C_ofNat]
    ring
  have hR' : R.derivative = P.derivative.comp Y * (C 4 * X) := by
    rw [show R = P.comp Y from rfl, derivative_comp, hY', mul_comm]
  have hR'' : R.derivative.derivative =
      P.derivative.derivative.comp Y * (C 16 * X ^ 2) + P.derivative.comp Y * C 4 := by
    rw [hR', derivative_mul, derivative_comp, hY', derivative_C_mul, derivative_X, mul_one]
    have h16 : (C 4 : K[X]) * C 4 = C 16 := by rw [← map_mul]; norm_num
    linear_combination P.derivative.derivative.comp Y * X ^ 2 * h16
  have hode := congrArg (fun q : K[X] ↦ q.comp Y) (jacobiPoly_ode K a b m)
  simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, one_comp, pow_comp, zero_comp] at hode
  have h1Y2 : (1 - Y ^ 2 : K[X]) = C 4 * X ^ 2 * (1 - X ^ 2) := by
    simp only [Y, C_ofNat]; ring
  rw [hR'', hR']
  have h4X : C 4 * X * ((1 - Y ^ 2) * P.derivative.derivative.comp Y +
      (C (b - a) - C (a + b + 2) * Y) * P.derivative.comp Y +
      C ((m : K) * ((m : K) + a + b + 1)) * P.comp Y) = 0 := by
    rw [hode, mul_zero]
  rw [h1Y2] at h4X
  dsimp only [R]
  simp only [Y, map_add, map_sub, map_mul, map_ofNat, map_one] at h4X ⊢
  linear_combination h4X

private lemma X_mul_derivative_X_pow_mul {K : Type*} [Field K] [CharZero K]
    (R : K[X]) (ℓ : ℕ) :
    X * (X ^ ℓ * R).derivative = C (ℓ : K) * (X ^ ℓ * R) + X ^ (ℓ + 1) * R.derivative := by
  have hXpow : X * (X ^ ℓ : K[X]).derivative = C (ℓ : K) * X ^ ℓ := by
    cases ℓ with
    | zero => simp
    | succ k =>
      rw [derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast, pow_succ]
      ring
  rw [derivative_mul, mul_add, ← mul_assoc, hXpow, pow_succ]
  ring

private lemma X_sq_mul_derivative_derivative_X_pow_mul {K : Type*} [Field K] [CharZero K]
    (R : K[X]) (ℓ : ℕ) :
    X ^ 2 * (X ^ ℓ * R).derivative.derivative =
      C ((ℓ : K) * ((ℓ : K) - 1)) * (X ^ ℓ * R) +
        C (2 * (ℓ : K)) * (X ^ (ℓ + 1) * R.derivative) +
        X ^ (ℓ + 2) * R.derivative.derivative := by
  have h1 := X_mul_derivative_X_pow_mul R ℓ
  have hd := congrArg Polynomial.derivative h1
  have hlhs : (X * (X ^ ℓ * R).derivative).derivative =
      (X ^ ℓ * R).derivative + X * (X ^ ℓ * R).derivative.derivative := by
    rw [derivative_mul, derivative_X, one_mul]
  have h2 : (X ^ (ℓ + 1) * R.derivative).derivative =
      C ((ℓ : K) + 1) * X ^ ℓ * R.derivative + X ^ (ℓ + 1) * R.derivative.derivative := by
    rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
    push_cast
    rfl
  have hrhs : (C (ℓ : K) * (X ^ ℓ * R) + X ^ (ℓ + 1) * R.derivative).derivative =
      C (ℓ : K) * (X ^ ℓ * R).derivative +
        C ((ℓ : K) + 1) * X ^ ℓ * R.derivative + X ^ (ℓ + 1) * R.derivative.derivative := by
    rw [derivative_add, derivative_C_mul, h2]
    ring
  rw [hlhs, hrhs] at hd
  have hmulX := congrArg (X * ·) hd
  have hpow1 : (X : K[X]) * X ^ ℓ = X ^ (ℓ + 1) := by ring
  have hpow2 : (X : K[X]) * X ^ (ℓ + 1) = X ^ (ℓ + 2) := by ring
  simp only [map_sub, map_mul, map_add, map_one, C_ofNat] at hmulX ⊢
  linear_combination hmulX + (C (ℓ : K) - 1) * h1 +
    (C (ℓ : K) + 1) * R.derivative * hpow1 + R.derivative.derivative * hpow2

/-- **Centrifugal-weighted transformed Jacobi polynomial ODE**: over any field `K` of
characteristic zero, `Q(X) = X^ℓ P_m^{(a, b)}(2 X^2 - 1)` satisfies
`X^2 (1 - X^2) Q'' + X ((2b + 1 - 2ℓ) - (2a + 2b + 3 - 2ℓ) X^2) Q'
  + (ℓ(ℓ - 2b) + (4 m (m + a + b + 1) + ℓ(2a + 2b + 2 - ℓ)) X^2) Q = 0`. -/
theorem X_pow_mul_jacobiPoly_comp_two_mul_sq_sub_one_ode {K : Type*} [Field K] [CharZero K]
    (a b : K) (m ℓ : ℕ) :
    let Q : K[X] := X ^ ℓ * (jacobiPoly K a b m).comp (C 2 * X ^ 2 - 1)
    X ^ 2 * (1 - X ^ 2) * Q.derivative.derivative +
      X * (C (2 * b + 1 - 2 * (ℓ : K)) - C (2 * a + 2 * b + 3 - 2 * (ℓ : K)) * X ^ 2) *
        Q.derivative +
      (C ((ℓ : K) * ((ℓ : K) - 2 * b)) +
        C (4 * (m : K) * ((m : K) + a + b + 1) + (ℓ : K) * (2 * a + 2 * b + 2 - (ℓ : K))) *
          X ^ 2) * Q = 0 := by
  intro Q
  set R : K[X] := (jacobiPoly K a b m).comp (C 2 * X ^ 2 - 1)
  have hXQ' : X * Q.derivative = C (ℓ : K) * Q + X ^ (ℓ + 1) * R.derivative :=
    X_mul_derivative_X_pow_mul R ℓ
  have hX2Q'' : X ^ 2 * Q.derivative.derivative =
      C ((ℓ : K) * ((ℓ : K) - 1)) * Q + C (2 * (ℓ : K)) * (X ^ (ℓ + 1) * R.derivative) +
        X ^ (ℓ + 2) * R.derivative.derivative :=
    X_sq_mul_derivative_derivative_X_pow_mul R ℓ
  have hRode := congrArg (X ^ (ℓ + 1) * ·)
    (jacobiPoly_comp_two_mul_sq_sub_one_ode (K := K) a b m)
  rw [mul_zero] at hRode
  have hRode' : (1 - X ^ 2) * (X ^ (ℓ + 2) * R.derivative.derivative) +
      (C (2 * b + 1) - C (2 * a + 2 * b + 3) * X ^ 2) * (X ^ (ℓ + 1) * R.derivative) +
      C (4 * (m : K) * ((m : K) + a + b + 1)) * X ^ 2 * Q = 0 := by
    have heq : X ^ (ℓ + 1) * (X * (1 - X ^ 2) * R.derivative.derivative +
        (C (2 * b + 1) - C (2 * a + 2 * b + 3) * X ^ 2) * R.derivative +
        C (4 * (m : K) * ((m : K) + a + b + 1)) * X * R) =
        (1 - X ^ 2) * (X ^ (ℓ + 2) * R.derivative.derivative) +
        (C (2 * b + 1) - C (2 * a + 2 * b + 3) * X ^ 2) * (X ^ (ℓ + 1) * R.derivative) +
        C (4 * (m : K) * ((m : K) + a + b + 1)) * X ^ 2 * Q := by
      show _ = _
      dsimp only [Q]
      rw [pow_succ X (ℓ + 1), pow_succ X ℓ]
      ring
    rwa [heq] at hRode
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one] at hRode' hX2Q'' ⊢
  linear_combination hRode' + (1 - X ^ 2) * hX2Q'' +
    (2 * C b + 1 - 2 * C (ℓ : K) - (2 * C a + 2 * C b + 3 - 2 * C (ℓ : K)) * X ^ 2) * hXQ'

/-- **Real calculus form of the centrifugal-weighted transformed Jacobi ODE**: for all `a, b : ℝ`,
`m, ℓ : ℕ`, and `t : ℝ`, the function `u(t) = t^ℓ P_m^{(a, b)}(2 t^2 - 1)` satisfies
`t^2 (1 - t^2) u''(t) + t ((2b + 1 - 2ℓ) - (2a + 2b + 3 - 2ℓ) t^2) u'(t)
  + (ℓ(ℓ - 2b) + (4 m (m + a + b + 1) + ℓ(2a + 2b + 2 - ℓ)) t^2) u(t) = 0`. -/
theorem deriv_X_pow_mul_jacobiPoly_comp_two_mul_sq_sub_one_ode (a b : ℝ) (m ℓ : ℕ) (t : ℝ) :
    let u : ℝ → ℝ := fun s ↦ s ^ ℓ * (jacobiPoly ℝ a b m).eval (2 * s ^ 2 - 1)
    t ^ 2 * (1 - t ^ 2) * deriv (deriv u) t +
      t * ((2 * b + 1 - 2 * (ℓ : ℝ)) - (2 * a + 2 * b + 3 - 2 * (ℓ : ℝ)) * t ^ 2) * deriv u t +
      ((ℓ : ℝ) * ((ℓ : ℝ) - 2 * b) +
        (4 * (m : ℝ) * ((m : ℝ) + a + b + 1) + (ℓ : ℝ) * (2 * a + 2 * b + 2 - (ℓ : ℝ))) *
          t ^ 2) * u t = 0 := by
  intro u
  set Q : ℝ[X] := X ^ ℓ * (jacobiPoly ℝ a b m).comp (C 2 * X ^ 2 - 1)
  have hu : u = fun s : ℝ ↦ Q.eval s := by
    ext s
    simp only [u, Q, eval_mul, eval_pow, eval_X, eval_comp, eval_sub, eval_C, eval_one]
  have hdu : deriv u = fun s : ℝ ↦ Q.derivative.eval s := by
    rw [hu]; ext s; exact Q.deriv
  have hddu : deriv (deriv u) t = Q.derivative.derivative.eval t := by
    rw [hdu]; exact Q.derivative.deriv
  have hev := congrArg (eval t)
    (X_pow_mul_jacobiPoly_comp_two_mul_sq_sub_one_ode (K := ℝ) a b m ℓ)
  rw [hddu, hdu, hu]
  dsimp only [Q]
  simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero] using hev

end ReflectedHypergeometricAndODE

section Witnesses

/-- Concrete Legendre witness: `orthonormalJacobiPoly 0 0 0 = C (Real.sqrt 2)⁻¹`. -/
theorem orthonormalJacobiPoly_legendre_zero :
    orthonormalJacobiPoly 0 0 0 = C (Real.sqrt 2)⁻¹ := by
  rw [orthonormalJacobiPoly_zero, jacobiNormSq_zero_zero]
  norm_num

/-- Concrete Gegenbauer Legendre (`lam = 1 / 2`) witness:
`orthonormalGegenbauerPoly (1 / 2) 0 = C (Real.sqrt 2)⁻¹`. -/
theorem orthonormalGegenbauerPoly_half_zero :
    orthonormalGegenbauerPoly (1 / 2) 0 = C (Real.sqrt 2)⁻¹ := by
  rw [orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly (by norm_num),
    show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, orthonormalJacobiPoly_legendre_zero]

/-- Concrete degree-one witness for the reflected hypergeometric-to-Jacobi identity:
`₂F₁(-1, 3; 1; 1/2) = -1/2`. -/
theorem ordinaryHypergeometric_neg_one_witness :
    ordinaryHypergeometric (-1 : ℝ) 3 1 (1 / 2 : ℝ) = (-1 / 2 : ℝ) := by
  have h := ordinaryHypergeometric_neg_nat_eq_jacobiPoly (K := ℝ) 1 2 1
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; norm_num) (1 / 2 : ℝ)
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
    show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, jacobiPoly_one] at h
  simp only [Nat.factorial_one, Nat.cast_one, ascPochhammer_one, eval_X, div_one, pow_one,
    eval_add, eval_mul, eval_C, eval_X] at h
  norm_num at h
  linarith

end Witnesses

end Polynomial
