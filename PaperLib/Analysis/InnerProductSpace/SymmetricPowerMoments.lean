module

public import PaperLib.Analysis.InnerProductSpace.SymmetricPowerHilbert
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.MeasureTheory.Integral.SphereMonomial

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Complex Sphere Moment Identities and Schatten-`p` Bounds for Symmetric Tensor Powers

This module derives the Haar-uniform spherical expectation identities for symmetric tensor powers
`Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))` over the complex unit sphere `S^{2n-1} ⊂ ℂ^n` equipped with
`MeasureTheory.complexSphereMeasure n`, and proves the corresponding Schatten-`p` trace-power and
quasinorm upper bounds for `\vee^k A`.

## Main declarations

* `MeasureTheory.integral_complexSphere_purePower_inner_map_eq_trace`: general spherical
  quadratic-form expectation `∫ ⟪ξ^{⊙k}, T(ξ^{⊙k})⟫ dσ(ξ) = \binom{n+k-1}{k}^{-1} tr(T)`.
* `MeasureTheory.integral_complexSphere_rayleigh_pow_eq_trace_symm`,
  `MeasureTheory.integral_complexSphere_norm_mulVec_pow_eq_trace_symm`,
  `MeasureTheory.integral_complexSphere_norm_rayleigh_pow_eq_trace_symm_of_posSemidef`,
  `MeasureTheory.integral_complexSphere_norm_rayleigh_pow_le_trace_symm`,
  `MeasureTheory.integral_complexSphere_norm_inner_pow_eq_trace_symm_of_posSemidef`,
  `MeasureTheory.integral_complexSphere_norm_inner_pow_le_trace_symm`: spherical Rayleigh power,
  vector-norm, positive-semidefinite Rayleigh modulus, and general modulus upper-bound identities.
* `Matrix.schattenNorm_rpow_eq`, `Matrix.schattenNorm_eq_toEuclideanCLM`: real-power trace identity
  and operator comparison for `Matrix.schattenNorm` over `RCLike` fields.
* `SymmetricPower.schattenNorm_map_le`, `SymmetricPower.trace_abs_map_rpow_eq_integral`,
  `SymmetricPower.schattenNorm_map_two_sq_eq_integral`,
  `SymmetricPower.trace_abs_map_rpow_le_of_one_le_of_le_two`,
  `SymmetricPower.trace_abs_map_rpow_le_of_two_le`,
  `SymmetricPower.schattenNorm_map_le_integral`,
  `SymmetricPower.tauCeti_schatten_map_le_integral`,
  `SymmetricPower.trace_abs_map_rpow_le_integral_pow`: Schatten-`p` trace-power and spherical
  moment upper bounds for `\vee^k A`.

## References

* H. A. Issa, B. Mourad, H. Abbas, *New applications to combinatorics and invariant matrix norms
  of an integral representation of natural powers of the numerical values*, arXiv:2106.03810
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped TensorProduct InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule
  ENNReal SymmetricPower
open MeasureTheory Metric Set

/-! ### 1. Symmetric-Power Moment Identities on `S^{2n-1} ⊂ ℂ^n` -/

namespace MeasureTheory

private lemma ofReal_norm_sq_toEuclideanLin {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    ((‖M.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) = ⟪x, (Mᴴ * M).toEuclideanLin x⟫_ℂ := by
  have hns : ((‖M.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
      ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℂ := by
    exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (M.toEuclideanLin x)).symm
  have hmul : (Mᴴ * M).toEuclideanLin x = Mᴴ.toEuclideanLin (M.toEuclideanLin x) := by
    change (Mᴴ * M).toLpLin 2 2 x = _
    rw [Matrix.toLpLin_mul_same (p := 2)]; rfl
  rw [hns, hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma integrable_of_continuous_complexSphere {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → F} (hf : Continuous f) :
    Integrable f (complexSphereMeasure n) := by
  have _ : IsFiniteMeasure (complexSphereMeasure n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [complexSphereMeasure_zero]; infer_instance
    · have : NeZero n := ⟨hn.ne'⟩; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma map_linearIsometryEquiv_complexSphereMeasure (n : ℕ)
    (f : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)) :
    (complexSphereMeasure n).map (Subtype.map f fun x hx ↦ by simpa using hx) =
      complexSphereMeasure n := by
  set g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  ext s hs
  rw [Measure.map_apply hg hs, complexSphereMeasure_apply, ← Measure.map_apply hg hs,
    f.map_toSphere, f.measurePreserving.map_eq, ← complexSphereMeasure_apply]

private def phaseRotLinearMap (n : ℕ) (k : Fin n) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 fun i ↦ (if i = k then Complex.exp (θ * Complex.I) else 1) * z i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [Complex.real_smul, mul_left_comm]

private def phaseRotEquiv (n : ℕ) (k : Fin n) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toLinearMap := phaseRotLinearMap n k θ
  invFun := phaseRotLinearMap n k (-θ)
  left_inv x := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [phaseRotLinearMap, ← mul_assoc, ← Complex.exp_add]
    · simp [phaseRotLinearMap, hik]
  right_inv x := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [phaseRotLinearMap, ← mul_assoc, ← Complex.exp_add]
    · simp [phaseRotLinearMap, hik]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, LinearEquiv.coe_mk, phaseRotLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [Complex.norm_exp_ofReal_mul_I]
    · simp [hik]

private lemma integral_complexSphere_prod_pow_mul_conj_pow {n : ℕ} (hn : 0 < n)
    (α β : Fin n → ℕ) :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ j : Fin n, z.val j ^ α j * star (z.val j ^ β j)) ∂(complexSphereMeasure n) =
      if α = β then
        (((n - 1).factorial : ℂ) * (∏ j : Fin n, ((α j).factorial : ℂ))) /
          (((∑ j : Fin n, α j) + n - 1).factorial : ℂ)
      else 0 := by
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have heq : (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ∏ j : Fin n, z.val j ^ α j * star (z.val j ^ α j)) =
        fun z ↦ ((∏ j : Fin n, ‖z.val j‖ ^ (2 * α j) : ℝ) : ℂ) := by
      ext z
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [star_pow, ← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow, ← pow_mul]
    rw [heq, integral_complex_ofReal, integral_complexSphere_monomial hn α]
    push_cast; rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hαβ)]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hαβ
    let d : ℝ := (α k : ℝ) - (β k : ℝ)
    have hd : d ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hk)
    let θ : ℝ := Real.pi / d
    let f := phaseRotEquiv n k θ
    let g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    let F : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ :=
      fun z ↦ ∏ j : Fin n, z.val j ^ α j * star (z.val j ^ β j)
    have hg_cont : Continuous g := f.continuous.subtype_map _
    have hF_cont : Continuous F := by fun_prop
    have hphase : Complex.exp (θ * Complex.I) ^ α k *
        star (Complex.exp (θ * Complex.I) ^ β k) = -1 := by
      have hconj : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      have hdθ : d * θ = Real.pi := mul_div_cancel₀ Real.pi hd
      calc Complex.exp (θ * Complex.I) ^ α k * star (Complex.exp (θ * Complex.I) ^ β k)
          = Complex.exp ((α k : ℂ) * (θ * Complex.I)) *
              Complex.exp ((β k : ℂ) * (-(θ * Complex.I))) := by
              rw [star_pow, hconj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
        _ = Complex.exp (((d * θ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; simp [d]; ring
        _ = -1 := by rw [hdθ, Complex.exp_pi_mul_I]
    have hFg : ∀ z, F (g z) = -F z := fun z ↦ by
      dsimp only [F]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : (∏ j ∈ Finset.univ.erase k, (g z).val j ^ α j * star ((g z).val j ^ β j)) =
          ∏ j ∈ Finset.univ.erase k, z.val j ^ α j * star (z.val j ^ β j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          have hgj : (g z).val j = z.val j := by simp [g, f, phaseRotEquiv, phaseRotLinearMap, hjk]
          rw [hgj]
      have hk_val : (g z).val k = Complex.exp (θ * Complex.I) * z.val k := by
        simp [g, f, phaseRotEquiv, phaseRotLinearMap]
      have hk_fac : (g z).val k ^ α k * star ((g z).val k ^ β k) =
          -(z.val k ^ α k * star (z.val k ^ β k)) := by
        rw [hk_val, mul_pow, mul_pow, star_mul']
        linear_combination (z.val k ^ α k * star (z.val k ^ β k)) * hphase
      rw [hrest, hk_fac, neg_mul]
    have hI : ∫ z, F z ∂(complexSphereMeasure n) = -∫ z, F z ∂(complexSphereMeasure n) := by
      calc ∫ z, F z ∂(complexSphereMeasure n)
          = ∫ z, F z ∂((complexSphereMeasure n).map g) := by
              rw [map_linearIsometryEquiv_complexSphereMeasure n f]
        _ = ∫ z, F (g z) ∂(complexSphereMeasure n) :=
              integral_map hg_cont.aemeasurable hF_cont.aestronglyMeasurable
        _ = ∫ z, -F z ∂(complexSphereMeasure n) := by simp_rw [hFg]
        _ = -∫ z, F z ∂(complexSphereMeasure n) := integral_neg F
    have h2 : (2 : ℂ) * ∫ z, F z ∂(complexSphereMeasure n) = 0 := by linear_combination hI
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **General spherical expectation of symmetric-power quadratic forms.** For `0 < n`, `k : ℕ`, and
any linear endomorphism `T` of `Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))`,
`∫ ⟪ξ^{⊙k}, T(ξ^{⊙k})⟫ dσ(ξ) = \binom{n + k - 1}{k}^{-1} tr(T)`. -/
theorem integral_complexSphere_purePower_inner_map_eq_trace {n : ℕ} (hn : 0 < n) (k : ℕ)
    (T : Sym[ℂ]^k(EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] Sym[ℂ]^k(EuclideanSpace ℂ (Fin n))) :
    ∫ ξ, ⟪SymmetricPower.purePower ℂ (Fin k) (EuclideanSpace ℂ (Fin n)) ξ.val,
        T (SymmetricPower.purePower ℂ (Fin k) (EuclideanSpace ℂ (Fin n)) ξ.val)⟫_ℂ
      ∂(complexSphereMeasure n) =
      (Nat.choose (n + k - 1) k : ℂ)⁻¹ *
        LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) T := by
  let E := EuclideanSpace ℂ (Fin n)
  let e0 := EuclideanSpace.basisFun (Fin n) ℂ
  let e := e0.toBasis
  let B := SymmetricPower.basisOf e (Fin k)
  let ONB := SymmetricPower.orthonormalBasisOf e0 (Fin k)
  let c : Sym (Fin n) (Fintype.card (Fin k)) → ℕ :=
    fun s ↦ (Finset.univ.filter fun p : Fin k → Fin n ↦ Sym.ofFintype p = s).card
  have hrepr : ∀ (z : E) (s : Sym (Fin n) (Fintype.card (Fin k))),
      B.repr (SymmetricPower.purePower ℂ (Fin k) E z) s =
        (c s : ℂ) * ∏ a : Fin n, z a ^ (s : Multiset (Fin n)).count a := fun z s ↦ by
    rw [SymmetricPower.purePower_def]
    dsimp only [B]
    rw [SymmetricPower.basisOf_repr_tprod_apply]
    simp only [Set.mem_ofPred_eq]
    rw [finsum_cond_eq_sum_of_cond_iff _
      (t := Finset.univ.filter fun p : Fin k → Fin n ↦ Sym.ofFintype p = s)]
    · have hpt : ∀ p ∈ Finset.univ.filter (fun p : Fin k → Fin n ↦ Sym.ofFintype p = s),
          (∏ i : Fin k, e.repr z (p i)) =
            ∏ a : Fin n, z a ^ (s : Multiset (Fin n)).count a := fun p hp ↦ by
        have hps : Sym.ofFintype p = s := (Finset.mem_filter.mp hp).2
        have hprod1 : (∏ i : Fin k, e.repr z (p i)) = ((s : Multiset (Fin n)).map z).prod := by
          rw [← hps, Sym.coe_ofFintype, Multiset.map_map]; rfl
        rw [hprod1, Finset.prod_multiset_map_count]
        refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
        rw [Multiset.count_eq_zero_of_notMem (by simpa using ha), pow_zero]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    · intro p; simp
  have hexp_integrand : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ⟪SymmetricPower.purePower ℂ (Fin k) (EuclideanSpace ℂ (Fin n)) ξ.val,
        T (SymmetricPower.purePower ℂ (Fin k) (EuclideanSpace ℂ (Fin n)) ξ.val)⟫_ℂ =
      ∑ s : Sym (Fin n) (Fintype.card (Fin k)), ∑ t : Sym (Fin n) (Fintype.card (Fin k)),
        ((c s : ℂ) * (c t : ℂ) * ⟪B s, T (B t)⟫_ℂ) *
          (∏ a : Fin n, ξ.val a ^ (t : Multiset (Fin n)).count a *
            star (ξ.val a ^ (s : Multiset (Fin n)).count a)) := fun ξ ↦ by
    have h1 : SymmetricPower.purePower ℂ (Fin k) E ξ.val =
        ∑ s, B.repr (SymmetricPower.purePower ℂ (Fin k) E ξ.val) s • B s := (B.sum_repr _).symm
    have h2 : T (SymmetricPower.purePower ℂ (Fin k) E ξ.val) =
        ∑ t, B.repr (SymmetricPower.purePower ℂ (Fin k) E ξ.val) t • T (B t) := by
      conv_lhs => rw [h1, map_sum]
      simp_rw [map_smul]
    have h12 : ⟪SymmetricPower.purePower ℂ (Fin k) E ξ.val,
        T (SymmetricPower.purePower ℂ (Fin k) E ξ.val)⟫_ℂ =
        ⟪∑ s, B.repr (SymmetricPower.purePower ℂ (Fin k) E ξ.val) s • B s,
          ∑ t, B.repr (SymmetricPower.purePower ℂ (Fin k) E ξ.val) t • T (B t)⟫_ℂ := by
      rw [← h1, ← h2]
    change ⟪SymmetricPower.purePower ℂ (Fin k) E ξ.val,
        T (SymmetricPower.purePower ℂ (Fin k) E ξ.val)⟫_ℂ = _
    rw [h12, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, hrepr ξ.val,
      map_mul, map_natCast, map_prod, map_pow]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    have hst : (∏ a : Fin n, starRingEnd ℂ (ξ.val a) ^ (s : Multiset (Fin n)).count a) *
          (∏ a : Fin n, ξ.val a ^ (t : Multiset (Fin n)).count a) =
        ∏ a : Fin n, ξ.val a ^ (t : Multiset (Fin n)).count a *
          star (ξ.val a ^ (s : Multiset (Fin n)).count a) := by
      rw [mul_comm, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ by simp
    calc ((c s : ℂ) * ∏ a : Fin n, starRingEnd ℂ (ξ.val a) ^ (s : Multiset (Fin n)).count a) *
          (((c t : ℂ) * ∏ a : Fin n, ξ.val a ^ (t : Multiset (Fin n)).count a) * ⟪B s, T (B t)⟫_ℂ)
        = ((c s : ℂ) * (c t : ℂ) * ⟪B s, T (B t)⟫_ℂ) *
            ((∏ a : Fin n, starRingEnd ℂ (ξ.val a) ^ (s : Multiset (Fin n)).count a) *
              (∏ a : Fin n, ξ.val a ^ (t : Multiset (Fin n)).count a)) := by ring
      _ = ((c s : ℂ) * (c t : ℂ) * ⟪B s, T (B t)⟫_ℂ) *
            ∏ a : Fin n, ξ.val a ^ (t : Multiset (Fin n)).count a *
              star (ξ.val a ^ (s : Multiset (Fin n)).count a) := by rw [hst]
  simp_rw [hexp_integrand]
  have hint : ∀ s t : Sym (Fin n) (Fintype.card (Fin k)),
      Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ((c s : ℂ) * (c t : ℂ) * ⟪B s, T (B t)⟫_ℂ) *
          (∏ a : Fin n, ξ.val a ^ (t : Multiset (Fin n)).count a *
            star (ξ.val a ^ (s : Multiset (Fin n)).count a))) (complexSphereMeasure n) :=
    fun s t ↦ integrable_of_continuous_complexSphere (by fun_prop)
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint s t]
  simp_rw [integral_finsetSum _ fun t _ ↦ hint _ t, integral_const_mul,
    integral_complexSphere_prod_pow_mul_conj_pow hn]
  have hdiag : (∑ s : Sym (Fin n) (Fintype.card (Fin k)), ∑ t : Sym (Fin n) (Fintype.card (Fin k)),
      ((c s : ℂ) * (c t : ℂ) * ⟪B s, T (B t)⟫_ℂ) *
        if (fun a ↦ (t : Multiset (Fin n)).count a) = (fun a ↦ (s : Multiset (Fin n)).count a)
        then (((n - 1).factorial : ℂ) *
            ∏ a : Fin n, (((t : Multiset (Fin n)).count a).factorial : ℂ)) /
          (((∑ a : Fin n, (t : Multiset (Fin n)).count a) + n - 1).factorial : ℂ)
        else 0) =
      ∑ s : Sym (Fin n) (Fintype.card (Fin k)),
        ((c s : ℂ) * (c s : ℂ) * ⟪B s, T (B s)⟫_ℂ) *
          (((n - 1).factorial : ℂ) *
              ∏ a : Fin n, (((s : Multiset (Fin n)).count a).factorial : ℂ)) /
            ((k + n - 1).factorial : ℂ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single s]
    · have hsum_cnt : (∑ a : Fin n, (s : Multiset (Fin n)).count a) = k := by
        rw [Multiset.sum_count_eq_card fun a _ ↦ Finset.mem_univ a, s.card_coe, Fintype.card_fin]
      simp only [↓reduceIte, hsum_cnt, mul_div_assoc]
    · intro t _ hts
      have hne : (fun a ↦ (t : Multiset (Fin n)).count a) ≠
          (fun a ↦ (s : Multiset (Fin n)).count a) :=
        fun hfn ↦ hts (Subtype.ext (Multiset.ext.mpr fun a ↦ congrFun hfn a))
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ _) hs
  rw [hdiag, LinearMap.trace_eq_sum_inner T ONB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmult_eq : (s.multiplicityFactorial : ℂ) =
      ∏ a : Fin n, (((s : Multiset (Fin n)).count a).factorial : ℂ) := by
    rw [Sym.multiplicityFactorial_def, Nat.cast_prod]
    refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    rw [Multiset.count_eq_zero_of_notMem (by simpa using ha), Nat.factorial_zero, Nat.cast_one]
  have hcard_mul : c s * s.multiplicityFactorial = Nat.factorial k := by
    simpa [Fintype.card_fin] using
      SymmetricPower.card_filter_ofFintype_eq_mul_multiplicityFactorial (ι := Fin k) s
  have honb_inner : ⟪ONB s, T (ONB s)⟫_ℂ =
      ((Nat.factorial k : ℂ) / (s.multiplicityFactorial : ℂ)) * ⟪B s, T (B s)⟫_ℂ := by
    dsimp only [ONB, B]
    rw [SymmetricPower.orthonormalBasisOf_apply, ← SymmetricPower.basisOf_apply,
      map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc]
    congr 1
    have hcard_fac : (Nat.factorial (Fintype.card (Fin k)) : ℝ) = (Nat.factorial k : ℝ) := by
      rw [Fintype.card_fin]
    have hmulR : √((Nat.factorial k : ℝ) / (s.multiplicityFactorial : ℝ)) *
        √((Nat.factorial k : ℝ) / (s.multiplicityFactorial : ℝ)) =
        (Nat.factorial k : ℝ) / (s.multiplicityFactorial : ℝ) :=
      Real.mul_self_sqrt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (Nat.cast_pos.mpr s.multiplicityFactorial_pos)).le
    rw [hcard_fac, ← RCLike.ofReal_mul, hmulR]
    simp only [RCLike.ofReal_div, RCLike.ofReal_natCast]
  rw [honb_inner]
  have hs_ne : (s.multiplicityFactorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnm1_ne : (Nat.factorial (n - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hchoose_ne : (Nat.choose (n + k - 1) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcs_eq : (c s : ℂ) * (s.multiplicityFactorial : ℂ) = (Nat.factorial k : ℂ) := by
    exact_mod_cast hcard_mul
  have hchoose_mul : (Nat.choose (n + k - 1) k : ℂ) *
      ((Nat.factorial (n - 1) : ℂ) * (Nat.factorial k : ℂ)) =
      (Nat.factorial (k + n - 1) : ℂ) := by
    have hnk1 : n + k - 1 = (n - 1) + k := by omega
    have hnk2 : k + n - 1 = (n - 1) + k := by omega
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose ((n - 1) + k) k
    have hmul_desc : Nat.descFactorial ((n - 1) + k) k * Nat.factorial (n - 1) =
        Nat.factorial ((n - 1) + k) := by
      simpa [Nat.add_sub_cancel, mul_comm] using
        Nat.factorial_mul_descFactorial (Nat.le_add_left k (n - 1))
    have hnat : Nat.choose (n + k - 1) k * (Nat.factorial (n - 1) * Nat.factorial k) =
        Nat.factorial (k + n - 1) := by
      rw [hnk1, hnk2]
      calc Nat.choose ((n - 1) + k) k * (Nat.factorial (n - 1) * Nat.factorial k)
          = (Nat.factorial k * Nat.choose ((n - 1) + k) k) * Nat.factorial (n - 1) := by ring
        _ = Nat.descFactorial ((n - 1) + k) k * Nat.factorial (n - 1) := by rw [← hdesc]
        _ = Nat.factorial ((n - 1) + k) := hmul_desc
    exact_mod_cast hnat
  rw [← hmult_eq, ← hchoose_mul]
  have hscalar : ((c s : ℂ) * (c s : ℂ)) * (((n - 1).factorial : ℂ) *
      (s.multiplicityFactorial : ℂ)) /
      ((Nat.choose (n + k - 1) k : ℂ) * ((Nat.factorial (n - 1) : ℂ) * (Nat.factorial k : ℂ))) =
      (Nat.choose (n + k - 1) k : ℂ)⁻¹ *
        ((Nat.factorial k : ℂ) / (s.multiplicityFactorial : ℂ)) := by
    have hL : ((c s : ℂ) * (c s : ℂ)) * (((n - 1).factorial : ℂ) *
        (s.multiplicityFactorial : ℂ)) /
        ((Nat.choose (n + k - 1) k : ℂ) * ((Nat.factorial (n - 1) : ℂ) * (Nat.factorial k : ℂ))) =
        ((c s : ℂ) * (s.multiplicityFactorial : ℂ)) ^ 2 /
          ((s.multiplicityFactorial : ℂ) *
            ((Nat.choose (n + k - 1) k : ℂ) * (Nat.factorial k : ℂ))) := by
      field_simp
    rw [hL, hcs_eq]
    field_simp
  calc ((c s : ℂ) * (c s : ℂ) * ⟪B s, T (B s)⟫_ℂ) *
        (((n - 1).factorial : ℂ) * (s.multiplicityFactorial : ℂ)) /
        ((Nat.choose (n + k - 1) k : ℂ) * ((Nat.factorial (n - 1) : ℂ) * (Nat.factorial k : ℂ)))
      = (((c s : ℂ) * (c s : ℂ)) * (((n - 1).factorial : ℂ) *
          (s.multiplicityFactorial : ℂ)) /
          ((Nat.choose (n + k - 1) k : ℂ) *
            ((Nat.factorial (n - 1) : ℂ) * (Nat.factorial k : ℂ)))) * ⟪B s, T (B s)⟫_ℂ := by ring
    _ = (Nat.choose (n + k - 1) k : ℂ)⁻¹ *
          ((Nat.factorial k : ℂ) / (s.multiplicityFactorial : ℂ) * ⟪B s, T (B s)⟫_ℂ) := by
        rw [hscalar, mul_assoc]

/-- **Spherical Rayleigh power expectation identity.** For `0 < n`, any
`A : Matrix (Fin n) (Fin n) ℂ`, and `k : ℕ`,
`∫ ⟪ξ, Aξ⟫^k dσ(ξ) = \binom{n + k - 1}{k}^{-1} tr(\vee^k A)`. -/
theorem integral_complexSphere_rayleigh_pow_eq_trace_symm {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∫ ξ, ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ k ∂(complexSphereMeasure n) =
      (Nat.choose (n + k - 1) k : ℂ)⁻¹ *
        LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin k) A.toEuclideanLin) := by
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ k) =
      fun ξ ↦
        ⟪SymmetricPower.purePower ℂ (Fin k) (EuclideanSpace ℂ (Fin n)) ξ.val,
          SymmetricPower.map (ι := Fin k) A.toEuclideanLin
            (SymmetricPower.purePower ℂ (Fin k) (EuclideanSpace ℂ (Fin n)) ξ.val)⟫_ℂ := by
    ext ξ
    rw [SymmetricPower.map_purePower, SymmetricPower.inner_purePower_eq_inner_pow,
      Fintype.card_fin]
  rw [heq]
  exact integral_complexSphere_purePower_inner_map_eq_trace hn k
    (SymmetricPower.map (ι := Fin k) A.toEuclideanLin)

/-- **Spherical vector-norm moment trace identity.** For `0 < n`, `A : Matrix (Fin n) (Fin n) ℂ`,
and `k : ℕ`,
`∫ ‖Aξ‖_2^{2k} dσ(ξ) = \binom{n + k - 1}{k}^{-1} Re tr(\vee^k (Aᴴ A))`. -/
theorem integral_complexSphere_norm_mulVec_pow_eq_trace_symm {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n) =
      (Nat.choose (n + k - 1) k : ℝ)⁻¹ *
        RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin k) (Aᴴ * A).toEuclideanLin)) := by
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ((‖A.toEuclideanLin ξ.val‖ ^ (2 * k) : ℝ) : ℂ)) =
      fun ξ ↦ ⟪ξ.val, (Aᴴ * A).toEuclideanLin ξ.val⟫_ℂ ^ k := by
    ext ξ
    rw [pow_mul, Complex.ofReal_pow, ofReal_norm_sq_toEuclideanLin A ξ.val]
  have hint := congrArg Complex.re
    (integral_complexSphere_rayleigh_pow_eq_trace_symm hn (Aᴴ * A) k)
  rw [← heq, integral_complex_ofReal, Complex.ofReal_re] at hint
  rw [hint]
  simp [RCLike.re_to_complex, Complex.mul_re]

/-- **Spherical Rayleigh modulus moment trace identity for positive semidefinite matrices.** For
`0 < n`, `A.PosSemidef` (`A : Matrix (Fin n) (Fin n) ℂ`), and `k : ℕ`,
`∫ |⟪ξ, Aξ⟫|^{2k} dσ(ξ) = \binom{n + 2k - 1}{2k}^{-1} Re tr(\vee^{2k} A)`. -/
theorem integral_complexSphere_norm_inner_pow_eq_trace_symm_of_posSemidef {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (k : ℕ) :
    ∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) =
      (Nat.choose (n + 2 * k - 1) (2 * k) : ℝ)⁻¹ *
        RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin (2 * k)) A.toEuclideanLin)) := by
  have hpos : LinearMap.IsPositive A.toEuclideanLin := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ((‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) : ℝ) : ℂ)) =
      fun ξ ↦ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ (2 * k) := by
    ext ξ
    have hnonneg : 0 ≤ RCLike.re ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ := by
      rw [← inner_conj_symm, RCLike.conj_re]
      exact hpos.re_inner_nonneg_left ξ.val
    have hconj : starRingEnd ℂ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ =
        ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ := by
      rw [inner_conj_symm]
      exact hpos.isSymmetric ξ.val ξ.val
    have him : (⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hreal : ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ =
        (RCLike.re ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ : ℂ) := Complex.ext rfl (by simp [him])
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnonneg, Complex.ofReal_pow]
  have hint := congrArg Complex.re
    (integral_complexSphere_rayleigh_pow_eq_trace_symm hn A (2 * k))
  rw [← heq, integral_complex_ofReal, Complex.ofReal_re] at hint
  rw [hint]
  simp [RCLike.re_to_complex, Complex.mul_re]

/-- **Spherical Rayleigh modulus moment upper bound via operator modulus `|A|`.** For `0 < n`,
any `A : Matrix (Fin n) (Fin n) ℂ`, and `k : ℕ`,
`∫ |⟪ξ, Aξ⟫|^{2k} dσ(ξ) ≤ \binom{n + 2k - 1}{2k}^{-1} Re tr(\vee^{2k} |A|)`. -/
theorem integral_complexSphere_norm_inner_pow_le_trace_symm {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) ≤
      (Nat.choose (n + 2 * k - 1) (2 * k) : ℝ)⁻¹ *
        RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin (2 * k)) (CFC.abs A).toEuclideanLin)) := by
  rw [← integral_complexSphere_norm_inner_pow_eq_trace_symm_of_posSemidef hn
    (Matrix.posSemidef_abs A) k]
  let E := EuclideanSpace ℂ (Fin n)
  let L : E →ₗ[ℂ] E := A.toEuclideanLin
  obtain ⟨U, hU⟩ := L.exists_linearIsometryEquiv_eqOn_polarFactor rfl
  set B := CFC.abs A
  set P := CFC.sqrt B
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hP_sym : LinearMap.IsSymmetric P.toEuclideanLin :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP_psd.isHermitian
  have hPP : P * P = B := CFC.sqrt_mul_sqrt_self B (CFC.abs_nonneg A)
  have hopAbs : L.operatorAbs = B.toEuclideanLin := by
    refine (LinearMap.IsPositive.eq_operatorAbs
      (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.posSemidef_abs A)) ?_).symm
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same (p := 2),
      ← Matrix.toLpLin_mul_same (p := 2), Matrix.abs_mul_self]
  have hUL : ∀ z : E, U (B.toEuclideanLin z) = L z := fun z ↦ by
    have hz : L.operatorAbs z ∈ L.kerᗮ := by
      rw [← L.range_operatorAbs]
      exact ⟨z, rfl⟩
    calc U (B.toEuclideanLin z)
        = U (L.operatorAbs z) := by rw [hopAbs]
      _ = L.polarFactor (L.operatorAbs z) := hU hz
      _ = L z := L.polarFactor_operatorAbs_apply z
  let U_real : E ≃ₗᵢ[ℝ] E :=
    { U.symm.toLinearEquiv.restrictScalars ℝ with norm_map' := U.symm.norm_map }
  let φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map U_real fun x hx ↦ by simpa using hx
  let g : Metric.sphere (0 : E) 1 → ℝ := fun ξ ↦ ‖⟪ξ.val, B.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k)
  have hP_norm_sq : ∀ z : E, ‖P.toEuclideanLin z‖ ^ 2 = ‖⟪z, B.toEuclideanLin z⟫_ℂ‖ := fun z ↦ by
    have hinner : ((‖P.toEuclideanLin z‖ ^ 2 : ℝ) : ℂ) = ⟪z, B.toEuclideanLin z⟫_ℂ := by
      rw [ofReal_norm_sq_toEuclideanLin P z, hP_psd.isHermitian.eq, hPP]
    have hB_pos : LinearMap.IsPositive B.toEuclideanLin :=
      Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.posSemidef_abs A)
    have hre : ‖P.toEuclideanLin z‖ ^ 2 = RCLike.re ⟪z, B.toEuclideanLin z⟫_ℂ := by
      simpa only [Complex.ofReal_re, RCLike.re_to_complex] using congrArg Complex.re hinner
    have him : (⟪z, B.toEuclideanLin z⟫_ℂ).im = 0 := by
      rw [← hinner]; exact Complex.ofReal_im _
    have hnn : 0 ≤ RCLike.re ⟪z, B.toEuclideanLin z⟫_ℂ := by
      rw [← inner_conj_symm, RCLike.conj_re]; exact hB_pos.re_inner_nonneg_left z
    have hreal : ⟪z, B.toEuclideanLin z⟫_ℂ = (RCLike.re ⟪z, B.toEuclideanLin z⟫_ℂ : ℂ) :=
      Complex.ext rfl (by simp [him])
    rw [hre]
    conv_rhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  have hpt : ∀ ξ : Metric.sphere (0 : E) 1,
      ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ≤ (1 / 2 : ℝ) * (g (φ ξ) + g ξ) := fun ξ ↦ by
    have hinner_eq : ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ =
        ⟪P.toEuclideanLin (φ ξ).val, P.toEuclideanLin ξ.val⟫_ℂ := by
      have hBPP : B.toEuclideanLin ξ.val = P.toEuclideanLin (P.toEuclideanLin ξ.val) := by
        rw [← hPP]
        change (P * P).toLpLin 2 2 ξ.val = _
        rw [Matrix.toLpLin_mul_same (p := 2)]; rfl
      calc ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ
          = ⟪U (U.symm ξ.val), U (B.toEuclideanLin ξ.val)⟫_ℂ := by
              rw [U.apply_symm_apply, hUL ξ.val]
        _ = ⟪(φ ξ).val, P.toEuclideanLin (P.toEuclideanLin ξ.val)⟫_ℂ := by
              rw [U.inner_map_map, hBPP]; rfl
        _ = ⟪P.toEuclideanLin (φ ξ).val, P.toEuclideanLin ξ.val⟫_ℂ :=
              (hP_sym (φ ξ).val (P.toEuclideanLin ξ.val)).symm
    have hcs : ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ 2 ≤
        ‖⟪(φ ξ).val, B.toEuclideanLin (φ ξ).val⟫_ℂ‖ * ‖⟪ξ.val, B.toEuclideanLin ξ.val⟫_ℂ‖ := by
      rw [hinner_eq, ← hP_norm_sq (φ ξ).val, ← hP_norm_sq ξ.val, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    have hpow : ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ≤
        ‖⟪(φ ξ).val, B.toEuclideanLin (φ ξ).val⟫_ℂ‖ ^ k *
          ‖⟪ξ.val, B.toEuclideanLin ξ.val⟫_ℂ‖ ^ k := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hcs k
    have h2 := two_mul_le_add_sq (‖⟪(φ ξ).val, B.toEuclideanLin (φ ξ).val⟫_ℂ‖ ^ k)
      (‖⟪ξ.val, B.toEuclideanLin ξ.val⟫_ℂ‖ ^ k)
    have hg1 : (‖⟪(φ ξ).val, B.toEuclideanLin (φ ξ).val⟫_ℂ‖ ^ k) ^ 2 = g (φ ξ) := by
      dsimp only [g]; rw [← pow_mul, mul_comm k 2]
    have hg2 : (‖⟪ξ.val, B.toEuclideanLin ξ.val⟫_ℂ‖ ^ k) ^ 2 = g ξ := by
      dsimp only [g]; rw [← pow_mul, mul_comm k 2]
    rw [hg1, hg2] at h2
    exact hpow.trans (by linarith)
  have hg_cont : Continuous g :=
    Continuous.pow (continuous_norm.comp (Continuous.inner continuous_subtypeVal
      (B.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtypeVal))) (2 * k)
  have hφ_cont : Continuous φ := U_real.continuous.subtype_map _
  have hint_g : Integrable g (complexSphereMeasure n) :=
    integrable_of_continuous_complexSphere hg_cont
  have hint_gφ : Integrable (fun ξ ↦ g (φ ξ)) (complexSphereMeasure n) :=
    integrable_of_continuous_complexSphere (hg_cont.comp hφ_cont)
  have hint_inv : ∫ ξ, g (φ ξ) ∂(complexSphereMeasure n) = ∫ ξ, g ξ ∂(complexSphereMeasure n) := by
    conv_rhs => rw [← map_linearIsometryEquiv_complexSphereMeasure n U_real]
    exact (integral_map hφ_cont.aemeasurable hg_cont.aestronglyMeasurable).symm
  calc ∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n)
      ≤ ∫ ξ, (1 / 2 : ℝ) * (g (φ ξ) + g ξ) ∂(complexSphereMeasure n) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ ↦ pow_nonneg (norm_nonneg _) _)
          ((hint_gφ.add hint_g).const_mul (1 / 2 : ℝ)) (Filter.Eventually.of_forall hpt)
    _ = (1 / 2 : ℝ) *
          (∫ ξ, g (φ ξ) ∂(complexSphereMeasure n) + ∫ ξ, g ξ ∂(complexSphereMeasure n)) := by
        rw [integral_const_mul, integral_add hint_gφ hint_g]
    _ = ∫ ξ, g ξ ∂(complexSphereMeasure n) := by rw [hint_inv]; ring

end MeasureTheory

/-! ### 2. Matrix / Operator Schatten Bridge and Symmetric-Power Moment Upper Bounds -/

namespace Matrix

/-- Power identity `(Matrix.schattenNorm p A) ^ p = Re Tr(|A|^p)` for `p > 0` over any `RCLike`
scalar field. -/
theorem schattenNorm_rpow_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    (Matrix.schattenNorm p A) ^ p = RCLike.re (((CFC.abs A) ^ p).trace) := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow p A, one_div]
  refine Real.rpow_inv_rpow ?_ hp.ne'
  rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg A), (Matrix.isHermitian_abs A).trace_cfc, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [RCLike.ofReal_re]
  exact Real.rpow_nonneg ((Matrix.posSemidef_abs A).eigenvalues_nonneg i) p

/-- Identification of `Matrix.schattenNorm p A` with
`ContinuousLinearMap.schattenNorm p (Matrix.toEuclideanCLM A)` on square complex matrices. -/
theorem schattenNorm_eq_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (A : Matrix n n ℂ) :
    Matrix.schattenNorm p A =
      ContinuousLinearMap.schattenNorm p ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A) := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow p A, ContinuousLinearMap.schattenNorm_def, one_div]
  congr 2
  have hclm_eq (X : Matrix n n ℂ) :
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) X = X.toEuclideanLin.toContinuousLinearMap :=
    ContinuousLinearMap.coe_inj.mp (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin X)
  have hclm_nonneg : 0 ≤ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (CFC.abs A) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, hclm_eq,
      LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]
    exact Matrix.posSemidef_abs A
  have habs : CFC.abs ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A) =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (CFC.abs A) := by
    refine CFC.sqrt_unique ?_ hclm_nonneg
    rw [← map_star, ← map_mul, ← map_mul]
    congr 1
    exact Matrix.abs_mul_self A
  have hrpow : (CFC.abs ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A)) ^ p =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) ((CFC.abs A) ^ p) := by
    rw [habs, CFC.rpow_eq_cfc_real (CFC.abs_nonneg A), CFC.rpow_eq_cfc_real hclm_nonneg]
    let φℝ : Matrix n n ℂ ≃ₐ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.restrictScalars ℝ
    have hspec : spectrum ℝ ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (CFC.abs A)) =
        spectrum ℝ (CFC.abs A) := AlgEquiv.spectrum_eq φℝ (CFC.abs A)
    have hcont_clm : Continuous
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toStarAlgHom :
          Matrix n n ℂ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toStarAlgHom.toAlgHom.toLinearMap
    have hA_sa : IsSelfAdjoint (CFC.abs A) := (Matrix.isHermitian_abs A).isSelfAdjoint
    have hclm_sa : IsSelfAdjoint ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (CFC.abs A)) :=
      hA_sa.map (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toStarAlgHom
    by_cases hf : ContinuousOn (fun x : ℝ ↦ x ^ p) (spectrum ℝ (CFC.abs A))
    · exact ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toStarAlgHom.map_cfc
        (fun x : ℝ ↦ x ^ p) (CFC.abs A) hf hcont_clm hA_sa hclm_sa).symm
    · have hf' : ¬ContinuousOn (fun x : ℝ ↦ x ^ p)
          (spectrum ℝ ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (CFC.abs A))) := by
        simpa only [hspec] using hf
      rw [cfc_apply_of_not_continuousOn (CFC.abs A) hf,
        cfc_apply_of_not_continuousOn _ hf', map_zero]
  rw [hrpow, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.trace_toLin_eq ((CFC.abs A) ^ p) (EuclideanSpace.basisFun n ℂ).toBasis).symm

end Matrix

namespace SymmetricPower

/-- **Schatten-`p` upper bound on symmetric tensor powers.** For any `A : Matrix (Fin n) (Fin n) ℂ`,
`k : ℕ`, and `1 ≤ p`, `‖\vee^k A‖_p ≤ ‖A‖_1^k`. -/
theorem schattenNorm_map_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    {p : ℝ} (hp : 1 ≤ p) :
    ContinuousLinearMap.schattenNorm p
        (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap ≤
      (Matrix.schattenNorm 1 A) ^ k := by
  refine (ContinuousLinearMap.schattenNorm_le_schattenNorm_one _ hp).trans ?_
  rw [ContinuousLinearMap.schattenNorm_def, inv_one, Real.rpow_one,
    CFC.rpow_one _ (CFC.abs_nonneg _), coe_abs_map_eq_map_abs]
  have hB_psd : (CFC.abs A).PosSemidef := Matrix.posSemidef_abs A
  have hBh : (CFC.abs A).IsHermitian := hB_psd.isHermitian
  let b := hBh.eigenvectorBasis.toBasis
  let B_sym := basisOf b (Fin k)
  let ev : Fin n → ℝ := hBh.eigenvalues
  have hBeig : ∀ i : Fin n, (CFC.abs A).toEuclideanLin (b i) = (ev i : ℂ) • b i := fun i ↦ by
    change WithLp.toLp 2 ((CFC.abs A) *ᵥ ⇑(hBh.eigenvectorBasis i)) =
      (hBh.eigenvalues i : ℂ) • hBh.eigenvectorBasis i
    rw [hBh.mulVec_eigenvectorBasis i]
    ext j; simp [Complex.real_smul]
  have htr_sym : LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
      (map (ι := Fin k) (CFC.abs A).toEuclideanLin) =
      ((∑ s : Sym (Fin n) (Fintype.card (Fin k)),
        ((s : Multiset (Fin n)).map ev).prod : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B_sym, Matrix.trace]
    have hdiag : ∀ s : Sym (Fin n) (Fintype.card (Fin k)),
        (LinearMap.toMatrix B_sym B_sym (map (ι := Fin k) (CFC.abs A).toEuclideanLin)) s s =
          (((s : Multiset (Fin n)).map ev).prod : ℂ) := fun s ↦ by
      rw [LinearMap.toMatrix_apply,
        map_basisOf_of_apply b (Fin k) (CFC.abs A).toEuclideanLin (fun i ↦ (ev i : ℂ)) hBeig s,
        map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
      simpa [Function.comp_def] using
        (map_multiset_prod (algebraMap ℝ ℂ) ((s : Multiset (Fin n)).map ev)).symm
    simp_rw [Matrix.diag_apply, hdiag, ← Complex.ofReal_sum]
  rw [htr_sym]
  refine (RCLike.ofReal_re _).trans_le ?_
  have hpow_eq : (Matrix.schattenNorm 1 A) ^ k = ∑ f : Fin k → Fin n, ∏ j : Fin k, ev (f j) := by
    have htr1 : Matrix.schattenNorm 1 A = ∑ i : Fin n, ev i := by
      have h1 := Matrix.schattenNorm_rpow_eq (p := 1) zero_lt_one A
      rw [Real.rpow_one, CFC.rpow_one (a := CFC.abs A) (CFC.abs_nonneg A),
        ← cfc_id' ℝ (CFC.abs A) hBh.isSelfAdjoint, hBh.trace_cfc, map_sum] at h1
      simpa [ev] using h1
    rw [htr1, Fintype.sum_pow ev k]
  rw [hpow_eq, ← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → Fin n)) Sym.ofFintype]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hconst : ∀ f ∈ (Finset.univ : Finset (Fin k → Fin n)).filter (fun f ↦ Sym.ofFintype f = s),
      (∏ j : Fin k, ev (f j)) = ((s : Multiset (Fin n)).map ev).prod := fun f hf ↦ by
    rw [← (Finset.mem_filter.mp hf).2, Sym.coe_ofFintype, Multiset.map_map]; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨f0, hf0⟩ := Sym.ofFintype_surjective s
  have hcard_pos : 1 ≤ ((Finset.univ : Finset (Fin k → Fin n)).filter
      (fun f ↦ Sym.ofFintype f = s)).card :=
    Finset.card_pos.mpr ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩⟩
  have hprod_nn : 0 ≤ ((s : Multiset (Fin n)).map ev).prod :=
    Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact hB_psd.eigenvalues_nonneg i
  exact le_mul_of_one_le_left hprod_nn (by exact_mod_cast hcard_pos)

/-- **Spherical expectation identity for symmetric-power Schatten `p`-powers.** For `0 < n`,
`A : Matrix (Fin n) (Fin n) ℂ`, `k : ℕ`, and `p : ℝ`,
`Re tr(|\vee^k A|^p) = \binom{n + k - 1}{k} ∫ (Re ⟪ξ, |A|^p ξ⟫)^k dσ(ξ)`. -/
theorem trace_abs_map_rpow_eq_integral {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (p : ℝ) :
    RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (((CFC.abs (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap) ^ p :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))) =
      (Nat.choose (n + k - 1) k : ℝ) *
        ∫ ξ, (RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ k
          ∂(complexSphereMeasure n) := by
  rw [abs_map_eq_map_abs A k, coe_rpow_map_eq_map_rpow (CFC.abs_nonneg A) k p]
  have hpos : LinearMap.IsPositive ((CFC.abs A) ^ p).toEuclideanLin :=
    Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.posSemidef_rpow (CFC.abs A) p)
  have hint_eq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (((RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ k : ℝ) : ℂ)) =
      fun ξ ↦ ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ ^ k := by
    ext ξ
    have hconj : starRingEnd ℂ ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ =
        ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ := by
      rw [inner_conj_symm]; exact hpos.isSymmetric ξ.val ξ.val
    have him : (⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp hconj
    have hreal : ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ =
        (RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ : ℂ) :=
      Complex.ext rfl (by simp [him])
    rw [hreal, Complex.ofReal_pow]; simp
  have hray := integral_complexSphere_rayleigh_pow_eq_trace_symm hn ((CFC.abs A) ^ p) k
  have hchoose_ne : (Nat.choose (n + k - 1) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hmul : LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
      (map (ι := Fin k) ((CFC.abs A) ^ p).toEuclideanLin) =
      (Nat.choose (n + k - 1) k : ℂ) *
        ∫ ξ, ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ ^ k
          ∂(complexSphereMeasure n) := by
    rw [hray, ← mul_assoc, mul_inv_cancel₀ hchoose_ne, one_mul]
  have hre := congrArg Complex.re hmul
  rw [← hint_eq, integral_complex_ofReal] at hre
  change (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
      (map (ι := Fin k) ((CFC.abs A) ^ p).toEuclideanLin)).re = _
  rw [hre, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.ofReal_re]

/-- **Exact Hilbert–Schmidt (`p = 2`) spherical moment identity.** For `0 < n`,
`A : Matrix (Fin n) (Fin n) ℂ`, and `k : ℕ`,
`‖\vee^k A‖_2^2 = \binom{n + k - 1}{k} ∫ ‖Aξ‖_2^{2k} dσ(ξ)`. -/
theorem schattenNorm_map_two_sq_eq_integral {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ContinuousLinearMap.schattenNorm 2
        (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap ^ 2 =
      (Nat.choose (n + k - 1) k : ℝ) *
        ∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n) := by
  have hrpow : (ContinuousLinearMap.schattenNorm 2
      (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap) ^ (2 : ℝ) =
      ContinuousLinearMap.schattenNorm 2
        (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap ^ 2 := Real.rpow_two _
  rw [← hrpow, ContinuousLinearMap.schattenNorm_rpow_eq (by norm_num),
    trace_abs_map_rpow_eq_integral hn A k 2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have habs2 : (CFC.abs A) ^ (2 : ℝ) = Aᴴ * A := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, CFC.rpow_natCast (CFC.abs A) 2 (CFC.abs_nonneg A), sq, CFC.abs_mul_abs A]; rfl
  rw [habs2]
  have hre := congrArg Complex.re (ofReal_norm_sq_toEuclideanLin A ξ.val)
  change (‖A.toEuclideanLin ξ.val‖ ^ 2 : ℝ) =
    RCLike.re ⟪ξ.val, (Aᴴ * A).toEuclideanLin ξ.val⟫_ℂ at hre
  rw [← hre, pow_mul]

private lemma re_inner_abs_rpow_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ k ≤
      (‖A.toEuclideanLin ξ.val‖ ^ (2 * k)) ^ (p / 2) := by
  set B := CFC.abs A
  have hB_psd : B.PosSemidef := Matrix.posSemidef_abs A
  have hBh : B.IsHermitian := hB_psd.isHermitian
  set e := hBh.eigenvectorBasis
  set σ : Fin n → ℝ := hBh.eigenvalues
  have hBeig : ∀ i : Fin n, B.toEuclideanLin (e i) = (σ i : ℂ) • e i := fun i ↦ by
    change WithLp.toLp 2 (B *ᵥ ⇑(hBh.eigenvectorBasis i)) =
      (hBh.eigenvalues i : ℂ) • hBh.eigenvectorBasis i
    rw [hBh.mulVec_eigenvectorBasis i]; ext j; simp [Complex.real_smul]
  have hBrpow_eig : ∀ i : Fin n,
      (B ^ p).toEuclideanLin (e i) = ((σ i ^ p : ℝ) : ℂ) • e i := fun i ↦ by
    rw [CFC.rpow_eq_cfc_real hB_psd.nonneg]
    exact hBh.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ p) (hBeig i)
  have hre_Bp : RCLike.re ⟪ξ.val, (B ^ p).toEuclideanLin ξ.val⟫_ℂ =
      ∑ i : Fin n, ‖⟪e i, ξ.val⟫_ℂ‖ ^ 2 * (σ i ^ 2) ^ (p / 2) := by
    have hsym : RCLike.re ⟪ξ.val, (B ^ p).toEuclideanLin ξ.val⟫_ℂ =
        RCLike.re ⟪(B ^ p).toEuclideanLin ξ.val, ξ.val⟫_ℂ := by
      rw [← inner_conj_symm]; exact (RCLike.conj_re _).symm
    rw [hsym, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ e hBrpow_eig ξ.val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e.repr_apply_apply, mul_comm]
    congr 1
    rw [← Real.rpow_natCast (σ i) 2, ← Real.rpow_mul (hB_psd.eigenvalues_nonneg i),
      show ((2 : ℕ) : ℝ) * (p / 2) = p by ring]
    rfl
  have hnorm_sq : ‖A.toEuclideanLin ξ.val‖ ^ 2 =
      ∑ i : Fin n, ‖⟪e i, ξ.val⟫_ℂ‖ ^ 2 * σ i ^ 2 := by
    rw [← Matrix.norm_toEuclideanLin_abs A ξ.val]
    have hB2 : ‖B.toEuclideanLin ξ.val‖ ^ 2 =
        RCLike.re ⟪(B ^ (2 : ℕ)).toEuclideanLin ξ.val, ξ.val⟫_ℂ := by
      have hsq : B ^ 2 = Bᴴ * B := by rw [sq, hBh.eq]
      rw [hsq]
      have hre := congrArg Complex.re (ofReal_norm_sq_toEuclideanLin B ξ.val)
      change (‖B.toEuclideanLin ξ.val‖ ^ 2 : ℝ) =
        RCLike.re ⟪ξ.val, (Bᴴ * B).toEuclideanLin ξ.val⟫_ℂ at hre
      rw [← inner_conj_symm] at hre
      exact hre.trans (RCLike.conj_re _).symm
    have hB2_lin : (B ^ 2).toEuclideanLin = B.toEuclideanLin ∘ₗ B.toEuclideanLin := by
      rw [sq]; simpa only [Matrix.toEuclideanLin] using Matrix.toLpLin_mul_same (p := 2) B B
    have hB2_eig : ∀ i : Fin n,
        (B ^ 2).toEuclideanLin (e i) = ((σ i ^ 2 : ℝ) : ℂ) • e i := fun i ↦ by
      rw [hB2_lin, LinearMap.comp_apply, hBeig i, map_smul, hBeig i, smul_smul,
        ← Complex.ofReal_mul, ← sq]
    rw [hB2, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ e hB2_eig ξ.val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e.repr_apply_apply]; exact mul_comm _ _
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (p / 2)) :=
    Real.concaveOn_rpow (by linarith) (by linarith)
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), ‖⟪e i, ξ.val⟫_ℂ‖ ^ 2 = 1 := by
    rw [e.sum_sq_norm_inner_right ξ.val, mem_sphere_zero_iff_norm.mp ξ.property, one_pow]
  have hjensen := hconc.le_map_sum (fun i _ ↦ sq_nonneg _) hw_sum (fun i _ ↦ sq_nonneg (σ i))
  simp only [smul_eq_mul, ← hre_Bp, ← hnorm_sq] at hjensen
  have hre_nonneg : 0 ≤ RCLike.re ⟪ξ.val, (B ^ p).toEuclideanLin ξ.val⟫_ℂ := by
    rw [hre_Bp]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)
  have hpow_k : (RCLike.re ⟪ξ.val, (B ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ k ≤
      ((‖A.toEuclideanLin ξ.val‖ ^ 2) ^ (p / 2)) ^ k := pow_le_pow_left₀ hre_nonneg hjensen k
  have hpow_eq : ((‖A.toEuclideanLin ξ.val‖ ^ 2) ^ (p / 2)) ^ k =
      (‖A.toEuclideanLin ξ.val‖ ^ (2 * k)) ^ (p / 2) := by
    rw [← Real.rpow_natCast ((‖A.toEuclideanLin ξ.val‖ ^ 2) ^ (p / 2)) k,
      ← Real.rpow_mul (sq_nonneg _), ← Real.rpow_natCast (‖A.toEuclideanLin ξ.val‖) 2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast (‖A.toEuclideanLin ξ.val‖) (2 * k),
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  exact hpow_k.trans_eq hpow_eq

/-- **Schatten-`p` trace-power spherical moment bound (`1 ≤ p ≤ 2`).** For `0 < n`,
`A : Matrix (Fin n) (Fin n) ℂ`, `k : ℕ`, `1 ≤ p`, and `p ≤ 2`,
`Re tr(|\vee^k A|^p) ≤ \binom{n + k - 1}{k} (∫ ‖Aξ‖_2^{2k} dσ(ξ))^{p/2}`. -/
theorem trace_abs_map_rpow_le_of_one_le_of_le_two {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (((CFC.abs (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap) ^ p :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))) ≤
      (Nat.choose (n + k - 1) k : ℝ) *
        (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (p / 2) := by
  have hprob : IsProbabilityMeasure (complexSphereMeasure n) :=
    isProbabilityMeasure_complexSphereMeasure hn
  rw [trace_abs_map_rpow_eq_integral hn A k p]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hcontA : Continuous
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖A.toEuclideanLin ξ.val‖ ^ (2 * k)) :=
    Continuous.pow (continuous_norm.comp
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtypeVal)) (2 * k)
  have hintA : Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖A.toEuclideanLin ξ.val‖ ^ (2 * k)) (complexSphereMeasure n) :=
    MeasureTheory.integrable_of_continuous_complexSphere hcontA
  have hintArpow : Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (‖A.toEuclideanLin ξ.val‖ ^ (2 * k)) ^ (p / 2)) (complexSphereMeasure n) :=
    MeasureTheory.integrable_of_continuous_complexSphere
      (hcontA.rpow continuous_const fun _ ↦ Or.inr (by linarith))
  have hnonneg_lhs : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      0 ≤ (RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ k := fun ξ ↦ by
    have hpos : LinearMap.IsPositive ((CFC.abs A) ^ p).toEuclideanLin :=
      Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.posSemidef_rpow (CFC.abs A) p)
    have hnonneg : 0 ≤ RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ := by
      rw [← inner_conj_symm, RCLike.conj_re]; exact hpos.re_inner_nonneg_left ξ.val
    exact pow_nonneg hnonneg k
  have hint_le : (∫ ξ, (RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ k
      ∂(complexSphereMeasure n)) ≤
      ∫ ξ, (‖A.toEuclideanLin ξ.val‖ ^ (2 * k)) ^ (p / 2) ∂(complexSphereMeasure n) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hnonneg_lhs) hintArpow
      (Filter.Eventually.of_forall (re_inner_abs_rpow_pow_le A k hp1 hp2))
  have hconc_int : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (p / 2)) :=
    Real.concaveOn_rpow (by linarith) (by linarith)
  have hcont_g : ContinuousOn (fun t : ℝ ↦ t ^ (p / 2)) (Set.Ici (0 : ℝ)) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)
  have hjensen_int := @ConcaveOn.le_map_integral
    (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) ℝ _ _ _ _
    (complexSphereMeasure n) (Set.Ici (0 : ℝ))
    (fun ξ ↦ ‖A.toEuclideanLin ξ.val‖ ^ (2 * k)) (fun t : ℝ ↦ t ^ (p / 2)) hprob
    hconc_int hcont_g isClosed_Ici
    (Filter.Eventually.of_forall fun ξ ↦ pow_nonneg (norm_nonneg (A.toEuclideanLin ξ.val)) (2 * k))
    hintA hintArpow
  exact hint_le.trans hjensen_int

private lemma clm_re_trace_abs_rpow_le_two_sq_rpow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) {p : ℝ} (hp2 : 2 ≤ p) :
    RCLike.re (LinearMap.trace ℂ H (((CFC.abs T) ^ p : H →L[ℂ] H) : H →ₗ[ℂ] H)) ≤
      (ContinuousLinearMap.schattenNorm 2 T ^ 2) ^ (p / 2) := by
  let P := (CFC.abs T) ^ (2 : ℝ)
  have hP_nonneg : 0 ≤ P := CFC.rpow_nonneg
  have hP_rpow : (CFC.abs T) ^ p = P ^ (p / 2) := by
    rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg T), CFC.rpow_eq_cfc_real hP_nonneg]
    dsimp only [P]
    rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg T),
      ← cfc_comp (fun x : ℝ ↦ x ^ (p / 2)) (fun x : ℝ ↦ x ^ (2 : ℝ)) (CFC.abs T)]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (CFC.abs_nonneg T) ht
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul ht0, show (2 : ℝ) * (p / 2) = p by ring]
  have htr_le := ContinuousLinearMap.re_trace_rpow_le hP_nonneg (by linarith : 1 ≤ p / 2)
  have hP_tr : RCLike.re (LinearMap.trace ℂ H (P : H →ₗ[ℂ] H)) =
      ContinuousLinearMap.schattenNorm 2 T ^ 2 := by
    rw [← Real.rpow_two (ContinuousLinearMap.schattenNorm 2 T),
      ContinuousLinearMap.schattenNorm_rpow_eq (by norm_num)]
  rw [hP_tr] at htr_le
  rw [hP_rpow]
  exact htr_le

/-- **Schatten-`p` trace-power spherical moment bound (`2 ≤ p`).** For `0 < n`,
`A : Matrix (Fin n) (Fin n) ℂ`, `k : ℕ`, and `2 ≤ p`,
`Re tr(|\vee^k A|^p) ≤ \binom{n+k-1}{k}^{p/2} (∫ ‖Aξ‖_2^{2k} dσ(ξ))^{p/2}`. -/
theorem trace_abs_map_rpow_le_of_two_le {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) {p : ℝ} (hp2 : 2 ≤ p) :
    RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (((CFC.abs (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap) ^ p :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))) ≤
      (Nat.choose (n + k - 1) k : ℝ) ^ (p / 2) *
        (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (p / 2) := by
  have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :=
    Module.Basis.finiteDimensional_of_finite (symStdBasis ℂ (Fin k) (EuclideanSpace ℂ (Fin n)))
  have hle := clm_re_trace_abs_rpow_le_two_sq_rpow
    (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap hp2
  rw [schattenNorm_map_two_sq_eq_integral hn A k,
    Real.mul_rpow (Nat.cast_nonneg _) (integral_nonneg fun ξ ↦ pow_nonneg (norm_nonneg _) _)] at hle
  exact hle

/-- **Schatten-`p` spherical moment upper bound.** For `0 < n`, `A : Matrix (Fin n) (Fin n) ℂ`,
`k : ℕ`, and `1 ≤ p`,
`‖\vee^k A‖_p ≤ \binom{n + k - 1}{k}^{\max(p^{-1}, 1/2)} (∫ ‖Aξ‖_2^{2k} dσ(ξ))^{1/2}`. -/
theorem schattenNorm_map_le_integral {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ContinuousLinearMap.schattenNorm p
        (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap ≤
      (Nat.choose (n + k - 1) k : ℝ) ^ max p⁻¹ (1 / 2) *
        (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (1 / 2 : ℝ) := by
  have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :=
    Module.Basis.finiteDimensional_of_finite (symStdBasis ℂ (Fin k) (EuclideanSpace ℂ (Fin n)))
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hint_nonneg : 0 ≤ ∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n) :=
    integral_nonneg fun ξ ↦ pow_nonneg (norm_nonneg _) _
  let T := (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap
  have hT_trace_nn :
      0 ≤ RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (((CFC.abs T) ^ p : Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ]
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))) := by
    rw [← T.schattenNorm_rpow_eq hp_pos]
    exact Real.rpow_nonneg (T.schattenNorm_nonneg p) p
  change ContinuousLinearMap.schattenNorm p T ≤ _
  rw [ContinuousLinearMap.schattenNorm_def]
  rcases le_total p 2 with hp2 | hp2
  · have hmax : max p⁻¹ (1 / 2) = p⁻¹ := max_eq_left (by rw [one_div]; exact inv_anti₀ hp_pos hp2)
    rw [hmax]
    have hle := trace_abs_map_rpow_le_of_one_le_of_le_two hn A k hp hp2
    calc (RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
            (((CFC.abs T) ^ p : Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ]
              Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
              Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
              Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))))) ^ p⁻¹
        ≤ ((Nat.choose (n + k - 1) k : ℝ) *
            (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (p / 2)) ^ p⁻¹ :=
          Real.rpow_le_rpow hT_trace_nn hle (inv_pos.mpr hp_pos).le
      _ = (Nat.choose (n + k - 1) k : ℝ) ^ p⁻¹ *
            ((∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (p / 2)) ^
              p⁻¹ :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hint_nonneg _)
      _ = (Nat.choose (n + k - 1) k : ℝ) ^ p⁻¹ *
            (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^
              (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hint_nonneg]; congr 2; field_simp
  · have hmax : max p⁻¹ (1 / 2) = 1 / 2 :=
      max_eq_right (by rw [one_div]; exact inv_anti₀ (by norm_num) hp2)
    rw [hmax]
    have hle := trace_abs_map_rpow_le_of_two_le hn A k hp2
    calc (RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
            (((CFC.abs T) ^ p : Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ]
              Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
              Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
              Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))))) ^ p⁻¹
        ≤ ((Nat.choose (n + k - 1) k : ℝ) ^ (p / 2) *
            (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (p / 2)) ^ p⁻¹ :=
          Real.rpow_le_rpow hT_trace_nn hle (inv_pos.mpr hp_pos).le
      _ = ((Nat.choose (n + k - 1) k : ℝ) ^ (p / 2)) ^ p⁻¹ *
            ((∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (p / 2)) ^
              p⁻¹ :=
          Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hint_nonneg _)
      _ = (Nat.choose (n + k - 1) k : ℝ) ^ (1 / 2 : ℝ) *
            (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^
              (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul hint_nonneg]
          have hdiv : p / 2 * p⁻¹ = 1 / 2 := by field_simp
          rw [hdiv]

/-- **Spherical moment upper bound for `TauCeti.UnitarilyInvariantSeminorm.schatten`.** For
`0 < n`, `A : Matrix (Fin n) (Fin n) ℂ`, `k : ℕ`, and `1 ≤ p < ∞`,
`‖\vee^k A‖_p ≤ \binom{n + k - 1}{k}^{\max(p^{-1}, 1/2)} (∫ ‖Aξ‖_2^{2k} dσ(ξ))^{1/2}`. -/
theorem tauCeti_schatten_map_le_integral {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :=
      Module.Basis.finiteDimensional_of_finite (symStdBasis ℂ (Fin k) (EuclideanSpace ℂ (Fin n)))
    TauCeti.UnitarilyInvariantSeminorm.schatten ℂ
        (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) p
        (map (ι := Fin k) A.toEuclideanLin) ≤
      (Nat.choose (n + k - 1) k : ℝ) ^ max p.toReal⁻¹ (1 / 2) *
        (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^ (1 / 2 : ℝ) := by
  intro _
  have hp1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have h := ContinuousLinearMap.schattenNorm_eq_tauCeti_schatten (p := p) hp
    (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap
  change _ = TauCeti.UnitarilyInvariantSeminorm.schatten ℂ _ _ p
    (map (ι := Fin k) A.toEuclideanLin) at h
  rw [← h]
  exact schattenNorm_map_le_integral hn A k hp1

/-- **Trace-power spherical moment bound via `|A|`.** For `0 < n`, `A : Matrix (Fin n) (Fin n) ℂ`,
`k : ℕ`, and `1 ≤ p`,
`Re tr(|\vee^k A|^p) ≤ \binom{n + k - 1}{k}^p (∫ (Re ⟪ξ, |A|ξ⟫)^k dσ(ξ))^p`. -/
theorem trace_abs_map_rpow_le_integral_pow {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (((CFC.abs (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap) ^ p :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))) ≤
      (Nat.choose (n + k - 1) k : ℝ) ^ p *
        (∫ ξ, (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ k
          ∂(complexSphereMeasure n)) ^ p := by
  have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :=
    Module.Basis.finiteDimensional_of_finite (symStdBasis ℂ (Fin k) (EuclideanSpace ℂ (Fin n)))
  let T := (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap
  have h1 := ContinuousLinearMap.re_trace_rpow_le (CFC.abs_nonneg T) hp
  have h2 := trace_abs_map_rpow_eq_integral hn A k 1
  rw [CFC.rpow_one (CFC.abs A) (CFC.abs_nonneg A), CFC.rpow_one (CFC.abs T) (CFC.abs_nonneg T)]
    at h2
  rw [h2, Real.mul_rpow (Nat.cast_nonneg _) (integral_nonneg fun ξ ↦ ?_)] at h1
  · exact h1
  · have hpos : LinearMap.IsPositive (CFC.abs A).toEuclideanLin :=
      Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.posSemidef_abs A)
    have hnonneg : 0 ≤ RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ := by
      rw [← inner_conj_symm, RCLike.conj_re]
      exact hpos.re_inner_nonneg_left ξ.val
    exact pow_nonneg hnonneg k

end SymmetricPower

end
