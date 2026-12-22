/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Hilbert Structure, Derivative Reproducing Kernels, and Projection on $A_\alpha^2(\mathbb{D})$

Equips `Complex.DiskWeightedBergmanSpace 2 α` ($A_\alpha^2(\mathbb{D})$) with its diamond-free
Hilbert space structure induced by `DiskWeightedBergmanSpace.toLpTwo α` into
`Lp ℂ 2 (weightedDiskAreaMeasure α)`, proves exact monomial orthogonality and norm identities for
$\alpha > -1$, constructs the orthonormal Hilbert basis
`Complex.DiskWeightedBergmanSpace.orthonormalBasis`, establishes the weighted Bergman reproducing
kernels `Complex.weightedBergmanKernel` and higher-derivative reproducing kernels
`Complex.weightedBergmanDerivKernel` with their reproducing identities, and defines the closed
weighted Bergman subspace `Complex.weightedBergmanSubmodule` and orthogonal projection
`Complex.weightedBergmanProj` / `Complex.weightedBergmanProjSpace`.

## Main declarations

* `Complex.DiskWeightedBergmanSpace.toLpTwo`,
  `Complex.DiskWeightedBergmanSpace.instInnerProductSpace`,
  `Complex.DiskWeightedBergmanSpace.norm_monomial_two_sq`,
  `Complex.DiskWeightedBergmanSpace.inner_monomial_monomial`,
  `Complex.DiskWeightedBergmanSpace.orthonormalBasis`,
  `Complex.DiskWeightedBergmanSpace.orthonormalBasis_repr_apply`.
* `Complex.one_sub_mul_mem_slitPlane_of_norm_lt_one`, `Complex.iteratedDeriv_one_sub_mul_cpow`,
  `Complex.weightedBergmanKernel`, `Complex.weightedBergmanKernel_conj_symm`,
  `Complex.weightedBergmanDerivKernel`,
  `Complex.DiskWeightedBergmanSpace.reproducingKernel`,
  `Complex.DiskWeightedBergmanSpace.derivReproducingKernel`,
  `Complex.DiskWeightedBergmanSpace.inner_reproducingKernel`,
  `Complex.DiskWeightedBergmanSpace.inner_derivReproducingKernel`,
  `Complex.DiskWeightedBergmanSpace.reproducingKernel_eq_toDual_symm`,
  `Complex.DiskWeightedBergmanSpace.norm_reproducingKernel_sq`,
  `Complex.DiskWeightedBergmanSpace.hasSum_reproducingKernel`.
* `Complex.weightedBergmanSubmodule`, `Complex.isClosed_weightedBergmanSubmodule`,
  `Complex.weightedBergmanProj`, `Complex.weightedBergmanProjSpace`,
  `Complex.weightedBergmanProj_idempotent`, `Complex.weightedBergmanProj_isSelfAdjoint`,
  `Complex.norm_weightedBergmanProj`, `Complex.weightedBergmanProjSpace_apply_of_mem`,
  `Complex.weightedBergmanProj_ae_eq_integral`.

## References

* Aakriti Sharma, *Complex symmetric generalized product type operators on weighted Bergman
  spaces*, arXiv:2606.25633 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal Real

namespace Complex

namespace DiskWeightedBergmanSpace

/-! ### Bridge to `Lp ℂ 2 (weightedDiskAreaMeasure α)` and Hilbert Structure -/

section LpTwoBridge

/-- `NormedAddCommGroup` structure on `DiskWeightedBergmanSpace 2 α`. -/
instance instNormedAddCommGroupTwo (α : ℝ) :
    NormedAddCommGroup (DiskWeightedBergmanSpace 2 α) :=
  @instNormedAddCommGroup 2 α ⟨by norm_num⟩

/-- Complex `NormedSpace` structure on `DiskWeightedBergmanSpace 2 α`. -/
instance instNormedSpaceTwo (α : ℝ) :
    NormedSpace ℂ (DiskWeightedBergmanSpace 2 α) :=
  @instNormedSpace 2 α ⟨by norm_num⟩

/-- Real `NormedSpace` structure on `DiskWeightedBergmanSpace 2 α`. -/
instance instNormedSpaceRealTwo (α : ℝ) :
    NormedSpace ℝ (DiskWeightedBergmanSpace 2 α) :=
  @instNormedSpaceReal 2 α ⟨by norm_num⟩

/-- `DiskWeightedBergmanSpace 2 α` ($\alpha > -1$) is a complete normed space. -/
instance instCompleteSpaceTwo (α : ℝ) [Fact (-1 < α)] :
    CompleteSpace (DiskWeightedBergmanSpace 2 α) :=
  @instCompleteSpace 2 α ⟨by norm_num⟩ _

local instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

/-- Every element of `DiskWeightedBergmanSpace 2 α` lies in
`MemLp _ 2 (weightedDiskAreaMeasure α)`. -/
theorem memLp_two {α : ℝ} (f : DiskWeightedBergmanSpace 2 α) :
    MemLp (f : ℂ → ℂ) 2 (weightedDiskAreaMeasure α) := by simpa [ENNReal.ofReal_ofNat] using f.memLp

/-- Canonical linear isometry embedding `DiskWeightedBergmanSpace 2 α` into
`Lp ℂ 2 (weightedDiskAreaMeasure α)`. -/
def toLpTwo (α : ℝ) : DiskWeightedBergmanSpace 2 α →ₗᵢ[ℂ] Lp ℂ 2 (weightedDiskAreaMeasure α) where
  toFun f := (memLp_two f).toLp f
  map_add' f g := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_two (f + g)),
      Lp.coeFn_add ((memLp_two f).toLp f) ((memLp_two g).toLp g),
      MemLp.coeFn_toLp (memLp_two f), MemLp.coeFn_toLp (memLp_two g)] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_two (c • f)),
      Lp.coeFn_smul c ((memLp_two f).toLp f), MemLp.coeFn_toLp (memLp_two f)] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl
  norm_map' f := by
    change ‖(memLp_two f).toLp f‖ = ‖f‖
    rw [Lp.norm_toLp (f : ℂ → ℂ) (memLp_two f), norm_eq_eLpNorm]; congr 1; norm_num

theorem toLpTwo_def {α : ℝ} (f : DiskWeightedBergmanSpace 2 α) :
    toLpTwo α f = (memLp_two f).toLp f := rfl

theorem toLpTwo_coeFn_ae {α : ℝ} (f : DiskWeightedBergmanSpace 2 α) :
    (toLpTwo α f : ℂ → ℂ) =ᵐ[weightedDiskAreaMeasure α] f := (memLp_two f).coeFn_toLp

theorem toLpTwo_injective (α : ℝ) :
    Function.Injective (toLpTwo α :
      DiskWeightedBergmanSpace 2 α → Lp ℂ 2 (weightedDiskAreaMeasure α)) := (toLpTwo α).injective

end LpTwoBridge

section HilbertSpaceStructure

instance instInner (α : ℝ) : Inner ℂ (DiskWeightedBergmanSpace 2 α) where
  inner f g := ⟪toLpTwo α f, toLpTwo α g⟫_ℂ

/-- Diamond-free `InnerProductSpace ℂ (DiskWeightedBergmanSpace 2 α)` instance. -/
instance instInnerProductSpace (α : ℝ) : InnerProductSpace ℂ (DiskWeightedBergmanSpace 2 α) where
  norm_sq_eq_re_inner f := by
    change ‖f‖ ^ 2 = RCLike.re ⟪toLpTwo α f, toLpTwo α f⟫_ℂ
    rw [← (toLpTwo α).norm_map f]; exact InnerProductSpace.norm_sq_eq_re_inner (toLpTwo α f)
  conj_inner_symm f g := @inner_conj_symm ℂ _ _ _ _ (toLpTwo α f) (toLpTwo α g)
  add_left f₁ f₂ g := by
    change ⟪toLpTwo α (f₁ + f₂), toLpTwo α g⟫_ℂ =
      ⟪toLpTwo α f₁, toLpTwo α g⟫_ℂ + ⟪toLpTwo α f₂, toLpTwo α g⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left f g r := by
    change ⟪toLpTwo α (r • f), toLpTwo α g⟫_ℂ = (starRingEnd ℂ) r * ⟪toLpTwo α f, toLpTwo α g⟫_ℂ
    rw [map_smul, inner_smul_left]

theorem inner_def {α : ℝ} (f g : DiskWeightedBergmanSpace 2 α) :
    ⟪f, g⟫_ℂ = ⟪toLpTwo α f, toLpTwo α g⟫_ℂ := rfl

/-- Integral representation of the inner product on `DiskWeightedBergmanSpace 2 α`. -/
theorem inner_eq_integral {α : ℝ} (f g : DiskWeightedBergmanSpace 2 α) :
    ⟪f, g⟫_ℂ = ∫ z, star (f z) * g z ∂weightedDiskAreaMeasure α := by
  rw [inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLpTwo_coeFn_ae f, toLpTwo_coeFn_ae g] with z hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm, Complex.star_def]

end HilbertSpaceStructure

/-! ### Monomial Orthogonality, Norm Identities, and Orthonormal Basis -/

section OrthonormalBasis

variable {α : ℝ} [Fact (-1 < α)]

/-- Exact squared $A_\alpha^2$-norm of the $n$-th monomial in terms of `Real.Gamma`. -/
theorem norm_monomial_two_sq_gamma (n : ℕ) :
    ‖monomial 2 α n‖ ^ 2 = Real.Gamma (n + 1) * Real.Gamma (α + 1) / Real.Gamma (n + α + 2) := by
  rw [← Real.rpow_two, norm_monomial_rpow (p := 2) (α := α) n,
    show (n : ℝ) * (2 : ℝ) / 2 + 1 = (n : ℝ) + 1 by ring,
    show (n : ℝ) * (2 : ℝ) / 2 + α + 2 = (n : ℝ) + α + 2 by ring]

private lemma gamma_add_one_div_gamma_add (n : ℕ) :
    Real.Gamma (α + 1) / Real.Gamma (n + α + 2) = 1 / ∏ i ∈ Finset.range (n + 1), (α + 1 + i) := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  induction n with
  | zero =>
    rw [CharP.cast_eq_zero, zero_add, Finset.range_one, Finset.prod_singleton, CharP.cast_eq_zero,
      add_zero, show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1.ne',
      div_mul_cancel_right₀ (Real.Gamma_pos_of_pos hα1).ne', one_div]
  | succ k ih =>
    have hk_pos : 0 < (k : ℝ) + α + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [Nat.cast_succ, show (k : ℝ) + 1 + α + 2 = ((k : ℝ) + α + 2) + 1 by ring,
      Real.Gamma_add_one hk_pos.ne', div_mul_eq_div_div_swap, ih]
    nth_rw 2 [Finset.prod_range_succ]
    have hprod_ne : (∏ i ∈ Finset.range (k + 1), (α + 1 + (i : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    push_cast; field_simp [hprod_ne, hk_pos.ne']; ring

/-- Exact squared $A_\alpha^2$-norm of `monomial 2 α n`. -/
theorem norm_monomial_two_sq (n : ℕ) :
    ‖monomial 2 α n‖ ^ 2 = (n.factorial : ℝ) / ∏ i ∈ Finset.range (n + 1), (α + 1 + i) := by
  rw [norm_monomial_two_sq_gamma, mul_div_assoc, gamma_add_one_div_gamma_add,
    Real.Gamma_nat_eq_factorial, mul_one_div]

/-- Positivity of the $A_\alpha^2$-norm of `monomial 2 α n` for every `n : ℕ`. -/
theorem norm_monomial_two_pos (n : ℕ) : 0 < ‖monomial 2 α n‖ := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp (by
    rw [norm_monomial_two_sq]
    exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Finset.prod_pos fun i _ ↦ by positivity))))

/-- Orthogonality of monomials in `DiskWeightedBergmanSpace 2 α`. -/
theorem inner_monomial_monomial (m n : ℕ) :
    ⟪monomial 2 α m, monomial 2 α n⟫_ℂ =
      if m = n then (((‖monomial 2 α n‖ ^ 2 : ℝ) : ℂ)) else 0 := by
  split_ifs with h
  · subst h; rw [inner_self_eq_norm_sq_to_K]; simp
  · rw [inner_eq_integral]
    have hint : Integrable (fun z : ℂ ↦ star (monomial 2 α m z) * monomial 2 α n z)
        (weightedDiskAreaMeasure α) := by
      refine Integrable.of_bound (((memLp_two (monomial 2 α m)).aestronglyMeasurable.star).mul
        (memLp_two (monomial 2 α n)).aestronglyMeasurable) 1 ?_
      filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
      rw [monomial_apply_of_mem 2 α m hz, monomial_apply_of_mem 2 α n hz,
        norm_mul, norm_star, norm_pow, norm_pow]
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1) (pow_le_one₀ (norm_nonneg z) hz1)
        (pow_nonneg (norm_nonneg z) n) zero_le_one).trans_eq (one_mul 1)
    rw [integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r ⟨hr0, hr1⟩ ↦ ?_
    rw [Real.circleAverage_def]
    have hpt : ∀ θ : ℝ, star (monomial 2 α m (circleMap 0 r θ)) *
        monomial 2 α n (circleMap 0 r θ) =
        ((r ^ (m + n) : ℝ) : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (θ * Complex.I)) := fun θ ↦ by
      have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
          norm_exp_ofReal_mul_I, mul_one]; exact hr1
      rw [monomial_apply_of_mem 2 α m hmem, monomial_apply_of_mem 2 α n hmem]
      have hexp : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) =
          Complex.exp (-(θ * Complex.I)) := by rw [← Complex.exp_conj]; simp
      simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, Complex.star_def,
        Complex.conj_ofReal, hexp]
      rw [← exp_natCast_mul, ← exp_natCast_mul,
        show ((r : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
              ((r : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
            ((r : ℂ) ^ m * (r : ℂ) ^ n) *
              (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
        ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]; congr 2; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [show (fun θ : ℝ ↦ Complex.exp (((n : ℂ) - (m : ℂ)) * (θ * Complex.I))) =
        fun θ : ℝ ↦ Complex.exp ((((n : ℂ) - (m : ℂ)) * Complex.I) * θ) from
        funext fun θ ↦ by congr 1; ring,
      integral_exp_mul_complex (mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm h)))
        Complex.I_ne_zero),
      show ((n : ℂ) - (m : ℂ)) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

end OrthonormalBasis

/-- Orthonormal Hilbert basis of `DiskWeightedBergmanSpace 2 α` ($\alpha > -1$). -/
def orthonormalBasis (α : ℝ) [Fact (-1 < α)] :
    HilbertBasis ℕ ℂ (DiskWeightedBergmanSpace 2 α) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun n : ℕ ↦ ((‖monomial 2 α n‖⁻¹ : ℝ) : ℂ) • monomial 2 α n)
    (by
      rw [orthonormal_iff_ite]; intro m n
      rw [inner_smul_left, inner_smul_right, inner_monomial_monomial, Complex.conj_ofReal]
      split_ifs with h
      · subst h; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1; field_simp [(norm_monomial_two_pos m).ne']
      · simp)
    (by
      rw [eq_bot_iff]; intro f hf
      have hspan : Set.EqOn (innerSL ℂ f) (0 : DiskWeightedBergmanSpace 2 α →L[ℂ] ℂ)
          (Submodule.span ℂ (Set.range (monomial 2 α)) : Set (DiskWeightedBergmanSpace 2 α)) := by
        intro g hg
        refine Submodule.span_induction (p := fun x _ ↦ innerSL ℂ f x = 0) ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hg
        rintro _ ⟨n, rfl⟩
        have h0 := (Submodule.mem_orthogonal' _ f).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)
        rw [inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left
          (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_monomial_two_pos n).ne'))
      have hfull := congrFun (Continuous.ext_on (dense_span_monomial (p := 2) (α := α))
        (innerSL ℂ f).continuous continuous_zero hspan) f
      exact inner_self_eq_zero.mp (by simpa using hfull : ⟪f, f⟫_ℂ = 0))

section OrthonormalBasis

variable {α : ℝ} [Fact (-1 < α)]

@[simp] theorem orthonormalBasis_apply (n : ℕ) :
    orthonormalBasis α n = ((‖monomial 2 α n‖⁻¹ : ℝ) : ℂ) • monomial 2 α n := by
  rw [orthonormalBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Two continuous $\mathbb{C}$-linear operators out of `DiskWeightedBergmanSpace 2 α` that agree
on every monomial `monomial 2 α n` are equal. -/
theorem eq_of_eq_on_monomial_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₁ T₂ : DiskWeightedBergmanSpace 2 α →L[ℂ] E}
    (h : ∀ n : ℕ, T₁ (monomial 2 α n) = T₂ (monomial 2 α n)) : T₁ = T₂ := by
  have hspan : Set.EqOn T₁ T₂
      (Submodule.span ℂ (Set.range (monomial 2 α)) : Set (DiskWeightedBergmanSpace 2 α)) :=
    fun g hg ↦ Submodule.span_induction (p := fun x _ ↦ T₁ x = T₂ x)
      (by rintro _ ⟨n, rfl⟩; exact h n) (by simp)
      (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun c x _ hx ↦ by simp [hx]) hg
  exact ContinuousLinearMap.ext fun g ↦ congrFun
    (Continuous.ext_on (dense_span_monomial (p := 2) (α := α)) T₁.continuous T₂.continuous hspan) g

/-- Inner product of `monomial 2 α n` with `f : DiskWeightedBergmanSpace 2 α` in terms of
`taylorCoeffCLM 2 α n f`. -/
theorem inner_monomial_eq_taylorCoeffCLM (f : DiskWeightedBergmanSpace 2 α) (n : ℕ) :
    ⟪monomial 2 α n, f⟫_ℂ = ((‖monomial 2 α n‖ ^ 2 : ℝ) : ℂ) * taylorCoeffCLM 2 α n f := by
  have hop : innerSL ℂ (monomial 2 α n) =
      (((‖monomial 2 α n‖ ^ 2 : ℝ) : ℂ)) • taylorCoeffCLM 2 α n :=
    eq_of_eq_on_monomial_two fun m ↦ by
      rw [innerSL_apply_apply, _root_.smul_apply, smul_eq_mul,
        inner_monomial_monomial, taylorCoeffCLM_monomial]
      split_ifs with h <;> simp [h]
  simpa [innerSL_apply_apply] using
    congrArg (fun φ : DiskWeightedBergmanSpace 2 α →L[ℂ] ℂ ↦ φ f) hop

/-- Orthonormal basis coordinate `(orthonormalBasis α).repr f n` of
`f : DiskWeightedBergmanSpace 2 α` in terms of `taylorCoeffCLM 2 α n f`. -/
theorem orthonormalBasis_repr_apply (f : DiskWeightedBergmanSpace 2 α) (n : ℕ) :
    (orthonormalBasis α).repr f n =
      ((‖monomial 2 α n‖ : ℝ) : ℂ) * taylorCoeffCLM 2 α n f := by
  rw [(orthonormalBasis α).repr_apply_apply, orthonormalBasis_apply, inner_smul_left,
    Complex.conj_ofReal, inner_monomial_eq_taylorCoeffCLM, ← mul_assoc, ← Complex.ofReal_mul,
    sq, ← mul_assoc, inv_mul_cancel₀ (norm_monomial_two_pos n).ne', one_mul]

end OrthonormalBasis

end DiskWeightedBergmanSpace

/-! ### Iterated Derivatives and Weighted Bergman Reproducing Kernels -/

section WeightedBergmanKernels

/-- Whenever `‖u * v‖ < 1`, `1 - u * v` has positive real part and lies in `Complex.slitPlane`. -/
theorem one_sub_mul_mem_slitPlane_of_norm_lt_one {u v : ℂ} (huv : ‖u * v‖ < 1) :
    1 - u * v ∈ slitPlane := by
  refine Or.inl ?_; have hre := Complex.re_le_norm (u * v); simp only [sub_re, one_re]; linarith

/-- Explicit formula for the `n`-th complex iterated derivative of `z ↦ (1 - c * z) ^ (-a)` at any
`w : ℂ` with `‖c * w‖ < 1`. -/
theorem iteratedDeriv_one_sub_mul_cpow (n : ℕ) (a c : ℂ) {w : ℂ} (hw : ‖c * w‖ < 1) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - c * z) ^ (-a)) w =
      (∏ i ∈ Finset.range n, (a + i)) * c ^ n * (1 - c * w) ^ (-(a + n)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hopen : IsOpen {z : ℂ | ‖c * z‖ < 1} :=
      isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
    have hev : deriv (fun z : ℂ ↦ (1 - c * z) ^ (-a)) =ᶠ[𝓝 w]
        fun z : ℂ ↦ (a * c) * (1 - c * z) ^ (-(a + 1)) := by
      filter_upwards [hopen.mem_nhds hw] with z hz
      have hlin : HasDerivAt (fun u : ℂ ↦ 1 - c * u) (-c) z := by
        simpa using ((hasDerivAt_id z).const_mul c).const_sub (1 : ℂ)
      rw [(hlin.cpow_const (c := -a) (one_sub_mul_mem_slitPlane_of_norm_lt_one hz)).deriv,
        show -a - 1 = -(a + 1) by ring]; ring
    have hprod : (∏ i ∈ Finset.range (n + 1), (a + (i : ℂ))) =
        a * ∏ i ∈ Finset.range n, (a + 1 + (i : ℂ)) := by
      rw [Finset.prod_range_succ']; simp only [Nat.cast_zero, add_zero, mul_comm a]
      exact congrArg (· * a) (Finset.prod_congr rfl fun i _ ↦ by push_cast; ring)
    have hexp : -(a + 1 + (n : ℂ)) = -(a + ((n + 1 : ℕ) : ℂ)) := by push_cast; ring
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ih (a + 1),
      hprod, pow_succ', hexp]; ring

/-- The weighted Bergman reproducing kernel
$K_\alpha(z, w) = (\alpha + 1) (1 - \bar{z} w)^{-(\alpha + 2)}$. -/
def weightedBergmanKernel (α : ℝ) (z w : ℂ) : ℂ :=
  ((α + 1 : ℝ) : ℂ) * (1 - star z * w) ^ (-(α + 2 : ℂ))

/-- Definitional expansion of `Complex.weightedBergmanKernel`. -/
theorem weightedBergmanKernel_def (α : ℝ) (z w : ℂ) :
    weightedBergmanKernel α z w = ((α + 1 : ℝ) : ℂ) * (1 - star z * w) ^ (-(α + 2 : ℂ)) := rfl

/-- The $n$-th derivative reproducing kernel for $A_\alpha^2(\mathbb{D})$. -/
def weightedBergmanDerivKernel (α : ℝ) (n : ℕ) (z w : ℂ) : ℂ :=
  ((α + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((α + 2 + i : ℝ) : ℂ)) *
    w ^ n * (1 - star z * w) ^ (-(α + n + 2 : ℂ))

/-- Definitional expansion of `Complex.weightedBergmanDerivKernel`. -/
theorem weightedBergmanDerivKernel_def (α : ℝ) (n : ℕ) (z w : ℂ) :
    weightedBergmanDerivKernel α n z w =
      ((α + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((α + 2 + i : ℝ) : ℂ)) *
        w ^ n * (1 - star z * w) ^ (-(α + n + 2 : ℂ)) := rfl

@[simp] theorem weightedBergmanDerivKernel_zero (α : ℝ) (z w : ℂ) :
    weightedBergmanDerivKernel α 0 z w = weightedBergmanKernel α z w := by
  simp [weightedBergmanDerivKernel_def, weightedBergmanKernel_def]

private lemma norm_star_mul_lt_one_of_mem_ball {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : ‖star z * w‖ < 1 := by
  rw [norm_mul, norm_star]
  exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (norm_nonneg z)).trans_lt
    ((mul_one ‖z‖).trans_lt (mem_ball_zero_iff.mp hz))

/-- Conjugate symmetry of `Complex.weightedBergmanKernel` on `Metric.ball (0 : ℂ) 1`:
`star (weightedBergmanKernel α z w) = weightedBergmanKernel α w z`. -/
theorem weightedBergmanKernel_conj_symm (α : ℝ) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    star (weightedBergmanKernel α z w) = weightedBergmanKernel α w z := by
  have harg : (1 - star w * z).arg ≠ Real.pi := fun h ↦ by
    have := Complex.re_le_norm (star w * z)
    have hnorm := norm_star_mul_lt_one_of_mem_ball hw hz
    linarith [(Complex.arg_eq_pi_iff.mp h).1,
      show 0 < (1 - star w * z).re by simp only [sub_re, one_re]; linarith]
  have hconj : (starRingEnd ℂ) ((1 - star z * w) ^ (-(α + 2 : ℂ))) =
      (1 - star w * z) ^ (-(α + 2 : ℂ)) := by
    have h := (Complex.cpow_conj (1 - star w * z) (-(α + 2 : ℂ)) harg).symm
    rwa [show (starRingEnd ℂ) (-(α + 2 : ℂ)) = -(α + 2 : ℂ) by
          simp only [map_neg, map_add, Complex.conj_ofReal, map_ofNat],
      show (starRingEnd ℂ) (1 - star w * z) = 1 - star z * w by
          simp only [map_sub, map_one, map_mul, ← Complex.star_def, star_star, mul_comm]] at h
  simp only [Complex.star_def] at hconj
  simp only [weightedBergmanKernel_def, star_mul', Complex.star_def, Complex.conj_ofReal, hconj]

/-- For every `z ∈ Metric.ball (0 : ℂ) 1` and `n : ℕ`, `weightedBergmanDerivKernel α n z` is
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_weightedBergmanDerivKernel (α : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (weightedBergmanDerivKernel α n z) (ball (0 : ℂ) 1) := fun w hw ↦ by
  let C : ℂ := ((α + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((α + 2 + i : ℝ) : ℂ))
  have hcpow : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - star z * u) ^ (-(α + n + 2 : ℂ))) w :=
    (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (star z)).mul differentiableAt_id)).cpow_const
      (one_sub_mul_mem_slitPlane_of_norm_lt_one (norm_star_mul_lt_one_of_mem_ball hz hw)))
  exact ((((differentiableAt_const C).mul (differentiableAt_id.pow n)).mul
    hcpow).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp [C, weightedBergmanDerivKernel_def])).differentiableWithinAt

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, `weightedBergmanKernel α z` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_weightedBergmanKernel (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (weightedBergmanKernel α z) (ball (0 : ℂ) 1) := by
  rw [show weightedBergmanKernel α z = weightedBergmanDerivKernel α 0 z from
    funext fun w ↦ (weightedBergmanDerivKernel_zero α z w).symm]
  exact differentiableOn_weightedBergmanDerivKernel α 0 hz

/-- For `-1 < α`, `n : ℕ`, and `z ∈ Metric.ball (0 : ℂ) 1`, `weightedBergmanDerivKernel α n z`
belongs to `MemLp _ (ENNReal.ofReal 2) (weightedDiskAreaMeasure α)`. -/
theorem memLp_weightedBergmanDerivKernel (α : ℝ) [Fact (-1 < α)] (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    MemLp (weightedBergmanDerivKernel α n z) (ENNReal.ofReal 2) (weightedDiskAreaMeasure α) := by
  have hα : -1 < α := Fact.out
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  let C : ℝ := ‖((α + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((α + 2 + i : ℝ) : ℂ))‖ *
    (1 - ‖z‖) ^ (-(α + n + 2 : ℝ))
  refine MemLp.of_bound (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
    (differentiableOn_weightedBergmanDerivKernel α n hz).continuousOn) C ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with w hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden_ne : 1 - star z * w ≠ 0 :=
    slitPlane_ne_zero
      (one_sub_mul_mem_slitPlane_of_norm_lt_one (norm_star_mul_lt_one_of_mem_ball hz hw))
  have hden_ge : 1 - ‖z‖ ≤ ‖1 - star z * w‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star z * w)
    have h2 : ‖star z * w‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg z) hw1.le
    rw [norm_one] at h1; linarith
  have hcpow_norm : ‖(1 - star z * w) ^ (-(α + n + 2 : ℂ))‖ =
      ‖1 - star z * w‖ ^ (-(α + n + 2 : ℝ)) := by
    rw [show (-(α + n + 2 : ℂ)) = (((-(α + n + 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_of_ne_zero hden_ne]; simp
  rw [weightedBergmanDerivKernel_def, norm_mul, norm_mul, norm_pow, hcpow_norm]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw1.le)
    (norm_nonneg _)) (Real.rpow_le_rpow_of_nonpos h1z hden_ge (by linarith))
    (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (norm_nonneg _) zero_le_one)).trans_eq
    (by dsimp only [C]; ring)

/-- For `-1 < α` and `z ∈ Metric.ball (0 : ℂ) 1`, `weightedBergmanKernel α z` belongs to
`MemLp _ (ENNReal.ofReal 2) (weightedDiskAreaMeasure α)`. -/
theorem memLp_weightedBergmanKernel (α : ℝ) [Fact (-1 < α)] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    MemLp (weightedBergmanKernel α z) (ENNReal.ofReal 2) (weightedDiskAreaMeasure α) := by
  rw [show weightedBergmanKernel α z = weightedBergmanDerivKernel α 0 z from
    funext fun w ↦ (weightedBergmanDerivKernel_zero α z w).symm]
  exact memLp_weightedBergmanDerivKernel α 0 hz

end WeightedBergmanKernels

namespace DiskWeightedBergmanSpace

section ReproducingKernels

/-- The weighted Bergman reproducing kernel at `z ∈ Metric.ball (0 : ℂ) 1`. -/
def reproducingKernel (α : ℝ) [Fact (-1 < α)] (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    DiskWeightedBergmanSpace 2 α :=
  mkOfDifferentiableOn 2 α (weightedBergmanKernel α z)
    (differentiableOn_weightedBergmanKernel α hz) (memLp_weightedBergmanKernel α hz)

/-- Definitional expansion of `DiskWeightedBergmanSpace.reproducingKernel`. -/
theorem reproducingKernel_def (α : ℝ) [Fact (-1 < α)] (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (w : ℂ) :
    reproducingKernel α z hz w = (ball (0 : ℂ) 1).indicator (weightedBergmanKernel α z) w := rfl

@[simp, grind =] theorem reproducingKernel_apply_of_mem (α : ℝ) [Fact (-1 < α)] (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    reproducingKernel α z hz w = weightedBergmanKernel α z w :=
  mkOfDifferentiableOn_apply_of_mem 2 α _ _ _ hw

@[grind =] theorem reproducingKernel_apply_of_notMem (α : ℝ) [Fact (-1 < α)] (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    reproducingKernel α z hz w = 0 := mkOfDifferentiableOn_apply_of_notMem 2 α _ _ _ hw

/-- The `n`-th derivative reproducing kernel at `z ∈ Metric.ball (0 : ℂ) 1`. -/
def derivReproducingKernel (α : ℝ) [Fact (-1 < α)] (n : ℕ) (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) : DiskWeightedBergmanSpace 2 α :=
  mkOfDifferentiableOn 2 α (weightedBergmanDerivKernel α n z)
    (differentiableOn_weightedBergmanDerivKernel α n hz)
    (memLp_weightedBergmanDerivKernel α n hz)

/-- Definitional expansion of `DiskWeightedBergmanSpace.derivReproducingKernel`. -/
theorem derivReproducingKernel_def (α : ℝ) [Fact (-1 < α)] (n : ℕ) (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) (w : ℂ) :
    derivReproducingKernel α n z hz w =
      (ball (0 : ℂ) 1).indicator (weightedBergmanDerivKernel α n z) w := rfl

@[simp, grind =] theorem derivReproducingKernel_apply_of_mem (α : ℝ) [Fact (-1 < α)] (n : ℕ)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    derivReproducingKernel α n z hz w = weightedBergmanDerivKernel α n z w :=
  mkOfDifferentiableOn_apply_of_mem 2 α _ _ _ hw

@[grind =] theorem derivReproducingKernel_apply_of_notMem (α : ℝ) [Fact (-1 < α)] (n : ℕ)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    derivReproducingKernel α n z hz w = 0 := mkOfDifferentiableOn_apply_of_notMem 2 α _ _ _ hw

@[simp] theorem derivReproducingKernel_zero (α : ℝ) [Fact (-1 < α)] (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) :
    derivReproducingKernel α 0 z hz = reproducingKernel α z hz := by ext w hw; simp [hw]

private lemma prod_range_add_one_eq_div (n m : ℕ) :
    (∏ i ∈ Finset.range m, (((n + 1 : ℕ) : ℂ) + i)) =
      ((n + m).factorial : ℂ) / (n.factorial : ℂ) := by
  induction m with
  | zero => simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← add_assoc, Nat.factorial_succ]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; ring

private lemma taylorCoeffCLM_derivReproducingKernel {α : ℝ} [Fact (-1 < α)]
    (n k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    taylorCoeffCLM 2 α k (derivReproducingKernel α n z hz) =
      if n ≤ k then
        (((∏ i ∈ Finset.range (k + 1), (α + 1 + i)) / (k - n).factorial : ℝ) : ℂ) *
          star z ^ (k - n)
      else 0 := by
  let C : ℂ := ((α + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((α + 2 + i : ℝ) : ℂ))
  let h : ℂ → ℂ := fun w ↦ (1 - star z * w) ^ (-(α + n + 2 : ℂ))
  have hev : (derivReproducingKernel α n z hz : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ C * (w ^ n * h w) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
    rw [derivReproducingKernel_apply_of_mem α n z hz hw, weightedBergmanDerivKernel_def]
    dsimp only [C, h]; ring
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun w hw ↦
    (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (star z)).mul differentiableAt_id)).cpow_const
      (one_sub_mul_mem_slitPlane_of_norm_lt_one
        (norm_star_mul_lt_one_of_mem_ball hz hw))).differentiableWithinAt
  have hh_cd : ContDiffAt ℂ k h 0 :=
    (hh_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt.of_le le_top
  have hpow_cd : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ n) 0 :=
    ((analyticAt_id (𝕜 := ℂ)).pow n).contDiffAt.of_le le_top
  rw [taylorCoeffCLM_apply, hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field C]
  change (k.factorial : ℂ)⁻¹ * (C * iteratedDeriv k ((fun w : ℂ ↦ w ^ n) * h) 0) = _
  rw [iteratedDeriv_mul hpow_cd hh_cd]
  simp only [iteratedDeriv_fun_pow_zero]
  split_ifs with hnk
  · have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
        ((if i = n then n.factorial else 0 : ℕ) : ℂ) * iteratedDeriv (k - i) h 0) =
        (k.choose n : ℂ) * (n.factorial : ℂ) * iteratedDeriv (k - n) h 0 := by
      rw [Finset.sum_eq_single n (fun i _ hin ↦ by simp [hin])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))))]; simp
    have hder := iteratedDeriv_one_sub_mul_cpow (k - n) (α + n + 2 : ℂ) (star z) (w := 0) (by simp)
    simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one] at hder
    have hfac_eq : (k.factorial : ℂ)⁻¹ * ((k.choose n : ℂ) * (n.factorial : ℂ)) =
        ((k - n).factorial : ℂ)⁻¹ := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - n))]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnk
    have hprod_eq : C * (∏ i ∈ Finset.range (k - n), ((α + n + 2 : ℂ) + i)) =
        ((∏ i ∈ Finset.range (k + 1), (α + 1 + i) : ℝ) : ℂ) := by
      have hadd := (Finset.prod_range_add (fun i : ℕ ↦ ((α + 2 + i : ℝ) : ℂ)) n (k - n)).symm
      rw [Nat.add_sub_of_le hnk] at hadd; dsimp only [C]
      rw [mul_assoc, show (∏ i ∈ Finset.range (k - n), ((α + n + 2 : ℂ) + i)) =
        ∏ i ∈ Finset.range (k - n), ((α + 2 + ((n + i : ℕ) : ℝ) : ℝ) : ℂ) from
        Finset.prod_congr rfl fun i _ ↦ by push_cast; ring, hadd]
      push_cast; rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, mul_comm ((α : ℂ) + 1)]
      exact congrArg (· * ((α : ℂ) + 1)) (Finset.prod_congr rfl fun i _ ↦ by push_cast; ring)
    rw [hsum, hder]; push_cast at hprod_eq ⊢
    rw [← mul_assoc (k.factorial : ℂ)⁻¹, mul_comm (k.factorial : ℂ)⁻¹ C, mul_assoc C,
      ← mul_assoc (k.factorial : ℂ)⁻¹, hfac_eq,
      show C * (((k - n).factorial : ℂ)⁻¹ *
          ((∏ i ∈ Finset.range (k - n), ((α : ℂ) + n + 2 + i)) * star z ^ (k - n))) =
        (C * ∏ i ∈ Finset.range (k - n), ((α : ℂ) + n + 2 + i)) / ((k - n).factorial : ℂ) *
          star z ^ (k - n) by ring, hprod_eq]
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦ by
      simp [show i ≠ n by have := Finset.mem_range.mp hi; omega]))

private lemma summable_choose_mul_pow {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Summable fun m : ℕ ↦ ((n + m).choose m : ℝ) * a ^ m := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hm)]
  · let q : ℝ := (1 + a) / 2
    have haq : a < q := by dsimp only [q]; linarith
    obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) * a / (q - a))
    refine summable_of_ratio_norm_eventually_le (r := q) (by dsimp only [q]; linarith) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hpos_m : 0 < ((n + m).choose m : ℝ) * a ^ m :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m n))) (pow_pos ha_pos m)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 _)),
      Real.norm_of_nonneg hpos_m.le]
    have hch_real : ((n + (m + 1)).choose (m + 1) : ℝ) =
        ((n + m + 1 : ℝ) / (m + 1 : ℝ)) * ((n + m).choose m : ℝ) := by
      rw [Nat.cast_choose (K := ℝ) (Nat.le_add_left _ n),
        Nat.cast_choose (K := ℝ) (Nat.le_add_left m n), Nat.add_sub_cancel_right,
        Nat.add_sub_cancel_right, ← add_assoc,
        show ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) by
          rw [Nat.factorial_succ]; push_cast; rfl,
        show ((n + m + 1).factorial : ℝ) = ((n : ℝ) + m + 1) * ((n + m).factorial : ℝ) by
          rw [Nat.factorial_succ]; push_cast; ring]
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    have hratio : ((n + m + 1 : ℝ) / (m + 1 : ℝ)) * a ≤ q := by
      have h1 : (n : ℝ) * a / (q - a) ≤ m := hN.trans (Nat.cast_le.mpr hm)
      have h2 : (n : ℝ) * a ≤ (q - a) * m := by rw [div_le_iff₀ (sub_pos.mpr haq)] at h1; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)]; linarith
    calc ((n + (m + 1)).choose (m + 1) : ℝ) * a ^ (m + 1)
        = (((n + m + 1 : ℝ) / (m + 1 : ℝ)) * a) * (((n + m).choose m : ℝ) * a ^ m) := by
          rw [hch_real, pow_succ]; ring
      _ ≤ q * (((n + m).choose m : ℝ) * a ^ m) := mul_le_mul_of_nonneg_right hratio hpos_m.le

private lemma hasSum_circleMap_one_div_sub_pow {R : ℝ} (hR0 : 0 < R) {z : ℂ} (hzR : ‖z‖ < R)
    (n : ℕ) (f : ℂ → ℂ) (θ : ℝ) :
    HasSum (fun m : ℕ ↦ ((n + m).choose m : ℂ) * z ^ m *
        ((circleMap 0 R θ * Complex.I) * (circleMap 0 R θ)⁻¹ ^ (n + m + 1) *
          f (circleMap 0 R θ)))
      ((circleMap 0 R θ * Complex.I) •
        ((1 / (circleMap 0 R θ - z) ^ (n + 1)) • f (circleMap 0 R θ))) := by
  let w : ℂ := circleMap 0 R θ
  change HasSum _ ((w * Complex.I) • ((1 / (w - z) ^ (n + 1)) • f w))
  have hw_norm : ‖w‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR0]
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; exact hR0)
  let gw : ℂ → ℂ := fun u ↦ (1 - w⁻¹ * u) ^ (-((n + 1 : ℕ) : ℂ))
  have hgw_diff : DifferentiableOn ℂ gw (ball (0 : ℂ) R) := fun u hu ↦
    (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const w⁻¹).mul differentiableAt_id)).cpow_const
      (one_sub_mul_mem_slitPlane_of_norm_lt_one (by
        rw [norm_mul, norm_inv, hw_norm]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) (inv_pos.mpr hR0)).trans_eq
          (inv_mul_cancel₀ hR0.ne')))).differentiableWithinAt
  have hgw_val : (w⁻¹) ^ (n + 1) * gw z = 1 / (w - z) ^ (n + 1) := by
    rw [show gw z = ((1 - w⁻¹ * z) ^ (n + 1))⁻¹ by
      dsimp only [gw]; rw [Complex.cpow_neg, Complex.cpow_natCast],
      one_div, ← inv_pow, ← inv_pow, ← mul_pow]
    congr 1; rw [← mul_inv]; field_simp [hw_ne]
  have hser2 := (Complex.hasSum_taylorSeries_on_ball hgw_diff
    (mem_ball_zero_iff.mpr hzR)).mul_left ((w * Complex.I) * (w⁻¹) ^ (n + 1) * f w)
  rw [show (w * Complex.I) * (w⁻¹) ^ (n + 1) * f w * gw z =
      (w * Complex.I) • ((1 / (w - z) ^ (n + 1)) • f w) by
    rw [smul_eq_mul, smul_eq_mul, ← hgw_val]; ring] at hser2
  refine hser2.congr_fun fun m ↦ ?_
  have hder := iteratedDeriv_one_sub_mul_cpow m ((n + 1 : ℕ) : ℂ) w⁻¹ (w := 0) (by simp)
  simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one] at hder
  dsimp only [gw]
  rw [smul_eq_mul, smul_eq_mul, sub_zero, hder, prod_range_add_one_eq_div,
    Nat.cast_choose (K := ℂ) (Nat.le_add_left m n), Nat.add_sub_cancel_right,
    show (w⁻¹) ^ (n + m + 1) = (w⁻¹) ^ (n + 1) * (w⁻¹) ^ m by rw [← pow_add]; congr 1; ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; ring

private lemma hasSum_iteratedDeriv_taylorCoeffCLM {α : ℝ} [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace 2 α) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦ (((n + m).factorial : ℂ) / (m.factorial : ℂ)) *
        taylorCoeffCLM 2 α (n + m) f * z ^ m) (iteratedDeriv n f z) := by
  let R : ℝ := (1 + ‖z‖) / 2
  have hR0 : 0 < R := by dsimp only [R]; positivity
  have hzR : ‖z‖ < R := by have := mem_ball_zero_iff.mp hz; dsimp only [R]; linarith
  have hcb : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by have := mem_ball_zero_iff.mp hz; dsimp only [R]; linarith)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (f.continuousOn.mono hcb)
  let M : ℝ := max M₀ 0
  let F : ℕ → ℝ → ℂ := fun m θ ↦ ((n + m).choose m : ℂ) * z ^ m *
    ((circleMap 0 R θ * Complex.I) * (circleMap 0 R θ)⁻¹ ^ (n + m + 1) * f (circleMap 0 R θ))
  let bound : ℕ → ℝ → ℝ := fun m _ ↦ ((n + m).choose m : ℝ) * (‖z‖ / R) ^ m * (R⁻¹ ^ n * M)
  have hF_meas : ∀ m : ℕ,
      AEStronglyMeasurable (F m) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := fun m ↦
    (continuous_const.mul (((continuous_circleMap 0 R).mul continuous_const).mul
      (((continuous_circleMap 0 R).inv₀ fun θ ↦ by
        rw [← norm_pos_iff, norm_circleMap_zero, abs_of_pos hR0]; exact hR0).pow (n + m + 1)) |>.mul
      ((f.continuousOn.mono hcb).comp_continuous (continuous_circleMap 0 R) fun θ ↦
        mem_closedBall_zero_iff.mpr (by
          rw [norm_circleMap_zero, abs_of_pos hR0])))).aestronglyMeasurable
  have h_bound : ∀ m : ℕ, ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)),
      ‖F m θ‖ ≤ bound m θ := fun m ↦ Eventually.of_forall fun θ ↦ by
    have hw_norm : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR0]
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_mul, norm_mul,
      show ‖circleMap 0 R θ * Complex.I‖ = R by rw [norm_mul, hw_norm, Complex.norm_I, mul_one],
      show ‖(circleMap 0 R θ)⁻¹ ^ (n + m + 1)‖ = R⁻¹ ^ (n + m + 1) by
        rw [norm_pow, norm_inv, hw_norm],
      show R * R⁻¹ ^ (n + m + 1) = R⁻¹ ^ n * R⁻¹ ^ m by
        rw [pow_add, pow_add, pow_one]; field_simp [hR0.ne']]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hM₀ _ (mem_closedBall_zero_iff.mpr hw_norm.le)).trans (le_max_left M₀ 0)) (by positivity))
      (by positivity)).trans_eq (by rw [div_pow, div_eq_mul_inv, ← inv_pow]; ring)
  have hsumm_coeff := summable_choose_mul_pow (n := n) (div_nonneg (norm_nonneg z) hR0.le)
    ((div_lt_one hR0).mpr hzR)
  have htot := hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    (Eventually.of_forall fun _ ↦ hsumm_coeff.mul_right (R⁻¹ ^ n * M))
    (by rw [show (fun θ : ℝ ↦ ∑' m : ℕ, bound m θ) =
          fun _ ↦ (∑' m : ℕ, ((n + m).choose m : ℝ) * (‖z‖ / R) ^ m) * (R⁻¹ ^ n * M) from
          funext fun _ ↦ tsum_mul_right]; exact integrable_const _)
    (Eventually.of_forall fun θ ↦ hasSum_circleMap_one_div_sub_pow hR0 hzR n f θ)
  rw [show ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (circleMap 0 R θ * Complex.I) •
      ((1 / (circleMap 0 R θ - z) ^ (n + 1)) • f (circleMap 0 R θ)) =
      (2 * Real.pi * Complex.I / n.factorial) • iteratedDeriv n f z by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simpa [circleIntegral, deriv_circleMap] using
      (f.differentiableOn.mono hcb).circleIntegral_one_div_sub_pow_smul n
        (mem_ball_zero_iff.mpr hzR)] at htot
  have hterm_int : ∀ m : ℕ, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F m θ =
      (2 * Real.pi * Complex.I / n.factorial) *
        ((((n + m).factorial : ℂ) / (m.factorial : ℂ)) * taylorCoeffCLM 2 α (n + m) f * z ^ m) :=
    fun m ↦ by
      have h0_ioc : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (circleMap 0 R θ * Complex.I) *
          ((circleMap 0 R θ)⁻¹ ^ (n + m + 1) * f (circleMap 0 R θ)) =
          (2 * Real.pi * Complex.I / (n + m).factorial) * iteratedDeriv (n + m) f 0 := by
        rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
        simpa [circleIntegral, deriv_circleMap, sub_zero, one_div, inv_pow, smul_eq_mul,
          mul_assoc] using
          (f.differentiableOn.mono hcb).circleIntegral_one_div_sub_center_pow_smul hR0 (n + m)
      rw [show (fun θ ↦ F m θ) = fun θ ↦ (((n + m).choose m : ℂ) * z ^ m) *
          ((circleMap 0 R θ * Complex.I) * ((circleMap 0 R θ)⁻¹ ^ (n + m + 1) *
            f (circleMap 0 R θ))) from funext fun θ ↦ by dsimp only [F]; ring,
        integral_const_mul, h0_ioc, taylorCoeffCLM_apply,
        Nat.cast_choose (K := ℂ) (Nat.le_add_left m n), Nat.add_sub_cancel_right]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))]
  have hpi_ne : (2 * Real.pi * Complex.I / n.factorial : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have htot2 := (htot.congr_fun (fun m ↦ (hterm_int m).symm)).const_smul
    (2 * Real.pi * Complex.I / n.factorial)⁻¹
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul] at htot2
  exact htot2

/-- **Higher-derivative reproducing kernel identity**: for every `n : ℕ`,
`z ∈ Metric.ball (0 : ℂ) 1`, and `f : DiskWeightedBergmanSpace 2 α`,
`⟪derivReproducingKernel α n z hz, f⟫_ℂ = iteratedDeriv n f z`. -/
theorem inner_derivReproducingKernel {α : ℝ} [Fact (-1 < α)] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (f : DiskWeightedBergmanSpace 2 α) :
    ⟪derivReproducingKernel α n z hz, f⟫_ℂ = iteratedDeriv n f z := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hparseval := (orthonormalBasis α).hasSum_inner_mul_inner (derivReproducingKernel α n z hz) f
  have hterm : ∀ k : ℕ,
      ⟪derivReproducingKernel α n z hz, orthonormalBasis α k⟫_ℂ * ⟪orthonormalBasis α k, f⟫_ℂ =
        if n ≤ k then
          (((k.factorial : ℂ) / ((k - n).factorial : ℂ)) * taylorCoeffCLM 2 α k f * z ^ (k - n))
        else 0 := fun k ↦ by
    rw [← inner_conj_symm (derivReproducingKernel α n z hz) (orthonormalBasis α k),
      ← (orthonormalBasis α).repr_apply_apply, ← (orthonormalBasis α).repr_apply_apply,
      orthonormalBasis_repr_apply, orthonormalBasis_repr_apply,
      taylorCoeffCLM_derivReproducingKernel n k hz]
    split_ifs with hnk
    · simp only [map_mul, map_pow, Complex.conj_ofReal, ← Complex.star_def, star_star]
      have hprod_ne : (∏ i ∈ Finset.range (k + 1), (α + 1 + (i : ℝ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
      have hreal : ((k.factorial : ℝ) / ∏ i ∈ Finset.range (k + 1), (α + 1 + i)) *
          ((∏ i ∈ Finset.range (k + 1), (α + 1 + i)) / (k - n).factorial) =
          (k.factorial : ℝ) / (k - n).factorial := by field_simp [hprod_ne]
      rw [show (‖monomial 2 α k‖ : ℂ) * ((((∏ i ∈ Finset.range (k + 1), (α + 1 + (i : ℝ))) /
            ((k - n).factorial : ℝ) : ℝ) : ℂ) * z ^ (k - n)) *
            ((‖monomial 2 α k‖ : ℂ) * taylorCoeffCLM 2 α k f) =
          ((((‖monomial 2 α k‖ ^ 2 *
            ((∏ i ∈ Finset.range (k + 1), (α + 1 + i)) / (k - n).factorial) : ℝ) : ℂ))) *
            taylorCoeffCLM 2 α k f * z ^ (k - n) by push_cast; ring,
        norm_monomial_two_sq k, hreal]; push_cast; rfl
    · simp
  have hshift := (hasSum_nat_add_iff' n).mpr (hparseval.congr_fun fun k ↦ (hterm k).symm)
  rw [Finset.sum_eq_zero (fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]),
    sub_zero] at hshift
  refine (hshift.congr_fun fun m ↦ ?_).unique (hasSum_iteratedDeriv_taylorCoeffCLM f n hz)
  simp only [Nat.le_add_left n m, ↓reduceIte, Nat.add_sub_cancel_right]; rw [add_comm m n]

/-- **Reproducing kernel identity for $A_\alpha^2(\mathbb{D})$**:
for every `z ∈ Metric.ball (0 : ℂ) 1` and `f : DiskWeightedBergmanSpace 2 α`,
`⟪reproducingKernel α z hz, f⟫_ℂ = f z`. -/
theorem inner_reproducingKernel {α : ℝ} [Fact (-1 < α)] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : DiskWeightedBergmanSpace 2 α) : ⟪reproducingKernel α z hz, f⟫_ℂ = f z := by
  simpa using inner_derivReproducingKernel 0 hz f

/-- `reproducingKernel α z hz` is the Riesz representer `(InnerProductSpace.toDual ℂ _).symm` of
point evaluation `evalCLM 2 α z hz`. -/
theorem reproducingKernel_eq_toDual_symm {α : ℝ} [Fact (-1 < α)]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reproducingKernel α z hz =
      (InnerProductSpace.toDual ℂ (DiskWeightedBergmanSpace 2 α)).symm (evalCLM 2 α z hz) :=
  ext_inner_right ℂ fun f ↦ by
    rw [inner_reproducingKernel, InnerProductSpace.toDual_symm_apply, evalCLM_apply]

/-- Exact squared norm of the weighted Bergman reproducing kernel. -/
theorem norm_reproducingKernel_sq {α : ℝ} [Fact (-1 < α)]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖reproducingKernel α z hz‖ ^ 2 = (α + 1) * (1 - ‖z‖ ^ 2) ^ (-(α + 2)) := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_reproducingKernel hz,
    reproducingKernel_apply_of_mem α z hz hz, weightedBergmanKernel_def,
    show (1 : ℂ) - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]; push_cast; ring,
    show (-(α + 2 : ℂ)) = (((-(α + 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h1z.le, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]

/-- Orthogonal series expansion of `reproducingKernel α z hz` in `DiskWeightedBergmanSpace 2 α`. -/
theorem hasSum_reproducingKernel {α : ℝ} [Fact (-1 < α)]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((((‖monomial 2 α n‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * star z ^ n) •
        monomial 2 α n) (reproducingKernel α z hz) := by
  refine ((orthonormalBasis α).hasSum_repr (reproducingKernel α z hz)).congr_fun fun n ↦ ?_
  rw [(orthonormalBasis α).repr_apply_apply, orthonormalBasis_apply, inner_smul_left,
    Complex.conj_ofReal, ← inner_conj_symm (monomial 2 α n) (reproducingKernel α z hz),
    inner_reproducingKernel hz, monomial_apply_of_mem 2 α n hz, ← Complex.star_def,
    star_pow, smul_smul]
  congr 1; push_cast; ring

end ReproducingKernels

end DiskWeightedBergmanSpace

/-! ### Closed Weighted Bergman Subspace and Orthogonal Projection -/

section WeightedBergmanProjectionL2

/-- The weighted Bergman subspace
$A_\alpha^2(\mathbb{D}) \subseteq L^2(\mathbb{D}, \mathrm{d}A_\alpha)$. -/
def weightedBergmanSubmodule (α : ℝ) : Submodule ℂ (Lp ℂ 2 (weightedDiskAreaMeasure α)) :=
  LinearMap.range (DiskWeightedBergmanSpace.toLpTwo α).toLinearMap

/-- `Complex.weightedBergmanSubmodule α` is closed in `Lp ℂ 2 (weightedDiskAreaMeasure α)`. -/
theorem isClosed_weightedBergmanSubmodule (α : ℝ) [Fact (-1 < α)] :
    IsClosed (weightedBergmanSubmodule α : Set (Lp ℂ 2 (weightedDiskAreaMeasure α))) :=
  (DiskWeightedBergmanSpace.toLpTwo α).isometry.isClosedEmbedding.isClosed_range

instance instCompleteSpaceWeightedBergmanSubmodule (α : ℝ) [Fact (-1 < α)] :
    CompleteSpace (weightedBergmanSubmodule α) :=
  (isClosed_weightedBergmanSubmodule α).completeSpace_coe

theorem mem_weightedBergmanSubmodule_iff {α : ℝ} {u : Lp ℂ 2 (weightedDiskAreaMeasure α)} :
    u ∈ weightedBergmanSubmodule α ↔
      ∃ f : DiskWeightedBergmanSpace 2 α, DiskWeightedBergmanSpace.toLpTwo α f = u := Iff.rfl

/-- Canonical linear isometric equivalence between `DiskWeightedBergmanSpace 2 α` and
`Complex.weightedBergmanSubmodule α`. -/
def weightedBergmanSubspaceEquiv (α : ℝ) :
    DiskWeightedBergmanSpace 2 α ≃ₗᵢ[ℂ] weightedBergmanSubmodule α :=
  LinearIsometryEquiv.ofSurjective
    ({ toFun := fun f ↦ ⟨DiskWeightedBergmanSpace.toLpTwo α f, f, rfl⟩
       map_add' := fun f g ↦ Subtype.ext (map_add (DiskWeightedBergmanSpace.toLpTwo α) f g)
       map_smul' := fun c f ↦ Subtype.ext (map_smul (DiskWeightedBergmanSpace.toLpTwo α) c f)
       norm_map' := fun f ↦ (DiskWeightedBergmanSpace.toLpTwo α).norm_map f } :
      DiskWeightedBergmanSpace 2 α →ₗᵢ[ℂ] weightedBergmanSubmodule α)
    fun ⟨_, f, hf⟩ ↦ ⟨f, Subtype.ext hf⟩

@[simp] theorem weightedBergmanSubspaceEquiv_apply {α : ℝ} (f : DiskWeightedBergmanSpace 2 α) :
    (weightedBergmanSubspaceEquiv α f : Lp ℂ 2 (weightedDiskAreaMeasure α)) =
      DiskWeightedBergmanSpace.toLpTwo α f := rfl

@[simp] theorem toLpTwo_weightedBergmanSubspaceEquiv_symm {α : ℝ} (u : weightedBergmanSubmodule α) :
    DiskWeightedBergmanSpace.toLpTwo α ((weightedBergmanSubspaceEquiv α).symm u) = u :=
  Subtype.ext_iff.mp ((weightedBergmanSubspaceEquiv α).apply_symm_apply u)

/-- The orthogonal weighted Bergman projection
$P_\alpha : L^2(\mathbb{D}, \mathrm{d}A_\alpha) \to L^2(\mathbb{D}, \mathrm{d}A_\alpha)$. -/
def weightedBergmanProj (α : ℝ) [Fact (-1 < α)] :
    Lp ℂ 2 (weightedDiskAreaMeasure α) →L[ℂ] Lp ℂ 2 (weightedDiskAreaMeasure α) :=
  (weightedBergmanSubmodule α).starProjection

theorem weightedBergmanProj_def (α : ℝ) [Fact (-1 < α)] :
    weightedBergmanProj α = (weightedBergmanSubmodule α).starProjection := rfl

/-- The orthogonal weighted Bergman projection into `DiskWeightedBergmanSpace 2 α`. -/
def weightedBergmanProjSpace (α : ℝ) [Fact (-1 < α)] :
    Lp ℂ 2 (weightedDiskAreaMeasure α) →L[ℂ] DiskWeightedBergmanSpace 2 α :=
  (weightedBergmanSubspaceEquiv α).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (weightedBergmanSubmodule α).orthogonalProjectionOnto

theorem weightedBergmanProj_eq_toLpTwo_weightedBergmanProjSpace {α : ℝ} [Fact (-1 < α)]
    (f : Lp ℂ 2 (weightedDiskAreaMeasure α)) :
    weightedBergmanProj α f = DiskWeightedBergmanSpace.toLpTwo α (weightedBergmanProjSpace α f) :=
  (toLpTwo_weightedBergmanSubspaceEquiv_symm
    ((weightedBergmanSubmodule α).orthogonalProjectionOnto f)).symm

theorem weightedBergmanProj_apply_mem {α : ℝ} [Fact (-1 < α)]
    (f : Lp ℂ 2 (weightedDiskAreaMeasure α)) :
    weightedBergmanProj α f ∈ weightedBergmanSubmodule α :=
  Submodule.starProjection_apply_mem (weightedBergmanSubmodule α) f

/-- Idempotence of `Complex.weightedBergmanProj`. -/
theorem weightedBergmanProj_idempotent {α : ℝ} [Fact (-1 < α)]
    (f : Lp ℂ 2 (weightedDiskAreaMeasure α)) :
    weightedBergmanProj α (weightedBergmanProj α f) = weightedBergmanProj α f :=
  Submodule.starProjection_eq_self_iff.mpr (weightedBergmanProj_apply_mem f)

/-- Self-adjointness of `Complex.weightedBergmanProj`. -/
theorem weightedBergmanProj_isSelfAdjoint (α : ℝ) [Fact (-1 < α)] :
    IsSelfAdjoint (weightedBergmanProj α) :=
  isSelfAdjoint_starProjection (weightedBergmanSubmodule α)

theorem inner_weightedBergmanProj_left {α : ℝ} [Fact (-1 < α)]
    (f g : Lp ℂ 2 (weightedDiskAreaMeasure α)) :
    ⟪weightedBergmanProj α f, g⟫_ℂ = ⟪f, weightedBergmanProj α g⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right (weightedBergmanSubmodule α) f g

theorem weightedBergmanProj_eq_self_of_mem {α : ℝ} [Fact (-1 < α)]
    {f : Lp ℂ 2 (weightedDiskAreaMeasure α)} (hf : f ∈ weightedBergmanSubmodule α) :
    weightedBergmanProj α f = f := Submodule.starProjection_eq_self_iff.mpr hf

@[simp] theorem weightedBergmanProjSpace_toLpTwo {α : ℝ} [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace 2 α) :
    weightedBergmanProjSpace α (DiskWeightedBergmanSpace.toLpTwo α f) = f := by
  apply DiskWeightedBergmanSpace.toLpTwo_injective α
  rw [← weightedBergmanProj_eq_toLpTwo_weightedBergmanProjSpace]
  exact weightedBergmanProj_eq_self_of_mem ⟨f, rfl⟩

/-- Pointwise integral formula for the orthogonal weighted Bergman projection. -/
theorem weightedBergmanProjSpace_apply_of_mem {α : ℝ} [Fact (-1 < α)]
    (f : Lp ℂ 2 (weightedDiskAreaMeasure α)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedBergmanProjSpace α f z =
      ∫ w, f w * weightedBergmanKernel α w z ∂weightedDiskAreaMeasure α := by
  let Kz := DiskWeightedBergmanSpace.reproducingKernel α z hz
  have hk : DiskWeightedBergmanSpace.toLpTwo α Kz ∈ weightedBergmanSubmodule α := ⟨Kz, rfl⟩
  have hid : weightedBergmanProjSpace α f z = ⟪DiskWeightedBergmanSpace.toLpTwo α Kz, f⟫_ℂ :=
    calc weightedBergmanProjSpace α f z
        = ⟪Kz, weightedBergmanProjSpace α f⟫_ℂ :=
          (DiskWeightedBergmanSpace.inner_reproducingKernel hz _).symm
      _ = ⟪DiskWeightedBergmanSpace.toLpTwo α Kz,
            DiskWeightedBergmanSpace.toLpTwo α (weightedBergmanProjSpace α f)⟫_ℂ := rfl
      _ = ⟪weightedBergmanProj α (DiskWeightedBergmanSpace.toLpTwo α Kz), f⟫_ℂ := by
          rw [← weightedBergmanProj_eq_toLpTwo_weightedBergmanProjSpace,
            inner_weightedBergmanProj_left]
      _ = ⟪DiskWeightedBergmanSpace.toLpTwo α Kz, f⟫_ℂ := by
          rw [weightedBergmanProj_eq_self_of_mem hk]
  rw [hid, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [DiskWeightedBergmanSpace.toLpTwo_coeFn_ae Kz,
    ae_mem_ball_weightedDiskAreaMeasure α] with w hkw hw
  rw [hkw, RCLike.inner_apply,
    DiskWeightedBergmanSpace.reproducingKernel_apply_of_mem α z hz hw, ← Complex.star_def,
    weightedBergmanKernel_conj_symm α hz hw, mul_comm]

/-- Almost-everywhere integral representation of `Complex.weightedBergmanProj α f` on
`Lp ℂ 2 (weightedDiskAreaMeasure α)`. -/
theorem weightedBergmanProj_ae_eq_integral {α : ℝ} [Fact (-1 < α)]
    (f : Lp ℂ 2 (weightedDiskAreaMeasure α)) :
    (weightedBergmanProj α f : ℂ → ℂ) =ᵐ[weightedDiskAreaMeasure α]
      fun z ↦ ∫ w, f w * weightedBergmanKernel α w z ∂weightedDiskAreaMeasure α := by
  rw [weightedBergmanProj_eq_toLpTwo_weightedBergmanProjSpace]
  filter_upwards [DiskWeightedBergmanSpace.toLpTwo_coeFn_ae (weightedBergmanProjSpace α f),
    ae_mem_ball_weightedDiskAreaMeasure α] with z hfz hz
  rw [hfz, weightedBergmanProjSpace_apply_of_mem f hz]

/-- Exact operator norm `‖Complex.weightedBergmanProj α‖ = 1` for `-1 < α`. -/
theorem norm_weightedBergmanProj (α : ℝ) [Fact (-1 < α)] : ‖weightedBergmanProj α‖ = 1 := by
  rw [weightedBergmanProj_def]
  refine (weightedBergmanSubmodule α).norm_starProjection fun hbot ↦ ?_
  have hmem : DiskWeightedBergmanSpace.toLpTwo α (DiskWeightedBergmanSpace.monomial 2 α 0) ∈
      weightedBergmanSubmodule α := ⟨DiskWeightedBergmanSpace.monomial 2 α 0, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : DiskWeightedBergmanSpace.monomial (2 : ℝ) α 0 = 0 :=
    DiskWeightedBergmanSpace.toLpTwo_injective α (by simpa using hmem)
  exact (DiskWeightedBergmanSpace.norm_monomial_two_pos (α := α) 0).ne'
    (by rw [h0, norm_zero])

end WeightedBergmanProjectionL2

end Complex

end
