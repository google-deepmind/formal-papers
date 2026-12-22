/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

/-!
# Real 1D Schwartz Hermite Expansion and `L²(ℝ)` Factorization of Covariance Operators

This module establishes the real one-dimensional Hermite expansion on the Schwartz space `𝓢(ℝ, ℝ)`
and the `L²(ℝ)` operator factorization of continuous symmetric nonnegative covariance operators on
`𝓢(ℝ, ℝ)`:

1. **One-dimensional real Hermite expansion**: real Hermite coefficient functionals
   `SchwartzMap.realHermiteCoeffCLM`, biorthogonality with `TauCeti.hermiteSchwartzMap`, rapid
   coefficient decay controlled by finite suprema of Schwartz seminorms, unconditional convergence
   of the real Hermite expansion in `𝓢(ℝ, ℝ)`, and separability of `𝓢(ℝ, ℝ)`.
2. **Fréchet bilinear continuity and `L²(ℝ)` factorization**: joint seminorm continuity of
   separately continuous bilinear forms on any real Fréchet space via Baire category, and
   factorization of any continuous symmetric nonnegative operator
   `A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ)` as `A s₁ s₂ = ⟪T s₁, T s₂⟫_ℝ` for a continuous linear
   operator `T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)`.
3. **Canonical `L²(ℝ)` covariance operator**: `SchwartzMap.l2CovarianceOp` as a nondegenerate
   symmetric nonnegative witness on `𝓢(ℝ, ℝ)`.

## Main declarations

- `SchwartzMap.realHermiteCoeffCLM`, `SchwartzMap.realHermiteCoeffCLM_def`,
  `SchwartzMap.realHermiteCoeffCLM_apply`, `SchwartzMap.realHermiteCoeffCLM_hermiteSchwartzMap`,
  `SchwartzMap.exists_pow_mul_norm_realHermiteCoeffCLM_le`,
  `SchwartzMap.hasSum_realHermite_expansion`, `SchwartzMap.separableSpace_schwartzMap_real`.
- `SchwartzMap.exists_seminorm_bound_of_bilin_frechet`,
  `SchwartzMap.exists_factorization_L2_of_symm_nonneg`.
- `SchwartzMap.l2CovarianceOp`, `SchwartzMap.l2CovarianceOp_apply`,
  `SchwartzMap.l2CovarianceOp_symm`, `SchwartzMap.l2CovarianceOp_nonneg`.

## References

* D. Alpay, P. Cerejeiras, U. Kähler, *Generalized Grassmann algebras and applications to
  stochastic processes*, arXiv:2103.11449 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal RealInnerProductSpace SchwartzMap

namespace SchwartzMap

/-! ### Section 1: One-Dimensional Real Schwartz Hermite Expansion -/

section RealHermite

private noncomputable def euclidFinOneLIE : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private noncomputable def realToComplexFinOneCLM :
    𝓢(ℝ, ℝ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  (SchwartzMap.postcompCLM Complex.ofRealCLM).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ euclidFinOneLIE.symm.toContinuousLinearEquiv)

private noncomputable def complexFinOneToRealCLM :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  (SchwartzMap.postcompCLM Complex.reCLM).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ euclidFinOneLIE.toContinuousLinearEquiv)

private lemma realToComplexFinOneCLM_apply (f : 𝓢(ℝ, ℝ)) (y : EuclideanSpace ℝ (Fin 1)) :
    realToComplexFinOneCLM f y = (f (y 0) : ℂ) := rfl

private lemma complexFinOneToRealCLM_apply (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x : ℝ) :
    complexFinOneToRealCLM g x = (g (euclidFinOneLIE x)).re := rfl

private lemma complexFinOneToRealCLM_realToComplexFinOneCLM (f : 𝓢(ℝ, ℝ)) :
    complexFinOneToRealCLM (realToComplexFinOneCLM f) = f := by
  ext x
  simp [complexFinOneToRealCLM_apply, realToComplexFinOneCLM_apply, euclidFinOneLIE]

private lemma complexFinOneToRealCLM_hermitePiSchwartz (n : ℕ) :
    complexFinOneToRealCLM (SchwartzMap.hermitePiSchwartz 1 (fun _ ↦ n)) =
      TauCeti.hermiteSchwartzMap n := by
  ext x
  simp [complexFinOneToRealCLM_apply, SchwartzMap.hermitePiSchwartz_apply, euclidFinOneLIE]

/-- The `n`-th real Hermite coefficient functional on `𝓢(ℝ, ℝ)`, sending `f` to
`∫ x : ℝ, TauCeti.hermiteFunction n x * f x`. -/
noncomputable def realHermiteCoeffCLM (n : ℕ) : 𝓢(ℝ, ℝ) →L[ℝ] ℝ :=
  (SchwartzMap.integralCLM ℝ (volume : Measure ℝ)).comp
    (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
      (TauCeti.hermiteSchwartzMap n).hasTemperateGrowth)

/-- Definitional unfolding of `realHermiteCoeffCLM`. -/
theorem realHermiteCoeffCLM_def (n : ℕ) :
    realHermiteCoeffCLM n =
      (SchwartzMap.integralCLM ℝ (volume : Measure ℝ)).comp
        (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
          (TauCeti.hermiteSchwartzMap n).hasTemperateGrowth) := by
  ext f
  simp [realHermiteCoeffCLM]

/-- Evaluation formula for `realHermiteCoeffCLM`:
`realHermiteCoeffCLM n f = ∫ x : ℝ, TauCeti.hermiteFunction n x * f x`. -/
@[simp, grind =]
theorem realHermiteCoeffCLM_apply (n : ℕ) (f : 𝓢(ℝ, ℝ)) :
    realHermiteCoeffCLM n f = ∫ x : ℝ, TauCeti.hermiteFunction n x * f x := by
  simp [realHermiteCoeffCLM, SchwartzMap.integralCLM_apply, SchwartzMap.bilinLeftCLM_apply,
    mul_comm]

/-- Biorthogonality of `realHermiteCoeffCLM` and `TauCeti.hermiteSchwartzMap`. -/
@[grind =]
theorem realHermiteCoeffCLM_hermiteSchwartzMap (m n : ℕ) :
    realHermiteCoeffCLM m (TauCeti.hermiteSchwartzMap n) = if m = n then 1 else 0 := by
  simpa only [realHermiteCoeffCLM_apply, TauCeti.hermiteSchwartzMap_apply] using
    TauCeti.integral_hermiteFunction_mul_hermiteFunction m n

private lemma hermiteCoeffCLM_realToComplexFinOneCLM (n : ℕ) (f : 𝓢(ℝ, ℝ)) :
    SchwartzMap.hermiteCoeffCLM 1 (fun _ ↦ n) (realToComplexFinOneCLM f) =
      (realHermiteCoeffCLM n f : ℂ) := by
  rw [SchwartzMap.hermiteCoeffCLM_apply, realHermiteCoeffCLM_apply]
  let eMeas : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := euclidFinOneLIE.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eMeas volume volume := euclidFinOneLIE.measurePreserving
  rw [← hmp.integral_comp' (g := fun y ↦ SchwartzMap.hermitePiSchwartz 1 (fun _ ↦ n) y *
    realToComplexFinOneCLM f y)]
  simp_rw [SchwartzMap.hermitePiSchwartz_apply, realToComplexFinOneCLM_apply]
  have hfun : (fun x : ℝ ↦
      (∏ i : Fin 1, ((TauCeti.hermiteFunction n (eMeas x i) : ℝ) : ℂ)) *
        (f (eMeas x 0) : ℂ)) =
      fun x : ℝ ↦ (((TauCeti.hermiteFunction n x * f x : ℝ) : ℂ)) := by
    funext x
    simp [eMeas, euclidFinOneLIE, Complex.ofReal_mul]
  rw [hfun]
  exact integral_ofReal

private lemma schwartz_seminorm_real_eq_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k m : ℕ) (g : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℝ k m g = SchwartzMap.seminorm ℂ k m g := by
  apply le_antisymm
  · exact g.seminorm_le_bound ℝ k m (apply_nonneg _ _) fun x ↦ g.le_seminorm ℂ k m x
  · exact g.seminorm_le_bound ℂ k m (apply_nonneg _ _) fun x ↦ g.le_seminorm ℝ k m x

/-- Rapid decay of real Hermite coefficients of any Schwartz function `f : 𝓢(ℝ, ℝ)`, controlled
uniformly by a finite supremum of real Schwartz seminorms. -/
theorem exists_pow_mul_norm_realHermiteCoeffCLM_le (N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓢(ℝ, ℝ)) (n : ℕ),
        (1 + (n : ℝ)) ^ N * |realHermiteCoeffCLM n f| ≤
          C * (s.sup (schwartzSeminormFamily ℝ ℝ ℝ)) f := by
  obtain ⟨s', C', hC', hbound'⟩ := SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le 1 N
  let q' : Seminorm ℝ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    s'.sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)
  have hq'_cont : Continuous (q'.comp realToComplexFinOneCLM.toLinearMap) :=
    (Seminorm.continuous_finsetSup fun p _ ↦
      (schwartz_withSeminorms ℝ (EuclideanSpace ℝ (Fin 1)) ℂ).continuous_seminorm p).comp
      realToComplexFinOneCLM.continuous
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℝ)
    (q'.comp realToComplexFinOneCLM.toLinearMap) hq'_cont
  refine ⟨s, C' * (D : ℝ), by positivity, fun f n ↦ ?_⟩
  have h1 := hbound' (realToComplexFinOneCLM f) (fun _ ↦ n)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    hermiteCoeffCLM_realToComplexFinOneCLM, Complex.norm_real, Real.norm_eq_abs] at h1
  have hq_eq : (s'.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
      (realToComplexFinOneCLM f) ≤ q' (realToComplexFinOneCLM f) := by
    refine Seminorm.finset_sup_apply_le (apply_nonneg q' _) fun p hp ↦ ?_
    change SchwartzMap.seminorm ℂ p.1 p.2 (realToComplexFinOneCLM f) ≤ _
    rw [← schwartz_seminorm_real_eq_complex]
    exact Finset.le_sup (f := schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin 1)) ℂ) hp
      (realToComplexFinOneCLM f)
  have hsf : q' (realToComplexFinOneCLM f) ≤ (D : ℝ) * (s.sup (schwartzSeminormFamily ℝ ℝ ℝ)) f :=
    hs f
  calc (1 + (n : ℝ)) ^ N * |realHermiteCoeffCLM n f|
      ≤ C' * (s'.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
          (realToComplexFinOneCLM f) := h1
    _ ≤ C' * q' (realToComplexFinOneCLM f) := mul_le_mul_of_nonneg_left hq_eq hC'
    _ ≤ C' * ((D : ℝ) * (s.sup (schwartzSeminormFamily ℝ ℝ ℝ)) f) :=
        mul_le_mul_of_nonneg_left hsf hC'
    _ = (C' * (D : ℝ)) * (s.sup (schwartzSeminormFamily ℝ ℝ ℝ)) f := by ring

/-- **Unconditional real Hermite expansion in `𝓢(ℝ, ℝ)`**: every real Schwartz function `f` equals
the unconditionally convergent series of its Hermite projections in `𝓢(ℝ, ℝ)`. -/
theorem hasSum_realHermite_expansion (f : 𝓢(ℝ, ℝ)) :
    HasSum (fun n : ℕ ↦ realHermiteCoeffCLM n f • TauCeti.hermiteSchwartzMap n) f := by
  have hC := SchwartzMap.hasSum_hermite_expansion (realToComplexFinOneCLM f)
  have hNat : HasSum (fun n : ℕ ↦
      SchwartzMap.hermiteCoeffCLM 1 (fun _ ↦ n) (realToComplexFinOneCLM f) •
        SchwartzMap.hermitePiSchwartz 1 (fun _ ↦ n)) (realToComplexFinOneCLM f) :=
    ((Equiv.funUnique (Fin 1) ℕ).symm.hasSum_iff).2 hC
  have hR := complexFinOneToRealCLM.hasSum hNat
  rw [complexFinOneToRealCLM_realToComplexFinOneCLM] at hR
  refine hR.congr_fun fun n ↦ ?_
  rw [hermiteCoeffCLM_realToComplexFinOneCLM, Complex.coe_smul, map_smul,
    complexFinOneToRealCLM_hermitePiSchwartz]

/-- The real one-dimensional Schwartz space `𝓢(ℝ, ℝ)` is separable, with finite rational linear
combinations of Hermite functions forming a countable dense subset. -/
theorem separableSpace_schwartzMap_real : TopologicalSpace.SeparableSpace 𝓢(ℝ, ℝ) := by
  let F : (ℕ →₀ ℚ) → 𝓢(ℝ, ℝ) := fun c ↦ c.sum fun n q ↦ (q : ℝ) • TauCeti.hermiteSchwartzMap n
  refine ⟨⟨Set.range F, Set.countable_range F, ?_⟩⟩
  intro f
  rw [mem_closure_iff]
  intro U hU hfU
  have hhas := hasSum_realHermite_expansion f
  rw [HasSum] at hhas
  obtain ⟨s, hs⟩ := (hhas.eventually (hU.mem_nhds hfU)).exists
  let g : (s → ℝ) → 𝓢(ℝ, ℝ) := fun a ↦ ∑ n : s, a n • TauCeti.hermiteSchwartzMap n.val
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun n _ ↦ (continuous_apply n).smul continuous_const
  let a₀ : s → ℝ := fun n ↦ realHermiteCoeffCLM n.val f
  have hga₀ : g a₀ ∈ U := by
    change (∑ n : s, realHermiteCoeffCLM n.val f • TauCeti.hermiteSchwartzMap n.val) ∈ U
    rw [Finset.sum_coe_sort s
      (fun n ↦ realHermiteCoeffCLM n f • TauCeti.hermiteSchwartzMap n)]
    exact hs
  have hpre : g ⁻¹' U ∈ 𝓝 a₀ := hg_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hga₀)
  have hdense : DenseRange (fun q : s → ℚ ↦ fun n : s ↦ (q n : ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hdense.mem_nhds hpre
  classical
  let c : ℕ →₀ ℚ :=
    (Finsupp.equivFunOnFinite.symm (fun n : s ↦ q n)).mapDomain Subtype.val
  have hFc : F c = g (fun n : s ↦ (q n : ℝ)) := by
    simp only [F, c, g]
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rfl
  exact ⟨F c, hFc ▸ hq, ⟨c, rfl⟩⟩

end RealHermite

/-! ### Section 2: Fréchet Bilinear Continuity and `L²(ℝ)` Factorization -/

section FrechetBilinear

/-- **Joint seminorm continuity of separately continuous bilinear forms on real Fréchet spaces**:
if `E` is a real Fréchet space and `B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` is separately continuous in each
argument, then there exist continuous seminorms `p, q` on `E` and `C ≥ 0` such that
`|B x y| ≤ C * p x * q y` for all `x, y : E`. -/
theorem exists_seminorm_bound_of_bilin_frechet {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hleft : ∀ y : E, Continuous fun x ↦ B x y)
    (hright : ∀ x : E, Continuous fun y ↦ B x y) :
    ∃ (p q : Seminorm ℝ E) (C : ℝ),
      Continuous p ∧ Continuous q ∧ 0 ≤ C ∧ ∀ x y : E, |B x y| ≤ C * p x * q y := by
  have _ : IsUniformAddGroup E := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := E)
  have _ : BaireSpace E := IsFrechetSpace.baireSpace (𝕜 := ℝ) (E := E)
  obtain ⟨p, hp_mono, hp_ws⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := E)
  let U : ℕ → Set E := fun n ↦ {x : E | ∀ y : E, p n y ≤ 1 → |B x y| ≤ (n : ℝ)}
  have hU_closed (n : ℕ) : IsClosed (U n) := by
    have heq : U n = ⋂ (y : E) (_ : p n y ≤ 1), {x : E | |B x y| ≤ (n : ℝ)} := by
      ext x; simp [U]
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (hleft y).abs continuous_const
  have hU_cover : ⋃ n : ℕ, U n = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous hp_ws
      ((normSeminorm ℝ ℝ).comp (B x)) (hright x).norm
    let m : ℕ := s.sup id
    let n : ℕ := max m ⌈(C : ℝ)⌉₊
    refine ⟨n, fun y hy ↦ ?_⟩
    have hsup_le : (s.sup p) y ≤ p m y :=
      Seminorm.finset_sup_apply_le (apply_nonneg (p m) y) fun k hk ↦
        hp_mono (Finset.le_sup (f := id) hk) y
    have hpm : p m y ≤ 1 := (hp_mono (le_max_left m _) y).trans hy
    have hC_le : (C : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil (C : ℝ)).trans (Nat.cast_le.2 (le_max_right m _))
    have hbx : |B x y| ≤ (C : ℝ) * (s.sup p) y := by
      have hsy : ((normSeminorm ℝ ℝ).comp (B x)) y ≤ (C • s.sup p) y := hs y
      simpa only [Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs,
        smul_apply, NNReal.smul_def, smul_eq_mul] using hsy
    calc |B x y| ≤ (C : ℝ) * (s.sup p) y := hbx
      _ ≤ (C : ℝ) * p m y := mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg
      _ ≤ (C : ℝ) * 1 := mul_le_mul_of_nonneg_left hpm C.coe_nonneg
      _ ≤ (n : ℝ) := by linarith
  obtain ⟨n, ⟨x₀, hx₀⟩⟩ := nonempty_interior_of_iUnion_of_closed hU_closed hU_cover
  have hU_nhds : U n ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.1 hx₀
  have hshift_nhds : {x : E | x₀ + x ∈ U n} ∈ 𝓝 (0 : E) := by
    have hcont : Continuous fun x : E ↦ x₀ + x := continuous_const.add continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa only [add_zero] using hU_nhds)
  obtain ⟨⟨s, r⟩, hr, hsr⟩ := hp_ws.hasBasis_zero_ball.mem_iff.1 hshift_nhds
  let k : ℕ := s.sup id
  have hball : ∀ x : E, p k x < r → ∀ y : E, p n y ≤ 1 → |B x y| ≤ 2 * (n : ℝ) := by
    intro x hxk y hyn
    have hsup_lt : (s.sup p) x < r :=
      (Seminorm.finset_sup_apply_le (apply_nonneg (p k) x) fun j hj ↦
        hp_mono (Finset.le_sup (f := id) hj) x).trans_lt hxk
    have hx_mem : x₀ + x ∈ U n := hsr (by rwa [Seminorm.mem_ball_zero])
    have hx₀_mem : x₀ ∈ U n := interior_subset hx₀
    have hdiff : B x y = B (x₀ + x) y - B x₀ y := by simp [map_add]
    rw [hdiff]
    calc |B (x₀ + x) y - B x₀ y| ≤ |B (x₀ + x) y| + |B x₀ y| := abs_sub _ _
      _ ≤ (n : ℝ) + (n : ℝ) := add_le_add (hx_mem y hyn) (hx₀_mem y hyn)
      _ = 2 * (n : ℝ) := by ring
  refine ⟨p k, p n, 4 * (n : ℝ) / r, hp_ws.continuous_seminorm k, hp_ws.continuous_seminorm n,
    by positivity, fun x y ↦ ?_⟩
  by_cases hpy : p n y = 0
  · have hzero : B x y = 0 := by
      by_contra hne
      have habs : 0 < |B x y| := abs_pos.2 hne
      let α : ℝ := r / (2 * (p k x + 1))
      have hα_pos : 0 < α := by
        have : 0 < p k x + 1 := by linarith [apply_nonneg (p k) x]
        positivity
      have hαx : p k (α • x) < r := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg hα_pos.le]
        have hpos1 : 0 < p k x + 1 := by linarith [apply_nonneg (p k) x]
        have hlt : p k x < 2 * (p k x + 1) := by linarith [apply_nonneg (p k) x]
        calc r / (2 * (p k x + 1)) * p k x
            < r / (2 * (p k x + 1)) * (2 * (p k x + 1)) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = r := div_mul_cancel₀ r (by positivity)
      let t : ℝ := (2 * (n : ℝ) + 1) / (α * |B x y|)
      have ht_pos : 0 < t := by positivity
      have hty : p n (t • y) ≤ 1 := by
        rw [map_smul_eq_mul, hpy, mul_zero]; exact zero_le_one
      have hle := hball (α • x) hαx (t • y) hty
      have hB_eq : B (α • x) (t • y) = t * (α * B x y) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hB_eq, abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_pos hα_pos] at hle
      have heq : t * (α * |B x y|) = 2 * (n : ℝ) + 1 := by
        dsimp only [t]; field_simp [hα_pos.ne', habs.ne']
      linarith
    rw [hzero, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (apply_nonneg (p k) x)) (apply_nonneg (p n) y)
  · have hpy_pos : 0 < p n y := lt_of_le_of_ne (apply_nonneg (p n) y) (Ne.symm hpy)
    by_cases hpx : p k x = 0
    · have hzero : B x y = 0 := by
        by_contra hne
        have habs : 0 < |B x y| := abs_pos.2 hne
        let y' : E := (p n y)⁻¹ • y
        have hy' : p n y' ≤ 1 := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpy_pos.le),
            inv_mul_cancel₀ hpy_pos.ne']
        let t : ℝ := (2 * (n : ℝ) + 1) * p n y / |B x y|
        have ht_pos : 0 < t := by positivity
        have htx : p k (t • x) < r := by
          rw [map_smul_eq_mul, hpx, mul_zero]; exact hr
        have hle := hball (t • x) htx y' hy'
        have hB_eq : B (t • x) y' = (p n y)⁻¹ * (t * B x y) := by
          simp only [y', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hB_eq, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hpy_pos), abs_of_pos ht_pos] at hle
        have heq : (p n y)⁻¹ * (t * |B x y|) = 2 * (n : ℝ) + 1 := by
          dsimp only [t]; field_simp [hpy_pos.ne', habs.ne']
        linarith
      rw [hzero, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (apply_nonneg (p k) x)) (apply_nonneg (p n) y)
    · have hpx_pos : 0 < p k x := lt_of_le_of_ne (apply_nonneg (p k) x) (Ne.symm hpx)
      let x' : E := (r / (2 * p k x)) • x
      let y' : E := (p n y)⁻¹ • y
      have hx' : p k x' < r := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        have heq : r / (2 * p k x) * p k x = r / 2 := by field_simp [hpx_pos.ne']
        linarith
      have hy' : p n y' ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpy_pos.le),
          inv_mul_cancel₀ hpy_pos.ne']
      have hle := hball x' hx' y' hy'
      have hB_eq : B x' y' = (p n y)⁻¹ * (r / (2 * p k x) * B x y) := by
        simp only [x', y', map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hB_eq, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hpy_pos),
        abs_of_pos (by positivity : 0 < r / (2 * p k x))] at hle
      have hmul : 0 < 2 * p k x * p n y / r := by positivity
      have hscaled := mul_le_mul_of_nonneg_left hle hmul.le
      have hlhs : 2 * p k x * p n y / r * ((p n y)⁻¹ * (r / (2 * p k x) * |B x y|)) =
          |B x y| := by field_simp [hr.ne', hpx_pos.ne', hpy_pos.ne']
      have hrhs : 2 * p k x * p n y / r * (2 * (n : ℝ)) = 4 * (n : ℝ) / r * p k x * p n y := by
        ring
      linarith

end FrechetBilinear

section L2Factorization

private lemma sq_apply_le_mul_self_of_symm_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) (x y : E) :
    (B x y) ^ 2 ≤ B x x * B y y := by
  have hquad (t : ℝ) : 0 ≤ B x x + 2 * t * B x y + t ^ 2 * B y y := by
    have h0 := hpos (x + t • y)
    have hexp : B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsymm y x]
      ring
    linarith
  by_cases hy : B y y = 0
  · have hxy : B x y = 0 := by
      by_contra hne
      have h1 := hquad (-(B x x + 1) / (2 * B x y))
      rw [hy, mul_zero, add_zero] at h1
      have heq : 2 * (-(B x x + 1) / (2 * B x y)) * B x y = -(B x x + 1) := by
        field_simp [hne]
      linarith
    rw [hxy, hy, mul_zero, zero_pow two_ne_zero]
  · have hy_pos : 0 < B y y := lt_of_le_of_ne (hpos y) (Ne.symm hy)
    have h1 := hquad (-B x y / B y y)
    have h2 := mul_nonneg hy_pos.le h1
    have heq : B y y * (B x x + 2 * (-B x y / B y y) * B x y + (-B x y / B y y) ^ 2 * B y y) =
        B x x * B y y - (B x y) ^ 2 := by
      field_simp [hy_pos.ne']; ring
    linarith

private noncomputable def seminormOfSymmNonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) : Seminorm ℝ E where
  toFun x := Real.sqrt (B x x)
  map_zero' := by simp
  add_le' x y := by
    have hcs : |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
      have h1 := sq_apply_le_mul_self_of_symm_nonneg B hsymm hpos x y
      rw [← Real.sqrt_mul (hpos x), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    have hle : B (x + y) (x + y) ≤ (Real.sqrt (B x x) + Real.sqrt (B y y)) ^ 2 := by
      have hexp : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
        simp only [map_add, LinearMap.add_apply, hsymm y x]; ring
      have hsq : (Real.sqrt (B x x) + Real.sqrt (B y y)) ^ 2 =
          B x x + 2 * (Real.sqrt (B x x) * Real.sqrt (B y y)) + B y y := by
        rw [add_sq, Real.sq_sqrt (hpos x), Real.sq_sqrt (hpos y)]; ring
      linarith [le_abs_self (B x y)]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  neg' x := by simp [map_neg]
  smul' c x := by
    have hexp : B (c • x) (c • x) = c ^ 2 * B x x := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hexp, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma isHilbert_seminormOfSymmNonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) :
    (seminormOfSymmNonneg B hsymm hpos).IsHilbert := by
  intro x y
  change Real.sqrt (B (x + y) (x + y)) * Real.sqrt (B (x + y) (x + y)) +
      Real.sqrt (B (x - y) (x - y)) * Real.sqrt (B (x - y) (x - y)) =
    2 * (Real.sqrt (B x x) * Real.sqrt (B x x) + Real.sqrt (B y y) * Real.sqrt (B y y))
  rw [Real.mul_self_sqrt (hpos _), Real.mul_self_sqrt (hpos _),
    Real.mul_self_sqrt (hpos _), Real.mul_self_sqrt (hpos _)]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsymm y x]
  ring

private lemma continuous_seminorm_of_le_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p q : Seminorm ℝ E}
    (hq : Continuous q) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x, p x ≤ C * q x) :
    Continuous p := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hball : q.ball 0 (ε / (C + 1)) ∈ 𝓝 (0 : E) :=
    q.ball_mem_nhds hq (by positivity)
  have hnhds : (fun x : E ↦ x - x₀) ⁻¹' q.ball 0 (ε / (C + 1)) ∈ 𝓝 x₀ := by
    have hsub_cont : Continuous fun x : E ↦ x - x₀ := continuous_id.sub continuous_const
    exact hsub_cont.continuousAt.preimage_mem_nhds (by simpa only [sub_self] using hball)
  filter_upwards [hnhds] with x hx
  rw [Set.mem_preimage, Seminorm.mem_ball_zero] at hx
  rw [Real.dist_eq]
  have hsub : |p x - p x₀| ≤ p (x - x₀) := by
    rw [abs_le]
    constructor
    · have h1 : p x₀ ≤ p (x₀ - x) + p x := by
        simpa only [sub_add_cancel] using map_add_le_add p (x₀ - x) x
      rw [map_sub_rev] at h1
      linarith
    · have h2 : p x ≤ p (x - x₀) + p x₀ := by
        simpa only [sub_add_cancel] using map_add_le_add p (x - x₀) x₀
      linarith
  calc |p x - p x₀| ≤ p (x - x₀) := hsub
    _ ≤ C * q (x - x₀) := hle (x - x₀)
    _ ≤ (C + 1) * q (x - x₀) := by nlinarith [apply_nonneg q (x - x₀)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma hasSum_extend_sq {ι : Type*} (e : ι → ℕ) (he : Function.Injective e)
    (x : lp (fun _ : ι ↦ ℝ) 2) :
    HasSum (fun n : ℕ ↦ ‖Function.extend e (fun i ↦ x i) 0 n‖ ^ (2 : ℝ≥0∞).toReal)
      (∑' i : ι, ‖x i‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hx : Summable (fun i : ι ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff hp).1 x.memℓp
  have hzero : ∀ n ∉ Set.range e,
      ‖Function.extend e (fun i ↦ x i) 0 n‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
    intro n hn
    have hne : ¬ ∃ i, e i = n := by simpa [Set.mem_range] using hn
    rw [Function.extend_apply' _ _ _ hne, Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne']
  refine (he.hasSum_iff hzero).1 ?_
  simpa only [Function.comp_def, he.extend_apply] using hx.hasSum

private noncomputable def lpExtendIsometry {ι : Type*} (e : ι → ℕ) (he : Function.Injective e) :
    lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toLinearMap :=
    { toFun := fun x ↦
        ⟨Function.extend e (fun i ↦ x i) 0, by
          change Memℓp (Function.extend e (fun i ↦ x i) 0) 2
          rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
          exact (hasSum_extend_sq e he x).summable⟩
      map_add' := fun x y ↦ by
        ext n
        change Function.extend e (fun i ↦ (x + y) i) 0 n =
          Function.extend e (fun i ↦ x i) 0 n + Function.extend e (fun i ↦ y i) 0 n
        by_cases hn : ∃ i, e i = n
        · obtain ⟨i, rfl⟩ := hn; simp [he.extend_apply]
        · simp [Function.extend_apply' _ _ _ hn]
      map_smul' := fun c x ↦ by
        ext n
        change Function.extend e (fun i ↦ (c • x) i) 0 n =
          c * Function.extend e (fun i ↦ x i) 0 n
        by_cases hn : ∃ i, e i = n
        · obtain ⟨i, rfl⟩ := hn; simp [he.extend_apply]
        · simp [Function.extend_apply' _ _ _ hn] }
  norm_map' := fun x ↦ by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hhas := hasSum_extend_sq e he x
    let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
      ⟨Function.extend e (fun i ↦ x i) 0, (memℓp_gen_iff hp).2 hhas.summable⟩
    have hsq : ‖y‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
      exact hhas.tsum_eq
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2, Real.rpow_two, Real.rpow_two] at hsq
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg y]

/-- **Factorization of continuous symmetric nonnegative covariance operators on `𝓢(ℝ, ℝ)` via
`L²(ℝ)`**: every continuous linear operator `A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ)` that is
symmetric and nonnegative factors as `A s₁ s₂ = ⟪T s₁, T s₂⟫_ℝ` for a continuous linear map
`T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem exists_factorization_L2_of_symm_nonneg
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) :
    ∃ T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      ∀ s₁ s₂, A s₁ s₂ = inner ℝ (T s₁) (T s₂) := by
  let B : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun s₁ ↦ (A s₁).toLinearMap
      map_add' := fun s₁ s₂ ↦ by ext t; simp
      map_smul' := fun c s₁ ↦ by ext t; simp }
  have hB_left (t : 𝓢(ℝ, ℝ)) : Continuous fun s ↦ B s t := by
    change Continuous fun s ↦ (A s) t
    exact (continuous_eval_const t).comp A.continuous
  have hB_right (s : 𝓢(ℝ, ℝ)) : Continuous fun t ↦ B s t := (A s).continuous
  have _ : IsFrechetSpace ℝ 𝓢(ℝ, ℝ) := SchwartzMap.isFrechetSpace
  obtain ⟨p₁, p₂, C, hp₁, hp₂, hC, hbound⟩ :=
    exists_seminorm_bound_of_bilin_frechet B hB_left hB_right
  let pA : Seminorm ℝ 𝓢(ℝ, ℝ) := seminormOfSymmNonneg B hsymm hpos
  have hpA_hilb : pA.IsHilbert := isHilbert_seminormOfSymmNonneg B hsymm hpos
  have hpA_cont : Continuous pA := by
    let q : Seminorm ℝ 𝓢(ℝ, ℝ) := p₁ ⊔ p₂
    have hq_cont : Continuous q := hp₁.max hp₂
    refine continuous_seminorm_of_le_mul hq_cont (Real.sqrt_nonneg C) fun s ↦ ?_
    change Real.sqrt (A s s) ≤ Real.sqrt C * max (p₁ s) (p₂ s)
    have hle : A s s ≤ C * (max (p₁ s) (p₂ s)) ^ 2 := by
      have h1 := hbound s s
      change |A s s| ≤ C * p₁ s * p₂ s at h1
      rw [abs_of_nonneg (hpos s)] at h1
      have hm1 : p₁ s ≤ max (p₁ s) (p₂ s) := le_max_left _ _
      have hm2 : p₂ s ≤ max (p₁ s) (p₂ s) := le_max_right _ _
      calc A s s ≤ C * p₁ s * p₂ s := h1
        _ ≤ C * max (p₁ s) (p₂ s) * max (p₁ s) (p₂ s) := by gcongr
        _ = C * (max (p₁ s) (p₂ s)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hle).trans_eq <| by
      rw [Real.sqrt_mul hC, Real.sqrt_sq (le_trans (apply_nonneg p₁ s) (le_max_left _ _))]
  let _ : InnerProductSpace ℝ pA.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hpA_hilb
  have _ : TopologicalSpace.SeparableSpace 𝓢(ℝ, ℝ) := separableSpace_schwartzMap_real
  have _ : TopologicalSpace.SeparableSpace pA.LocalCompletion :=
    pA.denseRange_toLocalCompletion.separableSpace (pA.continuous_toLocalCompletion hpA_cont)
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ pA.LocalCompletion
  have _ : Countable ι := b.separableSpace_iff_countable.1 inferInstance
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let J : pA.LocalCompletion →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (TauCeti.hermiteHilbertBasis ℝ).repr.symm.toLinearIsometry.comp
      ((lpExtendIsometry e he).comp b.repr.toLinearIsometry)
  let π : 𝓢(ℝ, ℝ) →L[ℝ] pA.LocalCompletion :=
    ⟨pA.toLocalCompletion, pA.continuous_toLocalCompletion hpA_cont⟩
  refine ⟨J.toContinuousLinearMap.comp π, fun s₁ s₂ ↦ ?_⟩
  change A s₁ s₂ = ⟪J (pA.toLocalCompletion s₁), J (pA.toLocalCompletion s₂)⟫_ℝ
  rw [J.inner_map_map]
  have hadd := norm_add_sq_real (pA.toLocalCompletion s₁) (pA.toLocalCompletion s₂)
  have hsub := norm_sub_sq_real (pA.toLocalCompletion s₁) (pA.toLocalCompletion s₂)
  rw [← map_add, Seminorm.norm_toLocalCompletion, Seminorm.norm_toLocalCompletion,
    Seminorm.norm_toLocalCompletion] at hadd
  rw [← map_sub, Seminorm.norm_toLocalCompletion, Seminorm.norm_toLocalCompletion,
    Seminorm.norm_toLocalCompletion] at hsub
  have hp_sq (s : 𝓢(ℝ, ℝ)) : (pA s) ^ 2 = A s s := Real.sq_sqrt (hpos s)
  rw [hp_sq, hp_sq, hp_sq] at hadd hsub
  have hexp_add : A (s₁ + s₂) (s₁ + s₂) = A s₁ s₁ + 2 * A s₁ s₂ + A s₂ s₂ := by
    simp only [map_add, add_apply, hsymm s₂ s₁]; ring
  have hexp_sub : A (s₁ - s₂) (s₁ - s₂) = A s₁ s₁ - 2 * A s₁ s₂ + A s₂ s₂ := by
    simp only [map_sub, sub_apply, hsymm s₂ s₁]; ring
  linarith

end L2Factorization

/-! ### Section 3: Canonical `L²(ℝ)` Covariance Operator Witness -/

section L2CovarianceWitness

/-- The canonical `L²(ℝ)` inner-product covariance operator `𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ)`,
sending `s₁` to `s₂ ↦ ∫ x : ℝ, s₁ x * s₂ x`. -/
noncomputable def l2CovarianceOp : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ) :=
  let ι : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure ℝ)
  let B : 𝓢(ℝ, ℝ) →ₗ[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ) :=
    { toFun := fun s₁ ↦ (innerSL ℝ (ι s₁)).comp ι
      map_add' := fun s₁ s₂ ↦ by ext t; simp
      map_smul' := fun c s₁ ↦ by ext t; simp }
  { toLinearMap := B
    cont := ContinuousLinearMap.continuous_of_continuous_uncurry B
      (continuous_inner.comp
        ((ι.continuous.comp continuous_fst).prodMk (ι.continuous.comp continuous_snd))) }

/-- Integral formula for `l2CovarianceOp`:
`l2CovarianceOp s₁ s₂ = ∫ x : ℝ, s₁ x * s₂ x`. -/
@[simp, grind =]
theorem l2CovarianceOp_apply (s₁ s₂ : 𝓢(ℝ, ℝ)) :
    l2CovarianceOp s₁ s₂ = ∫ x : ℝ, s₁ x * s₂ x := by
  change ⟪s₁.toLp 2 (volume : Measure ℝ), s₂.toLp 2 (volume : Measure ℝ)⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [s₁.coeFn_toLp (p := 2) two_ne_zero volume,
    s₂.coeFn_toLp (p := 2) two_ne_zero volume] with x h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]

/-- Symmetry of `l2CovarianceOp`. -/
theorem l2CovarianceOp_symm (s₁ s₂ : 𝓢(ℝ, ℝ)) :
    l2CovarianceOp s₁ s₂ = l2CovarianceOp s₂ s₁ := by
  simp only [l2CovarianceOp_apply, mul_comm]

/-- Nonnegativity of `l2CovarianceOp`. -/
theorem l2CovarianceOp_nonneg (s : 𝓢(ℝ, ℝ)) :
    0 ≤ l2CovarianceOp s s := by
  rw [l2CovarianceOp_apply]
  exact integral_nonneg fun x ↦ mul_self_nonneg (s x)

end L2CovarianceWitness

end SchwartzMap
