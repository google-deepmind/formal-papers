/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.NumberOperator

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Unbounded Differential Second Quantization $\mathrm{d}\Gamma(A)$

Unbounded differential second quantization `SymmetricFock.dGamma` for any self-adjoint
operator $A : H \to_L H$ via Stone's theorem on each symmetric tensor sector
`SymmetricFock.dGammaSectorOp`, including:

* Positivity and monotonicity of `dGammaSector` for bounded operators;
* Self-adjointness and nonnegativity of `dGamma A hA`;
* Sectorwise spectral fractional powers `(dGamma A hA).rpow ...`;
* Form monotonicity `0 ≤ A ≤ B → ‖(dGamma A)^{1/2} Ψ‖ ≤ ‖(dGamma B)^{1/2} Ψ‖`;
* Identification `dGamma 1 = numberOp` and `dGamma P ≤ numberOp` for `0 ≤ P ≤ 1`;
* Unitary-group second quantization `exp(i t dGamma A) = Γ(exp(i t A))`.

## Main declarations

* `SymmetricFock.isSelfAdjoint_dGammaSector`, `SymmetricFock.dGammaSector_nonneg`,
  `SymmetricFock.dGammaSector_mono`
* `SymmetricFock.cutProj`, `SymmetricFock.cutOp`, `SymmetricFock.cutRpowOp`,
  `SymmetricFock.norm_cutRpowOp_apply_le`, `SymmetricFock.cutSqrtOp_adjoint_comp_self`
* `SymmetricFock.dGammaSectorGroup`, `SymmetricFock.isUnitary_dGammaSectorGroup`,
  `SymmetricFock.dGammaSectorOp`, `SymmetricFock.isSelfAdjoint_dGammaSectorOp`,
  `SymmetricFock.isNonnegative_dGammaSectorOp`, `SymmetricFock.symPow_mem_dGammaSectorOp`,
  `SymmetricFock.dGammaSectorOp_toPMap_top`,
  `SymmetricFock.re_inner_dGammaSector_cut_le_rpow_half`,
  `SymmetricFock.mem_dGammaSectorOp_rpow_half_of_cut_le`,
  `SymmetricFock.dGammaSectorOp_rpow_half_mono`
* `SymmetricFock.dGamma`, `SymmetricFock.isSelfAdjoint_dGamma`,
  `SymmetricFock.isNonnegative_dGamma`, `SymmetricFock.rpow_dGamma`,
  `SymmetricFock.dGamma_rpow_half_mono`, `SymmetricFock.re_inner_dGamma_le_of_le`,
  `SymmetricFock.dGamma_one_eq_numberOp`, `SymmetricFock.dGamma_bounded_le_numberOp`,
  `SymmetricFock.pvmUnitaryEquiv`, `SymmetricFock.pvmUnitaryGroup_dGamma_eq_secondQuantUnitary`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-! ### 1. Positivity and Monotonicity of Bounded Sector Second Quantization -/

theorem isSelfAdjoint_dGammaSector {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (n : ℕ) :
    IsSelfAdjoint (dGammaSector n B) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, dGammaSector_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, hB.star_eq]

/-- Positivity of `dGammaSector n B` when `0 ≤ B`. -/
theorem dGammaSector_nonneg {B : H →L[ℂ] H} (hB : 0 ≤ B) (n : ℕ) : 0 ≤ dGammaSector n B := by
  let R : H →L[ℂ] H := cfc Real.sqrt B
  have hR_sa : IsSelfAdjoint R := cfc_predicate _ B
  have hBR : B = R.adjoint ∘L R := by
    have hmul : R * R = B := by
      rw [← cfc_mul Real.sqrt Real.sqrt B (by fun_prop) (by fun_prop)]
      exact (cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hB hx)).trans
        (cfc_id ℝ B)
    rw [ContinuousLinearMap.mul_def] at hmul
    rw [← ContinuousLinearMap.star_eq_adjoint, hR_sa.star_eq]
    exact hmul.symm
  have hsa := isSelfAdjoint_dGammaSector
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).isSelfAdjoint n
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨hsa.isSymmetric, fun φ ↦ ?_⟩
  have hsym : ⟪dGammaSector n B φ, φ⟫_ℂ = ⟪φ, dGammaSector n B φ⟫_ℂ := hsa.isSymmetric φ φ
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsym, hBR]
  cases n with
  | zero => simp
  | succ m =>
    rw [re_inner_dGammaSector_comp_adjoint_self]
    positivity

/-- Monotonicity `B₁ ≤ B₂ → dGammaSector n B₁ ≤ dGammaSector n B₂`. -/
theorem dGammaSector_mono {B₁ B₂ : H →L[ℂ] H} (h : B₁ ≤ B₂) (n : ℕ) :
    dGammaSector n B₁ ≤ dGammaSector n B₂ := by
  rw [← sub_nonneg, ← dGammaSector_sub]; exact dGammaSector_nonneg (sub_nonneg.mpr h) n

/-! ### 2. Spectral Cutoffs and Sector Generator `dGammaSectorOp` -/

/-- Spectral cutoff projection `P_A([-M, M])` of a self-adjoint operator `A`. -/
def cutProj (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (M : ℕ) : H →L[ℂ] H :=
  (A.spectralPVM hA).proj (Set.Icc (-(M : ℝ)) M) measurableSet_Icc

private lemma truncate_ofReal_apply {f : ℝ → ℝ}
    {hf : Measurable (fun r : ℝ ↦ (f r : ℂ))} (n : ℕ) (r : ℝ) :
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ)) hf (n : ℝ) r =
      if |f r| ≤ (n : ℝ) then (f r : ℂ) else 0 := by
  simp [BoundedBorelFunction.truncate_apply, Set.indicator_apply]

/-- Spectral cutoff bounded operator `A P_A([-M, M])` of a self-adjoint operator `A`. -/
def cutOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (M : ℕ) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (BoundedBorelFunction.truncate (fun r : ℝ ↦ (r : ℂ))
    Complex.continuous_ofReal.measurable (M : ℝ))

/-- Spectral cutoff fractional-power operator `f_{p, K}(A)` of a self-adjoint operator `A`. -/
def cutRpowOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (p : ℝ) (K : ℕ) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (BoundedBorelFunction.truncate
    (fun r : ℝ ↦ (((max r 0) ^ p : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (LinearPMap.measurable_max_zero_rpow p)) (K : ℝ))

theorem cutProj_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (M : ℕ) :
    cutProj A hA M = (A.spectralPVM hA).proj (Set.Icc (-(M : ℝ)) M) measurableSet_Icc := rfl

theorem cutOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (M : ℕ) :
    cutOp A hA M = (A.spectralPVM hA).integral (BoundedBorelFunction.truncate
      (fun r : ℝ ↦ (r : ℂ)) Complex.continuous_ofReal.measurable (M : ℝ)) := rfl

theorem cutRpowOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (p : ℝ) (K : ℕ) :
    cutRpowOp A hA p K = (A.spectralPVM hA).integral (BoundedBorelFunction.truncate
      (fun r : ℝ ↦ (((max r 0) ^ p : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (LinearPMap.measurable_max_zero_rpow p))
      (K : ℝ)) := rfl

@[simp] theorem adjoint_cutRpowOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (p : ℝ) (K : ℕ) :
    (cutRpowOp A hA p K).adjoint = cutRpowOp A hA p K := by
  rw [← ContinuousLinearMap.star_eq_adjoint, cutRpowOp_def, ← map_star]; congr 1
  ext r; rw [BoundedBorelFunction.star_apply, truncate_ofReal_apply]; split_ifs <;> simp

/-- Norm bound `‖cutRpowOp A hA p K u‖ ≤ ‖A.rpow hA hA_nn p u‖`. -/
theorem norm_cutRpowOp_apply_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (p : ℝ) (K : ℕ) (u : (A.rpow hA hA_nn p).domain) :
    ‖cutRpowOp A hA p K (u : H)‖ ≤ ‖A.rpow hA hA_nn p u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [cutRpowOp_def, (A.spectralPVM hA).norm_sq_integral_apply, LinearPMap.norm_sq_rpow_apply]
  let g : BoundedBorelFunction ℝ := BoundedBorelFunction.truncate
    (fun r : ℝ ↦ (((max r 0) ^ p : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (LinearPMap.measurable_max_zero_rpow p)) (K : ℝ)
  refine integral_mono (Integrable.of_bound
    (g.measurable.norm.pow_const 2).aestronglyMeasurable
    (‖g‖ ^ 2)
    (Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm r) 2))
    ((LinearPMap.mem_rpow_domain_iff hA hA_nn p _).mp u.property) fun r ↦ ?_
  dsimp only [g]; rw [truncate_ofReal_apply]; split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp [sq_nonneg]

private lemma apply_cutProj_eq_cutOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (M : ℕ) (x : H) :
    ∃ hx : cutProj A hA M x ∈ A.domain, A ⟨cutProj A hA M x, hx⟩ = cutOp A hA M x := by
  have hx : cutProj A hA M x ∈ A.domain := LinearPMap.spectralProj_Icc_mem_domain hA M x
  refine ⟨hx, (linearPMap_congr_apply (LinearPMap.borelFunc_id hA).symm hx
    (by rwa [LinearPMap.borelFunc_id hA])).trans ?_⟩
  have hlim := LinearPMap.tendsto_borelFunc_apply hA measurable_id
    ⟨cutProj A hA M x, by rwa [LinearPMap.borelFunc_id hA]⟩
  refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
  filter_upwards [Filter.Ici_mem_atTop M] with m (hm : M ≤ m)
  change ((A.spectralPVM hA).integral _ * (A.spectralPVM hA).proj _ _) x = cutOp A hA M x
  rw [cutOp_def, ← (A.spectralPVM hA).integral_indicator measurableSet_Icc, ← map_mul]
  refine congrArg (fun S : H →L[ℂ] H ↦ S x) (congrArg (A.spectralPVM hA).integral ?_)
  ext r
  by_cases hr : r ∈ Set.Icc (-(M : ℝ)) M
  · simp [(abs_le.mpr hr).trans (Nat.cast_le.mpr hm), Set.indicator_of_mem hr, abs_le.mpr hr]
  · simp [hr, show ¬ |r| ≤ (M : ℝ) from fun h ↦ hr (abs_le.mp h)]

omit [CompleteSpace H] in
private lemma tendsto_mapPow_apply {ι' : Type*} {l : Filter ι'} {F : ι' → H →L[ℂ] H}
    (hF_norm : ∀ a, ‖F a‖ ≤ 1) (hF_lim : ∀ x : H, Tendsto (fun a ↦ F a x) l (𝓝 x)) :
    ∀ (n : ℕ) (ψ : TensorPow H n), Tendsto (fun a ↦ TensorPow.mapPow (F a) n ψ) l (𝓝 ψ)
  | 0, ψ => by simp [tendsto_const_nhds]
  | m + 1, ψ => by
    have ih := fun χ : TensorPow H m ↦ tendsto_mapPow_apply hF_norm hF_lim m χ
    let S : Submodule ℂ (TensorPow H (m + 1)) :=
      { carrier := {χ | Tendsto (fun a ↦ TensorPow.mapPow (F a) (m + 1) χ) l (𝓝 χ)}
        zero_mem' := by simp [tendsto_const_nhds]
        add_mem' := fun {a b} ha hb ↦ by
          dsimp only [Set.mem_ofPred_eq] at ha hb ⊢; simpa only [map_add] using ha.add hb
        smul_mem' := fun c {a} ha ↦ by
          dsimp only [Set.mem_ofPred_eq] at ha ⊢; simpa only [map_smul] using ha.const_smul c }
    have hmem (χ : TensorPow H (m + 1)) :
        χ ∈ S ↔ Tendsto (fun a ↦ TensorPow.mapPow (F a) (m + 1) χ) l (𝓝 χ) := Iff.rfl
    have hcl : IsClosed (S : Set (TensorPow H (m + 1))) := by
      rw [← closure_subset_iff_isClosed]; intro χ hχ
      have hχ' := Metric.mem_closure_iff.mp hχ
      rw [SetLike.mem_coe, hmem, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨ξ, hξS, hdist⟩ := hχ' (ε / 3) (by positivity)
      rw [dist_eq_norm] at hdist
      filter_upwards [(Metric.tendsto_nhds.mp ((hmem ξ).mp hξS)) (ε / 3) (by positivity)] with a ha
      rw [dist_eq_norm] at ha ⊢
      have htri : ‖TensorPow.mapPow (F a) (m + 1) χ - χ‖ ≤
          ‖TensorPow.mapPow (F a) (m + 1) (χ - ξ)‖ +
            ‖TensorPow.mapPow (F a) (m + 1) ξ - ξ‖ + ‖χ - ξ‖ := by
        have hsub : TensorPow.mapPow (F a) (m + 1) χ - χ =
            TensorPow.mapPow (F a) (m + 1) (χ - ξ) +
              (TensorPow.mapPow (F a) (m + 1) ξ - ξ) + (ξ - χ) := by
          rw [map_sub]; abel
        have h1' := norm_add_le
          (TensorPow.mapPow (F a) (m + 1) (χ - ξ) + (TensorPow.mapPow (F a) (m + 1) ξ - ξ)) (ξ - χ)
        have h2' := norm_add_le (TensorPow.mapPow (F a) (m + 1) (χ - ξ))
          (TensorPow.mapPow (F a) (m + 1) ξ - ξ)
        rw [hsub]; rw [norm_sub_rev ξ χ] at h1'; linarith [h1', h2']
      have h1 : ‖TensorPow.mapPow (F a) (m + 1) (χ - ξ)‖ ≤ ‖χ - ξ‖ :=
        ((TensorPow.mapPow (F a) (m + 1)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
          ((TensorPow.norm_mapPow_le _ _).trans
            ((pow_le_pow_left₀ (norm_nonneg _) (hF_norm a) (m + 1)).trans_eq (one_pow _))))
      linarith
    have htmul (v : H) (ξ : TensorPow H m) : TensorPow.succIncl m (v ⊗ₜ[ℂ] ξ) ∈ S := by
      rw [hmem]
      let g : ι' → H × TensorPow H m := fun a ↦ (F a v, TensorPow.mapPow (F a) m ξ)
      let h : H × TensorPow H m → TensorPow H (m + 1) :=
        fun p ↦ TensorPow.succIncl m (p.1 ⊗ₜ[ℂ] p.2)
      have hfun : (fun a ↦ TensorPow.mapPow (F a) (m + 1) (TensorPow.succIncl m (v ⊗ₜ[ℂ] ξ))) =
          h ∘ g := funext fun a ↦ TensorPow.mapPow_succ_tmul (F a) m v ξ
      have hcont : Continuous h := (TensorPow.succIncl m).continuous.comp
        (TensorProduct.mkL ℂ H (TensorPow H m)).continuous₂
      rw [hfun]
      exact (hcont.tendsto (v, ξ)).comp ((hF_lim v).prodMk_nhds (ih ξ))
    have hrng : Set.range (TensorPow.succIncl (H := H) m) ⊆ (S : Set (TensorPow H (m + 1))) := by
      rintro _ ⟨x, rfl⟩
      exact TensorProduct.inductionOn x (fun v ξ ↦ htmul v ξ)
        (fun x y hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
    exact hcl.closure_subset_iff.mpr hrng (TensorPow.denseRange_succIncl m ψ)

/-- Strongly continuous unitary group `t ↦ (exp(i t A))^{\vee n}` on `SymSector H n`. -/
def dGammaSectorGroup (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    Semigroups.StronglyContinuousGroup (SymSector H n) where
  toFun t := (symMap n ((A.spectralPVM hA).integral (expISymbol t))).restrictScalars ℝ
  map_zero' := by
    ext φ : 1
    change symMap n ((A.spectralPVM hA).integral (expISymbol 0)) φ = φ
    rw [expISymbol_zero, map_one, ContinuousLinearMap.one_def, symMap_id,
      ContinuousLinearMap.id_apply]
  map_add' s t := by
    ext φ : 1; simp [expISymbol_add, ContinuousLinearMap.mul_def, symMap_comp]
  continuousAt_zero' φ := by
    change Tendsto (fun t : ℝ ↦ symMap n ((A.spectralPVM hA).integral (expISymbol t)) φ)
      (𝓝 0) (𝓝 (symMap n ((A.spectralPVM hA).integral (expISymbol 0)) φ))
    rw [expISymbol_zero, map_one, ContinuousLinearMap.one_def, symMap_id,
      ContinuousLinearMap.id_apply, tendsto_subtype_rng]
    exact tendsto_mapPow_apply
      (fun t ↦ (A.spectralPVM hA).norm_integral_le zero_le_one fun r ↦ by
        simp [Complex.norm_exp, show (Complex.I * (t : ℂ) * (r : ℂ)).re = 0 by simp])
      (fun x ↦ by
        have h := (pvmUnitaryGroup (A.spectralPVM hA)).continuousAt_zero' x
        change Tendsto (fun t : ℝ ↦ (pvmUnitaryGroup (A.spectralPVM hA) t) x) (𝓝 0)
          (𝓝 ((pvmUnitaryGroup (A.spectralPVM hA) 0) x)) at h
        simpa only [pvmUnitaryGroup_apply, expISymbol_zero, map_one, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply] using h) n φ

private theorem dGammaSectorGroup_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ)
    (t : ℝ) (φ : SymSector H n) :
    dGammaSectorGroup A hA n t φ = symMap n ((A.spectralPVM hA).integral (expISymbol t)) φ :=
  rfl

theorem isUnitary_dGammaSectorGroup (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    (dGammaSectorGroup A hA n).IsUnitary :=
  Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t φ ψ ↦ by
    let U : H →L[ℂ] H := (A.spectralPVM hA).integral (expISymbol t)
    have hU : U.adjoint ∘L U = .id ℂ H := by
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
        ← map_mul, star_expISymbol, ← expISymbol_add, neg_add_cancel, expISymbol_zero, map_one,
        ContinuousLinearMap.one_def]
    rw [dGammaSectorGroup_apply, dGammaSectorGroup_apply,
      ← ContinuousLinearMap.adjoint_inner_left, symMap_adjoint, ← ContinuousLinearMap.comp_apply,
      ← symMap_comp, hU, symMap_id, ContinuousLinearMap.id_apply]

/-- Unbounded `n`-particle differential second quantization `dΓ_n(A)` on `SymSector H n`. -/
def dGammaSectorOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    SymSector H n →ₗ.[ℂ] SymSector H n :=
  (dGammaSectorGroup A hA n).stoneGenerator (isUnitary_dGammaSectorGroup A hA n)

theorem dGammaSectorOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    dGammaSectorOp A hA n =
      (dGammaSectorGroup A hA n).stoneGenerator (isUnitary_dGammaSectorGroup A hA n) := rfl

/-- Every `n`-particle second quantization `dGammaSectorOp A hA n` is self-adjoint. -/
theorem isSelfAdjoint_dGammaSectorOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    IsSelfAdjoint (dGammaSectorOp A hA n) :=
  (dGammaSectorGroup A hA n).isSelfAdjoint_stoneGenerator (isUnitary_dGammaSectorGroup A hA n)

theorem mem_dGammaSectorOp_of_tendsto {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {n : ℕ}
    {φ χ : SymSector H n} (h : Tendsto (fun t : ℝ ↦ (1 / t) • (dGammaSectorGroup A hA n t φ - φ))
      (𝓝[>] 0) (𝓝 (Complex.I • χ))) :
    ∃ hφ : φ ∈ (dGammaSectorOp A hA n).domain, dGammaSectorOp A hA n ⟨φ, hφ⟩ = χ := by
  let G := dGammaSectorGroup A hA n; have hU := isUnitary_dGammaSectorGroup A hA n
  have hmemG : φ ∈ G.domain := (G.mem_domain_iff_tendsto φ).mpr ⟨Complex.I • χ, h⟩
  have hdom : φ ∈ (dGammaSectorOp A hA n).domain := by
    rw [dGammaSectorOp_def, G.stoneGenerator_domain hU, G.mem_complexDomain_iff hU]; exact hmemG
  refine ⟨hdom, ?_⟩; change G.stoneGenerator hU ⟨φ, hdom⟩ = χ
  rw [G.stoneGenerator_apply hU, G.complexGenerator_apply hU, G.generator_eq_of_tendsto hmemG h,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem tendsto_pvmUnitaryGroup_slope {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : A.domain) :
    Tendsto (fun t : ℝ ↦ (1 / t) •
      ((A.spectralPVM hA).integral (expISymbol t) (x : H) - (x : H)))
      (𝓝[>] 0) (𝓝 (Complex.I • A x)) := by
  let U := pvmUnitaryGroup (A.spectralPVM hA)
  have hU := isUnitary_pvmUnitaryGroup (A.spectralPVM hA)
  have hgen := complexGenerator_pvmUnitaryGroup_spectralPVM hA
  have hxdom : (x : H) ∈ U.domain := by
    rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen]; exact x.property
  obtain ⟨y, hy⟩ := (U.mem_domain_iff_tendsto (x : H)).mp hxdom
  have h2 : U.complexGenerator hU
      ⟨(x : H), by rwa [U.complexGenerator_domain, U.mem_complexDomain_iff]⟩ =
      (Complex.I • A) x := linearPMap_congr_apply hgen _ x.property
  rw [U.complexGenerator_apply] at h2
  have hy_eq : y = Complex.I • A x := (U.generator_eq_of_tendsto hxdom hy).symm.trans h2
  rwa [← hy_eq]

omit [CompleteSpace H] in
private lemma tendsto_slope_purePow {γ : ℝ → H} {γ' : H}
    (hγ : Tendsto (fun t : ℝ ↦ (1 / t) • (γ t - γ 0)) (𝓝[>] 0) (𝓝 γ')) :
    ∀ n : ℕ, Tendsto (fun t : ℝ ↦ (1 / t) • (TensorPow.purePow n (γ t) - TensorPow.purePow n (γ 0)))
      (𝓝[>] 0) (𝓝 (TensorPow.dirDerivPurePow n (γ 0) γ'))
  | 0 => by simp [TensorPow.purePow, TensorPow.dirDerivPurePow]
  | m + 1 => by
    have hcont : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := by
      have hm := (tendsto_id.mono_left nhdsWithin_le_nhds).smul hγ; rw [zero_smul] at hm
      have hev : (fun t : ℝ ↦ id t • (1 / t) • (γ t - γ 0)) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ γ t - γ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [id_eq, smul_smul, mul_one_div_cancel ht.ne', one_smul]
      simpa using (hm.congr' hev).add_const (γ 0)
    have ih := tendsto_slope_purePow hγ m
    have hsplit :
        (fun t : ℝ ↦ (1 / t) • (TensorPow.purePow (m + 1) (γ t) - TensorPow.purePow (m + 1) (γ 0)))
          =ᶠ[𝓝[>] 0] fun t : ℝ ↦
            TensorPow.succIncl m (((1 / t) • (γ t - γ 0)) ⊗ₜ[ℂ] TensorPow.purePow m (γ 0)) +
              TensorPow.succIncl m (γ t ⊗ₜ[ℂ] ((1 / t) •
                (TensorPow.purePow m (γ t) - TensorPow.purePow m (γ 0)))) := by
      filter_upwards with t
      simp_rw [← Complex.coe_smul]
      have heq : (((1 / t : ℝ) : ℂ) • (γ t ⊗ₜ[ℂ] TensorPow.purePow m (γ t) -
          γ 0 ⊗ₜ[ℂ] TensorPow.purePow m (γ 0))) =
          (((1 / t : ℝ) : ℂ) • (γ t - γ 0)) ⊗ₜ[ℂ] TensorPow.purePow m (γ 0) +
            γ t ⊗ₜ[ℂ] (((1 / t : ℝ) : ℂ) •
              (TensorPow.purePow m (γ t) - TensorPow.purePow m (γ 0))) := by
        calc
          (((1 / t : ℝ) : ℂ) • (γ t ⊗ₜ[ℂ] TensorPow.purePow m (γ t) -
              γ 0 ⊗ₜ[ℂ] TensorPow.purePow m (γ 0)))
            = (((1 / t : ℝ) : ℂ) • ((γ t - γ 0) ⊗ₜ[ℂ] TensorPow.purePow m (γ 0) +
                γ t ⊗ₜ[ℂ] (TensorPow.purePow m (γ t) - TensorPow.purePow m (γ 0)))) := by
              rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel_nf
          _ = (((1 / t : ℝ) : ℂ) • (γ t - γ 0)) ⊗ₜ[ℂ] TensorPow.purePow m (γ 0) +
                γ t ⊗ₜ[ℂ] (((1 / t : ℝ) : ℂ) •
                  (TensorPow.purePow m (γ t) - TensorPow.purePow m (γ 0))) := by
              rw [smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      rw [TensorPow.purePow_succ, TensorPow.purePow_succ, ← map_sub, ← map_smul, heq, map_add]
    rw [tendsto_congr' hsplit, TensorPow.dirDerivPurePow_succ]
    refine Tendsto.add ?_ ?_
    · have hcont1 : Continuous fun v : H ↦
          TensorPow.succIncl m (v ⊗ₜ[ℂ] TensorPow.purePow m (γ 0)) := by
        change Continuous fun v : H ↦ (TensorPow.succIncl m).toContinuousLinearMap
          (TensorProduct.mkL ℂ H (TensorPow H m) v (TensorPow.purePow m (γ 0)))
        fun_prop
      exact (hcont1.tendsto γ').comp hγ
    · have hcont2 : Continuous fun p : H × TensorPow H m ↦
          TensorPow.succIncl m (p.1 ⊗ₜ[ℂ] p.2) :=
        (TensorPow.succIncl m).continuous.comp
          (TensorProduct.mkL ℂ H (TensorPow H m)).continuous₂
      exact (hcont2.tendsto (γ 0, TensorPow.dirDerivPurePow m (γ 0) γ')).comp
        (hcont.prodMk_nhds ih)

omit [CompleteSpace H] in
private lemma dirDerivPurePow_smul (n : ℕ) (h : H) (c : ℂ) (g : H) :
    TensorPow.dirDerivPurePow n h (c • g) = c • TensorPow.dirDerivPurePow n h g := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [TensorPow.dirDerivPurePow_succ, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      map_smul, ih, smul_add]

/-- Symmetric powers `symPow n f` for `f ∈ A.domain` lie in `(dGammaSectorOp A hA n).domain`. -/
theorem symPow_mem_dGammaSectorOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {f : H}
    (hf : f ∈ A.domain) (n : ℕ) :
    ∃ hdom : symPow n f ∈ (dGammaSectorOp A hA n).domain,
      dGammaSectorOp A hA n ⟨symPow n f, hdom⟩ = dirDerivSymPow n f (A ⟨f, hf⟩) := by
  let γ : ℝ → H := fun t ↦ (A.spectralPVM hA).integral (expISymbol t) f
  have hγ0 : γ 0 = f := by simp [γ, expISymbol_zero]
  have hslope0 :
      Tendsto (fun t : ℝ ↦ (1 / t) • (γ t - γ 0)) (𝓝[>] 0) (𝓝 (Complex.I • A ⟨f, hf⟩)) := by
    simpa only [γ, hγ0] using tendsto_pvmUnitaryGroup_slope hA ⟨f, hf⟩
  have hslope := tendsto_slope_purePow hslope0 n
  refine mem_dGammaSectorOp_of_tendsto hA ?_
  rw [tendsto_subtype_rng]
  have heq :
      (fun t : ℝ ↦ (((1 / t) • (dGammaSectorGroup A hA n t (symPow n f) - symPow n f) :
        SymSector H n) : TensorPow H n)) =
        fun t : ℝ ↦ (1 / t) • (TensorPow.purePow n (γ t) - TensorPow.purePow n (γ 0)) := by
    funext t
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, dGammaSectorGroup_apply,
      symMap_symPow, coe_symPow, hγ0]; rfl
  rw [heq]
  simpa only [hγ0, coe_dirDerivSymPow, Submodule.coe_smul, dirDerivPurePow_smul] using hslope

omit [CompleteSpace H] in
private lemma forall_symSector_domain_eq_of_isClosed {n : ℕ}
    {T : SymSector H n →ₗ.[ℂ] SymSector H n} (hT : T.IsClosed)
    (L₁ L₂ : SymSector H n →L[ℂ] SymSector H n)
    (h : ∀ f : H, ∃ hx : L₁ (symPow n f) ∈ T.domain, T ⟨L₁ (symPow n f), hx⟩ = L₂ (symPow n f))
    (φ : SymSector H n) : ∃ hx : L₁ φ ∈ T.domain, T ⟨L₁ φ, hx⟩ = L₂ φ := by
  have hcl : IsClosed ((fun y : SymSector H n ↦ (L₁ y, L₂ y)) ⁻¹' (T.graph : Set _)) :=
    hT.preimage (L₁.continuous.prodMk L₂.continuous)
  have hspan : ∀ ψ ∈ Submodule.span ℂ (Set.range (symPow (H := H) n)),
      (L₁ ψ, L₂ ψ) ∈ T.graph := fun ψ hψ ↦ Submodule.span_induction
    (fun _ ⟨f, hf⟩ ↦ hf ▸ let ⟨hx, heq⟩ := h f; T.mem_graph_iff.mpr ⟨⟨L₁ _, hx⟩, rfl, heq⟩)
    (by simp only [map_zero]; exact T.graph.zero_mem)
    (fun _ _ _ _ ha hb ↦ by simp only [map_add]; exact T.graph.add_mem ha hb)
    (fun c _ _ ha ↦ by simp only [map_smul]; exact T.graph.smul_mem c ha) hψ
  obtain ⟨u, hu1, hu2⟩ := T.mem_graph_iff.mp <| hcl.closure_subset_iff.mpr hspan
    (dense_span_range_symPow n φ)
  dsimp only at hu1 hu2
  exact ⟨hu1 ▸ u.property, by rw [show (⟨L₁ φ, hu1 ▸ u.property⟩ : T.domain) =
      u from Subtype.ext hu1.symm, hu2]⟩

/-- On bounded self-adjoint `B`, `dGammaSectorOp` agrees globally with `dGammaSector n B`. -/
theorem dGammaSectorOp_toPMap_top {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (n : ℕ) :
    dGammaSectorOp ((B : H →ₗ[ℂ] H).toPMap ⊤) (LinearPMap.isSelfAdjoint_toPMap_top hB) n =
      (dGammaSector n B : SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤ := by
  let S := dGammaSectorOp ((B : H →ₗ[ℂ] H).toPMap ⊤) (LinearPMap.isSelfAdjoint_toPMap_top hB) n
  have hall := forall_symSector_domain_eq_of_isClosed (isSelfAdjoint_dGammaSectorOp _ _ n).isClosed
    (ContinuousLinearMap.id ℂ (SymSector H n)) (dGammaSector n B) fun f ↦ by
      obtain ⟨hdom, heq⟩ := symPow_mem_dGammaSectorOp
        (LinearPMap.isSelfAdjoint_toPMap_top hB) (Submodule.mem_top : f ∈ _) n
      refine ⟨hdom, heq.trans ?_⟩
      change dirDerivSymPow n f (B f) = dGammaSector n B (symPow n f)
      rw [dGammaSector_symPow]
  refine LinearPMap.ext (top_unique fun φ _ ↦ (hall φ).1) fun φ h₁ _ ↦ ?_
  exact (congrArg S (Subtype.ext rfl : (⟨φ, h₁⟩ : S.domain) = ⟨φ, (hall φ).1⟩)).trans (hall φ).2

private lemma dGammaSectorOp_symMap_cutProj {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (n M : ℕ) (φ : SymSector H n) :
    ∃ hdom : symMap n (cutProj A hA M) φ ∈ (dGammaSectorOp A hA n).domain,
      dGammaSectorOp A hA n ⟨symMap n (cutProj A hA M) φ, hdom⟩ =
        dGammaSector n (cutOp A hA M) (symMap n (cutProj A hA M) φ) := by
  refine forall_symSector_domain_eq_of_isClosed (isSelfAdjoint_dGammaSectorOp A hA n).isClosed
    (symMap n (cutProj A hA M)) (dGammaSector n (cutOp A hA M) ∘L symMap n (cutProj A hA M))
    (fun f ↦ ?_) φ
  rw [symMap_symPow]; obtain ⟨hf_dom, hf_eq⟩ := apply_cutProj_eq_cutOp hA M f
  obtain ⟨hdom, heq⟩ := symPow_mem_dGammaSectorOp hA hf_dom n; refine ⟨hdom, heq.trans ?_⟩
  have hidem : cutOp A hA M (cutProj A hA M f) = cutOp A hA M f := by
    change (cutOp A hA M * cutProj A hA M) f = cutOp A hA M f
    rw [cutOp_def, cutProj_def, ← (A.spectralPVM hA).integral_indicator measurableSet_Icc,
      ← map_mul]
    refine congrArg (fun T : H →L[ℂ] H ↦ T f) (congrArg (A.spectralPVM hA).integral ?_)
    ext r
    by_cases hr : r ∈ Set.Icc (-(M : ℝ)) M
    · simp [Set.indicator_of_mem hr]
    · simp [hr, show ¬ |r| ≤ (M : ℝ) from fun h ↦ hr (abs_le.mp h)]
  rw [ContinuousLinearMap.comp_apply, symMap_symPow, dGammaSector_symPow, hf_eq, ← hidem]

private lemma dGammaSectorOp_intertwines_cutProj {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (n M : ℕ) (φ : (dGammaSectorOp A hA n).domain) :
    dGammaSector n (cutOp A hA M) (symMap n (cutProj A hA M) (φ : SymSector H n)) =
      symMap n (cutProj A hA M) (dGammaSectorOp A hA n φ) := by
  let P_M := symMap n (cutProj A hA M)
  have hcomm (t : ℝ) : P_M ∘L symMap n ((A.spectralPVM hA).integral (expISymbol t)) =
      symMap n ((A.spectralPVM hA).integral (expISymbol t)) ∘L P_M := by
    rw [← symMap_comp, ← symMap_comp]; congr 1
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, cutProj_def,
      ← (A.spectralPVM hA).integral_indicator measurableSet_Icc, ← map_mul, ← map_mul, mul_comm]
  let G := dGammaSectorGroup A hA n; have hU := isUnitary_dGammaSectorGroup A hA n
  have hφG : (φ : SymSector H n) ∈ G.domain := by
    have h1 : (φ : SymSector H n) ∈ (G.stoneGenerator hU).domain := φ.property
    rwa [G.stoneGenerator_domain hU, G.mem_complexDomain_iff hU] at h1
  obtain ⟨y, hy⟩ := (G.mem_domain_iff_tendsto (φ : SymSector H n)).mp hφG
  have hy_eq : y = Complex.I • dGammaSectorOp A hA n φ := by
    change y = Complex.I • G.stoneGenerator hU ⟨(φ : SymSector H n), φ.property⟩
    rw [G.stoneGenerator_apply hU, G.complexGenerator_apply hU, G.generator_eq_of_tendsto hφG hy,
      smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hcomp := (P_M.continuous.tendsto y).comp hy; rw [hy_eq, map_smul] at hcomp
  have hPt (t : ℝ) : G t (P_M (φ : SymSector H n)) = P_M (G t (φ : SymSector H n)) :=
    (DFunLike.congr_fun (hcomm t) (φ : SymSector H n)).symm
  obtain ⟨hdom1, heq1⟩ := mem_dGammaSectorOp_of_tendsto hA (hcomp.congr fun t ↦ by
    dsimp only [Function.comp_def]
    rw [hPt t, ← map_sub]
    simp_rw [← Complex.coe_smul]
    rw [map_smul])
  obtain ⟨hdom2, heq2⟩ := dGammaSectorOp_symMap_cutProj hA n M (φ : SymSector H n)
  exact heq2.symm.trans ((Subtype.ext rfl : (⟨P_M φ, hdom2⟩ : _) = ⟨P_M φ, hdom1⟩) ▸ heq1)

theorem cutSqrtOp_adjoint_comp_self {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (K : ℕ) :
    (cutRpowOp A hA (1 / 2) K).adjoint ∘L cutRpowOp A hA (1 / 2) K = cutOp A hA (K ^ 2) := by
  rw [adjoint_cutRpowOp, ← ContinuousLinearMap.mul_def, cutRpowOp_def, cutOp_def, ← map_mul]
  refine (A.spectralPVM hA).integral_congr_ae ?_
  filter_upwards [hA_nn.spectralPVM_ae_nonneg hA] with r hr
  simp only [_root_.mul_apply, truncate_ofReal_apply, max_eq_left hr, ← Real.sqrt_eq_rpow]
  have hiff : |Real.sqrt r| ≤ (K : ℝ) ↔ |r| ≤ ((K ^ 2 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg r), abs_of_nonneg hr, Nat.cast_pow, Real.sqrt_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.cast_nonneg K, h⟩⟩
  by_cases hk : |Real.sqrt r| ≤ (K : ℝ)
  · have hk' : |r| ≤ ((K : ℝ) ^ 2) := by simpa [Nat.cast_pow] using hiff.mp hk
    simp [hk, hk', ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  · have hk' : ¬ |r| ≤ ((K : ℝ) ^ 2) := fun h ↦ hk (hiff.mpr (by simpa [Nat.cast_pow] using h))
    simp [hk, hk']

private lemma cutRpowOp_half_comp_cutProj_sq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (K : ℕ) :
    cutRpowOp A hA (1 / 2) K ∘L cutProj A hA (K ^ 2) = cutRpowOp A hA (1 / 2) K := by
  rw [← ContinuousLinearMap.mul_def, cutProj_def, cutRpowOp_def,
    ← (A.spectralPVM hA).integral_indicator measurableSet_Icc, ← map_mul]; congr 1; ext r
  simp only [_root_.mul_apply, BoundedBorelFunction.indicator_apply, truncate_ofReal_apply,
    ← Real.sqrt_eq_rpow]
  by_cases hr0 : r ≤ 0
  · simp [max_eq_right hr0]
  · push Not at hr0; rw [max_eq_left hr0.le]
    by_cases hk : |Real.sqrt r| ≤ (K : ℝ)
    · have hrK : r ∈ Set.Icc (-((K ^ 2 : ℕ) : ℝ)) (K ^ 2 : ℕ) := by
        rw [abs_of_nonneg (Real.sqrt_nonneg r), Real.sqrt_le_iff] at hk
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (K ^ 2)], by simpa using hk.2⟩
      rw [Set.indicator_of_mem hrK]; simp [hk]
    · simp [hk]

private lemma tendsto_symMap_cutProj_pow {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {d : ℕ} (hd : d ≠ 0) (n : ℕ) (φ : SymSector H n) :
    Tendsto (fun K : ℕ ↦ symMap n (cutProj A hA (K ^ d)) φ) atTop (𝓝 φ) := by
  rw [tendsto_subtype_rng]
  exact tendsto_mapPow_apply (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun ξ ↦ by simpa using (A.spectralPVM hA).norm_proj_apply_le _ _ ξ)
    (fun ξ ↦ (LinearPMap.tendsto_spectralProj_Icc hA ξ).comp (tendsto_pow_atTop hd)) n φ

/-- If `A` is nonnegative and self-adjoint, then `dGammaSectorOp A hA n` is nonnegative. -/
theorem isNonnegative_dGammaSectorOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (n : ℕ) : (dGammaSectorOp A hA n).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro φ
  have h1 := tendsto_symMap_cutProj_pow hA two_ne_zero n (φ : SymSector H n)
  have h2 := tendsto_symMap_cutProj_pow hA two_ne_zero n (dGammaSectorOp A hA n φ)
  rw [RCLike.re_to_complex]
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h1.inner h2))
    (Eventually.of_forall fun K ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← dGammaSectorOp_intertwines_cutProj hA n (K ^ 2) φ, ← cutSqrtOp_adjoint_comp_self hA hA_nn K]
  cases n with
  | zero => simp
  | succ m => rw [re_inner_dGammaSector_comp_adjoint_self]; positivity

/-- Sector cutoff bound:
`Re ⟪φ, dGammaSector n (cutOp A (K ^ 2)) φ⟫ ≤ ‖(dGammaSectorOp A)^{1/2} φ‖²`. -/
theorem re_inner_dGammaSector_cut_le_rpow_half {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (n K : ℕ)
    (φ : ((dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
      (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)).domain) :
    (⟪(φ : SymSector H n), dGammaSector n (cutOp A hA (K ^ 2)) (φ : SymSector H n)⟫_ℂ).re ≤
      ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2) φ‖ ^ 2 := by
  let S := dGammaSectorOp A hA n
  have hS := isSelfAdjoint_dGammaSectorOp A hA n
  have hS_nn := isNonnegative_dGammaSectorOp hA hA_nn n
  have hdomS (ψ : S.domain) :
      (⟪(ψ : SymSector H n), dGammaSector n (cutOp A hA (K ^ 2)) ψ⟫_ℂ).re ≤
        (⟪(ψ : SymSector H n), S ψ⟫_ℂ).re := by
    have hpψ := tendsto_symMap_cutProj_pow hA two_ne_zero n (ψ : SymSector H n)
    refine le_of_tendsto_of_tendsto
      ((Complex.continuous_re.tendsto _).comp (hpψ.inner
        (((dGammaSector n (cutOp A hA (K ^ 2))).continuous.tendsto _).comp hpψ)))
      ((Complex.continuous_re.tendsto _).comp (hpψ.inner
        (tendsto_symMap_cutProj_pow hA two_ne_zero n (S ψ)))) ?_
    filter_upwards [Filter.Ici_mem_atTop K] with L (hKL : K ≤ L)
    dsimp only [Function.comp_def]
    rw [← dGammaSectorOp_intertwines_cutProj hA n (L ^ 2) ψ,
      ← cutSqrtOp_adjoint_comp_self hA hA_nn K, ← cutSqrtOp_adjoint_comp_self hA hA_nn L]
    cases n with
    | zero => simp
    | succ m =>
      rw [re_inner_dGammaSector_comp_adjoint_self, re_inner_dGammaSector_comp_adjoint_self]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
      let S_K : Set ℝ := {r : ℝ | |(max r 0) ^ (2⁻¹ : ℝ)| ≤ (K : ℝ)}
      have hSK : MeasurableSet S_K := measurableSet_le
        (continuous_abs.measurable.comp (LinearPMap.measurable_max_zero_rpow (2⁻¹ : ℝ)))
        measurable_const
      have hfac : cutRpowOp A hA (1 / 2) K =
          ((A.spectralPVM hA).proj S_K hSK) ∘L cutRpowOp A hA (1 / 2) L := by
        rw [← ContinuousLinearMap.mul_def, cutRpowOp_def, cutRpowOp_def,
          ← (A.spectralPVM hA).integral_indicator hSK, ← map_mul]; congr 1; ext r
        simp only [_root_.mul_apply, BoundedBorelFunction.indicator_apply, truncate_ofReal_apply,
          one_div]
        by_cases hr : r ∈ S_K
        · have hrK : |max r 0 ^ (2⁻¹ : ℝ)| ≤ (K : ℝ) := hr
          have hrL : |max r 0 ^ (2⁻¹ : ℝ)| ≤ (L : ℝ) := hrK.trans (Nat.cast_le.mpr hKL)
          simp [hr, hrK, hrL]
        · have hr' : ¬ |max r 0 ^ (2⁻¹ : ℝ)| ≤ (K : ℝ) := hr
          simp [hr, hr']
      have hfirst : firstMap m (cutRpowOp A hA (1 / 2) K) =
          firstMap m ((A.spectralPVM hA).proj S_K hSK) ∘L
            firstMap m (cutRpowOp A hA (1 / 2) L) := by rw [← firstMap_comp, hfac]
      rw [hfirst, ContinuousLinearMap.comp_apply]
      refine (firstMap m _).le_opNorm _ |>.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      exact (norm_firstMap_le m _).trans
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
          simpa using (A.spectralPVM hA).norm_proj_apply_le S_K hSK ξ)
  let Q (m : ℕ) := (S.spectralPVM hS).proj (Set.Icc (-(m : ℝ)) m) measurableSet_Icc
  have hQ_lim := LinearPMap.tendsto_spectralProj_Icc hS (φ : SymSector H n)
  refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp (hQ_lim.inner
    (((dGammaSector n (cutOp A hA (K ^ 2))).continuous.tendsto _).comp hQ_lim)))
    (Eventually.of_forall fun m ↦ ?_)
  dsimp only [Function.comp_def]
  have hQm : Q m φ ∈ S.domain := LinearPMap.spectralProj_Icc_mem_domain hS m φ
  have hQm1 : Q m φ ∈ (S.rpow hS hS_nn 1).domain := by rw [LinearPMap.rpow_one hS hS_nn]; exact hQm
  have h2 : (⟪Q m φ, S ⟨Q m φ, hQm⟩⟫_ℂ).re =
      ‖S.rpow hS hS_nn (1 / 2) ⟨Q m φ,
        LinearPMap.rpow_domain_le_of_le hS hS_nn (by norm_num) (by norm_num) hQm1⟩‖ ^ 2 := by
    have heq := LinearPMap.norm_sq_rpow_half_eq_re_inner hS hS_nn zero_lt_one ⟨Q m φ, hQm1⟩
    rw [heq]; congr 2
    exact linearPMap_congr_apply (LinearPMap.rpow_one hS hS_nn).symm hQm hQm1
  have hdiag : (S.spectralPVM hS).diag (Q m φ) ≤ (S.spectralPVM hS).diag φ :=
    Measure.le_iff.mpr fun B hB ↦ by
      have hcommB :=
        (S.spectralPVM hS).proj_inter B (Set.Icc (-(m : ℝ)) m) hB measurableSet_Icc
      have hpi : (S.spectralPVM hS).proj (B ∩ Set.Icc (-(m : ℝ)) m) (hB.inter measurableSet_Icc) =
          (S.spectralPVM hS).proj (Set.Icc (-(m : ℝ)) m ∩ B)
            (measurableSet_Icc.inter hB) := by simp only [Set.inter_comm]
      have hproj := congrArg (fun M : _ →L[ℂ] _ ↦ M (φ : SymSector H n))
        ((hcommB.trans hpi).trans
          ((S.spectralPVM hS).proj_inter (Set.Icc (-(m : ℝ)) m) B measurableSet_Icc hB).symm)
      have hQcomm : (S.spectralPVM hS).proj B hB (Q m (φ : SymSector H n)) =
          Q m ((S.spectralPVM hS).proj B hB (φ : SymSector H n)) := by
        simpa only [mul_apply_eq_comp] using hproj
      have h1 := ((S.spectralPVM hS).enorm_sq_proj_apply B hB (Q m φ)).symm
      have h2 := ((S.spectralPVM hS).enorm_sq_proj_apply B hB (φ : SymSector H n)).symm
      rw [h1, h2, hQcomm]
      exact pow_le_pow_left (by
        simpa only [← ofReal_norm] using
          ENNReal.ofReal_le_ofReal ((S.spectralPVM hS).norm_proj_apply_le ..)) 2
  exact ((hdomS ⟨Q m φ, hQm⟩).trans_eq h2).trans <| by
    rw [LinearPMap.norm_sq_rpow_apply, LinearPMap.norm_sq_rpow_apply]
    exact integral_mono_measure hdiag (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((LinearPMap.mem_rpow_domain_iff hS hS_nn (1 / 2) _).mp φ.property)

/-- Uniform cutoff criterion for membership in `dom((dGammaSectorOp A)^{1/2})`. -/
theorem mem_dGammaSectorOp_rpow_half_of_cut_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {n : ℕ} {φ : SymSector H n} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ K : ℕ, (⟪φ, dGammaSector n (cutOp A hA (K ^ 2)) φ⟫_ℂ).re ≤ C ^ 2) :
    ∃ hφ : φ ∈ ((dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
      (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)).domain,
      ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2) ⟨φ, hφ⟩‖ ≤ C := by
  let S := dGammaSectorOp A hA n
  have hS := isSelfAdjoint_dGammaSectorOp A hA n
  have hS_nn := isNonnegative_dGammaSectorOp hA hA_nn n
  let S_half := S.rpow hS hS_nn (1 / 2)
  have hSh_sa := LinearPMap.isSelfAdjoint_rpow hS hS_nn (1 / 2)
  let P_K (K : ℕ) := symMap n (cutProj A hA (K ^ 2))
  have hPK_norm (K : ℕ) : ‖cutProj A hA (K ^ 2)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
      rw [cutProj_def]; simpa using (A.spectralPVM hA).norm_proj_apply_le _ _ ξ
  have hPK_sh (K : ℕ) : ∃ hdom : P_K K φ ∈ S_half.domain, ‖S_half ⟨P_K K φ, hdom⟩‖ ≤ C := by
    obtain ⟨hdS, heqS⟩ := dGammaSectorOp_symMap_cutProj hA n (K ^ 2) φ
    have hd1 : P_K K φ ∈ (S.rpow hS hS_nn 1).domain := by
      rw [LinearPMap.rpow_one hS hS_nn]; exact hdS
    have hd12 : P_K K φ ∈ S_half.domain :=
      LinearPMap.rpow_domain_le_of_le hS hS_nn (by norm_num) (by norm_num) hd1
    refine ⟨hd12, (sq_le_sq₀ (norm_nonneg _) hC).mp ?_⟩
    have hsq := LinearPMap.norm_sq_rpow_half_eq_re_inner hS hS_nn zero_lt_one ⟨P_K K φ, hd1⟩
    change ‖S.rpow hS hS_nn (1 / 2) ⟨P_K K φ, hd12⟩‖ ^ 2 ≤ C ^ 2
    rw [show ‖S.rpow hS hS_nn (1 / 2) ⟨P_K K φ, hd12⟩‖ ^ 2 =
        ‖S.rpow hS hS_nn (1 / 2) ⟨(⟨P_K K φ, hd1⟩ : (S.rpow hS hS_nn 1).domain),
          LinearPMap.rpow_domain_le_of_le hS hS_nn (by norm_num) (by norm_num) hd1⟩‖ ^ 2 from rfl,
      hsq, linearPMap_congr_apply (LinearPMap.rpow_one hS hS_nn) hd1 hdS,
      heqS, ← cutSqrtOp_adjoint_comp_self hA hA_nn K]
    cases n with
    | zero =>
      simp only [one_div, adjoint_cutRpowOp, dGammaSector_zero, zero_apply, inner_zero_right,
        zero_re]
      positivity
    | succ m =>
      rw [re_inner_dGammaSector_comp_adjoint_self, symMap_def]
      refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        (by positivity)).trans_eq (re_inner_dGammaSector_comp_adjoint_self _ m φ).symm).trans
        (cutSqrtOp_adjoint_comp_self hA hA_nn K ▸ hbd K)
      rw [← ContinuousLinearMap.comp_apply, firstMap_comp_mapPow,
        cutRpowOp_half_comp_cutProj_sq hA K, ContinuousLinearMap.comp_apply]
      exact (idTensorMap m _).le_opNorm _ |>.trans
        (mul_le_of_le_one_left (norm_nonneg _) ((norm_idTensorMap_le m _).trans
          ((TensorPow.norm_mapPow_le _ _).trans
            ((pow_le_pow_left₀ (norm_nonneg _) (hPK_norm K) m).trans_eq (one_pow _)))))
  have hlin_bd (ψ : S_half.domain) : ‖⟪φ, S_half ψ⟫_ℂ‖ ≤ C * ‖ψ‖ := by
    have hlim : Tendsto (fun K : ℕ ↦ ‖⟪P_K K φ, S_half ψ⟫_ℂ‖) atTop (𝓝 ‖⟪φ, S_half ψ⟫_ℂ‖) :=
      ((tendsto_symMap_cutProj_pow hA two_ne_zero n φ).inner tendsto_const_nhds).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun K ↦ ?_)
    obtain ⟨hdK, hnormK⟩ := hPK_sh K
    rw [← hSh_sa.isFormalAdjoint ⟨P_K K φ, hdK⟩ ψ]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnormK (norm_nonneg _))
  have hφ_adj : φ ∈ S_half†.domain := (S_half.mem_adjoint_domain_iff φ).mpr
    (((innerₛₗ ℂ φ).comp S_half.toFun).mkContinuous C hlin_bd).continuous
  have hφ_dom : φ ∈ S_half.domain := by rwa [LinearPMap.isSelfAdjoint_def.mp hSh_sa] at hφ_adj
  refine ⟨hφ_dom, ?_⟩
  let η := S_half ⟨φ, hφ_dom⟩
  have hη_all : ‖⟪η, η⟫_ℂ‖ ≤ C * ‖η‖ := by
    have hcl : IsClosed {χ : SymSector H n | ‖⟪η, χ⟫_ℂ‖ ≤ C * ‖χ‖} :=
      isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
    exact hcl.closure_subset_iff.mpr (fun χ hχ ↦ by
      rw [Set.mem_ofPred_eq, show ⟪η, χ⟫_ℂ = ⟪φ, S_half ⟨χ, hχ⟩⟫_ℂ from
        hSh_sa.isFormalAdjoint ⟨φ, hφ_dom⟩ ⟨χ, hχ⟩]
      exact hlin_bd ⟨χ, hχ⟩) (hSh_sa.dense_domain η)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hη_all
  by_cases h0 : ‖η‖ = 0
  · change ‖η‖ ≤ C; rw [h0]; exact hC
  · exact le_of_mul_le_mul_right (by simpa [sq] using hη_all)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Sector form monotonicity for `dGammaSectorOp`. -/
theorem dGammaSectorOp_rpow_half_mono {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (hdom : (B.rpow hB hB_nn (1 / 2)).domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    (hle : ∀ x : (B.rpow hB hB_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨x, hdom x.property⟩‖ ≤ ‖B.rpow hB hB_nn (1 / 2) x‖) (n : ℕ)
    (φ : ((dGammaSectorOp B hB n).rpow (isSelfAdjoint_dGammaSectorOp B hB n)
      (isNonnegative_dGammaSectorOp hB hB_nn n) (1 / 2)).domain) :
    ∃ hφ : (φ : SymSector H n) ∈ ((dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
      (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)).domain,
      ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2) ⟨φ, hφ⟩‖ ≤
      ‖(dGammaSectorOp B hB n).rpow (isSelfAdjoint_dGammaSectorOp B hB n)
        (isNonnegative_dGammaSectorOp hB hB_nn n) (1 / 2) φ‖ := by
  refine mem_dGammaSectorOp_rpow_half_of_cut_le hA hA_nn (norm_nonneg _) fun K ↦ ?_
  rcases n with _ | m
  · simp [dGammaSector_zero]
  · have hpφ := tendsto_symMap_cutProj_pow hB two_ne_zero (m + 1) (φ : SymSector H (m + 1))
    refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp (hpφ.inner
      (((dGammaSector (m + 1) (cutOp A hA (K ^ 2))).continuous.tendsto _).comp hpφ)))
      (Eventually.of_forall fun L ↦ ?_)
    dsimp only [Function.comp_def]
    let P_L := cutProj B hB (L ^ 2); let R_K := cutRpowOp A hA (1 / 2) K
    have hPL_norm : ‖P_L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
      rw [show P_L = cutProj B hB (L ^ 2) from rfl, cutProj_def]
      simpa using (B.spectralPVM hB).norm_proj_apply_le _ _ ξ
    have hop_le : (R_K ∘L P_L).adjoint ∘L (R_K ∘L P_L) ≤ cutOp B hB (L ^ 2) := by
      have hsa_lhs : IsSelfAdjoint ((R_K ∘L P_L).adjoint ∘L (R_K ∘L P_L)) := by
        rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
        simp [ContinuousLinearMap.comp_assoc]
      have hsa_rhs : IsSelfAdjoint (cutOp B hB (L ^ 2)) := by
        rw [← cutSqrtOp_adjoint_comp_self hB hB_nn L, IsSelfAdjoint,
          ContinuousLinearMap.star_eq_adjoint]; simp
      rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
      refine ⟨(hsa_rhs.sub hsa_lhs).isSymmetric, fun ξ ↦ ?_⟩
      have hsym : ⟪(cutOp B hB (L ^ 2) - (R_K ∘L P_L).adjoint ∘L (R_K ∘L P_L)) ξ, ξ⟫_ℂ =
          ⟪ξ, (cutOp B hB (L ^ 2) - (R_K ∘L P_L).adjoint ∘L (R_K ∘L P_L)) ξ⟫_ℂ :=
        (hsa_rhs.sub hsa_lhs).isSymmetric ξ ξ
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsym,
        FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
      obtain ⟨hBdom, hBeq⟩ := apply_cutProj_eq_cutOp hB (L ^ 2) ξ
      have hB1 : P_L ξ ∈ (B.rpow hB hB_nn 1).domain := by
        rw [LinearPMap.rpow_one hB hB_nn]; exact hBdom
      have hB12 : P_L ξ ∈ (B.rpow hB hB_nn (1 / 2)).domain :=
        LinearPMap.rpow_domain_le_of_le hB hB_nn (by norm_num) (by norm_num) hB1
      have hcutA :
          ‖R_K (P_L ξ)‖ ^ 2 ≤ ‖A.rpow hA hA_nn (1 / 2) ⟨P_L ξ, hdom hB12⟩‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_cutRpowOp_apply_le hA hA_nn (1 / 2) K ⟨P_L ξ, hdom hB12⟩) 2
      have hBsq :
          ‖B.rpow hB hB_nn (1 / 2) ⟨P_L ξ, hB12⟩‖ ^ 2 = (⟪ξ, cutOp B hB (L ^ 2) ξ⟫_ℂ).re := by
        have h1 := LinearPMap.norm_sq_rpow_half_eq_re_inner hB hB_nn zero_lt_one ⟨P_L ξ, hB1⟩
        rw [show ‖B.rpow hB hB_nn (1 / 2) ⟨P_L ξ, hB12⟩‖ ^ 2 =
            ‖B.rpow hB hB_nn (1 / 2) ⟨(⟨P_L ξ, hB1⟩ : (B.rpow hB hB_nn 1).domain),
              LinearPMap.rpow_domain_le_of_le hB hB_nn (by norm_num) (by norm_num) hB1⟩‖ ^ 2 from
            rfl,
          h1, linearPMap_congr_apply (LinearPMap.rpow_one hB hB_nn) hB1 hBdom, hBeq,
          ← cutSqrtOp_adjoint_comp_self hB hB_nn L, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          cutRpowOp_half_comp_cutProj_sq hB L, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.comp_apply, cutSqrtOp_adjoint_comp_self hB hB_nn L]
      exact (hcutA.trans (pow_le_pow_left₀ (norm_nonneg _) (hle ⟨P_L ξ, hB12⟩) 2)).trans_eq hBsq
    rw [← cutSqrtOp_adjoint_comp_self hA hA_nn K, re_inner_dGammaSector_comp_adjoint_self,
      symMap_def]
    have hstep1 :
        ‖firstMap m R_K (TensorPow.mapPow P_L (m + 1) (φ : TensorPow H (m + 1)))‖ ^ 2 ≤
          ‖firstMap m (R_K ∘L P_L) (φ : TensorPow H (m + 1))‖ ^ 2 := by
      rw [← ContinuousLinearMap.comp_apply, firstMap_comp_mapPow, ContinuousLinearMap.comp_apply]
      refine pow_le_pow_left₀ (norm_nonneg _) (((idTensorMap m _).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((norm_idTensorMap_le m _).trans
          ((TensorPow.norm_mapPow_le _ _).trans
            ((pow_le_pow_left₀ (norm_nonneg _) hPL_norm m).trans_eq (one_pow _)))))) 2
    refine ((mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq
      (re_inner_dGammaSector_comp_adjoint_self (R_K ∘L P_L) m φ).symm).trans ?_
    have hmono := re_inner_nonneg_of_nonneg (sub_nonneg.mpr (dGammaSector_mono hop_le (m + 1)))
      (φ : SymSector H (m + 1))
    rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_re,
      sub_nonneg] at hmono
    exact hmono.trans (re_inner_dGammaSector_cut_le_rpow_half hB hB_nn (m + 1) L φ)

/-! ### 3. Full-Fock Unbounded Differential Second Quantization `dGamma` -/

/-- Unbounded differential second quantization `dΓ(A) = ⨁_{n=0}^∞ dGammaSectorOp A hA n`. -/
def dGamma (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : SymFock H →ₗ.[ℂ] SymFock H :=
  lpDirectSum (fun n ↦ dGammaSectorOp A hA n)

theorem dGamma_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    dGamma A hA = lpDirectSum (fun n ↦ dGammaSectorOp A hA n) := rfl

/-- `dGamma A hA` is self-adjoint on `SymFock H` for every self-adjoint `A`. -/
theorem isSelfAdjoint_dGamma (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (dGamma A hA) :=
  isSelfAdjoint_lpDirectSum (isSelfAdjoint_dGammaSectorOp A hA)

/-- `dGamma A hA` is nonnegative whenever `A` is nonnegative. -/
theorem isNonnegative_dGamma {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) :
    (dGamma A hA).IsNonnegative :=
  isNonnegative_lpDirectSum (isNonnegative_dGammaSectorOp hA hA_nn)

/-- Fractional powers of `dGamma A hA` decompose sectorwise across `n : ℕ`. -/
theorem rpow_dGamma {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (p : ℝ) :
    (dGamma A hA).rpow (isSelfAdjoint_dGamma A hA) (isNonnegative_dGamma hA hA_nn) p =
      lpDirectSum (fun n ↦ (dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) p) :=
  rpow_lpDirectSum (isSelfAdjoint_dGammaSectorOp A hA) (isNonnegative_dGammaSectorOp hA hA_nn) p

/-- Form monotonicity of `dGamma`: if `A ≤ B` in half-power form, then `dGamma A ≤ dGamma B`. -/
theorem dGamma_rpow_half_mono {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (hdom : (B.rpow hB hB_nn (1 / 2)).domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    (hle : ∀ x : (B.rpow hB hB_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨x, hdom x.property⟩‖ ≤ ‖B.rpow hB hB_nn (1 / 2) x‖)
    (Ψ : ((dGamma B hB).rpow (isSelfAdjoint_dGamma B hB)
      (isNonnegative_dGamma hB hB_nn) (1 / 2)).domain) :
    ∃ hΨ : (Ψ : SymFock H) ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain,
      ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
        (isNonnegative_dGamma hA hA_nn) (1 / 2) ⟨Ψ, hΨ⟩‖ ≤
      ‖(dGamma B hB).rpow (isSelfAdjoint_dGamma B hB)
        (isNonnegative_dGamma hB hB_nn) (1 / 2) Ψ‖ := by
  have hΨ' : (Ψ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp B hB n).rpow
      (isSelfAdjoint_dGammaSectorOp B hB n) (isNonnegative_dGammaSectorOp hB hB_nn n)
      (1 / 2)).domain := by rw [← rpow_dGamma hB hB_nn (1 / 2)]; exact Ψ.property
  obtain ⟨hsecB, hsumB⟩ := mem_lpDirectSum_domain_iff.mp hΨ'
  have hsec := fun n ↦
    dGammaSectorOp_rpow_half_mono hA hA_nn hB hB_nn hdom hle n ⟨(Ψ : SymFock H) n, hsecB n⟩
  have hsumA : Summable fun n ↦ ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
      (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2) ⟨(Ψ : SymFock H) n, (hsec n).1⟩‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ pow_le_pow_left₀ (norm_nonneg _) (hsec n).2 2) hsumB
  have hΨA' : (Ψ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp A hA n).rpow
      (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
      (1 / 2)).domain := mem_lpDirectSum_domain_iff.mpr ⟨fun n ↦ (hsec n).1, hsumA⟩
  have hΨA : (Ψ : SymFock H) ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain := by rwa [rpow_dGamma hA hA_nn (1 / 2)]
  refine ⟨hΨA, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  have heqA := linearPMap_congr_apply (rpow_dGamma hA hA_nn (1 / 2)) hΨA hΨA'
  have heqB := linearPMap_congr_apply (rpow_dGamma hB hB_nn (1 / 2)) Ψ.property hΨ'
  change ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2) ⟨(Ψ : SymFock H), hΨA⟩‖ ^ 2 ≤
    ‖(dGamma B hB).rpow (isSelfAdjoint_dGamma B hB)
      (isNonnegative_dGamma hB hB_nn) (1 / 2) ⟨(Ψ : SymFock H), Ψ.property⟩‖ ^ 2
  rw [heqA, heqB, norm_sq_lpDirectSum_apply _ _ (fun n ↦ (hsec n).1),
    norm_sq_lpDirectSum_apply _ _ hsecB]
  exact Summable.tsum_le_tsum (fun n ↦ pow_le_pow_left₀ (norm_nonneg _) (hsec n).2 2) hsumA hsumB

/-- Quadratic-form monotonicity `Re⟪Ψ, dGamma A Ψ⟫ ≤ Re⟪Ψ, dGamma B Ψ⟫` when `A ≤ B`. -/
theorem re_inner_dGamma_le_of_le {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (hdom : (B.rpow hB hB_nn (1 / 2)).domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    (hle : ∀ x : (B.rpow hB hB_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨x, hdom x.property⟩‖ ≤ ‖B.rpow hB hB_nn (1 / 2) x‖)
    {Ψ : SymFock H} (hΨA : Ψ ∈ (dGamma A hA).domain) (hΨB : Ψ ∈ (dGamma B hB).domain) :
    (⟪Ψ, dGamma A hA ⟨Ψ, hΨA⟩⟫_ℂ).re ≤ (⟪Ψ, dGamma B hB ⟨Ψ, hΨB⟩⟫_ℂ).re := by
  have hA1 : Ψ ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) 1).domain := by rw [LinearPMap.rpow_one]; exact hΨA
  have hB1 : Ψ ∈ ((dGamma B hB).rpow (isSelfAdjoint_dGamma B hB)
      (isNonnegative_dGamma hB hB_nn) 1).domain := by rw [LinearPMap.rpow_one]; exact hΨB
  have hB12 := LinearPMap.rpow_domain_le_of_le (isSelfAdjoint_dGamma B hB)
    (isNonnegative_dGamma hB hB_nn) (p := 1) (q := 1 / 2) (by norm_num) (by norm_num) hB1
  obtain ⟨_, hnorm⟩ := dGamma_rpow_half_mono hA hA_nn hB hB_nn hdom hle ⟨Ψ, hB12⟩
  have hsqA := LinearPMap.norm_sq_rpow_half_eq_re_inner (isSelfAdjoint_dGamma A hA)
    (isNonnegative_dGamma hA hA_nn) zero_lt_one ⟨Ψ, hA1⟩
  have hsqB := LinearPMap.norm_sq_rpow_half_eq_re_inner (isSelfAdjoint_dGamma B hB)
    (isNonnegative_dGamma hB hB_nn) zero_lt_one ⟨Ψ, hB1⟩
  rw [linearPMap_congr_apply (LinearPMap.rpow_one _ _) hA1 hΨA] at hsqA
  rw [linearPMap_congr_apply (LinearPMap.rpow_one _ _) hB1 hΨB] at hsqB
  rw [← hsqA, ← hsqB]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Second quantization of the identity operator `1` equals `numberOp`. -/
theorem dGamma_one_eq_numberOp :
    dGamma (((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤)
      (LinearPMap.isSelfAdjoint_toPMap_top (IsSelfAdjoint.one (H →L[ℂ] H))) = numberOp := by
  rw [dGamma_def, numberOp_def]
  have hnum := fockWeightOp_ofReal_eq_lpDirectSum (H := H) (fun n : ℕ ↦ (n : ℝ))
  simp only [Complex.ofReal_natCast] at hnum; rw [hnum]; congr 1; funext n
  rw [dGammaSectorOp_toPMap_top (IsSelfAdjoint.one (H →L[ℂ] H)) n,
    ContinuousLinearMap.one_def, dGammaSector_id]

private theorem isSelfAdjoint_toPMap_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) :
    IsSelfAdjoint ((P : H →ₗ[ℂ] H).toPMap ⊤) :=
  LinearPMap.isSelfAdjoint_toPMap_top
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSelfAdjoint

/-- A nonnegative bounded operator on `H` induces a nonnegative `toPMap ⊤`. -/
theorem isNonnegative_toPMap_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) :
    ((P : H →ₗ[ℂ] H).toPMap ⊤).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; exact fun x ↦ re_inner_nonneg_of_nonneg hP (x : H)

/-- For any bounded operator `P` with `0 ≤ P ≤ 1`, `dGamma P ≤ numberOp` in half-power form. -/
theorem dGamma_bounded_le_numberOp {P : H →L[ℂ] H} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    let hP_sa : IsSelfAdjoint ((P : H →ₗ[ℂ] H).toPMap ⊤) :=
      LinearPMap.isSelfAdjoint_toPMap_top
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hP₀).isSelfAdjoint
    ∃ hΨ : (Ψ : SymFock H) ∈ ((dGamma ((P : H →ₗ[ℂ] H).toPMap ⊤) hP_sa).rpow
      (isSelfAdjoint_dGamma _ hP_sa)
      (isNonnegative_dGamma hP_sa (isNonnegative_toPMap_of_nonneg hP₀)) (1 / 2)).domain,
      ‖(dGamma ((P : H →ₗ[ℂ] H).toPMap ⊤) hP_sa).rpow
        (isSelfAdjoint_dGamma _ hP_sa)
        (isNonnegative_dGamma hP_sa (isNonnegative_toPMap_of_nonneg hP₀)) (1 / 2) ⟨Ψ, hΨ⟩‖ ≤
      ‖numberOpSqrt Ψ‖ := by
  intro hP_sa; have hP_nn := isNonnegative_toPMap_of_nonneg hP₀
  let T1 := (((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤)
  have h1_sa := LinearPMap.isSelfAdjoint_toPMap_top (IsSelfAdjoint.one (H →L[ℂ] H))
  have h1_nn : T1.IsNonnegative := by
    rw [LinearPMap.isNonnegative_iff]; intro x
    change 0 ≤ RCLike.re (⟪(x : H), (x : H)⟫_ℂ); exact inner_self_nonneg
  have hTP_dom : ∀ x : H, x ∈ (((P : H →ₗ[ℂ] H).toPMap ⊤).rpow hP_sa hP_nn (1 / 2)).domain :=
    fun x ↦ LinearPMap.rpow_domain_le_of_le hP_sa hP_nn (p := 1) (q := 1 / 2)
      (by norm_num) (by norm_num) (by rw [LinearPMap.rpow_one]; trivial)
  have hsq_re : ∀ {Q : H →L[ℂ] H} (hQ_sa : IsSelfAdjoint ((Q : H →ₗ[ℂ] H).toPMap ⊤))
      (hQ_nn : ((Q : H →ₗ[ℂ] H).toPMap ⊤).IsNonnegative) (x : H)
      (hx12 : x ∈ (((Q : H →ₗ[ℂ] H).toPMap ⊤).rpow hQ_sa hQ_nn (1 / 2)).domain),
      ‖((Q : H →ₗ[ℂ] H).toPMap ⊤).rpow hQ_sa hQ_nn (1 / 2) ⟨x, hx12⟩‖ ^ 2 =
        (⟪x, Q x⟫_ℂ).re := fun {Q} hQ_sa hQ_nn x hx12 ↦ by
    have hx1 : x ∈ (((Q : H →ₗ[ℂ] H).toPMap ⊤).rpow hQ_sa hQ_nn 1).domain := by
      rw [LinearPMap.rpow_one]; trivial
    have h1 := LinearPMap.norm_sq_rpow_half_eq_re_inner hQ_sa hQ_nn zero_lt_one ⟨x, hx1⟩
    rw [linearPMap_congr_apply (LinearPMap.rpow_one hQ_sa hQ_nn) hx1 Submodule.mem_top] at h1
    exact (congrArg (‖·‖ ^ 2) (congrArg _ (Subtype.ext rfl))).trans h1
  have hle1 : ∀ x : (T1.rpow h1_sa h1_nn (1 / 2)).domain,
      ‖((P : H →ₗ[ℂ] H).toPMap ⊤).rpow hP_sa hP_nn (1 / 2) ⟨x, hTP_dom x⟩‖ ≤
        ‖T1.rpow h1_sa h1_nn (1 / 2) x‖ := fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hsq_re hP_sa hP_nn (x : H) (hTP_dom x), hsq_re h1_sa h1_nn
        (x : H) x.property, one_apply_eq_self]
    have hsub := re_inner_nonneg_of_nonneg (sub_nonneg.mpr hP₁) (x : H)
    rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at hsub
    exact hsub
  have hrpow_eq := rpow_congr_op (dGamma_one_eq_numberOp (H := H))
    (isSelfAdjoint_dGamma T1 h1_sa) (isNonnegative_dGamma h1_sa h1_nn)
    isSelfAdjoint_numberOp isNonnegative_numberOp (1 / 2)
  have hΨ' : (Ψ : SymFock H) ∈ ((numberOp (H := H)).rpow isSelfAdjoint_numberOp
      isNonnegative_numberOp (1 / 2)).domain := by
    rw [numberOp_rpow_half_eq_numberOpSqrt]; exact Ψ.property
  have hΨ1 : (Ψ : SymFock H) ∈ ((dGamma T1 h1_sa).rpow (isSelfAdjoint_dGamma T1 h1_sa)
      (isNonnegative_dGamma h1_sa h1_nn) (1 / 2)).domain := by rw [hrpow_eq]; exact hΨ'
  obtain ⟨hΨP, hbd⟩ := dGamma_rpow_half_mono hP_sa hP_nn h1_sa h1_nn
    (fun x _ ↦ hTP_dom x) hle1 ⟨Ψ, hΨ1⟩
  refine ⟨hΨP, hbd.trans_eq ?_⟩
  rw [linearPMap_congr_apply hrpow_eq hΨ1 hΨ',
    linearPMap_congr_apply (numberOp_rpow_half_eq_numberOpSqrt (H := H)) hΨ' Ψ.property]

/-- Spectral unitary operator `exp(i t A)` as a `LinearIsometryEquiv`. -/
def pvmUnitaryEquiv (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) : H ≃ₗᵢ[ℂ] H := by
  let S := (A.spectralPVM hA).integral (expISymbol t)
  let T := (A.spectralPVM hA).integral (expISymbol (-t))
  have hinv : ∀ s : ℝ, ((A.spectralPVM hA).integral (expISymbol s)).comp
      ((A.spectralPVM hA).integral (expISymbol (-s))) = ContinuousLinearMap.id ℂ H := fun s ↦ by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, ← expISymbol_add, add_neg_cancel, expISymbol_zero,
      map_one, ContinuousLinearMap.one_def]
  exact
    { toFun := S, invFun := T, map_add' := map_add S, map_smul' := map_smul S,
      left_inv := fun x ↦ by simpa [T, S, neg_neg] using DFunLike.congr_fun (hinv (-t)) x,
      right_inv := fun x ↦ DFunLike.congr_fun (hinv t) x,
      norm_map' := fun x ↦ by
        have hu := isUnitary_pvmUnitaryGroup (A.spectralPVM hA)
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg RCLike.re (hu.inner_map_map t x x) }

/-- Unitary group second quantization: `exp(i t dGamma A) = Γ(exp(i t A))` (and at `-t`,
`exp(-i t dGamma A) = Γ(exp(-i t A))`). -/
theorem pvmUnitaryGroup_dGamma_eq_secondQuantUnitary (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (t : ℝ) (Ψ : SymFock H) :
    pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA)) t Ψ =
      secondQuantUnitary (pvmUnitaryEquiv A hA t) Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  have h1 : (pvmUnitaryGroup ((dGamma A hA).spectralPVM (isSelfAdjoint_dGamma A hA)) t Ψ) n =
      pvmUnitaryGroup ((dGammaSectorOp A hA n).spectralPVM (isSelfAdjoint_dGammaSectorOp A hA n)) t
        (Ψ n) :=
    pvmUnitaryGroup_lpDirectSum_apply (isSelfAdjoint_dGammaSectorOp A hA) t Ψ n
  have hgen : (pvmUnitaryGroup ((dGammaSectorOp A hA n).spectralPVM
      (isSelfAdjoint_dGammaSectorOp A hA n))).complexGenerator (isUnitary_pvmUnitaryGroup _) =
      (dGammaSectorGroup A hA n).complexGenerator (isUnitary_dGammaSectorGroup A hA n) := by
    rw [complexGenerator_pvmUnitaryGroup_spectralPVM (isSelfAdjoint_dGammaSectorOp A hA n),
      (dGammaSectorGroup A hA n).complexGenerator_eq_I_smul_stoneGenerator
        (isUnitary_dGammaSectorGroup A hA n), dGammaSectorOp_def]
  have heq := TauCeti.Semigroups.StronglyContinuousGroup.eq_of_complexGenerator_eq
    (isUnitary_pvmUnitaryGroup _) (isUnitary_dGammaSectorGroup A hA n) hgen
  have heq_vec : ∀ ψ : SymSector H n,
      dGammaSectorGroup A hA n t ψ = symEquiv n (pvmUnitaryEquiv A hA t) ψ := fun ψ ↦ by
    rw [dGammaSectorGroup_apply]
    exact Set.EqOn.closure (fun _ hx ↦ Submodule.span_induction
      (by rintro _ ⟨f, rfl⟩; rw [symMap_symPow, symEquiv_symPow]; rfl) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hx)
      (symMap n _).continuous (symEquiv n _).continuous (dense_span_range_symPow n ψ)
  rw [h1, secondQuantUnitary_apply]
  exact (congrArg (fun U : TauCeti.Semigroups.StronglyContinuousGroup (SymSector H n) ↦
    U t (Ψ n)) heq).trans (heq_vec (Ψ n))

end SymmetricFock

end
