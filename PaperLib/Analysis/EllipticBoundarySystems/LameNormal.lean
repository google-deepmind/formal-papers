/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.LameQuotient
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticBoundarySystems.NitscheKorn
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm

/-!
# Model Lamé Weak Solutions, Localization Calculus, and Normal-Derivative Recovery

Under standard Lean axioms, analytic building blocks for higher elliptic regularity of flattened
Lamé systems:

1. **Unified model weak-solution predicate** (`modelTestDomain`, `IsModelLameWeakSol`): unifies
   interior (`isHalf = false`), flat Dirichlet (`isHalf = true, isDir = true`), and flat Neumann
   (`isHalf = true, isDir = false`) problems at arbitrary Sobolev order `m : ℕ`.
2. **Model-domain calculus helpers**:
   - `w1p_mul_c1_bounded`: multiplying `W^{1,2}(Ω)` by a globally bounded `C¹` Lipschitz factor.
   - `denseRange_restrictL_ofTestFunctionₗ_modelDomain`: density of smooth compactly supported
     restrictions in `W^{1,2}(modelDomain d isHalf)`.
   - `wkp_localize_zero_extend`: smooth cutoff localization of `W^{2,2}(U)` into `W^{2,2}(Ω)`.
   - `modelDomain_tangential_ibp_local`: localized tangential integration by parts on `H ⊓ W`.
3. **Normal-derivative recovery** (`normal_deriv_wkp`): for any `n : ℕ`, once tangential first
   derivatives lie in `W^{n+1,2}(Ω₀)`, inverting the normal acoustic matrix `M(z)` via
   `lameAcousticInv` recovers full `W^{n+2,2}(Ω₀)` regularity.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology
open PaperLib.Analysis.PDE (lameShearCoeff contDiff_lameShearCoeff lameAcousticInv
  contDiff_lameAcousticInv fderiv_lameAcousticInv_last sum_lameAcousticInv_mul_coeff)

/-! ### Section 1: Unified Model Weak-Solution Predicate -/

section ModelPredicate

variable {d : ℕ}

/-- Test-function domain for the unified model Lamé problem on `modelDomain d isHalf ⊓ W`:
`modelDomain d isHalf ⊓ W` for Dirichlet (`isDir = true`) and `W` otherwise. -/
@[expose] def modelTestDomain (d : ℕ) (isHalf isDir : Bool)
    (W : Opens (EuclideanSpace ℝ (Fin d))) : Opens (EuclideanSpace ℝ (Fin d)) :=
  if isDir then modelDomain d isHalf ⊓ W else W

@[simp] theorem modelTestDomain_true (d : ℕ) (isHalf : Bool)
    (W : Opens (EuclideanSpace ℝ (Fin d))) :
    modelTestDomain d isHalf true W = modelDomain d isHalf ⊓ W := rfl

@[simp] theorem modelTestDomain_false (d : ℕ) (isHalf : Bool)
    (W : Opens (EuclideanSpace ℝ (Fin d))) :
    modelTestDomain d isHalf false W = W := rfl

/-- Unified weak-solution predicate for the flattened Lamé system on `modelDomain d isHalf ⊓ W`
with profile `ψ`, source `f ∈ (W^{m,2})^d`, divergence source `F ∈ (W^{m+1,2})^{d×d}`, and
Dirichlet (`isDir = true`) or Neumann (`isDir = false`) boundary condition on `{z_{d-1} = 0}`. -/
def IsModelLameWeakSol {d m : ℕ} (hd : 0 < d) (isHalf isDir : Bool) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (W : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 m)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 (m + 1))
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W)) : Prop :=
  (isDir = true → ∀ (χ : EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) →
    ∀ a : Fin d, ∃ w : W1p volume (modelDomain d isHalf) 2,
      w ∈ w1p0Submodule volume (modelDomain d isHalf) 2 ∧
      (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
        ((modelDomain d isHalf ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _).indicator
          (fun x ↦ χ x * W1p.value (u a) x)) ∧
  ∀ φ : Fin d → 𝓓(modelTestDomain d isHalf isDir W, ℝ),
    ∫ x in ((modelDomain d isHalf ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ x a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (u b) x =
      ∫ x in ((modelDomain d isHalf ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
        (∑ a : Fin d, Wkp.value m (f a) x * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d,
            Wkp.value (m + 1) (F a α) x *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1))

@[simp] theorem isModelLameWeakSol_iff {d m : ℕ} (hd : 0 < d) (isHalf isDir : Bool) (μ lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (W : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 m)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 (m + 1))
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W)) :
    IsModelLameWeakSol hd isHalf isDir μ lam ψ W f F u ↔
      (isDir = true → ∀ (χ : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport χ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ a : Fin d, ∃ w : W1p volume (modelDomain d isHalf) 2,
          w ∈ w1p0Submodule volume (modelDomain d isHalf) 2 ∧
          (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
            volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
            ((modelDomain d isHalf ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _).indicator
              (fun x ↦ χ x * W1p.value (u a) x)) ∧
      ∀ φ : Fin d → 𝓓(modelTestDomain d isHalf isDir W, ℝ),
        ∫ x in ((modelDomain d isHalf ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
            ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
              lameShearCoeff hd μ lam ψ x a α b β *
                fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
                  (EuclideanSpace.single α 1) *
                w1pPartialDerivL β (u b) x =
          ∫ x in ((modelDomain d isHalf ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
            (∑ a : Fin d, Wkp.value m (f a) x * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
              ∑ a : Fin d, ∑ α : Fin d,
                Wkp.value (m + 1) (F a α) x *
                  fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
                    (EuclideanSpace.single α 1)) := by rfl

end ModelPredicate

/-! ### Section 2: Model-Domain Calculus Helpers -/

section CalculusHelpers

variable {d : ℕ}

/-- Multiplying `u ∈ W^{1,2}(Ω)` by a globally `C¹`, globally bounded function with globally
bounded Fréchet derivative yields an element of `W^{1,2}(Ω)`. -/
theorem w1p_mul_c1_bounded {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ) φ)
    {M₀ M₁ : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M₀)
    (hφ_grad : ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁)
    (u : W1p volume Ω 2) :
    ∃ w : W1p volume Ω 2,
      (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ φ x * W1p.value u x := by
  have hφ_top : MemLp φ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_top_of_bound hφ.continuous.aestronglyMeasurable M₀
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bd x)
  have hw : MemLp (fun x ↦ φ x * W1p.value u x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hφ_top.mul (Lp.memLp (W1p.value u))
  let w' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v x ↦ φ x * ⟪W1p.gradient u x, v⟫_ℝ + fderiv ℝ φ x v * W1p.value u x
  have hw' : ∀ v, MemLp (w' v) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro v
    have h1 : MemLp (fun x ↦ φ x * ⟪W1p.gradient u x, v⟫_ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hgv : MemLp (fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
        simpa only [real_inner_comm] using (Lp.memLp (W1p.gradient u)).const_inner v
      exact hφ_top.mul hgv
    have hd_top : MemLp (fun x ↦ fderiv ℝ φ x v) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      memLp_top_of_bound
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
        (M₁ * ‖v‖)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (hφ_grad x) (norm_nonneg v)))
    exact h1.add (hd_top.mul (Lp.memLp (W1p.value u)))
  have hwd : ∀ v, HasWeakLineDerivOn volume Ω (fun x ↦ φ x * W1p.value u x) (w' v) v := by
    intro v
    have hbase := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v).contDiffOn_smul_of_ne_zero
      hφ.contDiffOn (by norm_cast)
    have h1 : (fun x ↦ φ x • W1p.value u x) = fun x ↦ φ x * W1p.value u x := rfl
    have h2 : (fun x ↦ φ x • innerSL ℝ (W1p.gradient u x) v +
        fderiv ℝ φ x v • W1p.value u x) = w' v := funext fun x ↦ by
      simp only [w', innerSL_apply_apply, smul_eq_mul]
    rwa [h1, h2] at hbase
  obtain ⟨W, hW⟩ := Wkp.exists_value_one_ae_eq_of_forall_hasWeakLineDerivOn hw w' hw' hwd
  exact ⟨W, by rwa [Wkp.value_one] at hW⟩

/-- Restrictions of smooth compactly supported test functions on `ℝ^d` are dense in
`W^{1,2}(modelDomain d isHalf)`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_modelDomain (hd : 0 < d) (isHalf : Bool) :
    DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      W1p.restrictL (le_top : modelDomain d isHalf ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  intro u
  have hex : ∃ w : W1p volume ⊤ 2,
      W1p.restrictL (le_top : modelDomain d isHalf ≤ ⊤) w = u := by
    cases isHalf with
    | false =>
      refine ⟨u, W1p.ext_value (Lp.ext ?_)⟩
      exact W1p.value_restrictL_ae (le_top : modelDomain d false ≤ ⊤) u
    | true =>
      let E := EuclideanSpace ℝ (Fin (d - 1))
      let e := euclideanSplitEquiv hd
      let H := euclideanUpperHalfSpaceOpens d
      have hpre : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
          e.symm.toAffineIsometryEquiv ⁻¹' (H : Set (EuclideanSpace ℝ (Fin d))) := by
        ext z
        rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_normalHalfSpace]
        change 0 < z.fst ↔ e.symm z ∈ (euclideanUpperHalfSpaceOpens d : Set _)
        rw [coe_euclideanUpperHalfSpaceOpens, mem_euclideanUpperHalfSpace,
          show e.symm z = (euclideanSplitEquiv hd).symm z from rfl,
          euclideanSplitEquiv_symm_apply, verticalCoord_euclideanSplitJoin hd]
      have htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) =
          e.toAffineIsometryEquiv ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) := by simp
      let uH : W1p volume H 2 := u
      let uSplit : W1p volume (normalHalfSpace (E := E) 0) 2 :=
        W1p.compAffineIsometryEquivL (p := 2) e.symm.toAffineIsometryEquiv hpre uH
      let w : W1p volume ⊤ 2 :=
        W1p.compAffineIsometryEquivL (p := 2) e.toAffineIsometryEquiv htop_pre
          (W1p.extendByReflectionL (E := E) (p := 2) 0 uSplit)
      refine ⟨w, W1p.ext_value (Lp.ext ?_)⟩
      have hmp_e : MeasurePreserving e (volume.restrict (H : Set _))
          (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) := by
        have h1 := e.measurePreserving.restrict_preimage
          (normalHalfSpace (E := E) 0).isOpen.measurableSet
        have hpre2 : e ⁻¹' (normalHalfSpace (E := E) 0 : Set _) = (H : Set _) := by
          ext x
          rw [Set.mem_preimage, SetLike.mem_coe, mem_normalHalfSpace]
          change 0 < (euclideanSplitEquiv hd x).fst ↔ x ∈ (H : Set _)
          rw [fst_euclideanSplitEquiv, coe_euclideanUpperHalfSpaceOpens]
          exact (@mem_euclideanUpperHalfSpace d x).symm
        rwa [hpre2] at h1
      have hres_refl :=
        congrArg W1p.value (W1p.restrictL_extendByReflectionL (E := E) (p := 2) 0 uSplit)
      have hval_refl : W1p.value (W1p.extendByReflectionL 0 uSplit) =ᵐ[
          volume.restrict (normalHalfSpace (E := E) 0 : Set _)] W1p.value uSplit := by
        filter_upwards [W1p.value_restrictL_ae le_top (W1p.extendByReflectionL 0 uSplit)]
          with z hz
        rw [← hz, hres_refl]
      have hw_ae : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          fun x ↦ W1p.value (W1p.extendByReflectionL 0 uSplit) (e x) := by
        simpa only [Opens.coe_top, Measure.restrict_univ,
          LinearIsometryEquiv.coe_toAffineIsometryEquiv] using
          W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv htop_pre
            (W1p.extendByReflectionL 0 uSplit)
      filter_upwards [W1p.value_restrictL_ae (le_top : H ≤ ⊤) w,
        ae_restrict_of_ae hw_ae,
        hmp_e.quasiMeasurePreserving.ae hval_refl,
        hmp_e.quasiMeasurePreserving.ae
          (W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hpre uH)]
        with x h1 h2 h3 h4
      change W1p.value (W1p.restrictL (le_top : H ≤ ⊤) w) x = W1p.value uH x
      rw [h1, h2, h3, h4]
      simp [e.symm_apply_apply]
  obtain ⟨w, rfl⟩ := hex
  have hw_cl : w ∈ closure (range (W1p.ofTestFunctionₗ volume ⊤ 2)) :=
    W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top w
  have hmem := image_closure_subset_closure_image
    (W1p.restrictL (mu := volume) (p := 2) (le_top : modelDomain d isHalf ≤ ⊤)).continuous
    (mem_image_of_mem _ hw_cl)
  rw [← Set.range_comp] at hmem
  exact hmem

/-- Smooth cutoff localization of a `W^{2,2}(U)` function extends by zero into `W^{2,2}(Ω)`
whenever `Ω ∩ tsupport χ ⊆ U`, with first-order part equal to `W1p.localizeL`. -/
theorem wkp_localize_zero_extend {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hU : U ≤ Ω) (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {M : ℝ} (hM : 0 ≤ M)
    (hχM : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))), |χ x| ≤ M)
    (hgM : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))), ‖∇ χ x‖ ≤ M)
    (hχs : (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport χ ⊆ U)
    (u : Wkp volume U 2 2) :
    ∃ W : Wkp volume Ω 2 2,
      Wkp.firstOrder 1 W =
        W1p.localizeL hU χ hχ hM hχM hgM hχs (Wkp.firstOrder 1 u) := by
  let v : W1p volume Ω 2 := W1p.localizeL hU χ hχ hM hχM hgM hχs (Wkp.firstOrder 1 u)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  suffices hsec : ∀ i j : Fin d, ∃ g : Lp ℝ 2 (volume.restrict (Ω : Set _)),
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient v x, b j⟫_ℝ) g (b i) by
    obtain ⟨W, hW⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn v b hsec
    exact ⟨W, (Wkp.firstOrder_one W).trans hW⟩
  intro i j
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hbj : b j = ej := EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have hbi : b i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply (Fin d) ℝ i
  obtain ⟨uj, huj⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 u ej
  have huj_ae : ∀ᵐ x ∂volume.restrict (U : Set _),
      W1p.value uj x = ⟪W1p.gradient (Wkp.firstOrder 1 u) x, ej⟫_ℝ := by
    have h1 := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 u)).hasWeakLineDerivOn ej
    rw [Wkp.value_firstOrder] at h1
    rw [Wkp.value_one] at huj
    filter_upwards [huj.ae_eq h1] with x hx
    simpa only [innerSL_apply_apply] using hx
  let dχ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ χ x ej
  have hdχ : ContDiff ℝ ∞ dχ := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdχc : HasCompactSupport dχ := hχc.fderiv_apply (𝕜 := ℝ) ej
  have hdχs : (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport dχ ⊆ U :=
    (inter_subset_inter_right _ (tsupport_fderiv_apply_subset (𝕜 := ℝ) ej)).trans hχs
  obtain ⟨M', hM', hdχM, hdχgM⟩ :=
    (hdχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hdχc
  let v1 : W1p volume Ω 2 := W1p.localizeL hU χ hχ hM hχM hgM hχs uj
  let v2 : W1p volume Ω 2 :=
    W1p.localizeL hU dχ hdχ hM' (fun x _ ↦ hdχM x) (fun x _ ↦ hdχgM x) hdχs
      (Wkp.firstOrder 1 u)
  let vj : W1p volume Ω 2 := v1 + v2
  have hvj_ae : (fun x ↦ ⟪W1p.gradient v x, b j⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      W1p.value vj := by
    have hvj_add : W1p.value vj =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ W1p.value v1 x + W1p.value v2 x :=
      W1p.value_add_ae v1 v2
    have huj_Ω : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∈ (U : Set _) → W1p.value uj x = ⟪W1p.gradient (Wkp.firstOrder 1 u) x, ej⟫_ℝ :=
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 huj_ae)
    filter_upwards [W1p.gradient_localizeL_ae hU hχ hM hχM hgM hχs (Wkp.firstOrder 1 u),
      W1p.value_localizeL_ae hU hχ hM hχM hgM hχs uj,
      W1p.value_localizeL_ae hU hdχ hM' (fun x _ ↦ hdχM x) (fun x _ ↦ hdχgM x) hdχs
        (Wkp.firstOrder 1 u),
      hvj_add, huj_Ω] with x hgv hv1 hv2 hvj hu_at
    rw [hbj, hgv, hvj, hv1, hv2]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU,
        inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        smul_eq_mul, smul_eq_mul, hu_at hxU]
      have hgrad_inner : ⟪∇ χ x, ej⟫_ℝ = dχ x := by
        rw [_root_.gradient, InnerProductSpace.toDual_symm_apply]
      rw [hgrad_inner, mul_comm (W1p.value (Wkp.firstOrder 1 u) x)]
    · simp [indicator_of_notMem hxU]
  refine ⟨w1pPartialDerivL i vj, ?_⟩
  have hbase := ((W1p.hasWeakFDerivOn vj).hasWeakLineDerivOn (b i)).congr_ae hvj_ae.symm
  refine hbase.congr_ae_deriv ?_
  filter_upwards [w1pPartialDerivL_apply_ae i vj] with x hx
  rw [hbi, hx, innerSL_apply_apply]

/-- Localized tangential integration by parts on `modelDomain d isHalf ⊓ W` against any smooth
function `χ` compactly supported inside `W`. -/
theorem modelDomain_tangential_ibp_local (hd : 0 < d) (isHalf : Bool)
    (W : Opens (EuclideanSpace ℝ (Fin d))) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hχW : tsupport χ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume (modelDomain d isHalf ⊓ W) 2) :
    ∫ x in ((modelDomain d isHalf ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
      (fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x +
        χ x * w1pPartialDerivL j u x) = 0 := by
  let H := modelDomain d isHalf
  let U := H ⊓ W
  obtain ⟨θ, M, hθ, -, hθ1, -, hθW, hM, hθM, hθgM⟩ :=
    hχc.isCompact.exists_contDiff_cutoff_with_bounds W.isOpen hχW
  have hθs : (H : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport θ ⊆ (U : Set _) :=
    fun x hx ↦ ⟨hx.1, hθW hx.2⟩
  let w : W1p volume H 2 :=
    W1p.localizeL (inf_le_left : U ≤ H) θ hθ hM
      (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) hθs u
  have hibp := modelDomain_tangential_ibp hd isHalf hj w hχ hχc
  have hval_w := W1p.value_localizeL_ae (inf_le_left : U ≤ H) hθ hM
    (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) hθs u
  have hgrad_w := W1p.gradient_localizeL_ae (inf_le_left : U ≤ H) hθ hM
    (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) hθs u
  have hpw : ∀ᵐ x ∂volume.restrict (H : Set _),
      fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value w x +
        χ x * w1pPartialDerivL j w x =
      (U : Set _).indicator (fun y ↦
        fderiv ℝ χ y (EuclideanSpace.single j 1) * W1p.value u y +
          χ y * w1pPartialDerivL j u y) x := by
    have hu_p : ∀ᵐ x ∂volume.restrict (H : Set _),
        x ∈ (U : Set _) → w1pPartialDerivL j u x =
          ⟪W1p.gradient u x, EuclideanSpace.single j 1⟫_ℝ :=
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
        (w1pPartialDerivL_apply_ae j u))
    filter_upwards [hval_w, hgrad_w, w1pPartialDerivL_apply_ae j w, hu_p] with x hv hg hpw hu_at
    rw [hv, hpw, hg]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU, hu_at hxU]
      by_cases hxχ : x ∈ tsupport χ
      · have hθ_nhd : θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds (hθ1 hxχ)) fun y hy ↦
            interior_subset hy
        have hθx : θ x = 1 := hθ_nhd.eq_of_nhds
        have hgradθ : ∇ θ x = 0 := by
          have hfd0 : fderiv ℝ θ x = 0 := by
            rw [hθ_nhd.fderiv_eq, fderiv_const_apply]
          simp [_root_.gradient, hfd0]
        simp [hθx, hgradθ]
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
        have hdχx : fderiv ℝ χ x (EuclideanSpace.single j 1) = 0 := by
          have h0 : fderiv ℝ χ x = 0 := by
            have hnhd : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hxχ)
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
            rw [hnhd.fderiv_eq, fderiv_const_apply]
          simp [h0]
        simp [hχx, hdχx]
    · have hxU' : x ∉ ((H : Set _) ∩ (W : Set _)) := hxU
      simp [indicator_of_notMem hxU, indicator_of_notMem hxU']
  have hsub : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set _) := inf_le_left
  rw [← hibp]
  rw [show (∫ x in (U : Set _), (fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x +
        χ x * w1pPartialDerivL j u x)) =
      ∫ x in (H : Set _), (U : Set _).indicator (fun y ↦
        fderiv ℝ χ y (EuclideanSpace.single j 1) * W1p.value u y +
          χ y * w1pPartialDerivL j u y) x from by
    rw [setIntegral_indicator U.isOpen.measurableSet, inter_eq_right.mpr hsub]]
  exact (integral_congr_ae hpw).symm

end CalculusHelpers

/-! ### Section 3: Unified Normal-Derivative Recovery (`W^{n+1,2} → W^{n+2,2}`) -/

section NormalRecovery

variable {d : ℕ}

private lemma memLp_locallyIntegrableOn {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))) :
    LocallyIntegrableOn g (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable (by norm_num))

private theorem normal_mixed_weak_deriv {n : ℕ} {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    {u : W1p volume Ω₀ 2} {j k : Fin d} {Dj : Wkp volume Ω₀ 2 (n + 1)}
    (hDj : HasWeakLineDerivOn volume Ω₀ (W1p.value u) (Wkp.value (n + 1) Dj)
      (EuclideanSpace.single j 1)) :
    ∃ H : Wkp volume Ω₀ 2 n,
      HasWeakLineDerivOn volume Ω₀ (w1pPartialDerivL k u) (Wkp.value n H)
        (EuclideanSpace.single j 1) := by
  obtain ⟨H, hH⟩ := Wkp.exists_hasWeakLineDerivOn_value n Dj (EuclideanSpace.single k 1)
  have hDj_ae : (Wkp.value (n + 1) Dj : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω₀ : Set _)]
      fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.single j 1⟫_ℝ := by
    have h1 := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (EuclideanSpace.single j 1)
    filter_upwards [hDj.ae_eq h1] with x hx
    simpa only [innerSL_apply_apply] using hx
  have hcomm := W1p.hasWeakLineDerivOn_inner_gradient_comm (hH.congr_ae hDj_ae)
  refine ⟨H, hcomm.congr_ae ?_⟩
  filter_upwards [w1pPartialDerivL_apply_ae k u] with x hx
  exact hx.symm

private theorem normal_nonlast_weak_deriv (hd : 2 ≤ d) (n : ℕ) {μ lam : ℝ}
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsCompact (closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))))
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (n + 2 : ℕ) ψ)
    (u : SobolevH1Vec Ω₀)
    (hu_prev : ∀ a : Fin d, ∃ Ua : Wkp volume Ω₀ 2 (n + 1),
      Wkp.value (n + 1) Ua = W1p.value (u a))
    (htan : ∀ a : Fin d, ∀ j : Fin d,
      j ≠ ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩ →
      ∃ D : Wkp volume Ω₀ 2 (n + 1),
        HasWeakLineDerivOn volume Ω₀ (W1p.value (u a)) (Wkp.value (n + 1) D)
          (EuclideanSpace.single j 1))
    (a α b' β : Fin d)
    (hne : α ≠ ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩ ∨
      β ≠ ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩) :
    ∃ W : Wkp volume Ω₀ 2 n,
      HasWeakLineDerivOn volume Ω₀
        (fun x ↦ lameShearCoeff (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) μ lam ψ x a α b' β *
          w1pPartialDerivL β (u b') x)
        (Wkp.value n W) (EuclideanSpace.single α 1) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
  have hA_c : ContDiff ℝ (n + 1 : ℕ) (fun x ↦ lameShearCoeff hd0 μ lam ψ x a α b' β) :=
    contDiff_lameShearCoeff hd0 μ lam hψ a α b' β
  have hA_cn : ContDiff ℝ (n : ℕ) (fun x ↦ lameShearCoeff hd0 μ lam ψ x a α b' β) :=
    hA_c.of_le (by exact_mod_cast Nat.le_succ n)
  by_cases hβ : β = last
  · subst hβ
    have hα : α ≠ last := hne.resolve_right (not_not.mpr rfl)
    obtain ⟨Dα, hDα⟩ := htan b' α hα
    obtain ⟨H, hH⟩ := normal_mixed_weak_deriv (k := last) hDα
    obtain ⟨Ub, hUb⟩ := hu_prev b'
    obtain ⟨D, hD0⟩ := Wkp.exists_hasWeakLineDerivOn_value n Ub (EuclideanSpace.single last 1)
    have hD : (Wkp.value n D : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω₀ : Set _)] w1pPartialDerivL last (u b') := by
      rw [hUb] at hD0
      have h1 := (W1p.hasWeakFDerivOn (u b')).hasWeakLineDerivOn (EuclideanSpace.single last 1)
      filter_upwards [hD0.ae_eq h1, w1pPartialDerivL_apply_ae last (u b')] with x hx hp
      rw [hx, innerSL_apply_apply, hp]
    obtain ⟨W1, hW1⟩ := exists_wkp_value_ae_eq_mul_of_contDiff_nat hΩ₀ n hA_cn H
    have hdA : ContDiff ℝ (n : ℕ)
        (fun x ↦ fderiv ℝ (fun y ↦ lameShearCoeff hd0 μ lam ψ y a α b' last) x
          (EuclideanSpace.single α 1)) :=
      (hA_c.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const
    obtain ⟨W2, hW2⟩ := exists_wkp_value_ae_eq_mul_of_contDiff_nat hΩ₀ n hdA D
    have hleib := hH.contDiffOn_smul_of_ne_zero hA_c.contDiffOn
      (by exact_mod_cast Nat.succ_ne_zero n)
    refine ⟨W1 + W2, (hleib.congr_ae (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv ?_⟩
    filter_upwards [Wkp.value_add_ae n W1 W2, hW1, hW2, hD] with x hadd hw1 hw2 hd_ae
    rw [hadd, Pi.add_apply, hw1, hw2, hd_ae, smul_eq_mul, smul_eq_mul]
  · obtain ⟨Dβ, hDβ⟩ := htan b' β hβ
    have hDβ_ae : (Wkp.value (n + 1) Dβ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω₀ : Set _)] w1pPartialDerivL β (u b') := by
      have h1 := (W1p.hasWeakFDerivOn (u b')).hasWeakLineDerivOn (EuclideanSpace.single β 1)
      filter_upwards [hDβ.ae_eq h1, w1pPartialDerivL_apply_ae β (u b')] with x hx hp
      rw [hx, innerSL_apply_apply, hp]
    obtain ⟨P, hP⟩ := exists_wkp_value_ae_eq_mul_of_contDiff_nat hΩ₀ (n + 1) hA_c Dβ
    obtain ⟨W, hW⟩ := Wkp.exists_hasWeakLineDerivOn_value n P (EuclideanSpace.single α 1)
    refine ⟨W, hW.congr_ae ?_⟩
    filter_upwards [hP, hDβ_ae] with x hp hdb
    rw [hp, hdb]

private theorem normal_flux_weak_deriv (hd : 2 ≤ d) (n : ℕ) {μ lam : ℝ}
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsCompact (closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))))
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (n + 2 : ℕ) ψ)
    (f : Fin d → Wkp volume Ω₀ 2 n)
    (F : Fin d → Fin d → Wkp volume Ω₀ 2 (n + 1))
    (u : SobolevH1Vec Ω₀)
    (hu_prev : ∀ a : Fin d, ∃ Ua : Wkp volume Ω₀ 2 (n + 1),
      Wkp.value (n + 1) Ua = W1p.value (u a))
    (htan : ∀ a : Fin d, ∀ j : Fin d,
      j ≠ ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩ →
      ∃ D : Wkp volume Ω₀ 2 (n + 1),
        HasWeakLineDerivOn volume Ω₀ (W1p.value (u a)) (Wkp.value (n + 1) D)
          (EuclideanSpace.single j 1))
    (hpde : ∀ φ : Fin d → 𝓓(Ω₀, ℝ),
      ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
          ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) μ lam ψ x a α b β *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
                (EuclideanSpace.single α 1) *
              w1pPartialDerivL β (u b) x =
        ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
          (∑ a : Fin d, Wkp.value n (f a) x * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a : Fin d, ∑ α : Fin d,
              Wkp.value (n + 1) (F a α) x *
                fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
                  (EuclideanSpace.single α 1)))
    (a : Fin d) :
    ∃ R : Wkp volume Ω₀ 2 n,
      HasWeakLineDerivOn volume Ω₀
        (fun x ↦ ∑ b' : Fin d,
          lameShearCoeff (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) μ lam ψ x a
            ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩ b'
            ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩ *
            w1pPartialDerivL
              ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩
              (u b') x)
        (Wkp.value n R)
        (EuclideanSpace.single
          ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩ 1) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  let A : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ :=
    lameShearCoeff hd0 μ lam ψ
  have hA_c : ∀ a' α b' β, ContDiff ℝ (n + 1 : ℕ) (fun x ↦ A x a' α b' β) :=
    fun a' α b' β ↦ contDiff_lameShearCoeff hd0 μ lam hψ a' α b' β
  choose dF hdF using fun α : Fin d ↦ Wkp.exists_hasWeakLineDerivOn_value n (F a α) (e α)
  have hW_ex : ∀ (α b' β : Fin d), ∃ W : Wkp volume Ω₀ 2 n,
      (α = last ∧ β = last → W = 0) ∧
      (¬(α = last ∧ β = last) →
        HasWeakLineDerivOn volume Ω₀
          (fun x ↦ A x a α b' β * w1pPartialDerivL β (u b') x) (Wkp.value n W) (e α)) := by
    intro α b' β
    by_cases hll : α = last ∧ β = last
    · exact ⟨0, fun _ ↦ rfl, fun h ↦ absurd hll h⟩
    · obtain ⟨W, hW⟩ :=
        normal_nonlast_weak_deriv hd n hΩ₀ hψ u hu_prev htan a α b' β (not_and_or.mp hll)
      exact ⟨W, fun h ↦ absurd h hll, fun _ ↦ hW⟩
  choose W hW0 hWwd using hW_ex
  let R : Wkp volume Ω₀ 2 n :=
    -f a + (∑ α : Fin d, dF α) -
      ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d, W α b' β
  refine ⟨R, hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, ?_, ?_, fun ϕ ↦ ?_⟩⟩
  · have hS_mem : MemLp
        (fun x ↦ ∑ b' : Fin d, A x a last b' last * w1pPartialDerivL last (u b') x) 2
        (volume.restrict (Ω₀ : Set _)) := by
      refine memLp_finsetSum Finset.univ fun b' _ ↦ ?_
      obtain ⟨C, hC⟩ :=
        hΩ₀.exists_bound_of_continuousOn (hA_c a last b' last).continuous.continuousOn
      have hA_top : MemLp (fun x ↦ A x a last b' last) ⊤ (volume.restrict (Ω₀ : Set _)) :=
        memLp_top_of_bound (hA_c a last b' last).continuous.aestronglyMeasurable C
          (ae_restrict_of_forall_mem Ω₀.isOpen.measurableSet fun x hx ↦
            hC x (subset_closure hx))
      exact hA_top.mul (Lp.memLp (w1pPartialDerivL last (u b')))
    exact memLp_locallyIntegrableOn hS_mem
  · exact memLp_locallyIntegrableOn (Lp.memLp (Wkp.value n R))
  · let φ : Fin d → 𝓓(Ω₀, ℝ) := fun a' ↦ if a' = a then ϕ else 0
    have hφ_eq : ∀ a' x, (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x =
        if a' = a then (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x else 0 := fun a' x ↦ by
      dsimp only [φ]; split_ifs <;> rfl
    have hφ_fd : ∀ a' x v,
        fderiv ℝ (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x v =
          if a' = a then fderiv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x v else 0 :=
      fun a' x v ↦ by
        dsimp only [φ]
        split_ifs with ha'
        · rfl
        · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x v = 0
          simp
    have hline : ∀ x v,
        fderiv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x v =
          lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x v := fun x v ↦
      ((ϕ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
    have hpde_a := hpde φ
    have hL_simp : (∫ x in (Ω₀ : Set _),
        ∑ a' : Fin d, ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
          A x a' α b' β * fderiv ℝ (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
            w1pPartialDerivL β (u b') x) =
        ∫ x in (Ω₀ : Set _),
          ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
            lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
              (A x a α b' β * w1pPartialDerivL β (u b') x) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hcollapse : ∀ a' : Fin d,
          (∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
            A x a' α b' β * fderiv ℝ (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
              w1pPartialDerivL β (u b') x) =
          if a' = a then ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
            lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
              (A x a α b' β * w1pPartialDerivL β (u b') x) else 0 := fun a' ↦ by
        by_cases ha' : a' = a
        · subst ha'
          simp only [↓reduceIte, hφ_fd, hline, smul_eq_mul]
          refine Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [ha', hφ_fd]
      simp only [hcollapse, Finset.sum_ite_eq' Finset.univ a, Finset.mem_univ, ↓reduceIte]
    have hR_simp : (∫ x in (Ω₀ : Set _),
        (∑ a' : Fin d, Wkp.value n (f a') x * (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ a' : Fin d, ∑ α : Fin d, Wkp.value (n + 1) (F a' α) x *
            fderiv ℝ (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α))) =
        (∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (f a) x) +
        ∑ α : Fin d,
          ∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
            Wkp.value (n + 1) (F a α) x := by
      have hf_int : Integrable (fun x ↦ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          Wkp.value n (f a) x) (volume.restrict (Ω₀ : Set _)) :=
        (ϕ.integrable_smul (memLp_locallyIntegrableOn (Lp.memLp (Wkp.value n (f a))))).restrict
      have hF_int : ∀ α : Fin d, Integrable
          (fun x ↦ lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
            Wkp.value (n + 1) (F a α) x) (volume.restrict (Ω₀ : Set _)) := fun α ↦
        (integrable_lineDeriv_smul_of_locallyIntegrableOn
          (memLp_locallyIntegrableOn (Lp.memLp (Wkp.value (n + 1) (F a α)))) ϕ (e α)).restrict
      have hpt : ∀ x,
          (∑ a' : Fin d, Wkp.value n (f a') x * (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a' : Fin d, ∑ α : Fin d, Wkp.value (n + 1) (F a' α) x *
              fderiv ℝ (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) =
          (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (f a) x +
            ∑ α : Fin d, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
              Wkp.value (n + 1) (F a α) x := fun x ↦ by
        have h1 : (∑ a' : Fin d, Wkp.value n (f a') x *
            (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x) =
            (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (f a) x := by
          have : ∀ a' : Fin d, Wkp.value n (f a') x *
              (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x =
              if a' = a then (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x * Wkp.value n (f a) x
              else 0 := fun a' ↦ by
            rw [hφ_eq]; by_cases ha' : a' = a <;> simp [ha', mul_comm]
          simp only [this, Finset.sum_ite_eq' Finset.univ a, Finset.mem_univ, ↓reduceIte,
            smul_eq_mul]
        have h2 : (∑ a' : Fin d, ∑ α : Fin d, Wkp.value (n + 1) (F a' α) x *
            fderiv ℝ (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) =
            ∑ α : Fin d, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
              Wkp.value (n + 1) (F a α) x := by
          have : ∀ a' : Fin d, (∑ α : Fin d, Wkp.value (n + 1) (F a' α) x *
              fderiv ℝ (φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) =
              if a' = a then ∑ α : Fin d,
                lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
                  Wkp.value (n + 1) (F a α) x else 0 := fun a' ↦ by
            by_cases ha' : a' = a
            · subst ha'; simp only [↓reduceIte, hφ_fd, hline, smul_eq_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            · simp [ha', hφ_fd]
          simp only [this, Finset.sum_ite_eq' Finset.univ a, Finset.mem_univ, ↓reduceIte]
        rw [h1, h2]
      rw [integral_congr_ae (Eventually.of_forall hpt),
        integral_add hf_int (integrable_finsetSum Finset.univ fun α _ ↦ hF_int α),
        integral_finsetSum Finset.univ fun α _ ↦ hF_int α,
        setIntegral_smul_eq_integral_smul]
      congr 1
      exact Finset.sum_congr rfl fun α _ ↦
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul _ _
    have hA_term_int : ∀ α b' β, Integrable
        (fun x ↦ lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
          (A x a α b' β * w1pPartialDerivL β (u b') x))
        (volume.restrict (Ω₀ : Set _)) := fun α b' β ↦ by
      obtain ⟨C, hC⟩ :=
        hΩ₀.exists_bound_of_continuousOn (hA_c a α b' β).continuous.continuousOn
      have hloc : LocallyIntegrableOn (fun x ↦ A x a α b' β * w1pPartialDerivL β (u b') x)
          Ω₀ volume := by
        have hmem : MemLp (fun x ↦ A x a α b' β * w1pPartialDerivL β (u b') x) 2
            (volume.restrict (Ω₀ : Set _)) :=
          (memLp_top_of_bound (hA_c a α b' β).continuous.aestronglyMeasurable C
            (ae_restrict_of_forall_mem Ω₀.isOpen.measurableSet fun x hx ↦
              hC x (subset_closure hx))).mul (Lp.memLp (w1pPartialDerivL β (u b')))
        exact memLp_locallyIntegrableOn hmem
      exact (integrable_lineDeriv_smul_of_locallyIntegrableOn hloc ϕ (e α)).restrict
    have hL_split : (∫ x in (Ω₀ : Set _),
          ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
            lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
              (A x a α b' β * w1pPartialDerivL β (u b') x)) =
        (∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e last) •
          ∑ b' : Fin d, A x a last b' last * w1pPartialDerivL last (u b') x) -
        ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
          ∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (W α b' β) x := by
      have hsum_eq : (∫ x in (Ω₀ : Set _),
            ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
              lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
                (A x a α b' β * w1pPartialDerivL β (u b') x)) =
          ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
            ∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
              (A x a α b' β * w1pPartialDerivL β (u b') x) := by
        rw [integral_finsetSum Finset.univ fun α _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦
            integrable_finsetSum Finset.univ fun β _ ↦ hA_term_int α b' β]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun b' _ ↦
          integrable_finsetSum Finset.univ fun β _ ↦ hA_term_int α b' β]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun β _ ↦ hA_term_int α b' β]
        exact Finset.sum_congr rfl fun β _ ↦
          setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ϕ (e α)
      rw [hsum_eq]
      have hS_int : (∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e last) •
            ∑ b' : Fin d, A x a last b' last * w1pPartialDerivL last (u b') x) =
          ∑ b' : Fin d,
            ∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e last) •
              (A x a last b' last * w1pPartialDerivL last (u b') x) := by
        rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ϕ (e last)]
        simp_rw [Finset.smul_sum]
        rw [integral_finsetSum Finset.univ fun b' _ ↦ hA_term_int last b' last]
        exact Finset.sum_congr rfl fun b' _ ↦
          setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ϕ (e last)
      rw [hS_int]
      have hterm : ∀ α b' β : Fin d,
          (∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
            (A x a α b' β * w1pPartialDerivL β (u b') x)) =
          (if α = last ∧ β = last then
            ∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e last) •
              (A x a last b' last * w1pPartialDerivL last (u b') x)
          else 0) -
          ∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (W α b' β) x := by
        intro α b' β
        by_cases hll : α = last ∧ β = last
        · rcases hll with ⟨rfl, rfl⟩
          have h0 : W last b' last = 0 := hW0 last b' last ⟨rfl, rfl⟩
          have hz : (fun x ↦ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x •
              Wkp.value n (W last b' last) x) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
            have hval0 : Wkp.value n (0 : Wkp volume Ω₀ 2 n) = 0 := by
              rw [← Wkp.valueL_apply]; exact map_zero _
            filter_upwards [ae_imp_of_ae_restrict (Lp.coeFn_zero ℝ 2
              (volume.restrict (Ω₀ : Set _)))] with x hx
            by_cases hxΩ : x ∈ (Ω₀ : Set _)
            · rw [h0, hval0, hx hxΩ]; simp
            · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxΩ (ϕ.tsupport_subset h))]; simp
          simp only [and_self, ↓reduceIte, integral_congr_ae hz, integral_zero, sub_zero]
        · simp only [hll, ↓reduceIte, zero_sub]
          exact (hWwd α b' β hll).integral_lineDeriv_smul_eq_neg_integral_smul ϕ
      rw [Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun b' _ ↦
          Finset.sum_congr rfl fun β _ ↦ hterm α b' β]
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      have hinner : ∀ α : Fin d,
          (∑ β : Fin d, if α = last ∧ β = last then
            ∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e last) •
              (A x a last b' last * w1pPartialDerivL last (u b') x)
          else 0) =
          if α = last then
            ∫ x, lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e last) •
              (A x a last b' last * w1pPartialDerivL last (u b') x)
          else 0 := fun α ↦ by
        by_cases hα : α = last
        · subst hα; simp
        · simp [hα]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq' Finset.univ last, Finset.mem_univ, ↓reduceIte]
    have hR_val : ∀ᵐ x ∂volume.restrict (Ω₀ : Set _),
        Wkp.value n R x =
          -Wkp.value n (f a) x + (∑ α : Fin d, Wkp.value n (dF α) x) -
            ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d, Wkp.value n (W α b' β) x := by
      have h1 : Wkp.value n R =
          -Wkp.value n (f a) + (∑ α : Fin d, Wkp.value n (dF α)) -
            ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d, Wkp.value n (W α b' β) := by
        simp only [R, ← Wkp.valueL_apply, map_sub, map_add, map_neg, map_sum]
      rw [h1]
      filter_upwards [Lp.coeFn_sub (-Wkp.value n (f a) + ∑ α : Fin d, Wkp.value n (dF α)) _,
        Lp.coeFn_add (-Wkp.value n (f a)) (∑ α : Fin d, Wkp.value n (dF α)),
        Lp.coeFn_neg (Wkp.value n (f a)),
        Lp.coeFn_fun_finsetSum Finset.univ (fun α ↦ Wkp.value n (dF α)),
        Lp.coeFn_fun_finsetSum Finset.univ (fun α ↦ ∑ b' : Fin d, ∑ β : Fin d,
          Wkp.value n (W α b' β)),
        ae_all_iff.2 fun α ↦ Lp.coeFn_fun_finsetSum Finset.univ (fun b' ↦ ∑ β : Fin d,
          Wkp.value n (W α b' β)),
        ae_all_iff.2 fun α ↦ ae_all_iff.2 fun b' ↦
          Lp.coeFn_fun_finsetSum Finset.univ (fun β ↦ Wkp.value n (W α b' β))]
        with x hs ha hn hdF_s hW1 hW2 hW3
      rw [hs, Pi.sub_apply, ha, Pi.add_apply, hn, Pi.neg_apply, hdF_s, hW1]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hW2 α]
      exact Finset.sum_congr rfl fun b' _ ↦ hW3 α b'
    have hint_w : ∀ (v : Wkp volume Ω₀ 2 n),
        Integrable (fun x ↦ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n v x)
          (volume.restrict (Ω₀ : Set _)) := fun v ↦
      (ϕ.integrable_smul (memLp_locallyIntegrableOn (Lp.memLp (Wkp.value n v)))).restrict
    have hR_int : (∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n R x) =
        -(∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (f a) x) +
        (∑ α : Fin d,
          ∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (dF α) x) -
        ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
          ∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (W α b' β) x := by
      rw [← setIntegral_smul_eq_integral_smul]
      have hcongr :
          (fun x ↦ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n R x) =ᵐ[
            volume.restrict (Ω₀ : Set _)] fun x ↦
          -((ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (f a) x) +
          (∑ α : Fin d,
            (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (dF α) x) -
          ∑ α : Fin d, ∑ b' : Fin d, ∑ β : Fin d,
            (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (W α b' β) x := by
        filter_upwards [hR_val] with x hx
        rw [hx, smul_sub, smul_add, smul_neg, Finset.smul_sum]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun b' _ ↦ Finset.smul_sum
      have hneg_int : Integrable
          (fun x ↦ -((ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (f a) x))
          (volume.restrict (Ω₀ : Set _)) := (hint_w (f a)).neg
      have hleft_int : Integrable
          (fun x ↦ -((ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (f a) x) +
            ∑ α : Fin d, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (dF α) x)
          (volume.restrict (Ω₀ : Set _)) :=
        hneg_int.add (integrable_finsetSum Finset.univ fun α _ ↦ hint_w (dF α))
      rw [integral_congr_ae hcongr,
        integral_sub hleft_int
          (integrable_finsetSum Finset.univ fun α _ ↦
            integrable_finsetSum Finset.univ fun b' _ ↦
              integrable_finsetSum Finset.univ fun β _ ↦ hint_w (W α b' β)),
        integral_add hneg_int
          (integrable_finsetSum Finset.univ fun α _ ↦ hint_w (dF α)),
        integral_neg,
        integral_finsetSum Finset.univ fun α _ ↦ hint_w (dF α),
        integral_finsetSum Finset.univ fun α _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦
            integrable_finsetSum Finset.univ fun β _ ↦ hint_w (W α b' β),
        setIntegral_smul_eq_integral_smul]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun α _ ↦ setIntegral_smul_eq_integral_smul ϕ
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun b' _ ↦
          integrable_finsetSum Finset.univ fun β _ ↦ hint_w (W α b' β)]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun β _ ↦ hint_w (W α b' β)]
        exact Finset.sum_congr rfl fun β _ ↦ setIntegral_smul_eq_integral_smul ϕ
    have hdF_ibp : (∑ α : Fin d, ∫ x,
          lineDeriv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) •
            Wkp.value (n + 1) (F a α) x) =
        -∑ α : Fin d,
          ∫ x, (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • Wkp.value n (dF α) x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ ↦
        (hdF α).integral_lineDeriv_smul_eq_neg_integral_smul ϕ
    rw [hL_simp, hR_simp, hL_split, hdF_ibp] at hpde_a
    linarith [hpde_a, hR_int]

/-- **Unified Normal-Derivative Recovery (`W^{n+1,2} → W^{n+2,2}`)** for every `n : ℕ`:
on relatively compact open `Ω₀ ⊆ ℝ^d` (`d ≥ 2`), if `ψ ∈ C^{n+2}`, `u ∈ (W^{n+1,2})^d`,
every tangential derivative `∂_j u_a` (`j ≠ d - 1`) lies in `W^{n+1,2}`, and `u` solves
the weak sheared Lamé PDE against `𝓓(Ω₀, ℝ)` with `f ∈ (W^{n,2})^d` and
`F ∈ (W^{n+1,2})^{d×d}`, then every component `u_c` lifts to `W^{n+2,2}(Ω₀)`. -/
theorem normal_deriv_wkp (hd : 2 ≤ d) (n : ℕ) {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : IsCompact (closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))))
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (n + 2 : ℕ) ψ)
    (f : Fin d → Wkp volume Ω₀ 2 n)
    (F : Fin d → Fin d → Wkp volume Ω₀ 2 (n + 1))
    (u : SobolevH1Vec Ω₀)
    (hu_prev : ∀ a : Fin d, ∃ Ua : Wkp volume Ω₀ 2 (n + 1),
      Wkp.value (n + 1) Ua = W1p.value (u a))
    (htan : ∀ a : Fin d, ∀ j : Fin d,
      j ≠ ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) zero_lt_one⟩ →
      ∃ D : Wkp volume Ω₀ 2 (n + 1),
        HasWeakLineDerivOn volume Ω₀ (W1p.value (u a)) (Wkp.value (n + 1) D)
          (EuclideanSpace.single j 1))
    (hpde : ∀ φ : Fin d → 𝓓(Ω₀, ℝ),
      ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
          ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) μ lam ψ x a α b β *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
                (EuclideanSpace.single α 1) *
              w1pPartialDerivL β (u b) x =
        ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
          (∑ a : Fin d, Wkp.value n (f a) x * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a : Fin d, ∑ α : Fin d,
              Wkp.value (n + 1) (F a α) x *
                fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
                  (EuclideanSpace.single α 1))) :
    ∀ c : Fin d, ∃ U : Wkp volume Ω₀ 2 (n + 2), Wkp.value (n + 2) U = W1p.value (u c) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  let A : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ :=
    lameShearCoeff hd0 μ lam ψ
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hmix : ∀ (b' j : Fin d), j ≠ last → ∃ H : Wkp volume Ω₀ 2 n,
      HasWeakLineDerivOn volume Ω₀ (w1pPartialDerivL last (u b')) (Wkp.value n H) (e j) :=
    fun b' j hj ↦ let ⟨Dj, hDj⟩ := htan b' j hj; normal_mixed_weak_deriv (k := last) hDj
  choose R hR using fun a : Fin d ↦
    normal_flux_weak_deriv hd n hΩ₀ hψ f F u hu_prev htan hpde a
  have hlast_wd : ∀ c : Fin d, ∃ H : Wkp volume Ω₀ 2 n,
      HasWeakLineDerivOn volume Ω₀ (w1pPartialDerivL last (u c)) (Wkp.value n H) (e last) := by
    intro c
    have h2μlam : 0 < 2 * μ + lam := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hM_c : ∀ a : Fin d, ContDiff ℝ (n + 1 : ℕ)
        (fun x ↦ lameAcousticInv hd0 μ lam ψ x c a) := fun a ↦
      contDiff_lameAcousticInv hd0 hμ.ne' h2μlam.ne' hψ c a
    have hM_cn : ∀ a : Fin d, ContDiff ℝ (n : ℕ)
        (fun x ↦ lameAcousticInv hd0 μ lam ψ x c a) := fun a ↦
      (hM_c a).of_le (by exact_mod_cast Nat.le_succ n)
    choose P hP using fun a : Fin d ↦
      exists_wkp_value_ae_eq_mul_of_contDiff_nat hΩ₀ n (hM_cn a) (R a)
    refine ⟨∑ a : Fin d, P a, ?_⟩
    have hsum_wd : HasWeakLineDerivOn volume Ω₀
        (fun x ↦ ∑ a : Fin d, lameAcousticInv hd0 μ lam ψ x c a *
          ∑ b' : Fin d, A x a last b' last * w1pPartialDerivL last (u b') x)
        (fun x ↦ ∑ a : Fin d, lameAcousticInv hd0 μ lam ψ x c a * Wkp.value n (R a) x)
        (e last) := by
      refine HasWeakLineDerivOn.sum Finset.univ fun a _ ↦ ?_
      have hleib := (hR a).contDiffOn_smul_of_ne_zero (hM_c a).contDiffOn
        (by exact_mod_cast Nat.succ_ne_zero n)
      refine (hleib.congr_ae (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul,
        fderiv_lameAcousticInv_last hd0 hμ.ne' h2μlam.ne'
          (hψ.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))) x c a,
        zero_mul, add_zero]
    have hlhs_ae : (fun x ↦ ∑ a : Fin d, lameAcousticInv hd0 μ lam ψ x c a *
          ∑ b' : Fin d, A x a last b' last * w1pPartialDerivL last (u b') x) =ᵐ[
        volume.restrict (Ω₀ : Set _)] w1pPartialDerivL last (u c) :=
      Eventually.of_forall fun x ↦ by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hinner : ∀ b' : Fin d,
            (∑ a : Fin d, lameAcousticInv hd0 μ lam ψ x c a * A x a last b' last *
              w1pPartialDerivL last (u b') x) =
            (if c = b' then 1 else 0) * w1pPartialDerivL last (u b') x := fun b' ↦ by
          rw [← Finset.sum_mul]
          congr 1
          exact sum_lameAcousticInv_mul_coeff hd0 hμ.ne' h2μlam.ne' ψ x c b'
        simp_rw [hinner]
        simp
    have hrhs_ae :
        (fun x ↦ ∑ a : Fin d, lameAcousticInv hd0 μ lam ψ x c a * Wkp.value n (R a) x)
          =ᵐ[volume.restrict (Ω₀ : Set _)] Wkp.value n (∑ a : Fin d, P a) := by
      filter_upwards [Wkp.value_finsetSum_ae n Finset.univ P, ae_all_iff.2 fun a ↦ hP a]
        with x hsum hp
      rw [hsum]
      exact Finset.sum_congr rfl fun a _ ↦ (hp a).symm
    exact (hsum_wd.congr_ae hlhs_ae).congr_ae_deriv hrhs_ae
  intro c
  obtain ⟨Dlast, hDlast⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b
    (w1pPartialDerivL last (u c)) n fun j ↦ by
      rw [EuclideanSpace.basisFun_apply]
      by_cases hj : j = last
      · subst hj; exact hlast_wd c
      · exact hmix c j hj
  refine Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (W1p.value (u c)) (n + 1) fun j ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  by_cases hj : j = last
  · subst hj
    refine ⟨Dlast, ?_⟩
    rw [hDlast]
    have h1 := (W1p.hasWeakFDerivOn (u c)).hasWeakLineDerivOn (e last)
    refine h1.congr_ae_deriv ?_
    filter_upwards [w1pPartialDerivL_apply_ae last (u c)] with x hx
    rw [hx, innerSL_apply_apply]
  · exact htan c j hj

end NormalRecovery

end TauCeti.PDE
