/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LameShear
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.Trace.Kernel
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
# Finite-Order Sobolev Multipliers and Tangential Difference Quotients for Lamé Systems

Under standard Lean axioms, analytic toolkit supporting higher elliptic regularity for
variable-coefficient
flattened Lamé systems on half-space and whole-space model domains `H ∈ {ℝ^d_+, ℝ^d}` under
both Dirichlet and Neumann boundary conditions:

1. **Finite-order `W^{k,2}` multiplication** (`exists_wkp_value_ae_eq_mul_of_contDiffOn_nat`):
   multiplying `u ∈ W^{n,2}(Ω)` by a `C^n` function on an open neighborhood of compact
   `closure Ω` stays in `W^{n,2}(Ω)`.
2. **Model-domain tangential calculus**: tangential integration by parts with zero boundary term
   (`modelDomain_tangential_ibp`) and preservation of zero boundary trace under tangential
   differentiation of `H² ∩ H¹₀` functions (`w1p_tangential_deriv_mem_w1p0`).
3. **Uniform tangential difference-quotient estimates** (`norm_value_differenceQuotient_model_le`,
   `exists_tangential_second_deriv_global`): uniform `H¹` difference-quotient bounds for global
   Korn-coercive variable-coefficient elasticity systems on `ℝ^d_+` and `ℝ^d` with
   divergence-form `H¹` forcing and no trace assumption in the Neumann case.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

/-! ### Section 1: Finite-Order `W^{n,2}` Multiplication and Vector Lifting -/

section FiniteOrderMultiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem wkp_value_add_ae {Ω : Opens E} (k : ℕ) (w₁ w₂ : Wkp μ Ω 2 k) :
    ∀ᵐ x ∂μ.restrict Ω,
      Wkp.value k (w₁ + w₂) x = Wkp.value k w₁ x + Wkp.value k w₂ x := by
  rw [Wkp.value_add]
  exact Lp.coeFn_add (Wkp.value k w₁) (Wkp.value k w₂)

/-- **Finite-order `W^{n,2}` multiplication**: if `Ω` has compact closure inside an open set `U`,
`ψ` is `C^n` on `U`, and `u ∈ W^{n,2}(Ω)`, then `ψ u ∈ W^{n,2}(Ω)`. -/
theorem exists_wkp_value_ae_eq_mul_of_contDiffOn_nat {Ω : Opens E} {U : Set E} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U) (n : ℕ)
    {ψ : E → ℝ} (hψ : ContDiffOn ℝ (n : ℕ) ψ U) (u : Wkp μ Ω 2 n) :
    ∃ w : Wkp μ Ω 2 n, (Wkp.value n w : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ ψ x * Wkp.value n u x := by
  have hLp : ∀ {φ : E → ℝ}, ContinuousOn φ U → ∀ f : Lp ℝ 2 (μ.restrict Ω),
      ∃ g : Lp ℝ 2 (μ.restrict Ω), (g : E → ℝ) =ᵐ[μ.restrict Ω]
        fun x ↦ φ x * f x := fun {φ} hφ f ↦ by
    obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn (hφ.mono hΩU)
    have hφ_top : MemLp φ ⊤ (μ.restrict Ω) :=
      memLp_top_of_bound ((hφ.mono (subset_closure.trans hΩU)).aestronglyMeasurable
        Ω.isOpen.measurableSet) C (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
          hC x (subset_closure hx))
    have h : MemLp (fun x ↦ φ x * f x) 2 (μ.restrict Ω) := hφ_top.mul (Lp.memLp f)
    exact ⟨h.toLp _, h.coeFn_toLp⟩
  induction n generalizing ψ with
  | zero => simpa only [Wkp.value_zero] using hLp hψ.continuousOn (Wkp.value 0 u)
  | succ k ih =>
    obtain ⟨g, hg⟩ := hLp hψ.continuousOn (Wkp.value (k + 1) u)
    set b := stdOrthonormalBasis ℝ E
    refine (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b g k fun i ↦ ?_).imp
      fun w (hw : Wkp.value (k + 1) w = g) ↦ hw ▸ hg
    obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value k u (b i)
    have hψ_k : ContDiffOn ℝ (k : ℕ) ψ U :=
      hψ.of_le (by exact_mod_cast Nat.le_succ k)
    have hdψ : ContDiffOn ℝ (k : ℕ) (fun x ↦ fderiv ℝ ψ x (b i)) U :=
      (hψ.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const
    obtain ⟨w₁, hw₁⟩ := ih hψ_k d
    obtain ⟨w₂, hw₂⟩ := ih hdψ (Wkp.lowerOrder k u)
    have hne : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero k
    refine ⟨w₁ + w₂, (((hd.contDiffOn_smul_of_ne_zero
      (hψ.mono (subset_closure.trans hΩU)) hne).congr_ae ?_).congr_ae_deriv ?_)⟩
    · filter_upwards [hg] with x hx
      rw [hx, smul_eq_mul]
    · filter_upwards [wkp_value_add_ae k w₁ w₂, hw₁, hw₂] with x hx h₁ h₂
      rw [hx, h₁, h₂, ← Wkp.value_succ, smul_eq_mul, smul_eq_mul]

/-- Global `C^n` specialization of `exists_wkp_value_ae_eq_mul_of_contDiffOn_nat`. -/
theorem exists_wkp_value_ae_eq_mul_of_contDiff_nat {Ω : Opens E}
    (hΩ : IsCompact (closure (Ω : Set E))) (n : ℕ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (n : ℕ) ψ) (u : Wkp μ Ω 2 n) :
    ∃ w : Wkp μ Ω 2 n, (Wkp.value n w : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ ψ x * Wkp.value n u x :=
  exists_wkp_value_ae_eq_mul_of_contDiffOn_nat isOpen_univ hΩ (subset_univ _) n hψ.contDiffOn u

/-- Lifting componentwise `W^{m+1,2}(Ω)` witnesses to `SobolevHkVec Ω (m + 1)`. -/
theorem exists_sobolevHkVec_of_components {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : SobolevH1Vec Ω}
    (h : ∀ a : Fin d, ∃ Ua : Wkp volume Ω 2 (m + 1),
      Wkp.value (m + 1) Ua = W1p.value (u a)) :
    ∃ U : SobolevHkVec Ω (m + 1),
      sobolevHkVecCastLEL (show 1 ≤ m + 1 by omega) U = u := by
  choose Ua hUa using h
  refine ⟨WithLp.toLp 2 Ua, PiLp.ext fun a ↦ W1p.ext_value ?_⟩
  rw [sobolevHkVecCastLEL_apply]
  have hv := value_wkpCastLEL (Ω := Ω) (show 1 ≤ m + 1 by omega) (Ua a)
  rw [Wkp.value_one] at hv
  exact hv.trans (hUa a)

end FiniteOrderMultiplier

/-! ### Section 2: Model Domain (`ℝ^d_+` or `ℝ^d`), Tangential Directions, and IBP -/

section ModelDomain

variable {d : ℕ}

/-- Unified model domain: upper half-space `ℝ^d_+` when `isHalf = true`, and `ℝ^d` when
`isHalf = false`. -/
@[expose] def modelDomain (d : ℕ) (isHalf : Bool) : Opens (EuclideanSpace ℝ (Fin d)) :=
  if isHalf then euclideanUpperHalfSpaceOpens d else ⊤

@[simp] theorem modelDomain_true (d : ℕ) :
    modelDomain d true = euclideanUpperHalfSpaceOpens d := rfl

@[simp] theorem modelDomain_false (d : ℕ) :
    modelDomain d false = ⊤ := rfl

/-- Tangential coordinate directions for `modelDomain d isHalf`: all coordinates when
`isHalf = false`, and all `j ≠ d - 1` when `isHalf = true`. -/
def IsTangentialDir (hd : 0 < d) (isHalf : Bool) (j : Fin d) : Prop :=
  isHalf = false ∨ j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

@[simp] theorem isTangentialDir_false (hd : 0 < d) (j : Fin d) :
    IsTangentialDir hd false j ↔ True := by
  simp [IsTangentialDir]

@[simp] theorem isTangentialDir_true (hd : 0 < d) (j : Fin d) :
    IsTangentialDir hd true j ↔ j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  simp [IsTangentialDir]

/-- Tangential translation maps `modelDomain d isHalf` into itself. -/
theorem mapsTo_modelDomain_tangential (hd : 0 < d) (isHalf : Bool) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j) (t : ℝ) :
    MapsTo (· + t • EuclideanSpace.single j (1 : ℝ))
      (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))
      (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))) := by
  cases isHalf with
  | false => exact mapsTo_univ _ _
  | true =>
    intro x hx
    rw [modelDomain_true, coe_euclideanUpperHalfSpaceOpens, mem_euclideanUpperHalfSpace,
      verticalCoord_apply_of_pos hd] at hx ⊢
    have hne : j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := (isTangentialDir_true hd j).mp hj
    have hcoord :
        (x + t • EuclideanSpace.single j (1 : ℝ)) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ =
          x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      simp [PiLp.add_apply, PiLp.smul_apply, hne.symm]
    rwa [hcoord]

/-- Inverse tangential translation membership on `modelDomain d isHalf`. -/
theorem mem_modelDomain_of_add_tangential (hd : 0 < d) (isHalf : Bool) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : x + t • EuclideanSpace.single j (1 : ℝ) ∈
      (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :
    x ∈ (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))) := by
  have hback := mapsTo_modelDomain_tangential hd isHalf hj (-t) hx
  simpa [neg_smul, add_neg_cancel_right] using hback

/-- Preimage of `modelDomain d isHalf` under tangential translation equals itself. -/
theorem preimage_modelDomain_tangential (hd : 0 < d) (isHalf : Bool) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j) (t : ℝ) :
    (· + t • EuclideanSpace.single j (1 : ℝ)) ⁻¹'
      (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))) =
      (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))) :=
  Set.ext fun x ↦ ⟨mem_modelDomain_of_add_tangential hd isHalf hj t x,
    fun hx ↦ mapsTo_modelDomain_tangential hd isHalf hj t hx⟩

/-- Tangential translation is measure-preserving on `volume.restrict (modelDomain d isHalf)`. -/
theorem measurePreserving_add_tangential_modelDomain (hd : 0 < d) (isHalf : Bool) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j) (t : ℝ) :
    MeasurePreserving (· + t • EuclideanSpace.single j (1 : ℝ))
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hmp := (measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (t • EuclideanSpace.single j (1 : ℝ))).restrict_preimage
    (modelDomain d isHalf).isOpen.measurableSet
  rwa [preimage_modelDomain_tangential hd isHalf hj t] at hmp

private theorem halfSpaceSplit_preimage_local (hd : 0 < d) :
    (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).symm.toAffineIsometryEquiv ⁻¹'
        (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))) := by
  ext z
  simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    coe_euclideanUpperHalfSpaceOpens, mem_euclideanUpperHalfSpace, SetLike.mem_coe,
    mem_normalHalfSpace]
  have hv : verticalCoord ((euclideanSplitEquiv hd).symm z) = z.fst := by
    simpa using congrArg (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦ p.fst)
      ((euclideanSplitEquiv hd).apply_symm_apply z)
  rw [hv]

/-- **Tangential integration by parts on `modelDomain d isHalf` with zero boundary term**:
for any `u ∈ W^{1,2}(H)`, any compactly supported `C^∞` function `χ` on `ℝ^d` (with no
vanishing assumed on `∂H`), and any tangential coordinate `j`,
`∫_H (∂_j χ · u + χ · ∂_j u) = 0`. -/
theorem modelDomain_tangential_ibp (hd : 0 < d) (isHalf : Bool) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) (modelDomain d isHalf) 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      (fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x +
        χ x * w1pPartialDerivL j u x) = 0 := by
  cases isHalf with
  | false =>
    let φ : 𝓓(modelDomain d false, ℝ) :=
      TestFunction.mk χ hχ hχc (subset_univ _)
    have hwd := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (EuclideanSpace.single j (1 : ℝ))
    have hibp := hwd.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hmu : volume.restrict (modelDomain d false : Set (EuclideanSpace ℝ (Fin d))) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := Measure.restrict_univ
    change ∫ x in (univ : Set (EuclideanSpace ℝ (Fin d))),
      (fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x +
        χ x * w1pPartialDerivL j u x) = 0
    rw [setIntegral_univ]
    have h1 : ∀ x, fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ)) * W1p.value u x =
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) •
          W1p.value u x := fun x ↦ by
      change fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x =
        lineDeriv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x
      rw [(hχ.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have h2 : (fun x ↦ χ x * w1pPartialDerivL j u x) =ᵐ[volume]
        fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          innerSL ℝ (W1p.gradient u x) (EuclideanSpace.single j (1 : ℝ)) := by
      have hp_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          w1pPartialDerivL j u x = ⟪W1p.gradient u x, EuclideanSpace.single j 1⟫_ℝ := by
        simpa only [hmu] using w1pPartialDerivL_apply_ae j u
      filter_upwards [hp_ae] with x hx
      rw [hx, innerSL_apply_apply, smul_eq_mul]; rfl
    let dφ : 𝓓(modelDomain d false, ℝ) :=
      TestFunction.mk (fun x ↦ fderiv ℝ χ x (EuclideanSpace.single j 1))
        ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
        (hχc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)) (subset_univ _)
    have hint1 : Integrable (fun x ↦ fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ)) *
        W1p.value u x) volume := by
      have hcoe : (dφ : EuclideanSpace ℝ (Fin d) → ℝ) =
          fun x ↦ fderiv ℝ χ x (EuclideanSpace.single j 1) := TestFunction.coe_mk
      have hsmul := dφ.integrable_smul hwd.locallyIntegrableOn
      simpa only [hcoe, smul_eq_mul] using hsmul
    have hint2 : Integrable (fun x ↦ χ x * w1pPartialDerivL j u x) volume :=
      (φ.integrable_smul hwd.locallyIntegrableOn_deriv).congr h2.symm
    rw [integral_add hint1 hint2, integral_congr_ae (Eventually.of_forall h1),
      integral_congr_ae h2, hibp, neg_add_cancel]
  | true =>
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let e := euclideanSplitEquiv hd
    let H := euclideanUpperHalfSpaceOpens d
    let Hsplit := normalHalfSpace (E := E) 0
    let uSplit := W1p.compAffineIsometryEquivL (p := 2) e.symm.toAffineIsometryEquiv
      (halfSpaceSplit_preimage_local hd) u
    let χSplit : WithLp 2 (ℝ × E) → ℝ := fun z ↦ χ (e.symm z)
    let vSplit : WithLp 2 (ℝ × E) := e (EuclideanSpace.single j 1)
    have hχSplit : ContDiff ℝ 1 χSplit :=
      (hχ.of_le (by simp)).comp e.symm.toContinuousLinearEquiv.contDiff
    have hχSplit_c : HasCompactSupport χSplit :=
      hχc.comp_homeomorph e.symm.toHomeomorph
    have hgg := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
      (E := E) (p := 2) ENNReal.ofNat_ne_top 0 uSplit hχSplit hχSplit_c vSplit
    have hv_fst : vSplit.fst = 0 := by
      have hne : j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := (isTangentialDir_true hd j).mp hj
      rw [show vSplit = e (EuclideanSpace.single j 1) from rfl, fst_euclideanSplitEquiv,
        verticalCoord_apply_of_pos hd, PiLp.single_apply]
      simp [hne.symm]
    rw [hv_fst, zero_mul, neg_zero] at hgg
    have hpre_e : e.symm ⁻¹' (H : Set (EuclideanSpace ℝ (Fin d))) = (Hsplit : Set _) :=
      (halfSpaceSplit_preimage_local hd).symm
    have hmp : MeasurePreserving e.symm
        (volume.restrict (Hsplit : Set _)) (volume.restrict (H : Set _)) := by
      have h1 := e.symm.measurePreserving.restrict_preimage H.isOpen.measurableSet
      rwa [hpre_e] at h1
    change ∫ x in (H : Set _),
      (fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x +
        χ x * w1pPartialDerivL j u x) = 0
    have hpull := e.symm.measurePreserving.setIntegral_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ fderiv ℝ χ x (EuclideanSpace.single j 1) * W1p.value u x +
        χ x * w1pPartialDerivL j u x) (H : Set _)
    rw [hpre_e] at hpull
    rw [← hpull, ← hgg]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv
        (halfSpaceSplit_preimage_local hd) u,
      W1p.gradient_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv
        (halfSpaceSplit_preimage_local hd) u,
      hmp.quasiMeasurePreserving.ae (w1pPartialDerivL_apply_ae j u)] with z hv hg hp
    rw [hv, hp]
    have hfd : fderiv ℝ χSplit z vSplit =
        fderiv ℝ χ (e.symm z) (EuclideanSpace.single j 1) := by
      have hcomp := (hχ.differentiable (by simp) (e.symm z)).hasFDerivAt.comp z
        e.symm.toContinuousLinearEquiv.hasFDerivAt
      change fderiv ℝ (χ ∘ e.symm) z vSplit = _
      rw [hcomp.fderiv]
      simp [vSplit, e.symm_apply_apply]
    have hinn : ⟪vSplit, W1p.gradient uSplit z⟫_ℝ =
        ⟪W1p.gradient u (e.symm z), EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [hg, real_inner_comm]
      change ⟪e (W1p.gradient u (e.symm z)), e (EuclideanSpace.single j 1)⟫_ℝ = _
      exact e.inner_map_map _ _
    rw [hfd, hinn]
    rfl

private theorem halfSpaceTrace_eq_zero_of_cross_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (uSplit dwSplit dnSplit : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2)
    (v_n v_t : WithLp 2 (ℝ × E)) (hvn : v_n.fst = 1) (hvt : v_t.fst = 0)
    (htr_u : W1p.halfSpaceTrace (E := E) ENNReal.ofNat_ne_top 0 uSplit = 0)
    (hdwSplit_eq : ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0 : Set _),
      W1p.value dwSplit z = ⟪v_t, W1p.gradient uSplit z⟫_ℝ)
    (hdnSplit_eq : ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0 : Set _),
      W1p.value dnSplit z = ⟪v_n, W1p.gradient uSplit z⟫_ℝ)
    (hcomm_S : ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0 : Set _),
      ⟪v_n, W1p.gradient dwSplit z⟫_ℝ = ⟪v_t, W1p.gradient dnSplit z⟫_ℝ) :
    W1p.halfSpaceTrace (E := E) ENNReal.ofNat_ne_top 0 dwSplit = 0 := by
  let Hsplit := normalHalfSpace (E := E) 0
  refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (volume : Measure E)).symm)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp (W1p.halfSpaceTrace (E := E) ENNReal.ofNat_ne_top 0 dwSplit)).locallyIntegrable
      (by norm_num))
    fun ψ hψ hψc ↦ ?_
  let η : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hη0 : η 0 = 1 := η.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  let χ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ η z.fst * ψ z.snd
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  have hfst : ContDiff ℝ ∞ (fun z : WithLp 2 (ℝ × E) ↦ z.fst) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.comp P.contDiff
  have hsnd : ContDiff ℝ ∞ (fun z : WithLp 2 (ℝ × E) ↦ z.snd) :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.comp P.contDiff
  have hχ_smooth : ContDiff ℝ ∞ χ := (η.contDiff.comp hfst).mul (hψ.comp hsnd)
  have hχ_cpt : HasCompactSupport χ := by
    have hprod : HasCompactSupport (fun p : ℝ × E ↦ η p.1 * ψ p.2) :=
      HasCompactSupport.of_support_subset_isCompact
        (η.hasCompactSupport.isCompact.prod hψc.isCompact)
        fun p hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
          subset_tsupport _ (right_ne_zero_of_mul hp)⟩
    exact hprod.comp_homeomorph P.toHomeomorph
  let χ_n : WithLp 2 (ℝ × E) → ℝ := fun z ↦ fderiv ℝ χ z v_n
  let χ_t : WithLp 2 (ℝ × E) → ℝ := fun z ↦ fderiv ℝ χ z v_t
  have hχ_fd : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ χ) :=
    hχ_smooth.fderiv_right (by simp)
  have hχn_sm : ContDiff ℝ 1 χ_n := hχ_fd.clm_apply contDiff_const
  have hχt_sm : ContDiff ℝ 1 χ_t := hχ_fd.clm_apply contDiff_const
  have hχn_cpt : HasCompactSupport χ_n := hχ_cpt.fderiv_apply (𝕜 := ℝ) v_n
  have hχt_cpt : HasCompactSupport χ_t := hχ_cpt.fderiv_apply (𝕜 := ℝ) v_t
  have hsymm_χ : ∀ z, fderiv ℝ χ_n z v_t = fderiv ℝ χ_t z v_n := fun z ↦ by
    have h2 := (hχ_smooth.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
    have hn : fderiv ℝ χ_n z v_t = fderiv ℝ (fderiv ℝ χ) z v_t v_n := by
      have hd1 := (hχ_fd.differentiable one_ne_zero z).hasFDerivAt
      have hd2 := hd1.clm_apply (hasFDerivAt_const v_n z)
      simpa [χ_n] using congrArg (fun L : WithLp 2 (ℝ × E) →L[ℝ] ℝ ↦ L v_t) hd2.fderiv
    have ht : fderiv ℝ χ_t z v_n = fderiv ℝ (fderiv ℝ χ) z v_n v_t := by
      have hd1 := (hχ_fd.differentiable one_ne_zero z).hasFDerivAt
      have hd2 := hd1.clm_apply (hasFDerivAt_const v_t z)
      simpa [χ_t] using congrArg (fun L : WithLp 2 (ℝ × E) →L[ℝ] ℝ ↦ L v_n) hd2.fderiv
    rw [hn, ht]
    exact h2.eq v_t v_n
  have hG1 := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (E := E) (p := 2) ENNReal.ofNat_ne_top 0 dwSplit (hχ_smooth.of_le (by simp)) hχ_cpt v_n
  have hG2 := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (E := E) (p := 2) ENNReal.ofNat_ne_top 0 uSplit hχn_sm hχn_cpt v_t
  have hG3 := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (E := E) (p := 2) ENNReal.ofNat_ne_top 0 dnSplit (hχ_smooth.of_le (by simp)) hχ_cpt v_t
  have hG4 := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (E := E) (p := 2) ENNReal.ofNat_ne_top 0 uSplit hχt_sm hχt_cpt v_n
  have hneg_mul0 : ∀ {a b c : ℝ}, a = -(b * c) → b = 0 → a = 0 := fun h hb ↦ by
    rw [h, hb, zero_mul, neg_zero]
  have hG2_zero := hneg_mul0 hG2 hvt
  have hG3_zero := hneg_mul0 hG3 hvt
  have hG4_zero : ∫ z in Hsplit,
      (fderiv ℝ χ_t z v_n * W1p.value uSplit z +
        χ_t z * ⟪v_n, W1p.gradient uSplit z⟫_ℝ) = 0 := by
    refine hG4.trans ?_
    rw [htr_u]
    have h0 : (fun y : E ↦ (0 : Lp ℝ 2 volume) y * χ_t (WithLp.toLp 2 (0, y))) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae h0, integral_zero, mul_zero, neg_zero]
  have hbulk_zero : ∫ z in Hsplit,
      (fderiv ℝ χ z v_n * W1p.value dwSplit z +
        χ z * ⟪v_n, W1p.gradient dwSplit z⟫_ℝ) = 0 := by
    have hint_pair : ∀ (u' : W1p volume Hsplit 2) (φ' : WithLp 2 (ℝ × E) → ℝ)
        (hφ' : ContDiff ℝ 1 φ') (hφ'c : HasCompactSupport φ') (v' : WithLp 2 (ℝ × E)),
        Integrable (fun z ↦ fderiv ℝ φ' z v' * W1p.value u' z +
          φ' z * ⟪v', W1p.gradient u' z⟫_ℝ) (volume.restrict (Hsplit : Set _)) := by
      intro u' φ' hφ' hφ'c v'
      have h1 : MemLp (fun z ↦ fderiv ℝ φ' z v') 2 (volume.restrict (Hsplit : Set _)) :=
        (((hφ'.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).memLp_of_hasCompactSupport
          (hφ'c.fderiv_apply (𝕜 := ℝ) v')).restrict _
      have h2 : MemLp φ' 2 (volume.restrict (Hsplit : Set _)) :=
        (hφ'.continuous.memLp_of_hasCompactSupport hφ'c).restrict _
      have h3 : MemLp (fun z ↦ ⟪v', W1p.gradient u' z⟫_ℝ) 2
          (volume.restrict (Hsplit : Set _)) :=
        (Lp.memLp (W1p.gradient u')).const_inner v'
      exact (h1.integrable_mul (Lp.memLp (W1p.value u'))).add (h2.integrable_mul h3)
    let f1 : WithLp 2 (ℝ × E) → ℝ := fun z ↦
      fderiv ℝ χ z v_n * W1p.value dwSplit z + χ z * ⟪v_n, W1p.gradient dwSplit z⟫_ℝ
    let f2 : WithLp 2 (ℝ × E) → ℝ := fun z ↦
      fderiv ℝ χ_n z v_t * W1p.value uSplit z + χ_n z * ⟪v_t, W1p.gradient uSplit z⟫_ℝ
    let f3 : WithLp 2 (ℝ × E) → ℝ := fun z ↦
      fderiv ℝ χ z v_t * W1p.value dnSplit z + χ z * ⟪v_t, W1p.gradient dnSplit z⟫_ℝ
    let f4 : WithLp 2 (ℝ × E) → ℝ := fun z ↦
      fderiv ℝ χ_t z v_n * W1p.value uSplit z + χ_t z * ⟪v_n, W1p.gradient uSplit z⟫_ℝ
    have hI2 : Integrable f2 (volume.restrict (Hsplit : Set _)) :=
      hint_pair uSplit χ_n hχn_sm hχn_cpt v_t
    have hI3 : Integrable f3 (volume.restrict (Hsplit : Set _)) :=
      hint_pair dnSplit χ (hχ_smooth.of_le (by simp)) hχ_cpt v_t
    have hI4 : Integrable f4 (volume.restrict (Hsplit : Set _)) :=
      hint_pair uSplit χ_t hχt_sm hχt_cpt v_n
    have hpw : f1 =ᵐ[volume.restrict (Hsplit : Set _)] fun z ↦ (f2 z + f3 z) - f4 z := by
      filter_upwards [hdwSplit_eq, hdnSplit_eq, hcomm_S] with z h1 h2 h3
      dsimp only [f1, f2, f3, f4]
      rw [h1, h2, h3, hsymm_χ z]
      dsimp only [χ_n, χ_t]
      ring
    have hcomb : ∫ z in Hsplit, f1 z =
        (∫ z in Hsplit, f2 z) + (∫ z in Hsplit, f3 z) - ∫ z in Hsplit, f4 z := by
      calc ∫ z in Hsplit, f1 z
          = ∫ z in Hsplit, ((f2 z + f3 z) - f4 z) := integral_congr_ae hpw
        _ = (∫ z in Hsplit, (f2 z + f3 z)) - ∫ z in Hsplit, f4 z :=
            integral_sub (hI2.add hI3) hI4
        _ = (∫ z in Hsplit, f2 z) + (∫ z in Hsplit, f3 z) - ∫ z in Hsplit, f4 z := by
            rw [integral_add hI2 hI3]
    calc ∫ z in Hsplit, f1 z
        = (∫ z in Hsplit, f2 z) + (∫ z in Hsplit, f3 z) - ∫ z in Hsplit, f4 z := hcomb
      _ = 0 := by linear_combination hG2_zero + hG3_zero - hG4_zero
  have htr_int : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 dwSplit y *
      χ (WithLp.toLp 2 (0, y)) = 0 := by
    have hneg_one : ∀ {b c : ℝ}, (0 : ℝ) = -(b * c) → b = 1 → c = 0 := fun h hb ↦ by
      rw [hb, one_mul] at h; linarith
    exact hneg_one (hbulk_zero.symm.trans hG1) hvn
  refine Eq.trans ?_ htr_int
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hχy : χ (WithLp.toLp 2 (0, y)) = ψ y := by
    change η 0 * ψ y = ψ y
    rw [hη0, one_mul]
  dsimp only
  rw [hχy, smul_eq_mul, mul_comm]

/-- **Zero-trace preservation under tangential differentiation**: if `w ∈ W^{2,2}(H)` has
first-order part in `W^{1,2}_0(H)` (`H = modelDomain d isHalf`), and `dw ∈ W^{1,2}(H)` is its
weak derivative in a tangential direction `e_j`, then `dw ∈ W^{1,2}_0(H)`. -/
theorem w1p_tangential_deriv_mem_w1p0 (hd : 0 < d) (isHalf : Bool) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) (modelDomain d isHalf) 2 2)
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume (modelDomain d isHalf) 2)
    (dw : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) (modelDomain d isHalf) 2)
    (hdw : HasWeakLineDerivOn volume (modelDomain d isHalf) (Wkp.value 2 w) (W1p.value dw)
      (EuclideanSpace.single j 1)) :
    dw ∈ w1p0Submodule volume (modelDomain d isHalf) 2 := by
  cases isHalf with
  | false => exact W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top dw
  | true =>
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let e := euclideanSplitEquiv hd
    let H := euclideanUpperHalfSpaceOpens d
    let Hsplit := normalHalfSpace (E := E) 0
    let eA := e.symm.toAffineIsometryEquiv
    have hpre := halfSpaceSplit_preimage_local hd
    let wH : Wkp volume H 2 2 := w
    let u₁ : W1p volume H 2 := Wkp.firstOrder 1 wH
    let dwH : W1p volume H 2 := dw
    let uSplit : W1p volume Hsplit 2 := W1p.compAffineIsometryEquivL (p := 2) eA hpre u₁
    let dwSplit : W1p volume Hsplit 2 := W1p.compAffineIsometryEquivL (p := 2) eA hpre dwH
    have huSplit0 : uSplit ∈ w1p0Submodule volume Hsplit 2 :=
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule eA hpre hw0
    have htr_u : W1p.halfSpaceTrace (E := E) ENNReal.ofNat_ne_top 0 uSplit = 0 :=
      (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero ENNReal.ofNat_ne_top 0 uSplit).1 huSplit0
    change dwH ∈ w1p0Submodule volume H 2
    refine (W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff (V := H) eA hpre).1 ?_
    change dwSplit ∈ w1p0Submodule volume Hsplit 2
    rw [W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero ENNReal.ofNat_ne_top 0 dwSplit]
    let en : EuclideanSpace ℝ (Fin d) :=
      EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ 1
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    obtain ⟨dn, hdn⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 wH en
    let dnH : W1p volume H 2 := dn
    let dnSplit : W1p volume Hsplit 2 := W1p.compAffineIsometryEquivL (p := 2) eA hpre dnH
    let v_n : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
    let v_t : WithLp 2 (ℝ × E) := e ej
    have he_en : e en = v_n := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change (euclideanSplitEquiv hd en).fst = 1
        rw [fst_euclideanSplitEquiv, verticalCoord_apply_of_pos hd]; simp [en]
      · ext i
        change (euclideanSplitEquiv hd en).snd i = 0
        rw [snd_euclideanSplitEquiv, tangentialCoord_apply, PiLp.single_apply]
        have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩ : Fin d) ≠
            ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
    have hvt_fst : v_t.fst = 0 := by
      have hne : j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := (isTangentialDir_true hd j).mp hj
      change (euclideanSplitEquiv hd ej).fst = 0
      rw [fst_euclideanSplitEquiv, verticalCoord_apply_of_pos hd, PiLp.single_apply]
      simp [hne.symm]
    have hpre_e : e.symm ⁻¹' (H : Set (EuclideanSpace ℝ (Fin d))) = (Hsplit : Set _) :=
      hpre.symm
    have hmp_inv : MeasurePreserving e.symm (volume.restrict (Hsplit : Set _))
        (volume.restrict (H : Set _)) := by
      have h1 := e.symm.measurePreserving.restrict_preimage H.isOpen.measurableSet
      rwa [hpre_e] at h1
    have hdw_eq : ∀ᵐ x ∂volume.restrict (H : Set _),
        W1p.value dwH x = ⟪W1p.gradient u₁ x, ej⟫_ℝ := by
      have h1 := (W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn ej
      dsimp only [u₁] at h1
      rw [Wkp.value_firstOrder] at h1
      have hdwH : HasWeakLineDerivOn volume H (Wkp.value 2 wH) (W1p.value dwH) ej := hdw
      have h2 := hdwH.ae_eq h1
      filter_upwards [h2] with x hx
      simpa only [innerSL_apply_apply] using hx
    have hdn_eq : ∀ᵐ x ∂volume.restrict (H : Set _),
        W1p.value dnH x = ⟪W1p.gradient u₁ x, en⟫_ℝ := by
      have h1 := (W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn en
      dsimp only [u₁] at h1
      rw [Wkp.value_firstOrder] at h1
      rw [Wkp.value_one] at hdn
      have h2 := hdn.ae_eq h1
      filter_upwards [h2] with x hx
      simpa only [innerSL_apply_apply] using hx
    have hcomm_H : ∀ᵐ x ∂volume.restrict (H : Set _),
        ⟪W1p.gradient dwH x, en⟫_ℝ = ⟪W1p.gradient dnH x, ej⟫_ℝ := by
      have h1 : HasWeakLineDerivOn volume H (fun x ↦ ⟪W1p.gradient u₁ x, ej⟫_ℝ)
          (fun x ↦ ⟪W1p.gradient dwH x, en⟫_ℝ) en := by
        have := ((W1p.hasWeakFDerivOn dwH).hasWeakLineDerivOn en).congr_ae hdw_eq
        simpa only [innerSL_apply_apply] using this
      have h2 : HasWeakLineDerivOn volume H (fun x ↦ ⟪W1p.gradient u₁ x, en⟫_ℝ)
          (fun x ↦ ⟪W1p.gradient dnH x, ej⟫_ℝ) ej := by
        have := ((W1p.hasWeakFDerivOn dnH).hasWeakLineDerivOn ej).congr_ae hdn_eq
        simpa only [innerSL_apply_apply] using this
      exact (W1p.hasWeakLineDerivOn_inner_gradient_comm h1).ae_eq h2
    have hl : ∀ u : EuclideanSpace ℝ (Fin d), eA.linearIsometryEquiv.symm u = e u :=
      fun _ ↦ rfl
    have heA : ∀ z, eA z = e.symm z := fun _ ↦ rfl
    have hdwSplit_eq : ∀ᵐ z ∂volume.restrict (Hsplit : Set _),
        W1p.value dwSplit z = ⟪v_t, W1p.gradient uSplit z⟫_ℝ := by
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae eA hpre dwH,
        W1p.gradient_compAffineIsometryEquivL_ae eA hpre u₁,
        hmp_inv.quasiMeasurePreserving.ae hdw_eq] with z h1 h2 h3
      rw [h1, heA, h3, h2, heA, hl, real_inner_comm _ v_t, show v_t = e ej from rfl,
        e.inner_map_map]
    have hdnSplit_eq : ∀ᵐ z ∂volume.restrict (Hsplit : Set _),
        W1p.value dnSplit z = ⟪v_n, W1p.gradient uSplit z⟫_ℝ := by
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae eA hpre dnH,
        W1p.gradient_compAffineIsometryEquivL_ae eA hpre u₁,
        hmp_inv.quasiMeasurePreserving.ae hdn_eq] with z h1 h2 h3
      rw [h1, heA, h3, h2, heA, hl, real_inner_comm _ v_n, ← he_en, e.inner_map_map]
    have hcomm_S : ∀ᵐ z ∂volume.restrict (Hsplit : Set _),
        ⟪v_n, W1p.gradient dwSplit z⟫_ℝ = ⟪v_t, W1p.gradient dnSplit z⟫_ℝ := by
      filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae eA hpre dwH,
        W1p.gradient_compAffineIsometryEquivL_ae eA hpre dnH,
        hmp_inv.quasiMeasurePreserving.ae hcomm_H] with z h1 h2 h3
      rw [h1, h2, heA, hl, hl, ← he_en, show v_t = e ej from rfl, e.inner_map_map,
        e.inner_map_map, real_inner_comm _ en, real_inner_comm _ ej]
      exact h3
    exact halfSpaceTrace_eq_zero_of_cross_deriv uSplit dwSplit dnSplit v_n v_t rfl hvt_fst
      htr_u hdwSplit_eq hdnSplit_eq hcomm_S

end ModelDomain

/-! ### Section 3: Tangential Difference Quotients on `modelDomain d isHalf` -/

section TangentialDifferenceQuotient

variable {d : ℕ}

/-- **Uniform `L²` bound on tangential difference quotients for ANY `u ∈ W^{1,2}(H)`** (with NO
zero-trace assumption, covering both Dirichlet and Neumann boundary conditions on `ℝ^d_+` as well
as `ℝ^d`). -/
theorem norm_value_differenceQuotient_model_le (hd : 0 < d) (isHalf : Bool) {j : Fin d}
    (hj : IsTangentialDir hd isHalf j) (t : ℝ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) (modelDomain d isHalf) 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl (EuclideanSpace.single j (1 : ℝ)) t
      (mapsTo_modelDomain_tangential hd isHalf hj t) u)‖ ≤ ‖W1p.gradient u‖ := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hej : ‖ej‖ = 1 := by simp [ej]
  cases isHalf with
  | false =>
    have h := W1p.norm_value_differenceQuotient_le (mu := volume) (p := 2) ENNReal.ofNat_ne_top
      ej t u
    rw [hej, one_mul] at h
    exact h
  | true =>
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let e := euclideanSplitEquiv hd
    let H := euclideanUpperHalfSpaceOpens d
    have hpre := halfSpaceSplit_preimage_local hd
    have htop_pre :
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
        e.toAffineIsometryEquiv ⁻¹'
          ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
    -- Extend `u` to `w ∈ W^{1,2}(ℝ^d)` via half-space reflection.
    let uSplit := W1p.compAffineIsometryEquivL (p := 2) e.symm.toAffineIsometryEquiv hpre u
    let w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 :=
      W1p.compAffineIsometryEquivL (p := 2) e.toAffineIsometryEquiv htop_pre
        (W1p.extendByReflectionL 0 uSplit)
    have hw_res : W1p.restrictL (le_top : H ≤ ⊤) w = u := by
      refine W1p.ext_value (Lp.ext ?_)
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
        filter_upwards [W1p.value_restrictL_ae le_top (W1p.extendByReflectionL 0 uSplit)] with z hz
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
          (W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hpre u)]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      simp [e.symm_apply_apply]
    have hw_val : W1p.value w =ᵐ[volume.restrict (H : Set _)] W1p.value u := by
      filter_upwards [W1p.value_restrictL_ae (le_top : H ≤ ⊤) w] with x hx
      rw [← hx, hw_res]; rfl
    have hw_grad : W1p.gradient w =ᵐ[volume.restrict (H : Set _)] W1p.gradient u := by
      filter_upwards [W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) w] with x hx
      rw [← hx, hw_res]; rfl
    -- Apply whole-space local translation estimate with `K = H` and `T = H`.
    set q := W1p.differenceQuotient le_rfl ej t
      (mapsTo_modelDomain_tangential hd true hj t) u
    have hquot : eLpNorm (W1p.value q : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (H : Set _)) ≤
        eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (H : Set _)) := by
      have hq_ae :
          (W1p.value q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (H : Set _)]
          fun x ↦ t⁻¹ * (W1p.value u (x + t • ej) - W1p.value u x) :=
        W1p.value_differenceQuotient_ae le_rfl ej t _ u
      rw [eLpNorm_congr_ae hq_ae]
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      have hseg : ∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin d))), ∀ s ∈ Icc (0 : ℝ) 1,
          x + s • (t • ej) ∈ (H : Set (EuclideanSpace ℝ (Fin d))) := fun x hx s _ ↦ by
        rw [smul_smul]
        exact mapsTo_modelDomain_tangential hd true hj (s * t) hx
      have hbase := W1p.eLpNorm_value_comp_add_sub_le_of_top (mu := volume) (p := 2)
        ENNReal.ofNat_ne_top w (t • ej) H.isOpen.measurableSet hseg
      have hqmp :=
        (measurePreserving_add_tangential_modelDomain hd true hj t).quasiMeasurePreserving
      have hL_ae : (fun x ↦ t⁻¹ * (W1p.value u (x + t • ej) - W1p.value u x)) =ᵐ[
          volume.restrict (H : Set _)]
          t⁻¹ • fun x ↦ W1p.value w (x + t • ej) - W1p.value w x := by
        filter_upwards [hw_val, hqmp.ae hw_val] with x h1 h2
        have h2' : W1p.value w (x + t • ej) = W1p.value u (x + t • ej) := h2
        simp only [Pi.smul_apply, smul_eq_mul, h1, h2']
      have hR_ae :
          (fun x ↦ ⟪t • ej, W1p.gradient w x⟫_ℝ) =ᵐ[volume.restrict (H : Set _)]
          t • fun x ↦ ⟪ej, W1p.gradient u x⟫_ℝ := by
        filter_upwards [hw_grad] with x hx
        simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, hx]
      rw [eLpNorm_congr_ae hR_ae, eLpNorm_const_smul] at hbase
      rw [eLpNorm_congr_ae hL_ae, eLpNorm_const_smul]
      have hinner :
          eLpNorm (fun x ↦ ⟪ej, W1p.gradient u x⟫_ℝ) 2 (volume.restrict (H : Set _)) ≤
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (H : Set _)) := by
        refine eLpNorm_mono_ae (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable _))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm ej _).trans_eq (by rw [hej, one_mul])
      calc ‖t⁻¹‖ₑ * eLpNorm (fun x ↦ W1p.value w (x + t • ej) - W1p.value w x) 2
            (volume.restrict (H : Set _))
          ≤ ‖t⁻¹‖ₑ * (‖t‖ₑ * eLpNorm (fun x ↦ ⟪ej, W1p.gradient u x⟫_ℝ) 2
              (volume.restrict (H : Set _))) := by gcongr
        _ = eLpNorm (fun x ↦ ⟪ej, W1p.gradient u x⟫_ℝ) 2 (volume.restrict (H : Set _)) := by
            rw [← mul_assoc, ← eNorm_mul, inv_mul_cancel₀ ht, eNorm_one, one_mul]
        _ ≤ _ := hinner
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hquot

/-- Discrete tangential integration by parts on `modelDomain d isHalf`:
`∫_H f(x) * (t⁻¹ * (g(x - t e_p) - g(x))) = ∫_H (t⁻¹ * (f(x + t e_p) - f(x))) * g(x)`. -/
theorem setIntegral_mul_negDiffQuot_eq (hd : 0 < d) (isHalf : Bool) {p : Fin d}
    (hp : IsTangentialDir hd isHalf p) (t : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        f x * (t⁻¹ * (g (x + (-t) • EuclideanSpace.single p 1) - g x)) =
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        (t⁻¹ * (f (x + t • EuclideanSpace.single p 1) - f x)) * g x := by
  let H : Set (EuclideanSpace ℝ (Fin d)) := modelDomain d isHalf
  let ep : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single p 1
  have hmp_p := measurePreserving_add_tangential_modelDomain hd isHalf hp t
  have hmp_m := measurePreserving_add_tangential_modelDomain hd isHalf hp (-t)
  have hf_shift : MemLp (fun x ↦ f (x + t • ep)) 2 (volume.restrict H) :=
    hf.comp_measurePreserving hmp_p
  have hg_shift : MemLp (fun x ↦ g (x + (-t) • ep)) 2 (volume.restrict H) :=
    hg.comp_measurePreserving hmp_m
  have h1 : ∫ x in H, f x * g (x + (-t) • ep) = ∫ x in H, f (x + t • ep) * g x := by
    have h := hmp_p.integral_comp (Homeomorph.addRight (t • ep)).measurableEmbedding
      (fun y ↦ f y * g (y + (-t) • ep))
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [ep, neg_smul, add_neg_cancel_right]
  have hL : (fun x ↦ f x * (t⁻¹ * (g (x + (-t) • ep) - g x))) =
      fun x ↦ t⁻¹ * (f x * g (x + (-t) • ep) - f x * g x) := funext fun x ↦ by ring
  have hR : (fun x ↦ (t⁻¹ * (f (x + t • ep) - f x)) * g x) =
      fun x ↦ t⁻¹ * (f (x + t • ep) * g x - f x * g x) := funext fun x ↦ by ring
  have hint1 : Integrable (fun x ↦ f x * g (x + (-t) • ep)) (volume.restrict H) :=
    hf.integrable_mul hg_shift
  have hint2 : Integrable (fun x ↦ f x * g x) (volume.restrict H) :=
    hf.integrable_mul hg
  have hint3 : Integrable (fun x ↦ f (x + t • ep) * g x) (volume.restrict H) :=
    hf_shift.integrable_mul hg
  rw [hL, hR, integral_const_mul, integral_const_mul,
    integral_sub hint1 hint2, integral_sub hint3 hint2, h1]

/-- Vector tangential difference quotient on `H = modelDomain d isHalf`. -/
@[expose] def vecDiffQuot (hd : 0 < d) (isHalf : Bool) {p : Fin d}
    (hp : IsTangentialDir hd isHalf p) (t : ℝ)
    (w : SobolevH1Vec (modelDomain d isHalf)) : SobolevH1Vec (modelDomain d isHalf) :=
  WithLp.toLp 2 fun a : Fin d ↦
    W1p.differenceQuotient le_rfl (EuclideanSpace.single p 1) t
      (mapsTo_modelDomain_tangential hd isHalf hp t) (w a)

@[simp] theorem vecDiffQuot_apply (hd : 0 < d) (isHalf : Bool) {p : Fin d}
    (hp : IsTangentialDir hd isHalf p) (t : ℝ)
    (w : SobolevH1Vec (modelDomain d isHalf)) (a : Fin d) :
    vecDiffQuot hd isHalf hp t w a =
      W1p.differenceQuotient le_rfl (EuclideanSpace.single p 1) t
        (mapsTo_modelDomain_tangential hd isHalf hp t) (w a) := rfl

private theorem vecDiffQuot_zero (hd : 0 < d) (isHalf : Bool) {p : Fin d}
    (hp : IsTangentialDir hd isHalf p)
    (w : SobolevH1Vec (modelDomain d isHalf)) :
    vecDiffQuot hd isHalf hp 0 w = 0 := by
  refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_differenceQuotient_ae le_rfl (EuclideanSpace.single p 1) 0
      (mapsTo_modelDomain_tangential hd isHalf hp 0) (w a),
    Lp.coeFn_zero ℝ 2 (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))))]
    with x h1 h2
  rw [vecDiffQuot_apply, h1, inv_zero, zero_mul]
  have hval0 : W1p.value (0 : W1p volume (modelDomain d isHalf) 2) = 0 :=
    map_zero _
  change 0 = (W1p.value (0 : W1p volume (modelDomain d isHalf) 2) :
    EuclideanSpace ℝ (Fin d) → ℝ) x
  rw [hval0, h2]
  rfl

private theorem partialDeriv_vecDiffQuot_ae (hd : 0 < d) (isHalf : Bool) {p : Fin d}
    (hp : IsTangentialDir hd isHalf p) (t : ℝ)
    (w : SobolevH1Vec (modelDomain d isHalf)) (a α : Fin d) :
    ∀ᵐ x ∂volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL α (vecDiffQuot hd isHalf hp t w a) x =
        t⁻¹ * (w1pPartialDerivL α (w a) (x + t • EuclideanSpace.single p 1) -
          w1pPartialDerivL α (w a) x) := by
  have hqmp := (measurePreserving_add_tangential_modelDomain hd isHalf hp t).quasiMeasurePreserving
  filter_upwards [w1pPartialDerivL_apply_ae α (vecDiffQuot hd isHalf hp t w a),
    W1p.gradient_differenceQuotient_ae le_rfl (EuclideanSpace.single p 1) t
      (mapsTo_modelDomain_tangential hd isHalf hp t) (w a),
    w1pPartialDerivL_apply_ae α (w a),
    hqmp.ae (w1pPartialDerivL_apply_ae α (w a))] with x h1 h2 h3 h4
  rw [h1, vecDiffQuot_apply, h2, inner_smul_left, inner_sub_left, conj_trivial, h3, h4]

private theorem shifted_coercivity_model (hd : 0 < d) (isHalf : Bool) {p : Fin d}
    (hp : IsTangentialDir hd isHalf p) (t c₁ : ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB_coerc : ∀ v : SobolevH1Vec (modelDomain d isHalf),
      c₁ * ‖sobolevGradL v‖ ^ 2 ≤
        ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
          ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            B x a α b β * w1pPartialDerivL α (v a) x * w1pPartialDerivL β (v b) x)
    (g : SobolevH1Vec (modelDomain d isHalf)) :
    c₁ * ‖sobolevGradL g‖ ^ 2 ≤
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          B (x + t • EuclideanSpace.single p 1) a α b β *
            w1pPartialDerivL α (g a) x * w1pPartialDerivL β (g b) x := by
  let H := modelDomain d isHalf
  let ep : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single p 1
  let v : SobolevH1Vec H := WithLp.toLp 2 fun a ↦
    W1p.translate (mapsTo_modelDomain_tangential hd isHalf hp (-t)) (g a)
  have hmp_p := measurePreserving_add_tangential_modelDomain hd isHalf hp t
  have hmp_m := measurePreserving_add_tangential_modelDomain hd isHalf hp (-t)
  have hderiv_v : ∀ a α, ∀ᵐ y ∂volume.restrict (H : Set _),
      w1pPartialDerivL α (v a) y = w1pPartialDerivL α (g a) (y + (-t) • ep) := fun a α ↦ by
    filter_upwards [w1pPartialDerivL_apply_ae α (v a),
      W1p.gradient_translate_ae (mapsTo_modelDomain_tangential hd isHalf hp (-t)) (g a),
      hmp_m.quasiMeasurePreserving.ae (w1pPartialDerivL_apply_ae α (g a))] with y h1 h2 h3
    rw [h1, h2, h3]
  have hnorm : ‖sobolevGradL v‖ ^ 2 = ‖sobolevGradL g‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    rw [sobolevGradL_apply, sobolevGradL_apply, Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (hderiv_v a α)]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp_m
  have hint : ∫ y in (H : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          B y a α b β * w1pPartialDerivL α (v a) y * w1pPartialDerivL β (v b) y =
      ∫ x in (H : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          B (x + t • ep) a α b β * w1pPartialDerivL α (g a) x *
            w1pPartialDerivL β (g b) x := by
    have hshift := hmp_p.integral_comp (Homeomorph.addRight (t • ep)).measurableEmbedding
      (fun y ↦ ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        B y a α b β * w1pPartialDerivL α (v a) y * w1pPartialDerivL β (v b) y)
    rw [← hshift]
    refine integral_congr_ae ?_
    have hall : ∀ᵐ x ∂volume.restrict (H : Set _), ∀ a α,
        w1pPartialDerivL α (v a) (x + t • ep) = w1pPartialDerivL α (g a) x := by
      refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun α ↦ ?_
      filter_upwards [hmp_p.quasiMeasurePreserving.ae (hderiv_v a α)] with x hx
      simpa [ep, neg_smul, add_neg_cancel_right] using hx
    filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hx a α, hx b β]
  rw [← hnorm, ← hint]
  exact hB_coerc v

private theorem cauchy_schwarz_lp_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def] at h
  have heq :
      ∫ x, ⟪hf.toLp f x, hg.toLp g x⟫_ℝ ∂μ = ∫ x, f x * g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq, Lp.norm_toLp, Lp.norm_toLp] at h
  exact h

private theorem norm_w1pPartialDerivL_le_grad {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : SobolevH1Vec Ω) (a α : Fin d) :
    ‖w1pPartialDerivL α (w a)‖ ≤ ‖sobolevGradL w‖ := by
  have h1 : ‖w1pPartialDerivL α (w a)‖ ≤ ‖sobolevGradL w a‖ := by
    rw [← sobolevGradL_apply]
    exact PiLp.norm_apply_le (sobolevGradL w a) α
  exact h1.trans (PiLp.norm_apply_le (sobolevGradL w) a)

private theorem norm_gradient_le_sobolevGradL {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : SobolevH1Vec Ω) (a : Fin d) :
    ‖W1p.gradient (w a)‖ ≤ ‖sobolevGradL w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sobolevGradL_sq_eq]
  exact Finset.single_le_sum (f := fun b : Fin d ↦ ‖W1p.gradient (w b)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)

private theorem w1pPartialDerivL_neg_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α : Fin d) (u : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL α (-u) x = -w1pPartialDerivL α u x := by
  rw [map_neg]
  exact Lp.coeFn_neg (w1pPartialDerivL α u)

private theorem integral_sum4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Fin d → Fin d → Fin d → Fin d → α → ℝ)
    (hf : ∀ a α' b β, Integrable (f a α' b β) μ) :
    ∫ x, ∑ a : Fin d, ∑ α' : Fin d, ∑ b : Fin d, ∑ β : Fin d, f a α' b β x ∂μ =
      ∑ a : Fin d, ∑ α' : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        ∫ x, f a α' b β x ∂μ := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun α' _ ↦
    integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun β _ ↦ hf a α' b β]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun α' _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun β _ ↦ hf a α' b β]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun β _ ↦ hf a α' b β]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact integral_finsetSum _ fun β _ ↦ hf a α' b β

private theorem abs_sum4_le {C : ℝ} (f : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hf : ∀ a α' b β, |f a α' b β| ≤ C) :
    |∑ a : Fin d, ∑ α' : Fin d, ∑ b : Fin d, ∑ β : Fin d, f a α' b β| ≤
      (d : ℝ) ^ 4 * C := by
  calc |∑ a : Fin d, ∑ α' : Fin d, ∑ b : Fin d, ∑ β : Fin d, f a α' b β|
      ≤ ∑ a : Fin d, |∑ α' : Fin d, ∑ b : Fin d, ∑ β : Fin d, f a α' b β| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin d, ∑ _α' : Fin d, ∑ _b : Fin d, ∑ _β : Fin d, C := by
        refine Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun α' _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun β _ ↦ hf a α' b β)))
    _ = (d : ℝ) ^ 4 * C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem diffQuot_coeff_lip_bound {L_B t : ℝ} (ht : t ≠ 0)
    {B : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB_lip : ∀ x y a α b β, |B x a α b β - B y a α b β| ≤ L_B * ‖x - y‖)
    (p a α b β : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a α b β - B x a α b β)| ≤ L_B := by
  have hep_norm :
      ‖(EuclideanSpace.single p (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [abs_mul, abs_inv]
  have h1 := hB_lip (x + t • EuclideanSpace.single p 1) x a α b β
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hep_norm, mul_one] at h1
  calc |t|⁻¹ * |B (x + t • EuclideanSpace.single p 1) a α b β - B x a α b β|
      ≤ |t|⁻¹ * (L_B * |t|) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
    _ = L_B := by field_simp [abs_ne_zero.mpr ht]

private theorem neg_vecDiffQuot_deriv_ae (hd : 0 < d) (isHalf : Bool) {p : Fin d}
    (hp : IsTangentialDir hd isHalf p) (t : ℝ)
    (q : SobolevH1Vec (modelDomain d isHalf)) (a' α' : Fin d) :
    ∀ᵐ x ∂volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL α' ((-vecDiffQuot hd isHalf hp (-t) q) a') x =
        t⁻¹ * (w1pPartialDerivL α' (q a') (x + (-t) • EuclideanSpace.single p 1) -
          w1pPartialDerivL α' (q a') x) := by
  filter_upwards [w1pPartialDerivL_neg_ae α' (vecDiffQuot hd isHalf hp (-t) q a'),
    partialDeriv_vecDiffQuot_ae hd isHalf hp (-t) q a' α'] with x h1 h2
  change w1pPartialDerivL α' (-vecDiffQuot hd isHalf hp (-t) q a') x = _
  rw [h1, h2, inv_neg]; ring

private theorem diffQuot_b_mul_memLp (isHalf : Bool) {M_B : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc_cont : Continuous c) (hc_bd : ∀ x, |c x| ≤ M_B)
    (u : Lp ℝ 2 (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ c x * u x) 2
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_top_of_bound hc_cont.aestronglyMeasurable M_B
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hc_bd x)).mul (Lp.memLp u)

private theorem diffQuot_bl_memLp (isHalf : Bool)
    {L_B t : ℝ} (ht : t ≠ 0)
    {B : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB_cont : ∀ a α b β, Continuous (fun x ↦ B x a α b β))
    (hB_lip : ∀ x y a α b β, |B x a α b β - B y a α b β| ≤ L_B * ‖x - y‖)
    (w : SobolevH1Vec (modelDomain d isHalf)) (p a' α' b' β' : Fin d) :
    MemLp (fun x ↦ t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' -
        B x a' α' b' β') * w1pPartialDerivL β' (w b') x) 2
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
  diffQuot_b_mul_memLp isHalf
    (continuous_const.mul (((hB_cont a' α' b' β').comp
      (continuous_id.add continuous_const)).sub (hB_cont a' α' b' β')))
    (fun x ↦ diffQuot_coeff_lip_bound ht hB_lip p a' α' b' β' x)
    (w1pPartialDerivL β' (w b'))

private theorem diffQuot_lhs_term_split (hd : 0 < d) (isHalf : Bool)
    {M_B L_B t : ℝ} (ht : t ≠ 0)
    {B : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB_cont : ∀ a α b β, Continuous (fun x ↦ B x a α b β))
    (hB_bd : ∀ x a α b β, |B x a α b β| ≤ M_B)
    (hB_lip : ∀ x y a α b β, |B x a α b β - B y a α b β| ≤ L_B * ‖x - y‖)
    (w : SobolevH1Vec (modelDomain d isHalf))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p) (a' α' b' β' : Fin d) :
    (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      B x a' α' b' β' *
        w1pPartialDerivL α'
          ((-vecDiffQuot hd isHalf hp (-t) (vecDiffQuot hd isHalf hp t w)) a') x *
        w1pPartialDerivL β' (w b') x) =
    (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      B (x + t • EuclideanSpace.single p 1) a' α' b' β' *
        w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x *
        w1pPartialDerivL β' (vecDiffQuot hd isHalf hp t w b') x) +
    (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
        w1pPartialDerivL β' (w b') x *
        w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x) := by
  have hB_mem := diffQuot_b_mul_memLp isHalf (hB_cont a' α' b' β')
    (fun x ↦ hB_bd x a' α' b' β') (w1pPartialDerivL β' (w b'))
  have hB_shift := diffQuot_b_mul_memLp isHalf
    ((hB_cont a' α' b' β').comp (continuous_id.add continuous_const))
    (fun x ↦ hB_bd (x + t • EuclideanSpace.single p 1) a' α' b' β')
    (w1pPartialDerivL β' (vecDiffQuot hd isHalf hp t w b'))
  have hint2 : Integrable (fun x ↦ B (x + t • EuclideanSpace.single p 1) a' α' b' β' *
      w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x *
      w1pPartialDerivL β' (vecDiffQuot hd isHalf hp t w b') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hB_shift.integrable_mul
      (Lp.memLp (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')))).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, id_eq]; ring)
  have hint3 : Integrable (fun x ↦
      t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
        w1pPartialDerivL β' (w b') x *
        w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    (diffQuot_bl_memLp isHalf ht hB_cont hB_lip w p a' α' b' β').integrable_mul
      (Lp.memLp (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')))
  have hterm_ibp := setIntegral_mul_negDiffQuot_eq hd isHalf hp t hB_mem
    (Lp.memLp (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')))
  have hL_congr :
      (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        B x a' α' b' β' *
          w1pPartialDerivL α'
            ((-vecDiffQuot hd isHalf hp (-t) (vecDiffQuot hd isHalf hp t w)) a') x *
          w1pPartialDerivL β' (w b') x) =
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        (B x a' α' b' β' * w1pPartialDerivL β' (w b') x) *
          (t⁻¹ * (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')
            (x + (-t) • EuclideanSpace.single p 1) -
            w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x)) :=
    integral_congr_ae ((neg_vecDiffQuot_deriv_ae hd isHalf hp t
      (vecDiffQuot hd isHalf hp t w) a' α').mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  rw [hL_congr, hterm_ibp, ← integral_add hint2 hint3]
  exact integral_congr_ae ((partialDeriv_vecDiffQuot_ae hd isHalf hp t w b' β').mono
    fun x hx ↦ by dsimp only; rw [hx]; ring)

private theorem diffQuot_lhs_split (hd : 0 < d) (isHalf : Bool)
    {M_B L_B t : ℝ} (ht : t ≠ 0)
    {B : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB_cont : ∀ a α b β, Continuous (fun x ↦ B x a α b β))
    (hB_bd : ∀ x a α b β, |B x a α b β| ≤ M_B)
    (hB_lip : ∀ x y a α b β, |B x a α b β - B y a α b β| ≤ L_B * ‖x - y‖)
    (w : SobolevH1Vec (modelDomain d isHalf))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p) :
    (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      ∑ a' : Fin d, ∑ α' : Fin d, ∑ b' : Fin d, ∑ β' : Fin d,
        B x a' α' b' β' *
          w1pPartialDerivL α'
            ((-vecDiffQuot hd isHalf hp (-t) (vecDiffQuot hd isHalf hp t w)) a') x *
          w1pPartialDerivL β' (w b') x) =
    (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      ∑ a' : Fin d, ∑ α' : Fin d, ∑ b' : Fin d, ∑ β' : Fin d,
        B (x + t • EuclideanSpace.single p 1) a' α' b' β' *
          w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x *
          w1pPartialDerivL β' (vecDiffQuot hd isHalf hp t w b') x) +
    (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      ∑ a' : Fin d, ∑ α' : Fin d, ∑ b' : Fin d, ∑ β' : Fin d,
        t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
          w1pPartialDerivL β' (w b') x *
          w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x) := by
  have hint1 : ∀ a' α' b' β', Integrable (fun x ↦ B x a' α' b' β' *
      w1pPartialDerivL α'
        ((-vecDiffQuot hd isHalf hp (-t) (vecDiffQuot hd isHalf hp t w)) a') x *
      w1pPartialDerivL β' (w b') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun a' α' b' β' ↦
      ((diffQuot_b_mul_memLp isHalf (hB_cont a' α' b' β') (fun x ↦ hB_bd x a' α' b' β')
        (w1pPartialDerivL β' (w b'))).integrable_mul
        (Lp.memLp (w1pPartialDerivL α'
          ((-vecDiffQuot hd isHalf hp (-t) (vecDiffQuot hd isHalf hp t w)) a')))).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint2 : ∀ a' α' b' β', Integrable (fun x ↦
      B (x + t • EuclideanSpace.single p 1) a' α' b' β' *
        w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x *
        w1pPartialDerivL β' (vecDiffQuot hd isHalf hp t w b') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun a' α' b' β' ↦
      ((diffQuot_b_mul_memLp isHalf
        ((hB_cont a' α' b' β').comp (continuous_id.add continuous_const))
        (fun x ↦ hB_bd (x + t • EuclideanSpace.single p 1) a' α' b' β')
        (w1pPartialDerivL β' (vecDiffQuot hd isHalf hp t w b'))).integrable_mul
        (Lp.memLp (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')))).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, id_eq]; ring)
  have hint3 : ∀ a' α' b' β', Integrable (fun x ↦
      t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
        w1pPartialDerivL β' (w b') x *
        w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun a' α' b' β' ↦
      (diffQuot_bl_memLp isHalf ht hB_cont hB_lip w p a' α' b' β').integrable_mul
        (Lp.memLp (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')))
  rw [integral_sum4 _ hint1, integral_sum4 _ hint2, integral_sum4 _ hint3]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun α' _ ↦
    Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  exact diffQuot_lhs_term_split hd isHalf ht hB_cont hB_bd hB_lip w hp a' α' b' β'

private theorem diffQuot_lip_bound (hd : 0 < d) (isHalf : Bool)
    {L_B t : ℝ} (hLB : 0 ≤ L_B) (ht : t ≠ 0)
    {B : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB_cont : ∀ a α b β, Continuous (fun x ↦ B x a α b β))
    (hB_lip : ∀ x y a α b β, |B x a α b β - B y a α b β| ≤ L_B * ‖x - y‖)
    (w : SobolevH1Vec (modelDomain d isHalf))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p) :
    |∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      ∑ a' : Fin d, ∑ α' : Fin d, ∑ b' : Fin d, ∑ β' : Fin d,
        t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
          w1pPartialDerivL β' (w b') x *
          w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x| ≤
    ((d : ℝ) ^ 4 * L_B * ‖sobolevGradL w‖) *
      ‖sobolevGradL (vecDiffQuot hd isHalf hp t w)‖ := by
  have hint3 : ∀ a' α' b' β', Integrable (fun x ↦
      t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
        w1pPartialDerivL β' (w b') x *
        w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun a' α' b' β' ↦
      (diffQuot_bl_memLp isHalf ht hB_cont hB_lip w p a' α' b' β').integrable_mul
        (Lp.memLp (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')))
  rw [integral_sum4 _ hint3]
  have hterm : ∀ a' α' b' β',
      |∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
          w1pPartialDerivL β' (w b') x *
          w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x| ≤
      L_B * ‖sobolevGradL w‖ * ‖sobolevGradL (vecDiffQuot hd isHalf hp t w)‖ :=
    fun a' α' b' β' ↦ by
      have hBL := diffQuot_bl_memLp isHalf ht hB_cont hB_lip w p a' α' b' β'
      have hcs := cauchy_schwarz_lp_bound hBL
        (Lp.memLp (w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')))
      have heLp_le : (eLpNorm (fun x ↦
            t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
              w1pPartialDerivL β' (w b') x) 2
            (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
          L_B * ‖w1pPartialDerivL β' (w b')‖ := by
        rw [Lp.norm_def]
        have h1 := eLpNorm_mono_ae (p := 2) hBL.aestronglyMeasurable
          (g := L_B • (w1pPartialDerivL β' (w b') : EuclideanSpace ℝ (Fin d) → ℝ))
          (Eventually.of_forall fun x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
            rw [abs_of_nonneg hLB]
            exact mul_le_mul_of_nonneg_right
              (by simpa only [abs_mul] using diffQuot_coeff_lip_bound ht hB_lip p a' α' b' β' x)
              (abs_nonneg _))
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hLB] at h1
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h1
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLB] at htr
      rw [← Lp.norm_def] at hcs
      calc |∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
            t⁻¹ * (B (x + t • EuclideanSpace.single p 1) a' α' b' β' - B x a' α' b' β') *
              w1pPartialDerivL β' (w b') x *
              w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a') x|
          ≤ (L_B * ‖w1pPartialDerivL β' (w b')‖) *
              ‖w1pPartialDerivL α' (vecDiffQuot hd isHalf hp t w a')‖ :=
            hcs.trans (mul_le_mul_of_nonneg_right heLp_le (norm_nonneg _))
        _ ≤ (L_B * ‖sobolevGradL w‖) * ‖sobolevGradL (vecDiffQuot hd isHalf hp t w)‖ := by
            gcongr
            · exact norm_w1pPartialDerivL_le_grad w b' β'
            · exact norm_w1pPartialDerivL_le_grad (vecDiffQuot hd isHalf hp t w) a' α'
  refine (abs_sum4_le _ hterm).trans_eq ?_
  ring

private theorem diffQuot_rhs_G_term_bound (hd : 0 < d) (isHalf : Bool)
    (G : W1p volume (modelDomain d isHalf) 2)
    (q : SobolevH1Vec (modelDomain d isHalf))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p) (t : ℝ) (a' α' : Fin d) :
    |∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value G x * w1pPartialDerivL α' ((-vecDiffQuot hd isHalf hp (-t) q) a') x| ≤
      ‖W1p.gradient G‖ * ‖sobolevGradL q‖ := by
  have hibp := setIntegral_mul_negDiffQuot_eq hd isHalf hp t
    (Lp.memLp (W1p.value G)) (Lp.memLp (w1pPartialDerivL α' (q a')))
  have hL : (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value G x * w1pPartialDerivL α' ((-vecDiffQuot hd isHalf hp (-t) q) a') x) =
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value G x *
          (t⁻¹ * (w1pPartialDerivL α' (q a') (x + (-t) • EuclideanSpace.single p 1) -
            w1pPartialDerivL α' (q a') x)) :=
    integral_congr_ae ((neg_vecDiffQuot_deriv_ae hd isHalf hp t q a' α').mono
      fun x hx ↦ by dsimp only; rw [hx])
  have heq1 : (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value G x * w1pPartialDerivL α' ((-vecDiffQuot hd isHalf hp (-t) q) a') x) =
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (W1p.differenceQuotient le_rfl (EuclideanSpace.single p 1) t
          (mapsTo_modelDomain_tangential hd isHalf hp t) G) x *
          w1pPartialDerivL α' (q a') x := by
    rw [hL, hibp]
    exact integral_congr_ae ((W1p.value_differenceQuotient_ae le_rfl (EuclideanSpace.single p 1) t
      (mapsTo_modelDomain_tangential hd isHalf hp t) G).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [heq1]
  have hcs := cauchy_schwarz_lp_bound (Lp.memLp (W1p.value (W1p.differenceQuotient le_rfl
    (EuclideanSpace.single p 1) t (mapsTo_modelDomain_tangential hd isHalf hp t) G)))
    (Lp.memLp (w1pPartialDerivL α' (q a')))
  rw [← Lp.norm_def, ← Lp.norm_def] at hcs
  exact hcs.trans (mul_le_mul
    (norm_value_differenceQuotient_model_le hd isHalf hp t G)
    (norm_w1pPartialDerivL_le_grad q a' α') (norm_nonneg _) (norm_nonneg _))

private theorem diffQuot_rhs_bound (hd : 0 < d) (isHalf : Bool)
    (g : Fin d → Lp ℝ 2
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Fin d → W1p volume (modelDomain d isHalf) 2)
    (q : SobolevH1Vec (modelDomain d isHalf))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p) (t : ℝ) :
    |∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
      (∑ a' : Fin d, g a' x * W1p.value ((-vecDiffQuot hd isHalf hp (-t) q) a') x +
        ∑ a' : Fin d, ∑ α' : Fin d,
          W1p.value (G a' α') x *
            w1pPartialDerivL α' ((-vecDiffQuot hd isHalf hp (-t) q) a') x)| ≤
    ((∑ a' : Fin d, ‖g a'‖) +
        ∑ a' : Fin d, ∑ α' : Fin d, ‖W1p.gradient (G a' α')‖) *
      ‖sobolevGradL q‖ := by
  have hg_int : ∀ a', Integrable (fun x ↦
      g a' x * W1p.value ((-vecDiffQuot hd isHalf hp (-t) q) a') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun a' ↦ (Lp.memLp (g a')).integrable_mul (Lp.memLp _)
  have hG_int : ∀ a' α', Integrable (fun x ↦
      W1p.value (G a' α') x * w1pPartialDerivL α' ((-vecDiffQuot hd isHalf hp (-t) q) a') x)
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun a' α' ↦ (Lp.memLp (W1p.value (G a' α'))).integrable_mul (Lp.memLp _)
  rw [integral_add (integrable_finsetSum _ fun a' _ ↦ hg_int a')
        (integrable_finsetSum _ fun a' _ ↦
          integrable_finsetSum _ fun α' _ ↦ hG_int a' α'),
    integral_finsetSum _ (fun a' _ ↦ hg_int a'),
    integral_finsetSum _ (fun a' _ ↦ integrable_finsetSum _ fun α' _ ↦ hG_int a' α')]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ ↦ ?_)
    have hcs := cauchy_schwarz_lp_bound (Lp.memLp (g a'))
      (Lp.memLp (W1p.value ((-vecDiffQuot hd isHalf hp (-t) q) a')))
    rw [← Lp.norm_def, ← Lp.norm_def] at hcs
    have hv_norm :
        ‖W1p.value ((-vecDiffQuot hd isHalf hp (-t) q) a')‖ ≤ ‖sobolevGradL q‖ := by
      have hneg : W1p.value ((-vecDiffQuot hd isHalf hp (-t) q) a') =
          -W1p.value (vecDiffQuot hd isHalf hp (-t) q a') :=
        map_neg W1p.value (vecDiffQuot hd isHalf hp (-t) q a')
      rw [hneg, norm_neg]
      exact (norm_value_differenceQuotient_model_le hd isHalf hp (-t) (q a')).trans
        (norm_gradient_le_sobolevGradL q a')
    exact hcs.trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ ↦ ?_)
    rw [integral_finsetSum _ (fun α' _ ↦ hG_int a' α'), Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α' _ ↦
      diffQuot_rhs_G_term_bound hd isHalf (G a' α') q hp t a' α')

/-- **Global tangential second-derivative theorem (Dirichlet, Neumann, and interior)**:
for a globally bounded, globally `L_B`-Lipschitz, globally coercive elasticity tensor `B` on
`H = modelDomain d isHalf` and a weak solution `w ∈ H¹(H; ℝ^d)` (with `w ∈ H¹₀` when
`isDir = true`) of
`∫_H ∑ B_{a,α,b,β} ∂_α v_a ∂_β w_b = ∫_H ∑ g_a v_a + ∫_H ∑ G_{a,α} ∂_α v_a`
with `g_a ∈ L²(H)` and `G_{a,α} ∈ W^{1,2}(H)`, every first derivative `∂_α w_a` has an
`L²(H)` weak derivative in every tangential direction `e_p`. -/
theorem exists_tangential_second_deriv_global (hd : 0 < d) (isHalf isDir : Bool)
    {c₁ M_B L_B : ℝ} (hc₁ : 0 < c₁) (hLB : 0 ≤ L_B)
    {B : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB_cont : ∀ a α b β, Continuous (fun x ↦ B x a α b β))
    (hB_bd : ∀ x a α b β, |B x a α b β| ≤ M_B)
    (hB_lip : ∀ x y a α b β, |B x a α b β - B y a α b β| ≤ L_B * ‖x - y‖)
    (hB_coerc : ∀ v : SobolevH1Vec (modelDomain d isHalf),
      c₁ * ‖sobolevGradL v‖ ^ 2 ≤
        ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
          ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            B x a α b β * w1pPartialDerivL α (v a) x * w1pPartialDerivL β (v b) x)
    {w : SobolevH1Vec (modelDomain d isHalf)}
    (hw0 : isDir = true → ∀ a : Fin d,
      w a ∈ w1p0Submodule volume (modelDomain d isHalf) 2)
    (g : Fin d → Lp ℝ 2
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Fin d → W1p volume (modelDomain d isHalf) 2)
    (hw : ∀ v : SobolevH1Vec (modelDomain d isHalf),
      (isDir = true → ∀ a : Fin d, v a ∈ w1p0Submodule volume (modelDomain d isHalf) 2) →
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
          ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            B x a α b β * w1pPartialDerivL α (v a) x * w1pPartialDerivL β (w b) x =
        ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
          (∑ a : Fin d, g a x * W1p.value (v a) x +
            ∑ a : Fin d, ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α (v a) x))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p) (a α : Fin d) :
    ∃ h : Lp ℝ 2 (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))),
      HasWeakLineDerivOn volume (modelDomain d isHalf)
        (fun x ↦ ⟪W1p.gradient (w a) x, EuclideanSpace.single α (1 : ℝ)⟫_ℝ) h
        (EuclideanSpace.single p 1) := by
  let K_tot : ℝ :=
    (∑ a' : Fin d, ‖g a'‖) +
    (∑ a' : Fin d, ∑ α' : Fin d, ‖W1p.gradient (G a' α')‖) +
    (d : ℝ) ^ 4 * L_B * ‖sobolevGradL w‖
  have hK_nn : 0 ≤ K_tot := by
    refine add_nonneg (add_nonneg ?_ ?_) (by positivity)
    · exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hgrad_unif :
      ∀ t : ℝ, ‖sobolevGradL (vecDiffQuot hd isHalf hp t w)‖ ≤ K_tot / c₁ := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [vecDiffQuot_zero, map_zero, norm_zero]
      exact div_nonneg hK_nn hc₁.le
    let q := vecDiffQuot hd isHalf hp t w
    let v : SobolevH1Vec (modelDomain d isHalf) := -vecDiffQuot hd isHalf hp (-t) q
    have hv_dir : isDir = true → ∀ a' : Fin d,
        v a' ∈ w1p0Submodule volume (modelDomain d isHalf) 2 := fun hdir a' ↦ by
      have hq_mem := W1p.differenceQuotient_mem_w1p0Submodule
        (mapsTo_modelDomain_tangential hd isHalf hp t)
        (mem_modelDomain_of_add_tangential hd isHalf hp t) (hw0 hdir a')
      have hv_mem := W1p.differenceQuotient_mem_w1p0Submodule
        (mapsTo_modelDomain_tangential hd isHalf hp (-t))
        (mem_modelDomain_of_add_tangential hd isHalf hp (-t)) hq_mem
      exact (w1p0Submodule volume (modelDomain d isHalf) 2).toSubmodule.neg_mem hv_mem
    have hweak := hw v hv_dir
    have hLHS_split := diffQuot_lhs_split hd isHalf ht hB_cont hB_bd hB_lip w hp
    have hLip_bd := diffQuot_lip_bound hd isHalf hLB ht hB_cont hB_lip w hp
    have hRHS_bd := diffQuot_rhs_bound hd isHalf g G q hp t
    have hcoerc := shifted_coercivity_model hd isHalf hp t c₁ hB_coerc q
    have hkey : c₁ * ‖sobolevGradL q‖ ^ 2 ≤ K_tot * ‖sobolevGradL q‖ := by
      have h1 := (abs_le.1 hLip_bd).1
      have h2 := (abs_le.1 hRHS_bd).2
      dsimp only [K_tot]
      linarith [hcoerc, hLHS_split, hweak]
    rcases eq_or_lt_of_le (norm_nonneg (sobolevGradL q)) with hzero | hpos
    · rw [← hzero]; exact div_nonneg hK_nn hc₁.le
    · rw [le_div_iff₀ hc₁]
      exact le_of_mul_le_mul_right (by linarith) hpos
  have hloc : LocallyIntegrableOn
      (fun x ↦ ⟪W1p.gradient (w a) x, EuclideanSpace.single α (1 : ℝ)⟫_ℝ)
      (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))) volume := by
    simpa only [innerSL_apply_apply] using
      ((W1p.hasWeakFDerivOn (w a)).hasWeakLineDerivOn
        (EuclideanSpace.single α 1)).locallyIntegrableOn_deriv
  have hglobal : ∀ t : ℝ, eLpNorm
      (fun x ↦ t⁻¹ *
        (⟪W1p.gradient (w a) (x + t • EuclideanSpace.single p 1),
            EuclideanSpace.single α (1 : ℝ)⟫_ℝ -
          ⟪W1p.gradient (w a) x, EuclideanSpace.single α (1 : ℝ)⟫_ℝ)) 2
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (K_tot / c₁) := by
    intro t
    have hae : (fun x ↦ t⁻¹ *
          (⟪W1p.gradient (w a) (x + t • EuclideanSpace.single p 1),
              EuclideanSpace.single α (1 : ℝ)⟫_ℝ -
            ⟪W1p.gradient (w a) x, EuclideanSpace.single α (1 : ℝ)⟫_ℝ)) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
        w1pPartialDerivL α (vecDiffQuot hd isHalf hp t w a) := by
      filter_upwards [w1pPartialDerivL_apply_ae α (vecDiffQuot hd isHalf hp t w a),
        W1p.gradient_differenceQuotient_ae le_rfl (EuclideanSpace.single p 1) t
          (mapsTo_modelDomain_tangential hd isHalf hp t) (w a)] with x h1 h2
      rw [h1, vecDiffQuot_apply, h2, inner_smul_left, inner_sub_left, conj_trivial]
    rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal
      ((norm_w1pPartialDerivL_le_grad _ a α).trans (hgrad_unif t))
  obtain ⟨h, -, hh⟩ := exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
    hloc (EuclideanSpace.single p 1) (div_nonneg hK_nn hc₁.le) fun S hS _ ↦
      Filter.Eventually.frequently <| by
        filter_upwards with t
        exact le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl)) (hglobal t)
  exact ⟨h, hh⟩

end TangentialDifferenceQuotient

end TauCeti.PDE
