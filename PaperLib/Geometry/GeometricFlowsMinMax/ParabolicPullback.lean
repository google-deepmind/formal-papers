module

public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicSlab

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Smooth Spatial Pullback and Linear Parabolic Difference-Quotient Regularity

Building on `ParabolicSlab`, this module proves:
1. `TauCeti.HolderSpace.ofCompactSupportContDiff`: any compactly supported `C¹` map defines an
   element of `HolderSpace α E G` (`α ≤ 1`).
2. `TauCeti.ParabolicC2HolderSpace.exists_compSmoothSpatialL`: smooth compactly-supported spatial
   pullback `u ↦ u ∘ (Φ × id)` on `ParabolicC2HolderSpace` (`Φ : E → E'` `C³` with compact support),
   with a uniform operator-norm bound independent of the closed slab `[a, b]`.
3. `TauCeti.ParabolicC2HolderSpace.exists_spatialFDeriv_mem_parabolicC2HolderSpace`: linear
   parabolic difference-quotient regularity, showing that if a `ParabolicC2HolderSpace α` solution
   of a uniformly elliptic Euclidean parabolic equation has `C^α` directional derivatives of its
   coefficients, forcing, and initial trace in direction `v`, then `spatialFDerivL u · v` lies in
   `ParabolicC2HolderSpace β` (`0 < β < α < 1`) and solves the differentiated parabolic equation.
-/

public noncomputable section

open Set Filter Topology TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace TauCeti

/-! ### 1. Compactly Supported `C¹` Maps in `HolderSpace` -/

namespace HolderSpace

section CompactSupport

variable {α : ℝ≥0} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Any compactly supported `C¹` function on `E` defines an element of `HolderSpace α E G`
for `α ≤ 1`. -/
def ofCompactSupportContDiff (hα : α ≤ 1) {f : E → G} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) : HolderSpace α E G :=
  let M := Classical.choose (hsupp.exists_bound_of_continuous hf.continuous)
  have hM : ∀ x, ‖f x‖ ≤ M :=
    Classical.choose_spec (hsupp.exists_bound_of_continuous hf.continuous)
  let K := Classical.choose (ContDiff.lipschitzWith_of_hasCompactSupport hsupp hf (by simp))
  have hK : LipschitzWith K f :=
    Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport hsupp hf (by simp))
  let bcf : E →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous M hM
  have hhold : HolderWith (max K (2 * ‖bcf‖₊)) α (bcf : E → G) := by
    intro x y
    by_cases hxy : dist x y ≤ 1
    · have h1 : dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
        have hlip := hK.dist_le_mul x y
        have hrpow : dist x y ≤ dist x y ^ (α : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy
            α.coe_nonneg (by exact_mod_cast hα : (α : ℝ) ≤ 1)
        exact hlip.trans (mul_le_mul_of_nonneg_left hrpow K.coe_nonneg)
      have h2 : dist (f x) (f y) ≤
          ((max K (2 * ‖bcf‖₊) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K (2 * ‖bcf‖₊))
          (by positivity))
      change edist (f x) (f y) ≤ _
      simpa only [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using
        ENNReal.ofReal_le_ofReal h2
    · push Not at hxy
      have h1 : dist (f x) (f y) ≤ 2 * ‖bcf‖ := bcf.dist_le_two_norm x y
      have h2 : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hxy.le α.coe_nonneg
      have h3 : dist (f x) (f y) ≤
          ((max K (2 * ‖bcf‖₊) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        calc dist (f x) (f y) ≤ 2 * ‖bcf‖ := h1
          _ ≤ (2 * ‖bcf‖) * dist x y ^ (α : ℝ) := le_mul_of_one_le_right (by positivity) h2
          _ ≤ ((max K (2 * ‖bcf‖₊) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_max_right K (2 * ‖bcf‖₊)) (by positivity)
      change edist (f x) (f y) ≤ _
      simpa only [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using
        ENNReal.ofReal_le_ofReal h3
  ofBoundedContinuousFunction bcf hhold.memHolder

@[simp]
theorem ofCompactSupportContDiff_apply (hα : α ≤ 1) {f : E → G} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (x : E) :
    ofCompactSupportContDiff hα hf hsupp x = f x := by
  unfold ofCompactSupportContDiff
  exact ofBoundedContinuousFunction_apply _ _ x

end CompactSupport

end HolderSpace

/-! ### 2. Smooth Compactly-Supported Spatial Pullback on `ParabolicC2HolderSpace` -/

namespace ParabolicC2HolderSpace

section SmoothPullback

variable {α : ℝ≥0} {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] E') := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] E') := inferInstance

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E') := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E') := inferInstance

private local instance : NormedAddCommGroup (E' →L[ℝ] F) := inferInstance

private local instance : NormedSpace ℝ (E' →L[ℝ] F) := inferInstance

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

private local instance : NormedAddCommGroup (E' →L[ℝ] E' →L[ℝ] F) := inferInstance

private local instance : NormedSpace ℝ (E' →L[ℝ] E' →L[ℝ] F) := inferInstance

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

/-- Smooth compactly-supported spatial pullback `u ↦ u ∘ (Φ × id)` on `ParabolicC2HolderSpace`,
with a uniform operator-norm bound independent of the closed slab `[a, b]`. -/
theorem exists_compSmoothSpatialL (hα : α ≤ 1) {Φ : E → E'} (hΦ : ContDiff ℝ 3 Φ)
    (hsupp : HasCompactSupport Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ} (hab : a < b),
      ∃ T : ParabolicC2HolderSpace α E' F hab →L[ℝ] ParabolicC2HolderSpace α E F hab,
        ‖T‖ ≤ C ∧ ∀ u p, T u p = u (slabSpaceMap Φ p) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hΦ (by norm_num)
  have hd1' : ContDiff ℝ 2 (fderiv ℝ Φ) := hΦ.fderiv_right (m := 2) (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hd1'.of_le (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Φ)) := hd1'.fderiv_right (m := 1) (by norm_num)
  have hs1 : HasCompactSupport (fderiv ℝ Φ) := hsupp.fderiv ℝ
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ Φ)) := hs1.fderiv ℝ
  let dΦ : HolderSpace α E (E →L[ℝ] E') := HolderSpace.ofCompactSupportContDiff hα hd1 hs1
  let d2Φ : HolderSpace α E (E →L[ℝ] E →L[ℝ] E') := HolderSpace.ofCompactSupportContDiff hα hd2 hs2
  let M_lip : ℝ := max 1 (((max K 1 : ℝ≥0) : ℝ) ^ (α : ℝ))
  let B₁ : (E' →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] E') →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E E' F).precompR E
  let B₂ : (E →L[ℝ] E') →L[ℝ] (E →L[ℝ] E' →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
    ((ContinuousLinearMap.compL ℝ E E' F).flip).precompR E
  let B₃ : (E' →L[ℝ] E' →L[ℝ] F) →L[ℝ] (E →L[ℝ] E') →L[ℝ] (E →L[ℝ] E' →L[ℝ] F) :=
    ContinuousLinearMap.compL ℝ E E' (E' →L[ℝ] F)
  let C : ℝ := 1 + ‖dΦ‖ +
    (‖B₁‖ * 24 * M_lip * ‖d2Φ‖ + ‖B₂‖ * ‖B₃‖ * M_lip * ‖dΦ‖ ^ 2) + M_lip
  refine ⟨C, by positivity, fun {a b} hab ↦ ?_⟩
  let hlip_slab : LipschitzWith (max K 1) (slabSpaceMap (a := a) (b := b) Φ) :=
    lipschitzWith_slabSpaceMap hK
  let φ : C(slab (E := E) a b, slab (E := E') a b) := ⟨slabSpaceMap Φ, hlip_slab.continuous⟩
  let dΦ_s : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E') := HolderSpace.compSlabSpaceL dΦ
  let d2Φ_s : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] E') :=
    HolderSpace.compSlabSpaceL d2Φ
  let mkFun (u : ParabolicC2HolderSpace α E' F hab) : ParabolicC2HolderSpace α E F hab :=
    let val : slab (E := E) a b →ᵇ F := (valueL u).compContinuous φ
    let gradH : HolderSpace α (slab (E := E) a b) (E →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ E E' F).compHolder₂
        (HolderSpace.compLipschitzL _ hlip_slab (spatialFDerivHolderL hα u)) dΦ_s
    let c' : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E' →L[ℝ] F) :=
      B₃.compHolder₂ (HolderSpace.compLipschitzL _ hlip_slab (spatialSecondFDerivL u)) dΦ_s
    let hessH : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
      B₁.compHolder₂ (HolderSpace.compLipschitzL _ hlip_slab (spatialFDerivHolderL hα u)) d2Φ_s +
        B₂.compHolder₂ dΦ_s c'
    let timeH : HolderSpace α (slab (E := E) a b) F :=
      HolderSpace.compLipschitzL _ hlip_slab (timeDerivL u)
    mk val gradH.toBoundedContinuousFunction hessH timeH
      (fun t x ↦ by
        have h1 := (u.hasSpatialFDerivAt t (Φ x)).comp x
          (hΦ.differentiable (by norm_num) x).hasFDerivAt
        simpa [val, gradH, dΦ_s, dΦ, φ, Function.comp_def,
          HolderSpace.toBoundedContinuousFunction_apply] using h1)
      (fun t x ↦ by
        have hc := (u.hasSpatialSecondFDerivAt t (Φ x)).comp x
          (hΦ.differentiable (by norm_num) x).hasFDerivAt
        have hd := (hd1.differentiable one_ne_zero x).hasFDerivAt
        have hclm := hc.clm_comp hd
        have heq_f : (fun y ↦ gradH.toBoundedContinuousFunction (slabMk y t)) =
            fun y ↦ (spatialFDerivL u (slabMk (Φ y) t)).comp (fderiv ℝ Φ y) := by
          funext y
          simp [gradH, dΦ_s, dΦ, HolderSpace.toBoundedContinuousFunction_apply]
        have heq_df : hessH (slabMk x t) =
            ((ContinuousLinearMap.compL ℝ E E' F (spatialFDerivL u (slabMk (Φ x) t))).comp
              (fderiv ℝ (fderiv ℝ Φ) x) +
            (((ContinuousLinearMap.compL ℝ E E' F).flip (fderiv ℝ Φ x)).comp
              ((spatialSecondFDerivL u (slabMk (Φ x) t)).comp (fderiv ℝ Φ x)))) := by
          ext h k
          simp [hessH, c', B₁, B₂, B₃, dΦ_s, d2Φ_s, dΦ, d2Φ]
        rw [heq_f, heq_df]
        exact hclm)
      (fun x t ↦ by
        simpa [val, timeH, φ, timeExtension_def] using u.hasTimeDerivWithinAt (Φ x) t)
  have hmk_apply (u : ParabolicC2HolderSpace α E' F hab) (p : slab (E := E) a b) :
      mkFun u p = u (slabSpaceMap Φ p) := by
    simp [mkFun, φ]
  have hC0 : 0 ≤ C := by positivity
  have hmk_norm (u : ParabolicC2HolderSpace α E' F hab) : ‖mkFun u‖ ≤ C * ‖u‖ := by
    have h0 : ‖valueL (mkFun u)‖ ≤ ‖u‖ := by
      dsimp only [mkFun]
      rw [valueL_mk]
      exact (BoundedContinuousFunction.norm_compContinuous_le _ _).trans (norm_valueL_le u)
    have h1 : ‖spatialFDerivL (mkFun u)‖ ≤ ‖dΦ‖ * ‖u‖ := by
      dsimp only [mkFun]
      rw [spatialFDerivL_mk]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      simp only [ContinuousLinearMap.compHolder₂_apply, HolderSpace.compLipschitzL_apply,
        spatialFDerivHolderL_apply, dΦ_s, HolderSpace.compSlabSpaceL_apply, dΦ,
        HolderSpace.ofCompactSupportContDiff_apply, ContinuousLinearMap.compL_apply]
      have hdu : ‖spatialFDerivL u (slabSpaceMap Φ p)‖ ≤ ‖u‖ := by
        have := (spatialFDerivL u).norm_coe_le_norm (slabSpaceMap Φ p)
        rw [norm_eq u]
        linarith [norm_nonneg (valueL u), norm_nonneg (spatialSecondFDerivL u),
          norm_nonneg (timeDerivL u)]
      have hdphi : ‖fderiv ℝ Φ (p : ParabolicSpaceTime E).space‖ ≤ ‖dΦ‖ := by
        have := dΦ.toBoundedContinuousFunction.norm_coe_le_norm (p : ParabolicSpaceTime E).space
        rw [HolderSpace.toBoundedContinuousFunction_apply,
          HolderSpace.ofCompactSupportContDiff_apply] at this
        exact this.trans dΦ.norm_toBoundedContinuousFunction_le
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hdu hdphi (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hdΦ_n : ‖dΦ_s‖ ≤ ‖dΦ‖ := HolderSpace.norm_compSlabSpaceL_apply_le_stationary dΦ
    have hd2Φ_n : ‖d2Φ_s‖ ≤ ‖d2Φ‖ := HolderSpace.norm_compSlabSpaceL_apply_le_stationary d2Φ
    have hgrad_n : ‖spatialFDerivHolderL hα u‖ ≤ 24 * ‖u‖ := by
      have := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα u
      linarith [norm_nonneg (valueHolderL hα u)]
    have h2a : ‖B₁.compHolder₂
        (HolderSpace.compLipschitzL _ hlip_slab (spatialFDerivHolderL hα u)) d2Φ_s‖ ≤
        ‖B₁‖ * 24 * M_lip * ‖d2Φ‖ * ‖u‖ := by
      have hb := B₁.norm_compHolder₂_apply_le
        (HolderSpace.compLipschitzL _ hlip_slab (spatialFDerivHolderL hα u)) d2Φ_s
      have hlip1 : ‖HolderSpace.compLipschitzL _ hlip_slab (spatialFDerivHolderL hα u)‖ ≤
          M_lip * (24 * ‖u‖) :=
        ((HolderSpace.compLipschitzL _ hlip_slab).le_of_opNorm_le
          (HolderSpace.norm_compLipschitzL_le hlip_slab) _).trans
          (mul_le_mul_of_nonneg_left hgrad_n (by positivity))
      calc _ ≤ ‖B₁‖ * (M_lip * (24 * ‖u‖)) * ‖d2Φ‖ :=
            hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlip1 (norm_nonneg _))
              hd2Φ_n (norm_nonneg _) (by positivity))
        _ = ‖B₁‖ * 24 * M_lip * ‖d2Φ‖ * ‖u‖ := by ring
    have h2b : ‖B₂.compHolder₂ dΦ_s (B₃.compHolder₂
        (HolderSpace.compLipschitzL _ hlip_slab (spatialSecondFDerivL u)) dΦ_s)‖ ≤
        ‖B₂‖ * ‖B₃‖ * M_lip * ‖dΦ‖ ^ 2 * ‖u‖ := by
      have hb2 := B₂.norm_compHolder₂_apply_le dΦ_s (B₃.compHolder₂
        (HolderSpace.compLipschitzL _ hlip_slab (spatialSecondFDerivL u)) dΦ_s)
      have hb3 := B₃.norm_compHolder₂_apply_le
        (HolderSpace.compLipschitzL _ hlip_slab (spatialSecondFDerivL u)) dΦ_s
      have hsec : ‖HolderSpace.compLipschitzL _ hlip_slab (spatialSecondFDerivL u)‖ ≤
          M_lip * ‖u‖ :=
        ((HolderSpace.compLipschitzL _ hlip_slab).le_of_opNorm_le
          (HolderSpace.norm_compLipschitzL_le hlip_slab) _).trans
          (mul_le_mul_of_nonneg_left (norm_spatialSecondFDerivL_le u) (by positivity))
      have h3 : ‖B₃.compHolder₂
          (HolderSpace.compLipschitzL _ hlip_slab (spatialSecondFDerivL u)) dΦ_s‖ ≤
          ‖B₃‖ * (M_lip * ‖u‖) * ‖dΦ‖ :=
        hb3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsec (norm_nonneg _)) hdΦ_n
          (norm_nonneg _) (by positivity))
      calc _ ≤ ‖B₂‖ * ‖dΦ‖ * (‖B₃‖ * (M_lip * ‖u‖) * ‖dΦ‖) :=
            hb2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdΦ_n (norm_nonneg _)) h3
              (norm_nonneg _) (by positivity))
        _ = ‖B₂‖ * ‖B₃‖ * M_lip * ‖dΦ‖ ^ 2 * ‖u‖ := by ring
    have h2 : ‖spatialSecondFDerivL (mkFun u)‖ ≤
        (‖B₁‖ * 24 * M_lip * ‖d2Φ‖ + ‖B₂‖ * ‖B₃‖ * M_lip * ‖dΦ‖ ^ 2) * ‖u‖ := by
      dsimp only [mkFun]
      rw [spatialSecondFDerivL_mk]
      linarith [norm_add_le
        (B₁.compHolder₂ (HolderSpace.compLipschitzL _ hlip_slab (spatialFDerivHolderL hα u)) d2Φ_s)
        (B₂.compHolder₂ dΦ_s (B₃.compHolder₂
          (HolderSpace.compLipschitzL _ hlip_slab (spatialSecondFDerivL u)) dΦ_s))]
    have ht : ‖timeDerivL (mkFun u)‖ ≤ M_lip * ‖u‖ := by
      dsimp only [mkFun]
      rw [timeDerivL_mk]
      exact ((HolderSpace.compLipschitzL _ hlip_slab).le_of_opNorm_le
        (HolderSpace.norm_compLipschitzL_le hlip_slab) _).trans
        (mul_le_mul_of_nonneg_left (norm_timeDerivL_le u) (by positivity))
    rw [norm_eq (mkFun u)]
    have hCeq : C * ‖u‖ = ‖u‖ + ‖dΦ‖ * ‖u‖ +
        ((‖B₁‖ * 24 * M_lip * ‖d2Φ‖ + ‖B₂‖ * ‖B₃‖ * M_lip * ‖dΦ‖ ^ 2) * ‖u‖ + M_lip * ‖u‖) := by
      simp only [C]; ring
    linarith
  let L : ParabolicC2HolderSpace α E' F hab →ₗ[ℝ] ParabolicC2HolderSpace α E F hab :=
    { toFun := mkFun
      map_add' u v := by ext p; simp [hmk_apply]
      map_smul' c u := by ext p; simp [hmk_apply] }
  have hL_norm : ∀ u, ‖L u‖ ≤ C * ‖u‖ := fun u ↦ by
    have heq : L u = mkFun u := rfl
    rw [heq]
    exact hmk_norm u
  let T : ParabolicC2HolderSpace α E' F hab →L[ℝ] ParabolicC2HolderSpace α E F hab :=
    LinearMap.mkContinuous L C fun u ↦ by convert hL_norm u
  exact ⟨T, LinearMap.mkContinuous_norm_le L hC0 fun u ↦ by convert hL_norm u, hmk_apply⟩

end SmoothPullback

/-! ### 3. Linear Parabolic Difference-Quotient Regularity -/

section LinearBootstrap

variable {α β : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private theorem eval_finset_sum_holder {γ : ℝ≥0} {X : Type*} [MetricSpace X]
    {κ : Type*} (s : Finset κ) (g : κ → HolderSpace γ X ℝ) (x : X) :
    (∑ k ∈ s, g k) x = ∑ k ∈ s, g k x := by
  simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA x) g s

private theorem diffQuotParabolic_pde_aux (hβα : β < α) (hα1 : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (hpde : euclideanParabolicOperatorL hα1.le a b c u = f)
    (v : EuclideanSpace ℝ ι) (h : ℝ) :
    let embH := HolderSpace.inclusionL (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁) (Y := ℝ) hβα.le
    let embP := embedL (E := EuclideanSpace ℝ ι) (F := ℝ) (hab := ht) hβα.le
    let d2u (i j : ι) : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
      HolderSpace.compLeftL
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) (EuclideanSpace.single i 1)))
        (spatialSecondFDerivL u)
    let d1u (i : ι) : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1.le u)
    let d0u : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ := valueHolderL hα1.le u
    euclideanParabolicOperatorL (hβα.trans hα1).le
      (fun i j ↦ embH (a i j)) (fun i ↦ embH (b i)) (embH c)
      (embP (diffQuotParabolic h v u)) =
      embH (HolderSpace.diffQuotHolder h v f) +
        ∑ i, ∑ j, embH (HolderSpace.diffQuotHolder h v (a i j)) *
          embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) (d2u i j)) +
        ∑ i, embH (HolderSpace.diffQuotHolder h v (b i)) *
          embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) (d1u i)) +
        embH (HolderSpace.diffQuotHolder h v c) *
          embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) d0u) := by
  intro embH embP d2u d1u d0u
  ext p
  have hp1 := congrArg (fun g : HolderSpace α _ ℝ ↦ g (slabSpaceMap (· + h • v) p)) hpde
  have hp0 := congrArg (fun g : HolderSpace α _ ℝ ↦ g p) hpde
  simp only [euclideanParabolicOperatorL_apply] at hp1 hp0 ⊢
  have ht_dq : timeDerivL (embP (diffQuotParabolic h v u)) p =
      h⁻¹ * (timeDerivL u (slabSpaceMap (· + h • v) p) - timeDerivL u p) := by
    simp [embP, smul_eq_mul]
  have h2_dq (i j : ι) :
      spatialSecondFDerivL (embP (diffQuotParabolic h v u)) p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        h⁻¹ * (spatialSecondFDerivL u (slabSpaceMap (· + h • v) p)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    simp [embP, smul_eq_mul]
  have h1_dq (i : ι) :
      spatialFDerivL (embP (diffQuotParabolic h v u)) p (EuclideanSpace.single i 1) =
        h⁻¹ * (spatialFDerivL u (slabSpaceMap (· + h • v) p) (EuclideanSpace.single i 1) -
          spatialFDerivL u p (EuclideanSpace.single i 1)) := by
    simp [embP, smul_eq_mul]
  have h0_dq : embP (diffQuotParabolic h v u) p =
      h⁻¹ * (u (slabSpaceMap (· + h • v) p) - u p) := by
    simp [embP, smul_eq_mul]
  rw [ht_dq, h0_dq]
  simp_rw [h2_dq, h1_dq]
  have hcoe_add : (⇑(IsometryEquiv.addRight (h • v)) : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      (· + h • v) := funext (IsometryEquiv.addRight_apply (h • v))
  simp only [embH, d2u, d1u, d0u, HolderSpace.add_apply, eval_finset_sum_holder,
    HolderSpace.mul_apply, HolderSpace.inclusionL_apply, HolderSpace.diffQuotHolder_apply,
    HolderSpace.slabSpaceIsometryEquivLIE_apply, hcoe_add,
    HolderSpace.compLeftL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    spatialFDerivHolderL_apply, valueHolderL_apply, smul_eq_mul]
  let p1 := slabSpaceMap (· + h • v) p
  let A1 (i j : ι) : ℝ := a i j p1
  let A0 (i j : ι) : ℝ := a i j p
  let U21 (i j : ι) : ℝ :=
    spatialSecondFDerivL u p1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let U20 (i j : ι) : ℝ :=
    spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let B1 (i : ι) : ℝ := b i p1
  let B0 (i : ι) : ℝ := b i p
  let U11 (i : ι) : ℝ := spatialFDerivL u p1 (EuclideanSpace.single i 1)
  let U10 (i : ι) : ℝ := spatialFDerivL u p (EuclideanSpace.single i 1)
  have hdiff : h⁻¹ * (f p1 - f p) =
      h⁻¹ * ((timeDerivL u p1 - (∑ i, ∑ j, A1 i j * U21 i j + ∑ i, B1 i * U11 i + c p1 * u p1)) -
        (timeDerivL u p - (∑ i, ∑ j, A0 i j * U20 i j + ∑ i, B0 i * U10 i + c p * u p))) := by
    rw [hp1, hp0]
  change h⁻¹ * (timeDerivL u p1 - timeDerivL u p) -
      (∑ i, ∑ j, A0 i j * (h⁻¹ * (U21 i j - U20 i j)) +
        ∑ i, B0 i * (h⁻¹ * (U11 i - U10 i)) + c p * (h⁻¹ * (u p1 - u p))) =
    h⁻¹ * (f p1 - f p) +
      ∑ i, ∑ j, (h⁻¹ * (A1 i j - A0 i j)) * U21 i j +
      ∑ i, (h⁻¹ * (B1 i - B0 i)) * U11 i +
      (h⁻¹ * (c p1 - c p)) * u p1
  rw [hdiff]
  have hsum2 : ∑ i : ι, ∑ j : ι, (h⁻¹ * (A1 i j - A0 i j)) * U21 i j +
      ∑ i : ι, ∑ j : ι, A0 i j * (h⁻¹ * (U21 i j - U20 i j)) =
      h⁻¹ * (∑ i : ι, ∑ j : ι, A1 i j * U21 i j - ∑ i : ι, ∑ j : ι, A0 i j * U20 i j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum1 : ∑ i : ι, (h⁻¹ * (B1 i - B0 i)) * U11 i +
      ∑ i : ι, B0 i * (h⁻¹ * (U11 i - U10 i)) =
      h⁻¹ * (∑ i : ι, B1 i * U11 i - ∑ i : ι, B0 i * U10 i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have halg (t1 t0 s21 s20 s11 s10 a2da a2dq b1db b1dq c1 c0 u1 u0 : ℝ)
      (h2 : a2da + a2dq = h⁻¹ * (s21 - s20)) (h1 : b1db + b1dq = h⁻¹ * (s11 - s10)) :
      h⁻¹ * (t1 - t0) - (a2dq + b1dq + c0 * (h⁻¹ * (u1 - u0))) =
        h⁻¹ * ((t1 - (s21 + s11 + c1 * u1)) - (t0 - (s20 + s10 + c0 * u0))) +
          a2da + b1db + h⁻¹ * (c1 - c0) * u1 := by
    linear_combination -h2 - h1
  exact halg (timeDerivL u p1) (timeDerivL u p)
    (∑ i, ∑ j, A1 i j * U21 i j) (∑ i, ∑ j, A0 i j * U20 i j)
    (∑ i, B1 i * U11 i) (∑ i, B0 i * U10 i)
    (∑ i, ∑ j, (h⁻¹ * (A1 i j - A0 i j)) * U21 i j)
    (∑ i, ∑ j, A0 i j * (h⁻¹ * (U21 i j - U20 i j)))
    (∑ i, (h⁻¹ * (B1 i - B0 i)) * U11 i)
    (∑ i, B0 i * (h⁻¹ * (U11 i - U10 i)))
    (c p1) (c p) (u p1) (u p) hsum2 hsum1

/-- **Linear parabolic difference-quotient bootstrap**: if `u ∈ ParabolicC2HolderSpace α` solves
`euclideanParabolicOperatorL a b c u = f` with uniformly elliptic `a`, and if in direction `v` the
coefficients `a, b, c`, forcing `f`, and initial trace `u(·, t₀)` admit directional derivatives in
`HolderSpace α` / `CkHolderSpace 2 α`, then the directional derivative `p ↦ spatialFDerivL u p v`
belongs to `ParabolicC2HolderSpace β` (`0 < β < α < 1`) and solves the differentiated parabolic
equation. -/
theorem exists_spatialFDeriv_mem_parabolicC2HolderSpace (hβ : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (a da : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b db : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c dc f df : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (hpde : euclideanParabolicOperatorL hα1.le a b c u = f)
    (v : EuclideanSpace ℝ ι)
    (hda : ∀ i j (t : Icc t₀ t₁) (x : EuclideanSpace ℝ ι),
      HasDerivAt (fun s : ℝ ↦ a i j (slabMk (x + s • v) t)) (da i j (slabMk x t)) 0)
    (hdb : ∀ i (t : Icc t₀ t₁) (x : EuclideanSpace ℝ ι),
      HasDerivAt (fun s : ℝ ↦ b i (slabMk (x + s • v) t)) (db i (slabMk x t)) 0)
    (hdc : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ ι),
      HasDerivAt (fun s : ℝ ↦ c (slabMk (x + s • v) t)) (dc (slabMk x t)) 0)
    (hdf : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ ι),
      HasDerivAt (fun s : ℝ ↦ f (slabMk (x + s • v) t)) (df (slabMk x t)) 0)
    (dg : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    (hdg : Tendsto (fun h : ℝ ↦ CkHolderSpace.inclusionL hβα.le
      (CkHolderSpace.diffQuotCk h v (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u))) (𝓝[≠] 0)
      (𝓝 (CkHolderSpace.inclusionL hβα.le dg))) :
    ∃ du : ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ ht,
      (∀ p, du p = spatialFDerivL u p v) ∧
      spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ du = CkHolderSpace.inclusionL hβα.le dg ∧
      ∀ p, euclideanParabolicOperatorL (hβα.trans hα1).le
        (fun i j ↦ HolderSpace.inclusionL hβα.le (a i j))
        (fun i ↦ HolderSpace.inclusionL hβα.le (b i))
        (HolderSpace.inclusionL hβα.le c) du p =
        df p + ∑ i, ∑ j, da i j p * spatialSecondFDerivL u p
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, db i p * spatialFDerivL u p (EuclideanSpace.single i 1) + dc p * u p := by
  have hβ1 : β < 1 := hβα.trans hα1
  let embH := HolderSpace.inclusionL (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁) (Y := ℝ) hβα.le
  let embP := embedL (E := EuclideanSpace ℝ ι) (F := ℝ) (hab := ht) hβα.le
  let embC := CkHolderSpace.inclusionL (k := 2) (E := EuclideanSpace ℝ ι) (F := ℝ) hβα.le
  let aβ := fun i j ↦ embH (a i j)
  let bβ := fun i ↦ embH (b i)
  let cβ := embH c
  have haβ_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ aβ i j p).toQuadraticForm' ξ := by
    simpa [aβ, embH] using ha_low
  let Φ := euclideanCauchyDataCLE ht hβ hβ1 aβ bβ cβ hlam haβ_low
  let d2u (i j : ι) : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    HolderSpace.compLeftL
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) (EuclideanSpace.single i 1)))
      (spatialSecondFDerivL u)
  let d1u (i : ι) : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1.le u)
  let d0u : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ := valueHolderL hα1.le u
  let rhsH (h : ℝ) : HolderSpace β (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    embH (HolderSpace.diffQuotHolder h v f) +
      ∑ i, ∑ j, embH (HolderSpace.diffQuotHolder h v (a i j)) *
        embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) (d2u i j)) +
      ∑ i, embH (HolderSpace.diffQuotHolder h v (b i)) *
        embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) (d1u i)) +
      embH (HolderSpace.diffQuotHolder h v c) *
        embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) d0u)
  let rhsLim : HolderSpace β (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
    embH df + ∑ i, ∑ j, embH (da i j) * embH (d2u i j) +
      ∑ i, embH (db i) * embH (d1u i) + embH dc * embH d0u
  have hpde_dq (h : ℝ) :
      euclideanParabolicOperatorL hβ1.le aβ bβ cβ (embP (diffQuotParabolic h v u)) = rhsH h :=
    diffQuotParabolic_pde_aux hβα hα1 a b c f u hpde v h
  have htr_tend (w : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
      Tendsto (fun h : ℝ ↦
          embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) w))
        (𝓝[≠] 0) (𝓝 (embH w)) := by
    have hsm : Tendsto (fun h : ℝ ↦ h • v) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ h • v) := continuous_id.smul continuous_const
      simpa using hc.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
    exact (HolderSpace.tendsto_inclusionL_slabSpaceIsometryEquivLIE_addRight hβα w).comp hsm
  have hrhs_tend : Tendsto rhsH (𝓝[≠] 0) (𝓝 rhsLim) := by
    have hf_t := HolderSpace.tendsto_inclusionL_diffQuotHolder hβα v f df hdf
    have hc_t := (HolderSpace.tendsto_inclusionL_diffQuotHolder hβα v c dc hdc).mul (htr_tend d0u)
    have hb_t : Tendsto (fun h : ℝ ↦ ∑ i, embH (HolderSpace.diffQuotHolder h v (b i)) *
        embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) (d1u i)))
        (𝓝[≠] 0) (𝓝 (∑ i, embH (db i) * embH (d1u i))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        (HolderSpace.tendsto_inclusionL_diffQuotHolder hβα v (b i) (db i) (hdb i)).mul
          (htr_tend (d1u i))
    have ha_t : Tendsto (fun h : ℝ ↦ ∑ i, ∑ j, embH (HolderSpace.diffQuotHolder h v (a i j)) *
        embH (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • v)) (d2u i j)))
        (𝓝[≠] 0) (𝓝 (∑ i, ∑ j, embH (da i j) * embH (d2u i j))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        (HolderSpace.tendsto_inclusionL_diffQuotHolder hβα v (a i j) (da i j) (hda i j)).mul
          (htr_tend (d2u i j))
    exact ((hf_t.add ha_t).add hb_t).add hc_t
  let du : ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ ht := Φ.symm (rhsLim, embC dg)
  have hdu_tend : Tendsto (fun h : ℝ ↦ embP (diffQuotParabolic h v u)) (𝓝[≠] 0) (𝓝 du) := by
    have hpair : Tendsto (fun h : ℝ ↦
        (rhsH h, embC (CkHolderSpace.diffQuotCk h v
          (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u)))) (𝓝[≠] 0) (𝓝 (rhsLim, embC dg)) :=
      hrhs_tend.prodMk_nhds hdg
    have hsymm := (Φ.symm.continuous.tendsto (rhsLim, embC dg)).comp hpair
    refine hsymm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    exact (euclideanCauchyDataCLE_symm_eq_iff ht hβ hβ1 aβ bβ cβ hlam haβ_low _ _ _).mpr
      ⟨hpde_dq h, by rw [spatialTrace_embedL, spatialTrace_diffQuotParabolic]⟩
  have hdu_eq : euclideanParabolicOperatorL hβ1.le aβ bβ cβ du = rhsLim ∧
      spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ du = embC dg :=
    (euclideanCauchyDataCLE_symm_eq_iff ht hβ hβ1 aβ bβ cβ hlam haβ_low _ _ _).mp rfl
  refine ⟨du, fun p ↦ ?_, hdu_eq.2, fun p ↦ ?_⟩
  · have heval : Continuous (fun w : ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ ht ↦ w p) :=
      ((BoundedContinuousFunction.evalCLM ℝ p).comp valueL).continuous
    have hlim1 : Tendsto (fun h : ℝ ↦ embP (diffQuotParabolic h v u) p) (𝓝[≠] 0) (𝓝 (du p)) :=
      (heval.tendsto du).comp hdu_tend
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hderiv_v : HasDerivAt (fun s : ℝ ↦ u (slabMk (x + s • v) t))
        (spatialFDerivL u (slabMk x t) v) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hfx : HasFDerivAt (fun y ↦ u (slabMk y t)) (spatialFDerivL u (slabMk x t))
          (x + (0 : ℝ) • v) := by
        simpa using u.hasSpatialFDerivAt t x
      exact hfx.comp_hasDerivAt (0 : ℝ) hline
    have hlim2 : Tendsto (fun h : ℝ ↦ embP (diffQuotParabolic h v u) (slabMk x t)) (𝓝[≠] 0)
        (𝓝 (spatialFDerivL u (slabMk x t) v)) := by
      have hslope := hderiv_v.tendsto_slope_zero
      refine hslope.congr fun h ↦ ?_
      simp [embP, smul_eq_mul]
    exact tendsto_nhds_unique hlim1 hlim2
  · have h := congrArg (fun g : HolderSpace β _ ℝ ↦ g p) hdu_eq.1
    change _ = rhsLim p at h
    rw [h]
    dsimp only [rhsLim]
    rw [HolderSpace.add_apply, HolderSpace.add_apply, HolderSpace.add_apply,
      HolderSpace.mul_apply, HolderSpace.inclusionL_apply, HolderSpace.inclusionL_apply,
      HolderSpace.inclusionL_apply, eval_finset_sum_holder, eval_finset_sum_holder]
    have hd2 (i j : ι) : d2u i j p =
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      dsimp only [d2u]
      rw [HolderSpace.compLeftL_apply]
      rfl
    have hd1 (i : ι) : d1u i p = spatialFDerivL u p (EuclideanSpace.single i 1) := by
      dsimp only [d1u]
      rw [HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply,
        spatialFDerivHolderL_apply]
    have hd0 : d0u p = u p := valueHolderL_apply hα1.le u p
    rw [hd0]
    congr 1
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_finset_sum_holder]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [HolderSpace.mul_apply, HolderSpace.inclusionL_apply, HolderSpace.inclusionL_apply, hd2]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [HolderSpace.mul_apply, HolderSpace.inclusionL_apply, HolderSpace.inclusionL_apply, hd1]

end LinearBootstrap

end ParabolicC2HolderSpace

end TauCeti
