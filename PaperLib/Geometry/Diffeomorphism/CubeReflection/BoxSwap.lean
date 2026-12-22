/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Calculus.DacorognaMoser
import PaperLib.Geometry.Diffeomorphism.EuclideanGluing
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# Box-Swapping Volume-Preserving Diffeomorphisms and Path-Connected Complements

This module constructs smooth compactly supported volume-preserving diffeomorphisms on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) that swap two symmetric interior sub-boxes by exact vertical
translation, together with the reusable convex-contraction, Dacorogna–Moser determinant-correction,
and path-connectedness infrastructure used in the Goldstein–Hajłasz cube reflection theorem.

## Main declarations

* `EuclideanSpace.CubeReflection.unitCube`, `EuclideanSpace.box`, `EuclideanSpace.lastIdx`:
  canonical closed unit
  cube, general closed coordinate boxes, and last-coordinate index on `EuclideanSpace ℝ (Fin n)`.
* `EuclideanSpace.exists_diffeomorph_contract_compact_convex`: smooth compactly supported radial
  contraction flow scaling a compact convex set around an interior point inside an open domain.
* `EuclideanSpace.measurePreserving_of_contDiff_det_eq_one`,
  `EuclideanSpace.exists_diffeomorph_det_eq_one_of_volume_image_eq`: Lebesgue volume preservation
  from unit Jacobian determinant and Dacorogna–Moser unit-determinant correction on bounded
  connected open sets.
* `EuclideanSpace.isPathConnected_sdiff_of_compact_shell`,
  `EuclideanSpace.isPathConnected_sdiff_finset_closedBox`,
  `EuclideanSpace.isPathConnected_ball_sdiff_closedBall`: path-connectedness of open domains
  after removing finitely many disjoint closed boxes or a closed ball when `n ≥ 2`.
* `EuclideanSpace.exists_measurePreserving_diffeomorph_swap_boxes`,
  `EuclideanSpace.exists_measurePreserving_diffeomorph_swap_box_halves`: `C^∞` volume-preserving
  diffeomorphisms fixing the complement of a compact interior subset and swapping two symmetric
  vertical sub-boxes by pure translation.

## References

* Jack M. Buckingham, Ivo Couckuyt, Juergen Branke, *Maximizing Reliability with Bayesian
  Optimization*, arXiv:2602.02432 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace EuclideanSpace

/-! ### 1. Unit Cube and Coordinate Boxes -/

section Boxes

/-- Closed coordinate box `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin n)`. -/
def box {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (a i) (b i)}

theorem box_def {n : ℕ} (a b : Fin n → ℝ) :
    box a b = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (a i) (b i)} := rfl

@[simp, grind =]
theorem mem_box {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ box a b ↔ ∀ i : Fin n, x i ∈ Icc (a i) (b i) := Iff.rfl

theorem isCompact_box {n : ℕ} (a b : Fin n → ℝ) : IsCompact (box a b) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  have hpre : box a b = e ⁻¹' (Set.pi univ fun i : Fin n ↦ Icc (a i) (b i)) := by
    ext x; exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  rw [hpre]; exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem isClosed_box {n : ℕ} (a b : Fin n → ℝ) : IsClosed (box a b) :=
  (isCompact_box a b).isClosed

theorem convex_box {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (box a b) := fun _ hx _ hy _ _ ha hb hab i ↦
  convex_Icc (a i) (b i) (hx i) (hy i) ha hb hab

theorem interior_box {n : ℕ} (a b : Fin n → ℝ) :
    interior (box a b) = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Ioo (a i) (b i)} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  have hpre : box a b = e ⁻¹' (Set.pi univ fun i : Fin n ↦ Icc (a i) (b i)) := by
    ext x; exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  rw [hpre, ← e.preimage_interior, interior_pi_set finite_univ]
  ext x; simp only [mem_preimage, mem_univ_pi, interior_Icc, mem_Ioo, mem_ofPred_eq]; rfl

@[simp, grind =]
theorem mem_interior_box {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (box a b) ↔ ∀ i : Fin n, x i ∈ Ioo (a i) (b i) := by rw [interior_box]; rfl

theorem convex_interior_box {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (interior (box a b)) :=
  (convex_box a b).interior

theorem isPathConnected_interior_box {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsPathConnected (interior (box a b)) :=
  (convex_interior_box a b).isPathConnected ⟨WithLp.toLp 2 (fun i ↦ (a i + b i) / 2),
    mem_interior_box.mpr fun i ↦ ⟨by linarith [hab i], by linarith [hab i]⟩⟩

theorem volume_box {n : ℕ} (a b : Fin n → ℝ) :
    volume (box a b) = ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' box a b =
      Set.pi univ (fun i : Fin n ↦ Icc (a i) (b i)) := by
    ext y; exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    ((isClosed_box a b).measurableSet.nullMeasurableSet), hpre, volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ Real.volume_Icc

namespace CubeReflection

/-- The closed unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}

theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

theorem unitCube_eq_box (n : ℕ) : unitCube n = box (fun _ : Fin n ↦ 0) (fun _ ↦ 1) := rfl

theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) :=
  unitCube_eq_box n ▸ isCompact_box _ _

theorem isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) :=
  (isCompact_unitCube n).isClosed

theorem interior_unitCube (n : ℕ) :
    interior (unitCube n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} :=
  unitCube_eq_box n ▸ interior_box _ _

@[simp, grind =]
theorem mem_interior_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (unitCube n) ↔ ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1 := by rw [interior_unitCube]; rfl

theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  rw [unitCube_eq_box, volume_box]; simp

end CubeReflection

/-- The last coordinate index `⟨n - 1, _⟩` in `Fin n` when `1 ≤ n`. -/
def lastIdx (n : ℕ) (hn : 1 ≤ n) : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

theorem lastIdx_def (n : ℕ) (hn : 1 ≤ n) :
    lastIdx n hn = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := rfl

@[simp]
theorem val_lastIdx (n : ℕ) (hn : 1 ≤ n) : (lastIdx n hn : ℕ) = n - 1 := rfl

end Boxes

/-! ### 2. Convex Contraction Flows and Dacorogna–Moser Correction -/

section FlowAndCorrection

private def flowOfLipschitzDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v)
    (t : ℝ) : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun := TauCeti.flowOfLipschitz v hv t
  invFun := TauCeti.flowOfLipschitz v hv (-t)
  left_inv x := by
    rw [← (TauCeti.flowOfLipschitz v hv).map_add, neg_add_cancel, Flow.map_zero_apply]
  right_inv x := by
    rw [← (TauCeti.flowOfLipschitz v hv).map_add, add_neg_cancel, Flow.map_zero_apply]
  contMDiff_toFun := contMDiff_iff_contDiff.2 <| contDiff_infty.2 fun m ↦
    (TauCeti.contDiff_flowOfLipschitz_apply m v hv
      (hvs.of_le (by exact_mod_cast le_top)) t).of_le (by exact_mod_cast Nat.le_succ m)
  contMDiff_invFun := contMDiff_iff_contDiff.2 <| contDiff_infty.2 fun m ↦
    (TauCeti.contDiff_flowOfLipschitz_apply m v hv
      (hvs.of_le (by exact_mod_cast le_top)) (-t)).of_le (by exact_mod_cast Nat.le_succ m)

/-- **Smooth compactly supported radial contraction flow**: given a compact convex set `C`
contained in an open set `U ⊆ EuclideanSpace ℝ (Fin n)`, a center `c ∈ C`, and a contraction
exponent `t ≤ 0`, there exist a compact set `K ⊆ U` and a `C^∞` diffeomorphism `Υ` of
`EuclideanSpace ℝ (Fin n)` equal to `id` outside `K` and satisfying
`Υ x = c + Real.exp t • (x - c)` for all `x ∈ C`. -/
theorem exists_diffeomorph_contract_compact_convex {n : ℕ}
    {C U : Set (EuclideanSpace ℝ (Fin n))} (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hU_open : IsOpen U) (hCU : C ⊆ U) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ C)
    {t : ℝ} (ht : t ≤ 0) :
    ∃ K ⊆ U, IsCompact K ∧
      ∃ Υ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, Υ x = x) ∧ (∀ x ∈ C, Υ x = c + Real.exp t • (x - c)) := by
  obtain ⟨ψ, hψ_smooth, _, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
    hC_cpt.exists_contDiff_cutoff hU_open hCU
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (t * ψ x) • (x - c)
  have hv_smooth : ContDiff ℝ ∞ v :=
    (contDiff_const.mul hψ_smooth).smul (contDiff_id.sub contDiff_const)
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun x hx ↦
      subset_tsupport ψ (fun h ↦ hx (by simp [v, h]))
  obtain ⟨L, hv_lip⟩ := hv_smooth.lipschitzWith_of_hasCompactSupport hv_supp (by simp)
  refine ⟨tsupport ψ, hψ_tsupp, hψ_cpt.isCompact, flowOfLipschitzDiffeomorph hv_lip hv_smooth 1,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    exact (TauCeti.forall_flowOfLipschitz_eq_self_iff hv_lip x).mpr (by simp [v, hψx]) 1
  · let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ c + Real.exp (τ * t) • (x - c)
    have hγ_mem : ∀ τ ∈ uIcc (0 : ℝ) 1, γ τ ∈ C := fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      have h0 : 0 ≤ Real.exp (τ * t) := (Real.exp_pos _).le
      have h1 : Real.exp (τ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ.1 ht)
      have heq : γ τ = (1 - Real.exp (τ * t)) • c + Real.exp (τ * t) • x := by
        dsimp only [γ]; module
      rw [heq]
      exact hC_conv hc hx (sub_nonneg.mpr h1) h0 (by ring)
    have hγ_deriv : IsIntegralCurveOn γ (fun _ y ↦ v y) (uIcc 0 1) := fun τ hτ ↦ by
      have hψγ : ψ (γ τ) = 1 := interior_subset (hψ_one (hγ_mem τ hτ))
      have hvγ : v (γ τ) = (t * Real.exp (τ * t)) • (x - c) := by
        simp only [v, hψγ, mul_one, γ, add_sub_cancel_left, smul_smul]
      have hs : HasDerivAt (fun s : ℝ ↦ Real.exp (s * t)) (t * Real.exp (τ * t)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).mul_const t).exp
      dsimp only
      rw [hvγ]
      exact ((hs.smul_const (x - c)).const_add c :
        HasDerivAt γ ((t * Real.exp (τ * t)) • (x - c)) τ).hasDerivWithinAt
    have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv_lip hγ_deriv le_rfl
    change (TauCeti.flowOfLipschitz v hv_lip).toFun 1 x = c + Real.exp t • (x - c)
    rw [← show γ 0 = x by simp [γ], ← hflow]
    simp [γ]

/-- Every `C¹` homeomorphism of `EuclideanSpace ℝ (Fin n)` with Jacobian determinant `1`
everywhere preserves Lebesgue volume. -/
theorem measurePreserving_of_contDiff_det_eq_one {n : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hΨ_diff : Differentiable ℝ Ψ)
    (hΨ_det : ∀ x, LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) :
    MeasurePreserving Ψ volume volume := by
  refine ⟨Ψ.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Ψ.continuous.measurable hs]
  have hpre_meas : MeasurableSet (Ψ ⁻¹' s) := hs.preimage Ψ.continuous.measurable
  have him : Ψ '' (Ψ ⁻¹' s) = s := Ψ.surjective.image_preimage s
  have hlin := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hpre_meas
    (fun x _ ↦ (hΨ_diff x).hasFDerivAt.hasFDerivWithinAt) Ψ.injective.injOn (fun _ ↦ 1)
  rw [him] at hlin
  simp only [setLIntegral_one] at hlin
  rw [hlin]
  calc volume (Ψ ⁻¹' s)
      = ∫⁻ _ in Ψ ⁻¹' s, (1 : ℝ≥0∞) := (setLIntegral_one (Ψ ⁻¹' s)).symm
    _ = ∫⁻ x in Ψ ⁻¹' s, ENNReal.ofReal |(fderiv ℝ Ψ x).det| * 1 :=
        setLIntegral_congr_fun hpre_meas fun x _ ↦ by
          have hdet : (fderiv ℝ Ψ x).det = 1 := hΨ_det x
          simp [hdet]

/-- For a `C^∞` diffeomorphism `Φ₀` of `EuclideanSpace ℝ (Fin n)` whose Jacobian determinant is
positive on a bounded connected open set `Ω`, equal to `1` outside `Ω` and near `∂Ω`, and such
that `volume (Φ₀ '' Ω) = volume Ω`, Dacorogna–Moser produces a compactly supported `C^∞` correction
inside `Ω` yielding a `C^∞` diffeomorphism `Ψ` agreeing with `Φ₀` outside a compact subset of `Ω`
with `det DΨ ≡ 1` everywhere. -/
theorem exists_diffeomorph_det_eq_one_of_volume_image_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsPreconnected Ω)
    (Φ₀ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n))
    (hΦ₀_pos : ∀ x ∈ Ω, 0 < LinearMap.det (fderiv ℝ Φ₀ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))
    (hΦ₀_one_in : ∃ K₀ ⊆ Ω, IsCompact K₀ ∧
      ∀ x ∈ Ω \ K₀, LinearMap.det (fderiv ℝ Φ₀ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1)
    (hΦ₀_one_out : ∀ x ∉ Ω, LinearMap.det (fderiv ℝ Φ₀ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1)
    (hΦ₀_vol : volume (Φ₀ '' Ω) = volume Ω) :
    ∃ K ⊆ Ω, IsCompact K ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, Ψ x = Φ₀ x) ∧
        ∀ x, LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let f : E → ℝ := fun x ↦ LinearMap.det (fderiv ℝ Φ₀ x : E →ₗ[ℝ] E)
  have hΦ₀_cd : ContDiff ℝ ∞ Φ₀ := contMDiff_iff_contDiff.mp Φ₀.contMDiff
  have hf_smooth : ContDiffOn ℝ ∞ f Ω :=
    (ContinuousLinearMap.contDiff_det.comp (hΦ₀_cd.fderiv_right (m := ∞) (by simp))).contDiffOn
  have hf_int : ∫ x in Ω, f x = volume.real Ω := by
    have him := integral_image_eq_integral_abs_det_fderiv_smul volume hΩ.measurableSet
      (fun x _ ↦ (hΦ₀_cd.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      Φ₀.injective.injOn (fun _ ↦ (1 : ℝ))
    have hcongr : ∫ x in Ω, |(fderiv ℝ Φ₀ x).det| • (1 : ℝ) = ∫ x in Ω, f x :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
        rw [smul_eq_mul, mul_one]
        exact abs_of_pos (hΦ₀_pos x hx)
    rw [hcongr] at him
    rw [← him, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hΦ₀_vol]; rfl
  obtain ⟨K, hKΩ, hKc, Θ, hΘ_out, hΘ_img, hΘ_det⟩ :=
    exists_diffeomorph_det_fderiv_eq hΩ hΩb hΩc hf_smooth hΦ₀_pos hΦ₀_one_in hf_int
  let Ψ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := Φ₀ * Θ⁻¹
  have hΘ_inv_out : ∀ x ∉ K, Θ.symm x = x := fun x hx ↦ by
    by_cases hmem : Θ.symm x ∈ K
    · exact Θ.injective ((Θ.apply_symm_apply x).trans (hΘ_out x hx).symm)
    · exact ((Θ.apply_symm_apply x).symm.trans (hΘ_out (Θ.symm x) hmem)).symm
  refine ⟨K, hKΩ, hKc, Ψ, fun x hx ↦ ?_, fun y ↦ ?_⟩
  · change Φ₀ (Θ.symm x) = Φ₀ x
    rw [hΘ_inv_out x hx]
  · change LinearMap.det (fderiv ℝ (Φ₀ ∘ Θ.symm) y : E →ₗ[ℝ] E) = 1
    have hΘ_cd : ContDiff ℝ ∞ Θ := contMDiff_iff_contDiff.mp Θ.contMDiff
    have hΘinv_cd : ContDiff ℝ ∞ Θ.symm := contMDiff_iff_contDiff.mp Θ.symm.contMDiff
    have hdiff_inv : DifferentiableAt ℝ Θ.symm y := (hΘinv_cd.differentiable (by simp)) y
    have hcomp_fd := fderiv_comp y ((hΦ₀_cd.differentiable (by simp)) (Θ.symm y)) hdiff_inv
    rw [hcomp_fd, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    have hinv_id : fderiv ℝ Θ (Θ.symm y) ∘L fderiv ℝ Θ.symm y = ContinuousLinearMap.id ℝ E := by
      have h1 : fderiv ℝ (Θ ∘ Θ.symm) y = fderiv ℝ Θ (Θ.symm y) ∘L fderiv ℝ Θ.symm y :=
        fderiv_comp y ((hΘ_cd.differentiable (by simp)) (Θ.symm y)) hdiff_inv
      have h2 : Θ ∘ Θ.symm = id := funext Θ.apply_symm_apply
      rw [h2, fderiv_id] at h1
      exact h1.symm
    have hdet_inv : LinearMap.det (fderiv ℝ Θ (Θ.symm y) : E →ₗ[ℝ] E) *
        LinearMap.det (fderiv ℝ Θ.symm y : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, hinv_id]
      exact LinearMap.det_id
    by_cases hyΩ : y ∈ Ω
    · have hxΩ : Θ.symm y ∈ Ω := by
        obtain ⟨x, hx, hxy⟩ := hΘ_img ▸ hyΩ
        rwa [← hxy, Θ.symm_apply_apply]
      have hdetΘ : LinearMap.det (fderiv ℝ Θ (Θ.symm y) : E →ₗ[ℝ] E) = f (Θ.symm y) :=
        hΘ_det (Θ.symm y) hxΩ
      have hmul : LinearMap.det (fderiv ℝ Φ₀ (Θ.symm y) : E →ₗ[ℝ] E) *
          LinearMap.det (fderiv ℝ Θ.symm y : E →ₗ[ℝ] E) =
          LinearMap.det (fderiv ℝ Θ (Θ.symm y) : E →ₗ[ℝ] E) *
          LinearMap.det (fderiv ℝ Θ.symm y : E →ₗ[ℝ] E) := by
        rw [hdetΘ]
      exact hmul.trans hdet_inv
    · have hyK : y ∉ K := fun h ↦ hyΩ (hKΩ h)
      have hev : Θ.symm =ᶠ[𝓝 y] id :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hyK) hΘ_inv_out
      rw [hΘ_inv_out y hyK, hΦ₀_one_out y hyΩ, hev.fderiv_eq, fderiv_id]
      simp [LinearMap.det_id]

end FlowAndCorrection

/-! ### 3. Path-Connectedness of Complements (`n ≥ 2`) -/

section ConnectedComplements

/-- Removing a compact set `B` from a path-connected open set `U ⊆ E` preserves path-connectedness
provided `B` has an open neighborhood `W ⊆ U` such that `W \ B` is nonempty and path-connected. -/
theorem isPathConnected_sdiff_of_compact_shell {E : Type*} [MetricSpace E]
    {U B W : Set E} (hU_pc : IsPathConnected U) (hB_cpt : IsCompact B)
    (hBW : B ⊆ W) (hW_open : IsOpen W) (hWU : W ⊆ U)
    (hWB_pc : IsPathConnected (W \ B)) :
    IsPathConnected (U \ B) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hWB_pc.nonempty
  have hz₀_mem : z₀ ∈ U \ B := ⟨hWU hz₀.1, hz₀.2⟩
  refine ⟨z₀, hz₀_mem, fun y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hU_pc.joinedIn z₀ hz₀_mem.1 y hy.1
  let g : ℝ → E := γ.extend
  have hg_cont : Continuous g := γ.continuous_extend
  have hg_extend_eq : ∀ t : ℝ, (ht : t ∈ Icc (0 : ℝ) 1) → g t = γ ⟨t, ht⟩ := fun t ht ↦ by
    change γ (projIcc 0 1 zero_le_one t) = γ ⟨t, ht⟩
    rw [projIcc_of_mem zero_le_one ht]
  have hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ U := fun t ht ↦ by
    rw [hg_extend_eq t ht]
    exact hγ ⟨t, ht⟩
  by_cases hhit : ∃ t ∈ Icc (0 : ℝ) 1, g t ∈ B
  · let S : Set ℝ := Icc (0 : ℝ) 1 ∩ g ⁻¹' B
    have hS_ne : S.Nonempty := hhit
    have hS_closed : IsClosed S := isClosed_Icc.inter (hB_cpt.isClosed.preimage hg_cont)
    have hS_bddB : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hS_bddA : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    let t₁ : ℝ := sInf S
    let t₂ : ℝ := sSup S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bddB
    have ht₂_mem : t₂ ∈ S := hS_closed.csSup_mem hS_ne hS_bddA
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
      have hg0 : g 0 ∈ B := by rw [h]; exact ht₁_mem.2
      simp only [g, Path.extend_zero] at hg0
      exact hz₀_mem.2 hg0
    have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂_mem.1.2 fun h ↦ by
      have hg1 : g 1 ∈ B := by rw [← h]; exact ht₂_mem.2
      simp only [g, Path.extend_one] at hg1
      exact hy.2 hg1
    have hpre_W : g ⁻¹' W ∈ 𝓝 t₁ :=
      hg_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds (hBW ht₁_mem.2))
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_W
    let s₁ : ℝ := max 0 (t₁ - min (δ₁ / 2) (t₁ / 2))
    have hs₁_lt : s₁ < t₁ := max_lt ht₁_pos (by linarith [lt_min (half_pos hδ₁) (half_pos ht₁_pos)])
    have hs₁_nonneg : 0 ≤ s₁ := le_max_left _ _
    have hs₁_Icc : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁_nonneg, hs₁_lt.le.trans ht₁_mem.1.2⟩
    have hs₁_nB : g s₁ ∉ B := fun h ↦
      not_le_of_gt hs₁_lt (csInf_le hS_bddB ⟨hs₁_Icc, h⟩)
    have hs₁_W : g s₁ ∈ W := by
      refine hδ₁_sub ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hle : min (δ₁ / 2) (t₁ / 2) ≤ t₁ := (min_le_right _ _).trans (by linarith)
      have hs₁_eq : s₁ = t₁ - min (δ₁ / 2) (t₁ / 2) := max_eq_right (by linarith)
      have hmin : min (δ₁ / 2) (t₁ / 2) < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
      constructor <;> linarith [hs₁_eq, hmin, lt_min (half_pos hδ₁) (half_pos ht₁_pos)]
    have hpre_W₂ : g ⁻¹' W ∈ 𝓝 t₂ :=
      hg_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds (hBW ht₂_mem.2))
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hpre_W₂
    let s₂ : ℝ := min 1 (t₂ + min (δ₂ / 2) ((1 - t₂) / 2))
    have ht₂_lt_s₂ : t₂ < s₂ :=
      lt_min ht₂_lt (by linarith [lt_min (half_pos hδ₂) (half_pos (sub_pos.mpr ht₂_lt))])
    have hs₂_le : s₂ ≤ 1 := min_le_left _ _
    have hs₂_Icc : s₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂_mem.1.1.trans ht₂_lt_s₂.le, hs₂_le⟩
    have hs₂_nB : g s₂ ∉ B := fun h ↦
      not_le_of_gt ht₂_lt_s₂ (le_csSup hS_bddA ⟨hs₂_Icc, h⟩)
    have hs₂_W : g s₂ ∈ W := by
      refine hδ₂_sub ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hs₂_eq : s₂ = t₂ + min (δ₂ / 2) ((1 - t₂) / 2) :=
        min_eq_right (by linarith [min_le_right (δ₂ / 2) ((1 - t₂) / 2)])
      have hmin : min (δ₂ / 2) ((1 - t₂) / 2) < δ₂ := (min_le_left _ _).trans_lt (half_lt_self hδ₂)
      constructor <;> linarith [hs₂_eq, hmin, lt_min (half_pos hδ₂) (half_pos (sub_pos.mpr ht₂_lt))]
    have hjoin₁ : JoinedIn (U \ B) z₀ (g s₁) := by
      let p₁ : Path z₀ (g s₁) :=
        { toFun := fun t ↦ g ((t : ℝ) * s₁)
          continuous_toFun := hg_cont.comp (continuous_subtypeVal.mul continuous_const)
          source' := by simp [g]
          target' := by simp }
      refine ⟨p₁, fun t ↦ ?_⟩
      change g ((t : ℝ) * s₁) ∈ U \ B
      have ht_mem : (t : ℝ) * s₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg t.property.1 hs₁_nonneg,
            (mul_le_of_le_one_left hs₁_nonneg t.property.2).trans hs₁_Icc.2⟩
      refine ⟨hg_mem _ ht_mem, fun hB ↦ ?_⟩
      have hle : t₁ ≤ (t : ℝ) * s₁ := csInf_le hS_bddB ⟨ht_mem, hB⟩
      have hle2 : (t : ℝ) * s₁ ≤ s₁ := mul_le_of_le_one_left hs₁_nonneg t.property.2
      linarith
    have hjoin₂ : JoinedIn (U \ B) (g s₂) y := by
      let p₂ : Path (g s₂) y :=
        { toFun := fun t ↦ g (s₂ + (t : ℝ) * (1 - s₂))
          continuous_toFun :=
            hg_cont.comp (continuous_const.add (continuous_subtypeVal.mul continuous_const))
          source' := by simp
          target' := by simp [g] }
      refine ⟨p₂, fun t ↦ ?_⟩
      change g (s₂ + (t : ℝ) * (1 - s₂)) ∈ U \ B
      have h1_s₂ : 0 ≤ 1 - s₂ := sub_nonneg.mpr hs₂_le
      have ht_mem : s₂ + (t : ℝ) * (1 - s₂) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hs₂_Icc.1, mul_nonneg t.property.1 h1_s₂],
         by nlinarith [t.property.2, h1_s₂]⟩
      refine ⟨hg_mem _ ht_mem, fun hB ↦ ?_⟩
      have hle : s₂ + (t : ℝ) * (1 - s₂) ≤ t₂ := le_csSup hS_bddA ⟨ht_mem, hB⟩
      have hge : s₂ ≤ s₂ + (t : ℝ) * (1 - s₂) := by linarith [mul_nonneg t.property.1 h1_s₂]
      linarith
    have hjoin_mid : JoinedIn (U \ B) (g s₁) (g s₂) :=
      (hWB_pc.joinedIn (g s₁) ⟨hs₁_W, hs₁_nB⟩ (g s₂) ⟨hs₂_W, hs₂_nB⟩).mono
        (sdiff_subset_sdiff_left hWU)
    exact (hjoin₁.trans hjoin_mid).trans hjoin₂
  · push Not at hhit
    exact ⟨γ, fun t ↦ ⟨hγ t, by
      have := hhit (t : ℝ) t.property
      rwa [hg_extend_eq (t : ℝ) t.property] at this⟩⟩

private lemma isPathConnected_openBox_sdiff_closedBox {n : ℕ} (hn : 2 ≤ n)
    {a b u v : Fin n → ℝ} (hau : ∀ i, a i < u i) (huv : ∀ i, u i ≤ v i) (hvb : ∀ i, v i < b i) :
    IsPathConnected ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (a i) (b i)} \ box u v) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i, x i ∈ Ioo (a i) (b i)}
  let B : Set (EuclideanSpace ℝ (Fin n)) := box u v
  let lowSlab (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ W | x i < u i}
  let highSlab (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ W | v i < x i}
  have hlow_sub (i : Fin n) : lowSlab i ⊆ W \ B := fun x ⟨hxW, hxi⟩ ↦
    ⟨hxW, fun hxB ↦ (not_le_of_gt hxi) (hxB i).1⟩
  have hhigh_sub (i : Fin n) : highSlab i ⊆ W \ B := fun x ⟨hxW, hxi⟩ ↦
    ⟨hxW, fun hxB ↦ (not_le_of_gt hxi) (hxB i).2⟩
  have hlow_conv (i : Fin n) : Convex ℝ (lowSlab i) := by
    intro x hx y hy r s hr hs hrs
    refine ⟨fun j ↦ convex_Ioo (a j) (b j) (hx.1 j) (hy.1 j) hr hs hrs, ?_⟩
    exact convex_Iio (u i) hx.2 hy.2 hr hs hrs
  have hhigh_conv (i : Fin n) : Convex ℝ (highSlab i) := by
    intro x hx y hy r s hr hs hrs
    refine ⟨fun j ↦ convex_Ioo (a j) (b j) (hx.1 j) (hy.1 j) hr hs hrs, ?_⟩
    exact convex_Ioi (v i) hx.2 hy.2 hr hs hrs
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hval : i₀.val = i₁.val := congrArg Fin.val h
    simp [i₀, i₁] at hval
  let p_ll : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (a j + u j) / 2
  let p_lh : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j ↦ if j = i₀ then (a i₀ + u i₀) / 2 else (v j + b j) / 2
  let p_hh : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (v j + b j) / 2
  have hp_ll_W : p_ll ∈ W := fun j ↦ by
    simp only [p_ll]
    exact ⟨by linarith [hau j], by linarith [hau j, huv j, hvb j]⟩
  have hp_hh_W : p_hh ∈ W := fun j ↦ by
    simp only [p_hh]
    exact ⟨by linarith [hau j, huv j, hvb j], by linarith [hvb j]⟩
  have hp_lh_W : p_lh ∈ W := fun j ↦ by
    simp only [p_lh]
    split_ifs with hj
    · subst hj; exact ⟨by linarith [hau i₀], by linarith [hau i₀, huv i₀, hvb i₀]⟩
    · exact ⟨by linarith [hau j, huv j, hvb j], by linarith [hvb j]⟩
  have hmem_ll : p_ll ∈ lowSlab i₀ :=
    ⟨hp_ll_W, by simp only [p_ll]; linarith [hau i₀]⟩
  have hmem_lh₀ : p_lh ∈ lowSlab i₀ :=
    ⟨hp_lh_W, by simp only [p_lh, ↓reduceIte]; linarith [hau i₀]⟩
  have hmem_lh₁ : p_lh ∈ highSlab i₁ :=
    ⟨hp_lh_W, by simp only [p_lh, hi₀₁.symm, ↓reduceIte]; linarith [hvb i₁]⟩
  have hmem_hh₁ : p_hh ∈ highSlab i₁ :=
    ⟨hp_hh_W, by simp only [p_hh]; linarith [hvb i₁]⟩
  have hjoin_to_ll : ∀ z ∈ W \ B, JoinedIn (W \ B) z p_ll := fun z ⟨hzW, hzB⟩ ↦ by
    have hnot : ∃ i : Fin n, z i ∉ Icc (u i) (v i) := by
      by_contra h; push Not at h; exact hzB h
    obtain ⟨i, hi⟩ := hnot
    rcases not_and_or.mp hi with hi_lt | hi_gt
    · rw [not_le] at hi_lt
      have hzi : z ∈ lowSlab i := ⟨hzW, hi_lt⟩
      exact (((hlow_conv i).isPathConnected ⟨z, hzi⟩).joinedIn z hzi
        p_ll ⟨hp_ll_W, by simp only [p_ll]; linarith [hau i]⟩).mono (hlow_sub i)
    · rw [not_le] at hi_gt
      have hzi : z ∈ highSlab i := ⟨hzW, hi_gt⟩
      have hq_mem : p_hh ∈ highSlab i :=
        ⟨hp_hh_W, by simp only [p_hh]; linarith [hvb i]⟩
      have h1 := (((hhigh_conv i).isPathConnected ⟨z, hzi⟩).joinedIn z hzi p_hh hq_mem).mono
        (hhigh_sub i)
      have h2 := (((hhigh_conv i₁).isPathConnected ⟨p_hh, hmem_hh₁⟩).joinedIn
        p_hh hmem_hh₁ p_lh hmem_lh₁).mono (hhigh_sub i₁)
      have h3 := (((hlow_conv i₀).isPathConnected ⟨p_lh, hmem_lh₀⟩).joinedIn
        p_lh hmem_lh₀ p_ll hmem_ll).mono (hlow_sub i₀)
      exact (h1.trans h2).trans h3
  refine ⟨p_ll, ⟨hp_ll_W, fun h ↦ by
    have h1 := (h i₀).1
    simp only [p_ll] at h1
    linarith [hau i₀]⟩, fun y hy ↦ (hjoin_to_ll y hy).symm⟩

/-- Removing a finite union of pairwise disjoint closed coordinate boxes contained in an open
path-connected set `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) preserves path-connectedness. -/
theorem isPathConnected_sdiff_finset_closedBox {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_pc : IsPathConnected Ω)
    {ι : Type*} (s : Finset ι) (a b : ι → Fin n → ℝ)
    (hab : ∀ k ∈ s, ∀ i, a k i ≤ b k i)
    (hsub : ∀ k ∈ s, box (a k) (b k) ⊆ Ω)
    (hdisj : (s : Set ι).PairwiseDisjoint fun k ↦ box (a k) (b k)) :
    IsPathConnected (Ω \ ⋃ k ∈ s, box (a k) (b k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hΩ_pc
  | @insert k₀ s hk₀ ih =>
    have hab_s : ∀ k ∈ s, ∀ i, a k i ≤ b k i := fun k hk ↦ hab k (Finset.mem_insert_of_mem hk)
    have hsub_s : ∀ k ∈ s, box (a k) (b k) ⊆ Ω := fun k hk ↦ hsub k (Finset.mem_insert_of_mem hk)
    have hdisj_s : (s : Set ι).PairwiseDisjoint fun k ↦ box (a k) (b k) :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hU_pc := ih hab_s hsub_s hdisj_s
    let U : Set (EuclideanSpace ℝ (Fin n)) := Ω \ ⋃ k ∈ s, box (a k) (b k)
    have hU_closed_sub : IsClosed (⋃ k ∈ s, box (a k) (b k)) :=
      isClosed_biUnion_finset fun k _ ↦ isClosed_box (a k) (b k)
    have hU_open : IsOpen U := hΩ_open.sdiff hU_closed_sub
    have hB_U : box (a k₀) (b k₀) ⊆ U := by
      refine subset_sdiff.mpr ⟨hsub k₀ (Finset.mem_insert_self _ _), ?_⟩
      rw [disjoint_iUnion₂_right]
      intro k hk
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk)) (ne_of_mem_of_not_mem hk hk₀).symm
    have hex_margin : ∃ η > 0, {x : EuclideanSpace ℝ (Fin n) |
        ∀ i, x i ∈ Ioo (a k₀ i - η) (b k₀ i + η)} ⊆ U := by
      have hB_cpt : IsCompact (box (a k₀) (b k₀)) := isCompact_box _ _
      by_cases hU_compl : Uᶜ = ∅
      · refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
        by_contra hx; exact (hU_compl ▸ hx : x ∈ (∅ : Set _))
      · obtain ⟨r, hr_pos, hr_sub⟩ := hB_cpt.exists_thickening_subset_open hU_open hB_U
        have hstep_pos : 0 < r / (Real.sqrt n + 1) := by positivity
        refine ⟨r / (Real.sqrt n + 1), hstep_pos, fun x hx ↦ hr_sub ?_⟩
        let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
          min (b k₀ i) (max (a k₀ i) (x i))
        have hyB : y ∈ box (a k₀) (b k₀) := fun i ↦ by
          have hab₀ := hab k₀ (Finset.mem_insert_self _ _) i
          simp only [y]
          exact ⟨le_min hab₀ (le_max_left _ _), min_le_left _ _⟩
        have hdist : dist x y < r := by
          rw [EuclideanSpace.dist_eq]
          have hcoord : ∀ i : Fin n, dist (x i) (y i) ≤ r / (Real.sqrt n + 1) := fun i ↦ by
            rw [Real.dist_eq, abs_le]
            have hxi := hx i
            have hab₀ := hab k₀ (Finset.mem_insert_self _ _) i
            simp only [y]
            rcases le_total (x i) (a k₀ i) with hxa | hax
            · rw [max_eq_left hxa, min_eq_right hab₀]
              constructor <;> linarith [hxi.1, hstep_pos]
            · rcases le_total (x i) (b k₀ i) with hxb | hbx
              · rw [max_eq_right hax, min_eq_right hxb, sub_self]
                exact ⟨neg_nonpos.mpr hstep_pos.le, hstep_pos.le⟩
              · rw [max_eq_right hax, min_eq_left hbx]
                constructor <;> linarith [hxi.2, hstep_pos]
          calc Real.sqrt (∑ i : Fin n, dist (x i) (y i) ^ 2)
              ≤ Real.sqrt (∑ _i : Fin n, (r / (Real.sqrt n + 1)) ^ 2) := by
                refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
                exact sq_le_sq' (by linarith [dist_nonneg (x := x i) (y := y i), hcoord i])
                  (hcoord i)
            _ = Real.sqrt (n * (r / (Real.sqrt n + 1)) ^ 2) := by simp
            _ = Real.sqrt n * (r / (Real.sqrt n + 1)) := by
                rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hstep_pos.le]
            _ < r := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
                nlinarith [Real.sqrt_nonneg n]
        exact mem_thickening_iff.mpr ⟨y, hyB, hdist⟩
    obtain ⟨η, hη_pos, hW_sub⟩ := hex_margin
    let W : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ i, x i ∈ Ioo (a k₀ i - η) (b k₀ i + η)}
    have hW_open : IsOpen W := by
      rw [show W = interior (box (fun i ↦ a k₀ i - η) (fun i ↦ b k₀ i + η)) by
        rw [interior_box]]
      exact isOpen_interior
    have hBW : box (a k₀) (b k₀) ⊆ W := fun x hx i ↦
      ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    have hWB_pc : IsPathConnected (W \ box (a k₀) (b k₀)) :=
      isPathConnected_openBox_sdiff_closedBox hn (fun i ↦ by linarith)
        (hab k₀ (Finset.mem_insert_self _ _)) (fun i ↦ by linarith)
    have hres := isPathConnected_sdiff_of_compact_shell hU_pc (isCompact_box _ _)
      hBW hW_open hW_sub hWB_pc
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    exact hres

/-- For `2 ≤ n` and `0 < ρ < r`, the open annulus `ball p r \ closedBall p ρ` in
`EuclideanSpace ℝ (Fin n)` is path-connected. -/
theorem isPathConnected_ball_sdiff_closedBall {n : ℕ} (hn : 2 ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
    IsPathConnected (ball p r \ closedBall p ρ) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank ℝ, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  have hpc_punct : IsPathConnected (ball p r \ {p}) :=
    isOpen_ball.isPathConnected_sdiff_of_finite hrank
      ((convex_ball p r).isConnected (nonempty_ball.mpr (hρ.trans hρr))) (finite_singleton p)
  let R : ℝ := (ρ + r) / 2
  have hR_gt : ρ < R := by dsimp [R]; linarith
  have hR_lt : R < r := by dsimp [R]; linarith
  let rad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ p + (R / ‖x - p‖) • (x - p)
  have hrad_cont : ContinuousOn rad (ball p r \ {p}) := by
    have hden : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ R / ‖x - p‖)
        (ball p r \ {p}) :=
      continuousOn_const.div
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
        fun x hx ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.2)
    exact continuousOn_const.add (hden.smul (continuous_id.sub continuous_const).continuousOn)
  have hrad_mem : ∀ x ∈ ball p r \ {p}, rad x ∈ ball p r \ closedBall p ρ := fun x hx ↦ by
    have hnorm : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.2)
    have hdist : ‖rad x - p‖ = R := by
      simp only [rad, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (hρ.trans hR_gt), abs_norm]
      exact div_mul_cancel₀ R hnorm.ne'
    exact ⟨mem_ball_iff_norm.mpr (hdist.symm ▸ hR_lt),
      fun h ↦ not_le_of_gt hR_gt (hdist ▸ mem_closedBall_iff_norm.mp h)⟩
  have hsph_pc : IsPathConnected (rad '' (ball p r \ {p})) :=
    hpc_punct.image' hrad_cont
  obtain ⟨x₀, hx₀⟩ := hpc_punct.nonempty
  refine ⟨rad x₀, hrad_mem x₀ hx₀, fun y hy ↦ ?_⟩
  have hseg : ∀ z ∈ ball p r \ closedBall p ρ,
      JoinedIn (ball p r \ closedBall p ρ) z (rad z) := fun z hz ↦ by
    have hzn : z ≠ p := fun h ↦ hz.2 (h ▸ mem_closedBall_self hρ.le)
    have hnorm : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzn)
    refine JoinedIn.of_segment_subset fun w hw ↦ ?_
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
    have hw_eq : u • z + v • rad z - p = (u + v * (R / ‖z - p‖)) • (z - p) := by
      have h1 : u • z + v • (p + (R / ‖z - p‖) • (z - p)) - p =
          (u + v - 1) • p + (u + v * (R / ‖z - p‖)) • (z - p) := by module
      rw [h1, huv, sub_self, zero_smul, zero_add]
    have hcoef_pos : 0 < u + v * (R / ‖z - p‖) := by
      rcases eq_or_lt_of_le hv with rfl | hv0
      · rw [add_zero] at huv; linarith
      · have hpos2 : 0 < v * (R / ‖z - p‖) :=
          mul_pos hv0 (div_pos (hρ.trans hR_gt) hnorm)
        linarith
    have hw_norm : ‖u • z + v • rad z - p‖ = u * ‖z - p‖ + v * R := by
      rw [hw_eq, norm_smul, Real.norm_of_nonneg hcoef_pos.le, add_mul, mul_assoc,
        div_mul_cancel₀ R hnorm.ne']
    have hz_gt : ρ < ‖z - p‖ := not_le.mp (mem_closedBall_iff_norm.not.mp hz.2)
    have hz_lt : ‖z - p‖ < r := mem_ball_iff_norm.mp hz.1
    refine ⟨mem_ball_iff_norm.mpr ?_, fun h ↦ not_le_of_gt ?_ (mem_closedBall_iff_norm.mp h)⟩
    · rw [hw_norm]
      rcases eq_or_lt_of_le hu with rfl | hu0
      · rw [zero_add] at huv; rw [huv]; nlinarith
      · nlinarith [mul_lt_mul_of_pos_left hz_lt hu0, mul_le_mul_of_nonneg_left hR_lt.le hv]
    · rw [hw_norm]
      rcases eq_or_lt_of_le hu with rfl | hu0
      · rw [zero_add] at huv; rw [huv]; nlinarith
      · nlinarith [mul_lt_mul_of_pos_left hz_gt hu0, mul_le_mul_of_nonneg_left hR_gt.le hv]
  have hy_p : y ∈ ball p r \ {p} := ⟨hy.1, fun h ↦ hy.2 (h ▸ mem_closedBall_self hρ.le)⟩
  have hmid := (hsph_pc.joinedIn (rad x₀) (mem_image_of_mem rad hx₀)
    (rad y) (mem_image_of_mem rad hy_p)).mono (fun z ⟨x, hx, hxz⟩ ↦ hxz ▸ hrad_mem x hx)
  exact hmid.trans (hseg y hy).symm

end ConnectedComplements

/-! ### 4. Box-Swapping Volume-Preserving Diffeomorphism -/

section BoxSwap

private lemma det_fderiv_pos_of_diffeomorph_eq_id_outside {n : ℕ} (hn : 1 ≤ n)
    (Φ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hΦ_out : ∀ x ∉ K, Φ x = x) :
    ∀ x, 0 < LinearMap.det (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.mp Φ.contMDiff
  have hΦinv_cd : ContDiff ℝ ∞ Φ.symm := contMDiff_iff_contDiff.mp Φ.symm.contMDiff
  let d : E → ℝ := fun x ↦ LinearMap.det (fderiv ℝ Φ x : E →ₗ[ℝ] E)
  have hd_cont : Continuous d :=
    (ContinuousLinearMap.contDiff_det.comp (hΦ_cd.fderiv_right (m := ∞) (by simp))).continuous
  have hd_ne : ∀ x, d x ≠ 0 := fun x ↦ by
    have hcomp : fderiv ℝ Φ.symm (Φ x) ∘L fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E := by
      have h1 := fderiv_comp x ((hΦinv_cd.differentiable (by simp)) (Φ x))
        ((hΦ_cd.differentiable (by simp)) x)
      have h2 : Φ.symm ∘ Φ = id := funext Φ.left_inv
      rw [h2, fderiv_id] at h1
      exact h1.symm
    have hmul : LinearMap.det (fderiv ℝ Φ.symm (Φ x) : E →ₗ[ℝ] E) * d x = 1 := by
      rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, hcomp]
      exact LinearMap.det_id
    exact right_ne_zero_of_mul_eq_one hmul
  have hex₀ : ∃ x₀ : E, x₀ ∉ K := by
    by_cases hKe : K.Nonempty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
      obtain ⟨y, hy⟩ := hKe
      have hR0 : 0 ≤ R := (norm_nonneg y).trans (mem_closedBall_zero_iff.mp (hR hy))
      let x₀ : E := (R + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
      refine ⟨x₀, fun h ↦ ?_⟩
      have hle := mem_closedBall_zero_iff.mp (hR h)
      have hsingle : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [PiLp.single_apply]
      have hnorm : ‖x₀‖ = R + 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hsingle, mul_one]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hKe]
      exact ⟨0, notMem_empty _⟩
  obtain ⟨x₀, hx₀_nK⟩ := hex₀
  have hd_x₀ : d x₀ = 1 := by
    have hev : Φ =ᶠ[𝓝 x₀] id :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx₀_nK) hΦ_out
    simp [d, hev.fderiv_eq, fderiv_id, LinearMap.det_id]
  intro x
  have hiv := (isPathConnected_univ (X := E)).joinedIn x₀ (mem_univ x₀) x (mem_univ x)
  obtain ⟨γ, -⟩ := hiv
  have hdγ_cont : Continuous (d ∘ γ.extend) := hd_cont.comp γ.continuous_extend
  have hdγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, (d ∘ γ.extend) t ≠ 0 := fun t _ ↦ hd_ne (γ.extend t)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hd_ne x heq
  · have hmem : (0 : ℝ) ∈ Icc ((d ∘ γ.extend) 1) ((d ∘ γ.extend) 0) := by
      simp only [Function.comp_apply, Path.extend_zero, Path.extend_one, hd_x₀]
      exact ⟨hlt.le, zero_le_one⟩
    obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc' zero_le_one hdγ_cont.continuousOn hmem
    exact hdγ_ne t ht hdt

private lemma exists_measurePreserving_diffeomorph_swap_boxes_aux {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4) :
    let idx := lastIdx n (by omega)
    let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx 1
    let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ (1 - δ)) ∧ x idx ∈ Icc δ (1 / 2 - δ)}
    let B₂ : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ (1 - δ)) ∧ x idx ∈ Icc (1 / 2 + δ) (1 - δ)}
    ∃ K ⊆ interior (CubeReflection.unitCube n), IsCompact K ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, Ψ x = x) ∧
        (∀ x, LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) ∧
        (∀ x ∈ B₁, Ψ x = x + (1 / 2 : ℝ) • eLast) ∧
        (∀ x ∈ B₂, Ψ x = x - (1 / 2 : ℝ) • eLast) := by
  let E := EuclideanSpace ℝ (Fin n)
  let idx := lastIdx n (by omega)
  let eLast : E := EuclideanSpace.single idx 1
  let B₁ : Set E :=
    {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ (1 - δ)) ∧ x idx ∈ Icc δ (1 / 2 - δ)}
  let B₂ : Set E :=
    {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ (1 - δ)) ∧ x idx ∈ Icc (1 / 2 + δ) (1 - δ)}
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_lt : δ' < 1 / 4 := by dsimp [δ']; linarith
  let B₁p : Set E :=
    {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ' (1 - δ')) ∧ x idx ∈ Icc δ' (1 / 2 - δ')}
  let B₂p : Set E :=
    {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ' (1 - δ')) ∧ x idx ∈ Icc (1 / 2 + δ') (1 - δ')}
  let a₁ : Fin n → ℝ := fun _ ↦ δ
  let b₁ : Fin n → ℝ := fun i ↦ if i = idx then 1 / 2 - δ else 1 - δ
  let a₂ : Fin n → ℝ := fun i ↦ if i = idx then 1 / 2 + δ else δ
  let b₂ : Fin n → ℝ := fun _ ↦ 1 - δ
  let a₁p : Fin n → ℝ := fun _ ↦ δ'
  let b₁p : Fin n → ℝ := fun i ↦ if i = idx then 1 / 2 - δ' else 1 - δ'
  let a₂p : Fin n → ℝ := fun i ↦ if i = idx then 1 / 2 + δ' else δ'
  let b₂p : Fin n → ℝ := fun _ ↦ 1 - δ'
  have hB₁_eq : B₁ = box a₁ b₁ := by
    ext x; refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
    · dsimp [a₁, b₁]; split_ifs with hi
      · exact hi ▸ h2
      · exact h1 i hi
    · simpa [a₁, b₁, hi] using h i
    · simpa [a₁, b₁] using h idx
  have hB₂_eq : B₂ = box a₂ b₂ := by
    ext x; refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
    · dsimp [a₂, b₂]; split_ifs with hi
      · exact hi ▸ h2
      · exact h1 i hi
    · simpa [a₂, b₂, hi] using h i
    · simpa [a₂, b₂] using h idx
  have hB₁p_eq : B₁p = box a₁p b₁p := by
    ext x; refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
    · dsimp [a₁p, b₁p]; split_ifs with hi
      · exact hi ▸ h2
      · exact h1 i hi
    · simpa [a₁p, b₁p, hi] using h i
    · simpa [a₁p, b₁p] using h idx
  have hB₂p_eq : B₂p = box a₂p b₂p := by
    ext x; refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
    · dsimp [a₂p, b₂p]; split_ifs with hi
      · exact hi ▸ h2
      · exact h1 i hi
    · simpa [a₂p, b₂p, hi] using h i
    · simpa [a₂p, b₂p] using h idx
  have hB₁_le : ∀ i, a₁ i ≤ b₁ i := fun i ↦ by dsimp [a₁, b₁]; split_ifs <;> linarith
  have hB₂_le : ∀ i, a₂ i ≤ b₂ i := fun i ↦ by dsimp [a₂, b₂]; split_ifs <;> linarith
  have hB₁_sub_int : B₁ ⊆ interior B₁p := fun x hx ↦ by
    rw [hB₁p_eq, mem_interior_box]; intro i; dsimp [a₁p, b₁p, δ']
    split_ifs with hi
    · subst hi; exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · exact ⟨by linarith [(hx.1 i hi).1], by linarith [(hx.1 i hi).2]⟩
  have hB₂_sub_int : B₂ ⊆ interior B₂p := fun x hx ↦ by
    rw [hB₂p_eq, mem_interior_box]; intro i; dsimp [a₂p, b₂p, δ']
    split_ifs with hi
    · subst hi; exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · exact ⟨by linarith [(hx.1 i hi).1], by linarith [(hx.1 i hi).2]⟩
  let p₁ : E := WithLp.toLp 2 fun i ↦ if i = idx then (1 / 4 : ℝ) else 1 / 2
  let p₂ : E := WithLp.toLp 2 fun i ↦ if i = idx then (3 / 4 : ℝ) else 1 / 2
  have hp₁_B₁p : p₁ ∈ B₁p := ⟨fun i hi ↦ by
    simp only [p₁, hi, ↓reduceIte, mem_Icc, δ']
    constructor <;> linarith,
    by simp only [p₁, ↓reduceIte, mem_Icc, δ']; constructor <;> linarith⟩
  have hp₂_B₂p : p₂ ∈ B₂p := ⟨fun i hi ↦ by
    simp only [p₂, hi, ↓reduceIte, mem_Icc, δ']
    constructor <;> linarith,
    by simp only [p₂, ↓reduceIte, mem_Icc, δ']; constructor <;> linarith⟩
  have hp₁_int : p₁ ∈ interior (CubeReflection.unitCube n) := by
    rw [CubeReflection.mem_interior_unitCube]; intro i; simp only [p₁]
    split_ifs <;> constructor <;> norm_num
  have hp₂_int : p₂ ∈ interior (CubeReflection.unitCube n) := by
    rw [CubeReflection.mem_interior_unitCube]; intro i; simp only [p₂]
    split_ifs <;> constructor <;> norm_num
  have hp_diff : p₂ - p₁ = (1 / 2 : ℝ) • eLast := by
    ext i
    dsimp [p₁, p₂, eLast]
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [PiLp.single_apply]
    change (if i = idx then (3 / 4 : ℝ) else 1 / 2) -
        (if i = idx then (1 / 4 : ℝ) else 1 / 2) =
      (1 / 2 : ℝ) * if i = idx then (1 : ℝ) else 0
    split_ifs <;> norm_num
  have hp_inj : Injective (fun b : Fin 2 ↦ if b = 0 then p₁ else p₂) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun x : E ↦ x idx) hij
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero, p₁, p₂] at h0
      norm_num at h0
    · have h0 := congrArg (fun x : E ↦ x idx) hij
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.zero_eta, p₁, p₂] at h0
      norm_num at h0
    · rfl
  have hq_inj : Injective (fun b : Fin 2 ↦ if b = 0 then p₂ else p₁) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun x : E ↦ x idx) hij
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero, p₁, p₂] at h0
      norm_num at h0
    · have h0 := congrArg (fun x : E ↦ x idx) hij
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.zero_eta, p₁, p₂] at h0
      norm_num at h0
    · rfl
  obtain ⟨ε, hε_pos, K_arr, hK_arr_cpt, hK_arr_sub, H_arr, hH_arr_out, hH_arr_in⟩ :=
    exists_diffeomorph_rearrange_points hn isOpen_interior
      (convex_interior_box _ _).isPreconnected
      (fun b : Fin 2 ↦ if b = 0 then p₁ else p₂)
      (fun b : Fin 2 ↦ if b = 0 then p₂ else p₁)
      hp_inj hq_inj
      (by rintro _ ⟨b, rfl⟩; fin_cases b <;> [exact hp₁_int; exact hp₂_int])
      (by rintro _ ⟨b, rfl⟩; fin_cases b <;> [exact hp₂_int; exact hp₁_int])
  let R₀ : ℝ := Real.sqrt n + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let t : ℝ := Real.log (min (ε / (2 * R₀)) (1 / 2))
  have ht_exp : Real.exp t = min (ε / (2 * R₀)) (1 / 2) :=
    Real.exp_log (lt_min (by positivity) (by norm_num))
  have ht_nonpos : t ≤ 0 := Real.log_nonpos (lt_min (by positivity) (by norm_num)).le
    ((min_le_right _ _).trans (by norm_num))
  let U₁ : Set E := {x | (∀ i, x i ∈ Ioo 0 1) ∧ x idx < 1 / 2}
  let U₂ : Set E := {x | (∀ i, x i ∈ Ioo 0 1) ∧ 1 / 2 < x idx}
  have hU₁_open : IsOpen U₁ := by
    rw [show U₁ = interior (box (fun _ ↦ 0) (fun i ↦ if i = idx then 1 / 2 else 1)) by
      rw [interior_box]; ext x
      refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, ?_⟩⟩
      · split_ifs with hi
        · exact ⟨(h1 i).1, hi ▸ h2⟩
        · exact h1 i
      · have hi := h i; split_ifs at hi
        · exact ⟨hi.1, hi.2.trans (by norm_num)⟩
        · exact hi
      · simpa using (h idx).2]
    exact isOpen_interior
  have hU₂_open : IsOpen U₂ := by
    rw [show U₂ = interior (box (fun i ↦ if i = idx then 1 / 2 else 0) (fun _ ↦ 1)) by
      rw [interior_box]; ext x
      refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, ?_⟩⟩
      · split_ifs with hi
        · exact ⟨hi ▸ h2, (h1 i).2⟩
        · exact h1 i
      · have hi := h i; split_ifs at hi
        · exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hi.1, hi.2⟩
        · exact hi
      · simpa using (h idx).1]
    exact isOpen_interior
  have hB₁p_U₁ : B₁p ⊆ U₁ := fun x ⟨h1, h2⟩ ↦
    ⟨fun i ↦ if hi : i = idx then hi ▸ ⟨by linarith [h2.1], by linarith [h2.2]⟩
      else ⟨by linarith [(h1 i hi).1], by linarith [(h1 i hi).2]⟩, by linarith [h2.2]⟩
  have hB₂p_U₂ : B₂p ⊆ U₂ := fun x ⟨h1, h2⟩ ↦
    ⟨fun i ↦ if hi : i = idx then hi ▸ ⟨by linarith [h2.1], by linarith [h2.2]⟩
      else ⟨by linarith [(h1 i hi).1], by linarith [(h1 i hi).2]⟩, by linarith [h2.1]⟩
  have hB₁p_cpt : IsCompact B₁p := hB₁p_eq ▸ isCompact_box a₁p b₁p
  have hB₂p_cpt : IsCompact B₂p := hB₂p_eq ▸ isCompact_box a₂p b₂p
  have hB₁p_conv : Convex ℝ B₁p := hB₁p_eq ▸ convex_box a₁p b₁p
  have hB₂p_conv : Convex ℝ B₂p := hB₂p_eq ▸ convex_box a₂p b₂p
  obtain ⟨K₁, hK₁U, hK₁_cpt, Υ₁, hΥ₁_out, hΥ₁_in⟩ :=
    exists_diffeomorph_contract_compact_convex hB₁p_cpt hB₁p_conv hU₁_open hB₁p_U₁ hp₁_B₁p ht_nonpos
  obtain ⟨K₂, hK₂U, hK₂_cpt, Υ₂, hΥ₂_out, hΥ₂_in⟩ :=
    exists_diffeomorph_contract_compact_convex hB₂p_cpt hB₂p_conv hU₂_open hB₂p_U₂ hp₂_B₂p ht_nonpos
  have hU₁₂_disj : Disjoint U₁ U₂ := disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.2]
  have hK₁_int : K₁ ⊆ interior (CubeReflection.unitCube n) :=
    fun x hx ↦ CubeReflection.mem_interior_unitCube.mpr (hK₁U hx).1
  have hK₂_int : K₂ ⊆ interior (CubeReflection.unitCube n) :=
    fun x hx ↦ CubeReflection.mem_interior_unitCube.mpr (hK₂U hx).1
  let Φ₀ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := Υ₂⁻¹ * Υ₁⁻¹ * H_arr * Υ₂ * Υ₁
  let K₀ : Set E := K₁ ∪ K₂ ∪ K_arr
  have hK₀_cpt : IsCompact K₀ := (hK₁_cpt.union hK₂_cpt).union hK_arr_cpt
  have hK₀_int : K₀ ⊆ interior (CubeReflection.unitCube n) :=
    union_subset (union_subset hK₁_int hK₂_int) hK_arr_sub
  have hΥ₁_inv_out : ∀ x ∉ K₁, Υ₁.symm x = x := fun x hx ↦ by
    by_cases hm : Υ₁.symm x ∈ K₁
    · exact Υ₁.injective ((Υ₁.apply_symm_apply x).trans (hΥ₁_out x hx).symm)
    · exact ((Υ₁.apply_symm_apply x).symm.trans (hΥ₁_out (Υ₁.symm x) hm)).symm
  have hΥ₂_inv_out : ∀ x ∉ K₂, Υ₂.symm x = x := fun x hx ↦ by
    by_cases hm : Υ₂.symm x ∈ K₂
    · exact Υ₂.injective ((Υ₂.apply_symm_apply x).trans (hΥ₂_out x hx).symm)
    · exact ((Υ₂.apply_symm_apply x).symm.trans (hΥ₂_out (Υ₂.symm x) hm)).symm
  have hΦ₀_out : ∀ x ∉ K₀, Φ₀ x = x := fun x hx ↦ by
    simp only [K₀, mem_union, not_or] at hx
    rcases hx with ⟨⟨hx1, hx2⟩, hxa⟩
    change Υ₂.symm (Υ₁.symm (H_arr (Υ₂ (Υ₁ x)))) = x
    rw [hΥ₁_out x hx1, hΥ₂_out x hx2, hH_arr_out x hxa, hΥ₁_inv_out x hx1, hΥ₂_inv_out x hx2]
  have hΥ₁_ball : ∀ x ∈ B₁p, Υ₁ x ∈ ball p₁ ε := fun x hx ↦ by
    rw [hΥ₁_in x hx, mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ht_exp]
    have hnorm : ‖x - p₁‖ ≤ Real.sqrt n := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∀ i : Fin n, ‖(x - p₁) i‖ ^ 2 ≤ 1 := fun i ↦ by
        have hx0 : x i ∈ Icc 0 1 := by
          have := (hB₁p_U₁ hx).1 i; exact ⟨this.1.le, this.2.le⟩
        have hp0 : p₁ i ∈ Icc 0 1 := by
          have := CubeReflection.mem_interior_unitCube.mp hp₁_int i; exact ⟨this.1.le, this.2.le⟩
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [hx0.1, hx0.2, hp0.1, hp0.2]
      calc Real.sqrt (∑ i : Fin n, ‖(x - p₁) i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, (1 : ℝ)) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hsq i)
        _ = Real.sqrt n := by simp
    calc min (ε / (2 * R₀)) (1 / 2) * ‖x - p₁‖
        ≤ (ε / (2 * R₀)) * R₀ := mul_le_mul (min_le_left _ _) (hnorm.trans (by linarith))
          (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hR₀_pos.ne']
      _ < ε := half_lt_self hε_pos
  have hΥ₂_ball : ∀ x ∈ B₂p, Υ₂ x ∈ ball p₂ ε := fun x hx ↦ by
    rw [hΥ₂_in x hx, mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ht_exp]
    have hnorm : ‖x - p₂‖ ≤ Real.sqrt n := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∀ i : Fin n, ‖(x - p₂) i‖ ^ 2 ≤ 1 := fun i ↦ by
        have hx0 : x i ∈ Icc 0 1 := by
          have := (hB₂p_U₂ hx).1 i; exact ⟨this.1.le, this.2.le⟩
        have hp0 : p₂ i ∈ Icc 0 1 := by
          have := CubeReflection.mem_interior_unitCube.mp hp₂_int i; exact ⟨this.1.le, this.2.le⟩
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [hx0.1, hx0.2, hp0.1, hp0.2]
      calc Real.sqrt (∑ i : Fin n, ‖(x - p₂) i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, (1 : ℝ)) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hsq i)
        _ = Real.sqrt n := by simp
    calc min (ε / (2 * R₀)) (1 / 2) * ‖x - p₂‖
        ≤ (ε / (2 * R₀)) * R₀ := mul_le_mul (min_le_left _ _) (hnorm.trans (by linarith))
          (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hR₀_pos.ne']
      _ < ε := half_lt_self hε_pos
  have heLast_zero : ∀ i : Fin n, i ≠ idx → eLast i = 0 := fun i hi ↦ by
    simp [eLast, hi]
  have heLast_one : eLast idx = 1 := by simp [eLast]
  have hΦ₀_B₁p : ∀ x ∈ B₁p, Φ₀ x = x + (1 / 2 : ℝ) • eLast := fun x hx ↦ by
    have h1 : Υ₁ x ∈ ball p₁ ε := hΥ₁_ball x hx
    have h1_U₁ : Υ₁ x ∈ U₁ := by
      by_cases hmem : Υ₁ x ∈ K₁
      · exact hK₁U hmem
      · rw [Υ₁.injective (hΥ₁_out (Υ₁ x) hmem)]
        exact hB₁p_U₁ hx
    have h1_nK₂ : Υ₁ x ∉ K₂ := fun h ↦ hU₁₂_disj.notMem_of_mem_left h1_U₁ (hK₂U h)
    have h2 : H_arr (Υ₂ (Υ₁ x)) = Υ₁ x + (p₂ - p₁) := by
      rw [hΥ₂_out _ h1_nK₂]
      exact hH_arr_in 0 (Υ₁ x) h1
    have h_shift_in_B₂p : x + (1 / 2 : ℝ) • eLast ∈ B₂p := by
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero, add_zero]
        exact hx.1 i hi
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
        exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have h2_eq : H_arr (Υ₂ (Υ₁ x)) = Υ₂ (x + (1 / 2 : ℝ) • eLast) := by
      rw [h2, hΥ₁_in x hx, hΥ₂_in _ h_shift_in_B₂p, ← hp_diff,
        show x + (p₂ - p₁) - p₂ = x - p₁ by abel]
      abel
    have h2_nK₁ : H_arr (Υ₂ (Υ₁ x)) ∉ K₁ := fun h ↦ by
      rw [h2_eq] at h
      have hU₂ : Υ₂ (x + (1 / 2 : ℝ) • eLast) ∈ U₂ := by
        by_cases hm : Υ₂ (x + (1 / 2 : ℝ) • eLast) ∈ K₂
        · exact hK₂U hm
        · exact (Υ₂.injective (hΥ₂_out _ hm)).symm ▸ hB₂p_U₂ h_shift_in_B₂p
      exact hU₁₂_disj.notMem_of_mem_left (hK₁U h) hU₂
    change Υ₂.symm (Υ₁.symm (H_arr (Υ₂ (Υ₁ x)))) = x + (1 / 2 : ℝ) • eLast
    rw [hΥ₁_inv_out _ h2_nK₁, h2_eq, Υ₂.symm_apply_apply]
  have hΦ₀_B₂p : ∀ x ∈ B₂p, Φ₀ x = x - (1 / 2 : ℝ) • eLast := fun x hx ↦ by
    have hx_nK₁ : x ∉ K₁ := fun h ↦ hU₁₂_disj.notMem_of_mem_right (hB₂p_U₂ hx) (hK₁U h)
    have h1 : Υ₂ x ∈ ball p₂ ε := hΥ₂_ball x hx
    have h2 : H_arr (Υ₂ (Υ₁ x)) = Υ₂ x + (p₁ - p₂) := by
      rw [hΥ₁_out x hx_nK₁]
      exact hH_arr_in 1 (Υ₂ x) h1
    have h_shift_in_B₁p : x - (1 / 2 : ℝ) • eLast ∈ B₁p := by
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero, sub_zero]
        exact hx.1 i hi
      · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
        exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have h2_eq : H_arr (Υ₂ (Υ₁ x)) = Υ₁ (x - (1 / 2 : ℝ) • eLast) := by
      rw [h2, hΥ₂_in x hx, hΥ₁_in _ h_shift_in_B₁p, ← hp_diff,
        show x - (p₂ - p₁) - p₁ = x - p₂ by abel]
      abel
    change Υ₂.symm (Υ₁.symm (H_arr (Υ₂ (Υ₁ x)))) = x - (1 / 2 : ℝ) • eLast
    rw [h2_eq, Υ₁.symm_apply_apply, hΥ₂_inv_out _ fun h ↦
      hU₁₂_disj.notMem_of_mem_left (hB₁p_U₁ h_shift_in_B₁p) (hK₂U h)]
  let Ω : Set E := interior (CubeReflection.unitCube n) \ (B₁ ∪ B₂)
  have hB₁_cpt : IsCompact B₁ := hB₁_eq ▸ isCompact_box a₁ b₁
  have hB₂_cpt : IsCompact B₂ := hB₂_eq ▸ isCompact_box a₂ b₂
  have hΩ_open : IsOpen Ω := isOpen_interior.sdiff (hB₁_cpt.isClosed.union hB₂_cpt.isClosed)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (CubeReflection.isCompact_unitCube n).isBounded.subset (sdiff_subset.trans interior_subset)
  have hB₁₂_disj : Disjoint B₁ B₂ :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2.2, hx₂.2.1]
  have hΩ_pc : IsPathConnected Ω := by
    let idx₂ : Fin 2 → Fin n → ℝ := ![a₁, a₂]
    let idx₂' : Fin 2 → Fin n → ℝ := ![b₁, b₂]
    have hpc := isPathConnected_sdiff_finset_closedBox hn isOpen_interior
      (isPathConnected_interior_box (fun _ ↦ zero_lt_one)) Finset.univ idx₂ idx₂'
      (fun k _ ↦ by fin_cases k <;> [exact hB₁_le; exact hB₂_le])
      (fun k _ ↦ by
        fin_cases k
        · intro x hx
          dsimp [idx₂, idx₂'] at hx
          rw [← hB₁_eq] at hx
          exact CubeReflection.mem_interior_unitCube.mpr
            (hB₁p_U₁ ⟨fun i hi ↦ ⟨by dsimp [δ']; linarith [(hx.1 i hi).1],
                by dsimp [δ']; linarith [(hx.1 i hi).2]⟩,
              ⟨by dsimp [δ']; linarith [hx.2.1], by dsimp [δ']; linarith [hx.2.2]⟩⟩).1
        · intro x hx
          dsimp [idx₂, idx₂'] at hx
          rw [← hB₂_eq] at hx
          exact CubeReflection.mem_interior_unitCube.mpr
            (hB₂p_U₂ ⟨fun i hi ↦ ⟨by dsimp [δ']; linarith [(hx.1 i hi).1],
                by dsimp [δ']; linarith [(hx.1 i hi).2]⟩,
              ⟨by dsimp [δ']; linarith [hx.2.1], by dsimp [δ']; linarith [hx.2.2]⟩⟩).1)
      (fun i _ j _ hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change Disjoint (box a₁ b₁) (box a₂ b₂)
          rw [← hB₁_eq, ← hB₂_eq]; exact hB₁₂_disj
        · change Disjoint (box a₂ b₂) (box a₁ b₁)
          rw [← hB₁_eq, ← hB₂_eq]; exact hB₁₂_disj.symm
        · exact (hij rfl).elim)
    rw [show Ω = interior (CubeReflection.unitCube n) \
        ⋃ k ∈ (Finset.univ : Finset (Fin 2)), box (idx₂ k) (idx₂' k) by
      ext x
      simp [Ω, idx₂, idx₂', hB₁_eq, hB₂_eq, Fin.exists_fin_two]]
    exact hpc
  have hΦ₀_img_Q :
      Φ₀ '' interior (CubeReflection.unitCube n) = interior (CubeReflection.unitCube n) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K₀
      · by_contra hy
        have hfix : Φ₀ (Φ₀ x) = Φ₀ x := hΦ₀_out (Φ₀ x) fun hK ↦ hy (hK₀_int hK)
        exact hy ((Φ₀.injective hfix).symm ▸ hx)
      · rw [hΦ₀_out x hxK]; exact hx
    · intro hy
      refine ⟨Φ₀.symm y, ?_, Φ₀.apply_symm_apply y⟩
      by_contra hx
      have hfix : Φ₀ (Φ₀.symm y) = Φ₀.symm y :=
        hΦ₀_out (Φ₀.symm y) fun hK ↦ hx (hK₀_int hK)
      rw [Φ₀.apply_symm_apply] at hfix
      exact hx (hfix ▸ hy)
  have hΦ₀_img_B₁ : Φ₀ '' B₁ = B₂ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hΦ₀_B₁p x (interior_subset (hB₁_sub_int hx))]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero, add_zero]
        exact hx.1 i hi
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
        exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · intro hy
      refine ⟨y - (1 / 2 : ℝ) • eLast, ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
      · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero, sub_zero]
        exact hy.1 i hi
      · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
        exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      · have hsub : y - (1 / 2 : ℝ) • eLast ∈ B₁p := by
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero,
              sub_zero, mem_Icc]
            exact ⟨by dsimp [δ']; linarith [(hy.1 i hi).1], by dsimp [δ']; linarith [(hy.1 i hi).2]⟩
          · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
            exact ⟨by dsimp [δ']; linarith [hy.2.1], by dsimp [δ']; linarith [hy.2.2]⟩
        rw [hΦ₀_B₁p _ hsub]; abel
  have hΦ₀_img_B₂ : Φ₀ '' B₂ = B₁ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hΦ₀_B₂p x (interior_subset (hB₂_sub_int hx))]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero, sub_zero]
        exact hx.1 i hi
      · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
        exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · intro hy
      refine ⟨y + (1 / 2 : ℝ) • eLast, ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero, add_zero]
        exact hy.1 i hi
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
        exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      · have hadd : y + (1 / 2 : ℝ) • eLast ∈ B₂p := by
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_zero i hi, mul_zero,
              add_zero, mem_Icc]
            exact ⟨by dsimp [δ']; linarith [(hy.1 i hi).1], by dsimp [δ']; linarith [(hy.1 i hi).2]⟩
          · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heLast_one, mul_one, mem_Icc]
            exact ⟨by dsimp [δ']; linarith [hy.2.1], by dsimp [δ']; linarith [hy.2.2]⟩
        rw [hΦ₀_B₂p _ hadd]; abel
  have hΦ₀_img_Ω : Φ₀ '' Ω = Ω := by
    have him : (Φ₀ : E → E) '' (interior (CubeReflection.unitCube n) \ (B₁ ∪ B₂)) =
        (Φ₀ : E → E) '' interior (CubeReflection.unitCube n) \ (Φ₀ : E → E) '' (B₁ ∪ B₂) :=
      image_sdiff Φ₀.injective _ _
    rw [show Ω = interior (CubeReflection.unitCube n) \ (B₁ ∪ B₂) from rfl,
      him, hΦ₀_img_Q, image_union,
      hΦ₀_img_B₁, hΦ₀_img_B₂, union_comm]
  have hΦ₀_det_pos : ∀ x ∈ Ω, 0 < LinearMap.det (fderiv ℝ Φ₀ x : E →ₗ[ℝ] E) :=
    fun x _ ↦ det_fderiv_pos_of_diffeomorph_eq_id_outside (by omega) Φ₀ hK₀_cpt hΦ₀_out x
  have hΦ₀_det_B₁p : ∀ x ∈ interior B₁p,
      LinearMap.det (fderiv ℝ Φ₀ x : E →ₗ[ℝ] E) = 1 := fun x hx ↦ by
    have hev : Φ₀ =ᶠ[𝓝 x] (fun y ↦ y + (1 / 2 : ℝ) • eLast) :=
      eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ hΦ₀_B₁p y (interior_subset hy)
    have hfd : fderiv ℝ (fun y : E ↦ y + (1 / 2 : ℝ) • eLast) x = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id x).add_const _).fderiv
    rw [hev.fderiv_eq, hfd]; simp
  have hΦ₀_det_B₂p : ∀ x ∈ interior B₂p,
      LinearMap.det (fderiv ℝ Φ₀ x : E →ₗ[ℝ] E) = 1 := fun x hx ↦ by
    have hev : Φ₀ =ᶠ[𝓝 x] (fun y ↦ y - (1 / 2 : ℝ) • eLast) :=
      eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ hΦ₀_B₂p y (interior_subset hy)
    have hfd : fderiv ℝ (fun y : E ↦ y - (1 / 2 : ℝ) • eLast) x = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id x).sub_const _).fderiv
    rw [hev.fderiv_eq, hfd]; simp
  have hΦ₀_det_out : ∀ x ∉ Ω, LinearMap.det (fderiv ℝ Φ₀ x : E →ₗ[ℝ] E) = 1 := fun x hx ↦ by
    by_cases hxQ : x ∈ interior (CubeReflection.unitCube n)
    · have hxB : x ∈ B₁ ∪ B₂ := by by_contra hnot; exact hx ⟨hxQ, hnot⟩
      rcases hxB with hxB₁ | hxB₂
      · exact hΦ₀_det_B₁p x (hB₁_sub_int hxB₁)
      · exact hΦ₀_det_B₂p x (hB₂_sub_int hxB₂)
    · have hxK₀ : x ∉ K₀ := fun h ↦ hxQ (hK₀_int h)
      have hev : Φ₀ =ᶠ[𝓝 x] id :=
        eventually_of_mem (hK₀_cpt.isClosed.isOpen_compl.mem_nhds hxK₀) hΦ₀_out
      rw [hev.fderiv_eq, fderiv_id]
      exact LinearMap.det_id
  have hΦ₀_one_in : ∃ K₁' ⊆ Ω, IsCompact K₁' ∧
      ∀ x ∈ Ω \ K₁', LinearMap.det (fderiv ℝ Φ₀ x : E →ₗ[ℝ] E) = 1 := by
    let K₁' : Set E := K₀ \ (interior B₁p ∪ interior B₂p)
    refine ⟨K₁', fun x hx ↦ ⟨hK₀_int hx.1, fun hB ↦ hx.2 ?_⟩,
      hK₀_cpt.diff (isOpen_interior.union isOpen_interior), fun x hx ↦ ?_⟩
    · rcases hB with hxB₁ | hxB₂
      · exact Or.inl (hB₁_sub_int hxB₁)
      · exact Or.inr (hB₂_sub_int hxB₂)
    · by_cases hxK₀ : x ∈ K₀
      · have hxint : x ∈ interior B₁p ∪ interior B₂p := by
          by_contra hnot; exact hx.2 ⟨hxK₀, hnot⟩
        rcases hxint with hx1 | hx2
        · exact hΦ₀_det_B₁p x hx1
        · exact hΦ₀_det_B₂p x hx2
      · have hev : Φ₀ =ᶠ[𝓝 x] id :=
          eventually_of_mem (hK₀_cpt.isClosed.isOpen_compl.mem_nhds hxK₀) hΦ₀_out
        rw [hev.fderiv_eq, fderiv_id]
        exact LinearMap.det_id
  obtain ⟨K_dm, hK_dm_Ω, hK_dm_cpt, Ψ, hΨ_eq_Φ₀, hΨ_det⟩ :=
    exists_diffeomorph_det_eq_one_of_volume_image_eq hΩ_open hΩ_bdd hΩ_pc.isConnected.isPreconnected
      Φ₀ hΦ₀_det_pos hΦ₀_one_in hΦ₀_det_out (by rw [hΦ₀_img_Ω])
  refine ⟨K₀ ∪ K_dm, union_subset hK₀_int (hK_dm_Ω.trans sdiff_subset),
    hK₀_cpt.union hK_dm_cpt, Ψ, fun x hx ↦ ?_, hΨ_det, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [mem_union, not_or] at hx
    rw [hΨ_eq_Φ₀ x hx.2, hΦ₀_out x hx.1]
  · have hx_nKdm : x ∉ K_dm := fun h ↦ (hK_dm_Ω h).2 (Or.inl hx)
    rw [hΨ_eq_Φ₀ x hx_nKdm]
    exact hΦ₀_B₁p x (interior_subset (hB₁_sub_int hx))
  · have hx_nKdm : x ∉ K_dm := fun h ↦ (hK_dm_Ω h).2 (Or.inr hx)
    rw [hΨ_eq_Φ₀ x hx_nKdm]
    exact hΦ₀_B₂p x (interior_subset (hB₂_sub_int hx))

/-- **Box-swapping volume-preserving diffeomorphism on the unit cube**: for `2 ≤ n` and
`0 < δ < 1 / 4`, there exists a `C^∞` diffeomorphism `Ψ` of `EuclideanSpace ℝ (Fin n)` equal to
the identity outside a compact subset `K ⊆ interior (CubeReflection.unitCube n)`, preserving
volume with
`det DΨ ≡ 1`, and swapping the lower and upper `(1 / 2 - 2 δ)`-sub-boxes by exact vertical
translation `±(1 / 2) e_{n-1}`. -/
theorem exists_measurePreserving_diffeomorph_swap_boxes {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4) :
    let idx := lastIdx n (by omega)
    let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx 1
    let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ (1 - δ)) ∧ x idx ∈ Icc δ (1 / 2 - δ)}
    let B₂ : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc δ (1 - δ)) ∧ x idx ∈ Icc (1 / 2 + δ) (1 - δ)}
    ∃ K ⊆ interior (CubeReflection.unitCube n), IsCompact K ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, Ψ x = x) ∧ Ψ '' CubeReflection.unitCube n = CubeReflection.unitCube n ∧
        (∀ x, LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) ∧
        MeasurePreserving Ψ volume volume ∧
        (∀ x ∈ B₁, Ψ x = x + (1 / 2 : ℝ) • eLast) ∧
        (∀ x ∈ B₂, Ψ x = x - (1 / 2 : ℝ) • eLast) := by
  obtain ⟨K, hK_int, hK_cpt, Ψ, hΨ_out, hΨ_det, hΨ_B₁, hΨ_B₂⟩ :=
    exists_measurePreserving_diffeomorph_swap_boxes_aux hn hδ_pos hδ_lt
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.mp Ψ.contMDiff
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    measurePreserving_of_contDiff_det_eq_one Ψ.toHomeomorph (hΨ_cd.differentiable (by simp)) hΨ_det
  have hΨ_img : Ψ '' CubeReflection.unitCube n = CubeReflection.unitCube n := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K
      · by_contra hy
        have hfix : Ψ (Ψ x) = Ψ x := hΨ_out (Ψ x) fun hK ↦ hy (interior_subset (hK_int hK))
        exact hy ((Ψ.injective hfix).symm ▸ hx)
      · rw [hΨ_out x hxK]; exact hx
    · intro hy
      refine ⟨Ψ.symm y, ?_, Ψ.apply_symm_apply y⟩
      by_contra hx
      have hfix : Ψ (Ψ.symm y) = Ψ.symm y :=
        hΨ_out (Ψ.symm y) fun hK ↦ hx (interior_subset (hK_int hK))
      rw [Ψ.apply_symm_apply] at hfix
      exact hx (hfix ▸ hy)
  exact ⟨K, hK_int, hK_cpt, Ψ, hΨ_out, hΨ_img, hΨ_det, hΨ_mp, hΨ_B₁, hΨ_B₂⟩

private def diagAffineCLE {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ (b i - a i) * x i
      invFun := fun y ↦ WithLp.toLp 2 fun i ↦ (b i - a i)⁻¹ * y i
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm]
      left_inv := fun x ↦ by
        ext i
        exact inv_mul_cancel_left₀ (sub_pos.mpr (hab i)).ne' _
      right_inv := fun y ↦ by
        ext i
        exact mul_inv_cancel_left₀ (sub_pos.mpr (hab i)).ne' _ }

private def diagAffineEquiv {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
  ((diagAffineCLE a b hab).toContDiffDiffeomorph ∞).trans
    (Diffeomorph.smulAdd ∞ (1 : ℝ) (WithLp.toLp 2 a) one_ne_zero)

/-- **Box-swapping volume-preserving diffeomorphism on an arbitrary closed box**: for `2 ≤ n`,
`a b : Fin n → ℝ` with `∀ i, a i < b i`, and `0 < δ < 1 / 4`, there exists a `C^∞` diffeomorphism
`Ψ` of `EuclideanSpace ℝ (Fin n)` equal to `id` outside a compact subset of `interior (box a b)`
with `det DΨ ≡ 1` and `MeasurePreserving Ψ volume volume`, swapping the symmetric lower and upper
sub-boxes by exact vertical translation `± ((b idx - a idx) / 2) • eLast`. -/
theorem exists_measurePreserving_diffeomorph_swap_box_halves {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4) :
    let idx := lastIdx n (by omega)
    let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx 1
    let len (i : Fin n) : ℝ := b i - a i
    let mid : ℝ := (a idx + b idx) / 2
    let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc (a i + δ * len i) (b i - δ * len i)) ∧
        x idx ∈ Icc (a idx + δ * len idx) (mid - δ * len idx)}
    let B₂ : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ i : Fin n, i ≠ idx → x i ∈ Icc (a i + δ * len i) (b i - δ * len i)) ∧
        x idx ∈ Icc (mid + δ * len idx) (b idx - δ * len idx)}
    ∃ K ⊆ interior (box a b), IsCompact K ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, Ψ x = x) ∧ Ψ '' box a b = box a b ∧
        (∀ x, LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) ∧
        MeasurePreserving Ψ volume volume ∧
        (∀ x ∈ B₁, Ψ x = x + (len idx / 2) • eLast) ∧
        (∀ x ∈ B₂, Ψ x = x - (len idx / 2) • eLast) := by
  let E := EuclideanSpace ℝ (Fin n)
  let idx := lastIdx n (by omega)
  let eLast : E := EuclideanSpace.single idx 1
  obtain ⟨K₀, hK₀_int, hK₀_cpt, Ψ₀, hΨ₀_out, -, hΨ₀_det, -, hΨ₀_B₁, hΨ₀_B₂⟩ :=
    exists_measurePreserving_diffeomorph_swap_boxes hn hδ_pos hδ_lt
  let L := diagAffineCLE a b hab
  let c : E := WithLp.toLp 2 a
  let T := diagAffineEquiv a b hab
  let Ψ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := T * Ψ₀ * T⁻¹
  have hT_fun : (T : E → E) = fun y ↦ c + L y := by
    ext y i
    dsimp [T, diagAffineEquiv, c, L]
    rw [Diffeomorph.smulAdd_apply, one_smul, ContinuousLinearEquiv.coe_toContDiffDiffeomorph,
      add_comm]
  have hT_apply : ∀ y : E, ∀ i : Fin n, T y i = a i + (b i - a i) * y i := fun y i ↦ by
    rw [hT_fun]; rfl
  have hT_symm_eq : ∀ x : E, T.symm x = L.symm (x - c) := fun x ↦
    T.symm_apply_eq.mpr (by change x = T (L.symm (x - c)); rw [hT_fun]; simp)
  have hT_symm_apply : ∀ x : E, ∀ i : Fin n, T.symm x i = (b i - a i)⁻¹ * (x i - a i) :=
    fun x i ↦ by rw [hT_symm_eq]; rfl
  have hT_img : T '' interior (CubeReflection.unitCube n) = interior (box a b) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_interior_box]; intro i
      have hyi := CubeReflection.mem_interior_unitCube.mp hy i
      have hli : 0 < b i - a i := sub_pos.mpr (hab i)
      rw [hT_apply]; exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
    · intro hx
      refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
      rw [CubeReflection.mem_interior_unitCube]; intro i
      have hxi := mem_interior_box.mp hx i
      have hli : 0 < b i - a i := sub_pos.mpr (hab i)
      rw [hT_symm_apply]; exact ⟨mul_pos (inv_pos.mpr hli) (sub_pos.mpr hxi.1),
        by rw [inv_mul_lt_one₀ hli]; linarith [hxi.2]⟩
  have hT_cd : ContDiff ℝ ∞ T := contMDiff_iff_contDiff.mp T.contMDiff
  have hTinv_cd : ContDiff ℝ ∞ T.symm := contMDiff_iff_contDiff.mp T.symm.contMDiff
  have hΨ₀_cd : ContDiff ℝ ∞ Ψ₀ := contMDiff_iff_contDiff.mp Ψ₀.contMDiff
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.mp Ψ.contMDiff
  have hΨ_det : ∀ x, LinearMap.det (fderiv ℝ Ψ x : E →ₗ[ℝ] E) = 1 := fun x ↦ by
    change LinearMap.det (fderiv ℝ (T ∘ (Ψ₀ ∘ T.symm)) x : E →ₗ[ℝ] E) = 1
    have h1 := fderiv_comp x ((hT_cd.differentiable (by simp)) (Ψ₀ (T.symm x)))
      (((hΨ₀_cd.differentiable (by simp)) (T.symm x)).comp x
        ((hTinv_cd.differentiable (by simp)) x))
    have h2 := fderiv_comp x ((hΨ₀_cd.differentiable (by simp)) (T.symm x))
      ((hTinv_cd.differentiable (by simp)) x)
    rw [h1, h2, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, LinearMap.det_comp, hΨ₀_det (T.symm x), one_mul]
    have hTTinv : T ∘ T.symm = id := funext T.apply_symm_apply
    have hfd_id : fderiv ℝ T (T.symm x) ∘L fderiv ℝ T.symm x = ContinuousLinearMap.id ℝ E := by
      have h3 := fderiv_comp x ((hT_cd.differentiable (by simp)) (T.symm x))
        ((hTinv_cd.differentiable (by simp)) x)
      rw [hTTinv, fderiv_id] at h3; exact h3.symm
    have hT_fd : ∀ z : E, fderiv ℝ T z = (L : E →L[ℝ] E) := fun z ↦
      (hT_fun ▸ ((L : E →L[ℝ] E).hasFDerivAt.const_add c :
        HasFDerivAt (fun y ↦ c + L y) _ z)).fderiv
    rw [hT_fd ((Ψ₀ ∘ T.symm) x), ← hT_fd (T.symm x), ← LinearMap.det_comp,
      ← ContinuousLinearMap.toLinearMap_comp, hfd_id]; simp
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    measurePreserving_of_contDiff_det_eq_one Ψ.toHomeomorph (hΨ_cd.differentiable (by simp)) hΨ_det
  have hK_sub : T '' K₀ ⊆ interior (box a b) := hT_img ▸ image_mono hK₀_int
  have hΨ_out : ∀ x ∉ T '' K₀, Ψ x = x := fun x hx ↦ by
    have hx' : T.symm x ∉ K₀ := fun h ↦ hx ⟨T.symm x, h, T.apply_symm_apply x⟩
    change T (Ψ₀ (T.symm x)) = x; rw [hΨ₀_out _ hx', T.apply_symm_apply]
  have hΨ_img : Ψ '' box a b = box a b := by
    ext y; refine ⟨?_, fun hy ↦ ⟨Ψ.symm y, ?_, Ψ.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ T '' K₀
      · by_contra hy
        have hfix : Ψ (Ψ x) = Ψ x := hΨ_out (Ψ x) fun hK ↦ hy (interior_subset (hK_sub hK))
        exact hy ((Ψ.injective hfix).symm ▸ hx)
      · rw [hΨ_out x hxK]; exact hx
    · by_contra hx
      have hfix : Ψ (Ψ.symm y) = Ψ.symm y :=
        hΨ_out (Ψ.symm y) fun hK ↦ hx (interior_subset (hK_sub hK))
      rw [Ψ.apply_symm_apply] at hfix; exact hx (hfix ▸ hy)
  have hTs_other : ∀ {x : E},
      (∀ i, i ≠ idx → x i ∈ Icc (a i + δ * (b i - a i)) (b i - δ * (b i - a i))) →
      ∀ i, i ≠ idx → T.symm x i ∈ Icc δ (1 - δ) := fun hx i hi ↦ by
    have hli : 0 < b i - a i := sub_pos.mpr (hab i)
    rw [hT_symm_apply, mem_Icc, inv_mul_eq_div, le_div_iff₀ hli, div_le_iff₀ hli]
    exact ⟨by linarith [(hx i hi).1], by linarith [(hx i hi).2]⟩
  have hTs_last : ∀ {x : E} {u v u' v' : ℝ}, x idx ∈ Icc u v →
      (u' * (b idx - a idx) ≤ u - a idx) → (v - a idx ≤ v' * (b idx - a idx)) →
      T.symm x idx ∈ Icc u' v' := fun hx hu hv ↦ by
    have hl : 0 < b idx - a idx := sub_pos.mpr (hab idx)
    rw [hT_symm_apply, mem_Icc, inv_mul_eq_div, le_div_iff₀ hl, div_le_iff₀ hl]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨T '' K₀, hK_sub, hK₀_cpt.image T.continuous, Ψ, hΨ_out, hΨ_img, hΨ_det, hΨ_mp,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hTs : T.symm x ∈ {y : E | (∀ i, i ≠ idx → y i ∈ Icc δ (1 - δ)) ∧
        y idx ∈ Icc δ (1 / 2 - δ)} :=
      ⟨hTs_other hx.1, hTs_last hx.2 (le_of_eq (by dsimp only [idx]; ring))
        (le_of_eq (by dsimp only [idx]; ring))⟩
    change T (Ψ₀ (T.symm x)) = x + ((b idx - a idx) / 2) • eLast
    rw [hΨ₀_B₁ _ hTs]; ext i
    rw [hT_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [eLast, PiLp.single_apply, hT_symm_apply]; dsimp only [idx]
    split_ifs with hi <;> [subst hi; skip] <;>
      · field_simp [(sub_pos.mpr (hab _)).ne']; ring
  · have hTs : T.symm x ∈ {y : E | (∀ i, i ≠ idx → y i ∈ Icc δ (1 - δ)) ∧
        y idx ∈ Icc (1 / 2 + δ) (1 - δ)} :=
      ⟨hTs_other hx.1, hTs_last hx.2 (le_of_eq (by dsimp only [idx]; ring))
        (le_of_eq (by dsimp only [idx]; ring))⟩
    change T (Ψ₀ (T.symm x)) = x - ((b idx - a idx) / 2) • eLast
    rw [hΨ₀_B₂ _ hTs]; ext i
    rw [hT_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [eLast, PiLp.single_apply, hT_symm_apply]; dsimp only [idx]
    split_ifs with hi <;> [subst hi; skip] <;>
      · field_simp [(sub_pos.mpr (hab _)).ne']; ring
end BoxSwap
end EuclideanSpace
end
