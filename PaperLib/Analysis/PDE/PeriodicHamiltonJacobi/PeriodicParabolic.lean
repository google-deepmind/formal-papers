/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicHolderDiff
public import PaperLib.Dynamics.AubryMather.Torus
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import TauCeti.Analysis.Holder.MeanValue
public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
public import TauCeti.Analysis.PDE.Parabolic.Holder.Translation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Classical Parabolic Solvers and Transport-Adjoint Bounds
$\mathbb{Z}^d$-periodic classical parabolic Cauchy and terminal-value solvers on closed space-time
slabs `EuclideanSpace ℝ (Fin d) × [t₀, t₁]`.

## Main declarations

- `TauCeti.PDE.holderSpaceOfPeriodicSlab`, `holderSpaceOfPeriodicContDiffSlab`,
  `holderSpaceOfPeriodicLipschitz`, `ckHolderSpaceOfBoundedC3`,
  `ckHolderSpaceOfPeriodicContDiff`: periodic smooth-to-Hölder constructors.
- `TauCeti.ParabolicC2HolderSpace.translateLIE_eq_self_of_euclideanBackwardParabolic`,
  `translateLIE_eq_self_of_euclideanParabolic`,
  `isLatticePeriodic_euclideanSlabTerminalDataCLE_symm`,
  `isLatticePeriodic_euclideanCauchyDataCLE_symm`: lattice invariance and uniqueness.
- `TauCeti.ParabolicC2HolderSpace.parabolicDiffusionCoeff`, `periodicBackwardAdjoint`,
  `isLatticePeriodic_periodicBackwardAdjoint`, `abs_periodicBackwardAdjoint_le`,
  `energy_identity_periodicBackwardAdjoint`, `l2_gradient_integral_periodicBackwardAdjoint_le`,
  `existsUnique_periodicBackwardAdjoint`: backward periodic transport-adjoint solver and bounds.
- `TauCeti.ParabolicC2HolderSpace.periodicForwardAdjoint`,
  `periodicForwardAdjoint_eq_timeReverseLIE`, `isLatticePeriodic_periodicForwardAdjoint`,
  `abs_periodicForwardAdjoint_le`, `energy_identity_periodicForwardAdjoint`,
  `l2_gradient_integral_periodicForwardAdjoint_le`, `existsUnique_periodicForwardAdjoint`:
  forward periodic transport-adjoint solver and bounds.
- `TauCeti.ParabolicC2HolderSpace.exists_nontrivial_periodicBackwardAdjoint_zero_drift`,
  `exists_sharp_growth_periodicBackwardAdjoint`, `exists_sharp_growth_periodicForwardAdjoint`:
  non-vacuity and sharpness witnesses (`d = 1`).
## References
* Alessio Basti, Fabio Camilli, *$L^p$ Estimates for Numerical Approximation of
  Convex Hamilton-Jacobi Equations*, arXiv:2512.24051 (2025) (CC BY 4.0). -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.ParabolicCauchyRegularity
open TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal

/-! ### 1. Periodic Smooth-to-Hölder Constructors -/

namespace TauCeti.PDE
section PeriodicSlabHolder
variable {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : 0 < α) {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] (f : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ → Y)
  (hf_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ f (slabMk x t)))
  (hf_hol : MemHolder α f)
/-- Build a `HolderSpace α` element on `slab t₀ t₁` from a globally `α`-Hölder (`0 < α`)
function that is `ℤ^d`-periodic in space on every time slice. -/
def holderSpaceOfPeriodicSlab : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) Y :=
  have hcont := hf_hol.holderWith.continuous (by exact_mod_cast hα)
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖f p‖ ≤ M := by
    by_cases ht : t₀ ≤ t₁
    · obtain ⟨M, hM⟩ := ((isCompact_unitCube d).prod (isCompact_Icc (a := t₀)
        (b := t₁))).exists_bound_of_continuousOn (hcont.comp (continuous_slabMk.comp
          (continuous_fst.prodMk ((continuous_projIcc (h := ht)).comp
            continuous_snd)))).continuousOn
      refine ⟨max M 0, le_max_right _ _, fun p ↦ ?_⟩
      let x₀ := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
      obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x₀
      have hm := hM (Dynamics.intShift k x₀, (slabTime p : ℝ))
        ⟨fun i ↦ Ico_subset_Icc_self (hk i), (slabTime p).property⟩
      change ‖f (slabMk (Dynamics.intShift k x₀) (projIcc t₀ t₁ ht (slabTime p : ℝ)))‖ ≤ M at hm
      rw [projIcc_of_mem ht (slabTime p).property, show f (slabMk (Dynamics.intShift k x₀)
          (slabTime p)) =
        f p from by simpa [slabMk_space_slabTime, x₀] using hf_per (slabTime p) x₀ k] at hm
      exact hm.trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun p ↦ (ht ((slabTime p).property.1.trans (slabTime p).property.2)).elim⟩
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f hcont hbd.choose hbd.choose_spec.2) hf_hol
lemma holderSpaceOfPeriodicSlab_def : (holderSpaceOfPeriodicSlab hα f hf_per hf_hol :
    slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ → Y) = f :=
  funext fun p ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ p

@[simp, grind =] theorem holderSpaceOfPeriodicSlab_apply
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    holderSpaceOfPeriodicSlab hα f hf_per hf_hol p = f p :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ p
end PeriodicSlabHolder
section PeriodicContDiffSlab
variable {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1) {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] (f : EuclideanSpace ℝ (Fin d) × ℝ → Y) (hf : ContDiff ℝ 1 f)
  (hf_per : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ f (x, t)))
/-- Build a `HolderSpace α` element on `slab t₀ t₁` (`α ≤ 1`) from a `C¹` function on space-time
that is `ℤ^d`-periodic in space at every time, reusing
`PaperLib.Analysis.ParabolicCauchyRegularity.holderSpaceOfBoundedSlab`. -/
def holderSpaceOfPeriodicContDiffSlab :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) Y :=
  let g : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ → Y :=
    fun p ↦ f ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ))
  if ht : t₀ ≤ t₁ then
    have hKc := (isCompact_unitCube d).prod (isCompact_Icc (a := t₀) (b := t₁))
    have hexM := hKc.exists_bound_of_continuousOn hf.continuous.continuousOn
    have hexL := hKc.exists_bound_of_continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn
    let M := max hexM.choose 0; let L := max hexL.choose 0
    have hmv : ∀ p₁ p₂ : EuclideanSpace ℝ (Fin d) × ℝ,
        p₁.2 ∈ Icc t₀ t₁ → p₂.2 ∈ Icc t₀ t₁ → ‖f p₁ - f p₂‖ ≤ L * ‖p₁ - p₂‖ :=
      fun p₁ p₂ h₁ h₂ ↦ Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun q _ ↦ hf.differentiable one_ne_zero q) (fun q hq ↦ by
          obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube q.1
          let v : EuclideanSpace ℝ (Fin d) × ℝ := (Dynamics.intLatticeVec k, (0 : ℝ))
          have hFT : (fun r ↦ f (r + v)) = f := funext fun r ↦ by
            change f (r.1 + Dynamics.intLatticeVec k, r.2 + 0) = f (r.1, r.2)
            rw [add_zero]; exact hf_per r.2 r.1 k
          have hd : HasFDerivAt f (fderiv ℝ f (q + v)) q := by
            have h1 := ((hf.differentiable one_ne_zero (q + v)).hasFDerivAt.comp q
              ((hasFDerivAt_id q).add_const v)).congr_fderiv (ContinuousLinearMap.comp_id _)
            change HasFDerivAt (fun r ↦ f (r + v)) (fderiv ℝ f (q + v)) q at h1; rwa [hFT] at h1
          rw [hd.fderiv, show q + v = (Dynamics.intShift k q.1, q.2) from Prod.ext rfl (add_zero _)]
          exact (hexL.choose_spec (Dynamics.intShift k q.1, q.2)
            ⟨fun i ↦ Ico_subset_Icc_self (hk i), (Set.mem_prod.mp hq).2⟩).trans (le_max_left _ _))
        (convex_univ.prod (convex_Icc t₀ t₁)) ⟨trivial, h₂⟩ ⟨trivial, h₁⟩
    holderSpaceOfBoundedSlab hα g (M := M) (Lx := L) (Lt := L) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _) (fun p ↦ by
        obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
        have hpx := hf_per (slabTime p : ℝ) (p : ParabolicSpaceTime _).space k
        dsimp only at hpx; change ‖f _‖ ≤ M; rw [← hpx]
        exact (hexM.choose_spec (Dynamics.intShift k (p : ParabolicSpaceTime _).space,
          (slabTime p : ℝ)) ⟨fun i ↦ Ico_subset_Icc_self (hk i), (slabTime p).property⟩).trans
            (le_max_left _ _))
      (fun t x y ↦ by
        simpa [g, Prod.norm_def, dist_eq_norm, sub_self] using
          hmv (x, (t : ℝ)) (y, (t : ℝ)) t.property t.property)
      (fun x t s ↦ by
        simpa [g, Prod.norm_def, Real.norm_eq_abs, sub_self] using
          hmv (x, (t : ℝ)) (x, (s : ℝ)) t.property s.property)
  else holderSpaceOfBoundedSlab hα g (M := 0) (Lx := 0) (Lt := 0) le_rfl le_rfl le_rfl
    (fun p ↦ (ht ((slabTime p).property.1.trans (slabTime p).property.2)).elim)
    (fun t ↦ (ht (t.property.1.trans t.property.2)).elim) (fun _ t ↦ (ht
        (t.property.1.trans t.property.2)).elim)

@[simp, grind =] theorem holderSpaceOfPeriodicContDiffSlab_apply
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    holderSpaceOfPeriodicContDiffSlab (t₀ := t₀) (t₁ := t₁) hα f hf hf_per p =
      f ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) := by
  by_cases ht : t₀ ≤ t₁ <;> simp [holderSpaceOfPeriodicContDiffSlab, ht]
end PeriodicContDiffSlab
/-- Build a `HolderSpace α` element on `EuclideanSpace ℝ (Fin d)` (`α ≤ 1`) from a globally
Lipschitz `ℤ^d`-periodic function, reusing
`PaperLib.Analysis.ParabolicCauchyRegularity.holderSpaceOfBoundedLipschitz`. -/
def holderSpaceOfPeriodicLipschitz {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf_per : Dynamics.IsLatticePeriodic f)
    {K : ℝ≥0} (hf_lip : LipschitzWith K f) : HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  let hbd := hf_per.exists_abs_le hf_lip.continuous
  holderSpaceOfBoundedLipschitz hα f hbd.choose_spec.1 hbd.choose_spec.2 hf_lip

@[simp, grind =] theorem holderSpaceOfPeriodicLipschitz_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf_per : Dynamics.IsLatticePeriodic f)
    {K : ℝ≥0} (hf_lip : LipschitzWith K f) (x : EuclideanSpace ℝ (Fin d)) :
    holderSpaceOfPeriodicLipschitz hα f hf_per hf_lip x = f x :=
  holderSpaceOfBoundedLipschitz_apply _ _ _ _ _ x
/-- Build a `CkHolderSpace 2 α E ℝ` element (`α ≤ 1`) from a globally `C³`-bounded function,
reusing `CkHolderSpace.ofContDiff`. -/
def ckHolderSpaceOfBoundedC3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) (g : E → ℝ) (hg : ContDiff ℝ 3 g)
    (hbdd : ∀ i ≤ 3, ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ i g x‖ ≤ M) : CkHolderSpace 2 α E ℝ :=
  CkHolderSpace.ofContDiff g (hg.of_le (by norm_num)) (fun i hi ↦ hbdd i (hi.trans (by norm_num)))
    (by
      obtain ⟨M₂, hM₂⟩ := hbdd 2 (by decide); obtain ⟨M₃, hM₃⟩ := hbdd 3 le_rfl
      have hdiff :=
        hg.differentiable_iteratedFDeriv (m := 2) (by exact_mod_cast (by norm_num : 2 < 3))
      exact (TauCeti.holderWith_of_norm_le_of_norm_fderiv_le hα hdiff
        (fun x ↦ (hM₂ x).trans (Real.le_coe_toNNReal _)) fun x ↦ by
          rw [norm_fderiv_iteratedFDeriv]; exact (hM₃ x).trans (Real.le_coe_toNNReal _)).memHolder)

@[simp, grind =] theorem ckHolderSpaceOfBoundedC3_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ≥0} (hα : α ≤ 1) (g : E → ℝ) (hg : ContDiff ℝ 3 g)
    (hbdd : ∀ i ≤ 3, ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ i g x‖ ≤ M) (x : E) :
    ckHolderSpaceOfBoundedC3 hα g hg hbdd x = g x := by simp [ckHolderSpaceOfBoundedC3]
/-- Build a `CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ` element (`α ≤ 1`) from a `C³`
`ℤ^d`-periodic function. -/
def ckHolderSpaceOfPeriodicContDiff {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ 3 g)
    (hg_per : Dynamics.IsLatticePeriodic g) : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ :=
  ckHolderSpaceOfBoundedC3 hα g hg fun i hi ↦ by
    have hper : Dynamics.IsLatticePeriodic (fun x ↦ ‖iteratedFDeriv ℝ i g x‖) := fun x k ↦ by
      have hfd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) i (Dynamics.intLatticeVec k) x
      rw [show (fun y ↦ g (y + Dynamics.intLatticeVec k)) = g from funext fun y ↦ hg_per y k] at hfd
      dsimp only; rw [Dynamics.intShift_def, hfd]
    obtain ⟨M, _, hM⟩ := hper.exists_abs_le
      ((hg.of_le (by exact_mod_cast hi)).continuous_iteratedFDeriv le_rfl).norm
    exact ⟨M, fun x ↦ (abs_norm (iteratedFDeriv ℝ i g x)).symm ▸ hM x⟩

@[simp, grind =] theorem ckHolderSpaceOfPeriodicContDiff_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ 3 g)
    (hg_per : Dynamics.IsLatticePeriodic g) (x : EuclideanSpace ℝ (Fin d)) :
    ckHolderSpaceOfPeriodicContDiff hα g hg hg_per x = g x := by
  simp [ckHolderSpaceOfPeriodicContDiff]
end TauCeti.PDE

/-! ### 2. Lattice-Translation Invariance and Uniqueness -/

namespace TauCeti.ParabolicC2HolderSpace
section LatticeInvariance
variable {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
private lemma isLatticePeriodic_fields_of_translateLIE_eq_self
    {u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht}
    (htrans : ∀ k : Fin d → ℤ, translateLIE α ℝ ht (Dynamics.intLatticeVec k) u = u)
    (t : Icc t₀ t₁) :
    Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL u (slabMk x t)) :=
  ⟨fun x k ↦ by
      simpa [translateLIE_apply, slabSpaceMap_slabMk, Dynamics.intShift_def] using
        congrArg (fun v : ParabolicC2HolderSpace α _ ℝ ht ↦ v (slabMk x t)) (htrans k),
   fun x k ↦ by
      simpa [timeDerivL_translateLIE, slabSpaceMap_slabMk, Dynamics.intShift_def] using
        congrArg (fun v : ParabolicC2HolderSpace α _ ℝ ht ↦ timeDerivL v (slabMk x t)) (htrans k),
   fun x k ↦ by
      simpa [spatialFDerivL_translateLIE, slabSpaceMap_slabMk, Dynamics.intShift_def] using
        congrArg (fun v : ParabolicC2HolderSpace α _ ℝ ht ↦ spatialFDerivL v (slabMk x t))
          (htrans k),
   fun x k ↦ by
      simpa [spatialSecondFDerivL_translateLIE, slabSpaceMap_slabMk, Dynamics.intShift_def] using
        congrArg (fun v : ParabolicC2HolderSpace α _ ℝ ht ↦ spatialSecondFDerivL v (slabMk x t))
          (htrans k)⟩
private lemma compIsometryEquivLIE_eq_self_of_periodic
    {f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
    (hf : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ f (slabMk x t))) (k : Fin d → ℤ) :
    HolderSpace.compIsometryEquivLIE α ℝ
      (slabSpaceIsometryEquiv (a := t₀) (b := t₁)
        (IsometryEquiv.addRight (Dynamics.intLatticeVec k))) f = f := by
  ext p; obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simpa [HolderSpace.compIsometryEquivLIE_apply, slabSpaceIsometryEquiv_apply,
    slabSpaceMap_slabMk, Dynamics.intShift_def] using hf t x k
private lemma isLatticePeriodic_of_spatialTraceL_eq
    {u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht} {t : Icc t₀ t₁}
    {g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ} (hu_tr : spatialTraceL t u = g)
    (hg_per : Dynamics.IsLatticePeriodic (g : EuclideanSpace ℝ (Fin d) → ℝ)) :
    Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x t)) := fun x k ↦ by
  have h1 (y) : u (slabMk y t) = g y := by
    simpa only [spatialTraceL_apply] using congrArg (· y) hu_tr
  dsimp only; rw [h1, h1, hg_per x k]
section TranslateUniq
variable {a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
  {b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
  {c f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ}
  {u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht}
/-- **Lattice-translation invariance for backward parabolic terminal-value problems.** -/
theorem translateLIE_eq_self_of_euclideanBackwardParabolic (hα : α ≤ 1)
    (ha_deg : ∀ p (ξ : EuclideanSpace ℝ (Fin d)),
      0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ha_per : ∀ i j (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ a i j (slabMk x t)))
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hc_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ c (slabMk x t)))
    (hf_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ f (slabMk x t)))
    (hu_pde : euclideanBackwardParabolicOperatorL hα a b c u = f)
    (hu_term : Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩)))
    (k : Fin d → ℤ) : translateLIE α ℝ ht (Dynamics.intLatticeVec k) u = u := by
  refine eq_of_euclideanBackwardParabolicOperatorL_eq hα (b := b) (c := c) ha_deg ?_ fun x ↦ by
    simpa [translateLIE_apply, slabSpaceMap_slabMk, Dynamics.intShift_def] using hu_term x k
  have htr := euclideanBackwardParabolicOperatorL_translateLIE hα (Dynamics.intLatticeVec k) a b c u
  simp only [compIsometryEquivLIE_eq_self_of_periodic (ha_per _ _) k,
    compIsometryEquivLIE_eq_self_of_periodic (hb_per _) k,
    compIsometryEquivLIE_eq_self_of_periodic hc_per k, hu_pde,
    compIsometryEquivLIE_eq_self_of_periodic hf_per k] at htr
  exact htr.trans hu_pde.symm
/-- **Lattice-translation invariance for forward parabolic Cauchy problems.** -/
theorem translateLIE_eq_self_of_euclideanParabolic (hα : α ≤ 1)
    (ha_deg : ∀ p (ξ : EuclideanSpace ℝ (Fin d)),
      0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ha_per : ∀ i j (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ a i j (slabMk x t)))
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hc_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ c (slabMk x t)))
    (hf_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ f (slabMk x t)))
    (hu_pde : euclideanParabolicOperatorL hα a b c u = f)
    (hu_init : Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩)))
    (k : Fin d → ℤ) : translateLIE α ℝ ht (Dynamics.intLatticeVec k) u = u := by
  refine eq_of_euclideanParabolicOperatorL_eq hα (b := b) (c := c) ha_deg ?_ fun x ↦ by
    simpa [translateLIE_apply, slabSpaceMap_slabMk, Dynamics.intShift_def] using hu_init x k
  have htr := euclideanParabolicOperatorL_translateLIE hα (Dynamics.intLatticeVec k) a b c u
  simp only [compIsometryEquivLIE_eq_self_of_periodic (ha_per _ _) k,
    compIsometryEquivLIE_eq_self_of_periodic (hb_per _) k,
    compIsometryEquivLIE_eq_self_of_periodic hc_per k, hu_pde,
    compIsometryEquivLIE_eq_self_of_periodic hf_per k] at htr
  exact htr.trans hu_pde.symm
end TranslateUniq
section LatticeCLE
variable (hα : 0 < α) (hα1 : α < 1)
  (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
  (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
  (c f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ) {lam : ℝ} (hlam : 0 < lam)
  (ha_low : ∀ p (ξ : EuclideanSpace ℝ (Fin d)),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
/-- If `(a, b, c)`, `f`, and `g` are `ℤ^d`-periodic in space, then
`(euclideanSlabTerminalDataCLE ...).symm (f, g)` and all derivatives are `ℤ^d`-periodic on
slices. -/
theorem isLatticePeriodic_euclideanSlabTerminalDataCLE_symm
    (ha_per : ∀ i j (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ a i j (slabMk x t)))
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hc_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ c (slabMk x t)))
    (hf_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ f (slabMk x t)))
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ)
    (hg_per : Dynamics.IsLatticePeriodic (g : EuclideanSpace ℝ (Fin d) → ℝ)) (t : Icc t₀ t₁) :
    let u := (euclideanSlabTerminalDataCLE ht hα hα1 a b c hlam ha_low).symm (f, g)
    Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL u (slabMk x t)) := by
  intro u; obtain ⟨hu_pde, hu_tr⟩ :=
    (euclideanSlabTerminalDataCLE_symm_eq_iff ht hα hα1 a b c hlam ha_low f g u).mp rfl
  exact isLatticePeriodic_fields_of_translateLIE_eq_self (fun k ↦
    translateLIE_eq_self_of_euclideanBackwardParabolic hα1.le (fun p ξ ↦
      (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans (ha_low p ξ)) ha_per hb_per hc_per hf_per
      hu_pde (isLatticePeriodic_of_spatialTraceL_eq hu_tr hg_per) k) t
/-- If `(a, b, c)`, `f`, and `g` are `ℤ^d`-periodic in space, then
`(euclideanCauchyDataCLE ...).symm (f, g)` and all derivatives are `ℤ^d`-periodic on slices. -/
theorem isLatticePeriodic_euclideanCauchyDataCLE_symm
    (ha_per : ∀ i j (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ a i j (slabMk x t)))
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hc_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ c (slabMk x t)))
    (hf_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ f (slabMk x t)))
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ)
    (hg_per : Dynamics.IsLatticePeriodic (g : EuclideanSpace ℝ (Fin d) → ℝ)) (t : Icc t₀ t₁) :
    let u := (euclideanCauchyDataCLE ht hα hα1 a b c hlam ha_low).symm (f, g)
    Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL u (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL u (slabMk x t)) := by
  intro u; obtain ⟨hu_pde, hu_tr⟩ :=
    (euclideanCauchyDataCLE_symm_eq_iff ht hα hα1 a b c hlam ha_low f g u).mp rfl
  exact isLatticePeriodic_fields_of_translateLIE_eq_self (fun k ↦
    translateLIE_eq_self_of_euclideanParabolic hα1.le (fun p ξ ↦
      (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans (ha_low p ξ)) ha_per hb_per hc_per hf_per
      hu_pde (isLatticePeriodic_of_spatialTraceL_eq hu_tr hg_per) k) t
end LatticeCLE
end LatticeInvariance

/-! ### 3. Periodic Integration by Parts and Energy Identity -/
section PeriodicEnergyIBP
private lemma sum_sq_apply_single_eq_norm_sq {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∑ i : Fin d, (L (EuclideanSpace.single i 1)) ^ 2 = ‖L‖ ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L
  rw [← (InnerProductSpace.toDual ℝ _).symm.norm_map L, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show v i = L (EuclideanSpace.single i 1) by
    rw [← EuclideanSpace.inner_basisFun_real (Fin d) v i, EuclideanSpace.basisFun_apply,
      InnerProductSpace.toDual_symm_apply], Real.norm_eq_abs, sq_abs]
private lemma integral_fundamentalCube_eq_unitCube {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin d) → E) :
    (∫ x in Dynamics.fundamentalCube d, f x) = ∫ x in unitCube d, f x := by
  rw [Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def, volume_restrict_unitCubeIco_eq]
private lemma integrableOn_unitCube_of_cont {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) : IntegrableOn f (unitCube d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_unitCube d)
private lemma setIntegral_fundamentalCube_le_const {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ} (hf : Continuous f) (hC : ∀ x, f x ≤ C) :
    (∫ x in Dynamics.fundamentalCube d, f x) ≤ C := by
  rw [integral_fundamentalCube_eq_unitCube,
    ← (by simp [Measure.real_def] : (∫ _ in unitCube d, C) = C)]
  exact setIntegral_mono_on (integrableOn_unitCube_of_cont hf) (integrableOn_const (by simp))
    (measurableSet_unitCube d) fun x _ ↦ hC x
private lemma isZPeriodic_of_isLatticePeriodic {d : ℕ} {E : Type*}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Dynamics.IsLatticePeriodic f) : IsZPeriodic f :=
  fun x k ↦ by simpa [Dynamics.intShift_def, Dynamics.intLatticeVec_def] using hf x k
private lemma continuous_slabMk_right {E : Type*} [TopologicalSpace E] {t₀ t₁ : ℝ}
    (t : Icc t₀ t₁) : Continuous (fun x : E ↦ slabMk x t) :=
  continuous_slabMk.comp (continuous_id.prodMk continuous_const)
private lemma continuous_spatialFDeriv_apply {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) (t : Icc t₀ t₁)
    (v : EuclideanSpace ℝ (Fin d)) : Continuous (fun x ↦ spatialFDerivL u (slabMk x t) v) :=
  ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (spatialFDerivL u).continuous).comp
    (continuous_slabMk_right t)
private lemma continuous_spatialSecondFDeriv_apply {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) (t : Icc t₀ t₁)
    (v w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ spatialSecondFDerivL u (slabMk x t) v w) :=
  ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp ((ContinuousLinearMap.apply ℝ _ v
    ).continuous.comp (spatialSecondFDerivL u).continuous)).comp (continuous_slabMk_right t)
private lemma continuous_integral_fundamentalCube_slab {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (F : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ → ℝ) (hF_cont : Continuous F)
    {C : ℝ} (hF_bd : ∀ p, |F p| ≤ C) : Continuous (fun s : ℝ ↦
      ∫ x in Dynamics.fundamentalCube d, F (slabMk x (projIcc t₀ t₁ ht s))) := by
  simp_rw [integral_fundamentalCube_eq_unitCube]
  have hc := hF_cont.comp (continuous_slabMk.comp (continuous_snd.prodMk
    ((continuous_projIcc (h := ht)).comp
      (continuous_fst (X := ℝ) (Y := EuclideanSpace ℝ (Fin d))))))
  rw [← continuousOn_univ]
  exact continuousOn_of_dominated
    (fun s _ ↦ (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s _ ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hF_bd _)
    (integrable_const C)
    (Eventually.of_forall fun x ↦ (hc.comp (continuous_id.prodMk continuous_const)).continuousOn)
private lemma laplacian_spatialSlice_eq_sum {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁) :
    Laplacian.laplacian (fun y ↦ u (slabMk y t)) x = ∑ i : Fin d,
      spatialSecondFDerivL u (slabMk x t) (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [u.iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.basisFun_apply]
private lemma inner_gradient_spatialSlice_eq_sum {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (v x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁) :
    inner ℝ v (gradient (fun y ↦ u (slabMk y t)) x) =
      ∑ i : Fin d, v i * spatialFDerivL u (slabMk x t) (EuclideanSpace.single i 1) := by
  rw [inner_gradient_right, conj_trivial, u.fderiv_eq]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    smul_eq_mul]
private lemma integral_fundamentalCube_mul_laplacian_eq_neg {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    {ht : t₀ < t₁} (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (t : Icc t₀ t₁) (hu_per : Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x t))) :
    (∫ x in Dynamics.fundamentalCube d, u (slabMk x t) * ∑ i : Fin d,
        spatialSecondFDerivL u (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)) =
      - ∫ x in Dynamics.fundamentalCube d, ‖spatialFDerivL u (slabMk x t)‖ ^ 2 := by
  simp_rw [integral_fundamentalCube_eq_unitCube]
  have hu_cd2 := u.contDiff_spatialSlice t; have hu_z := isZPeriodic_of_isLatticePeriodic hu_per
  have hvc := (valueL u).continuous.comp (continuous_slabMk_right (E := EuclideanSpace ℝ (Fin d)) t)
  have hterm : ∀ i : Fin d, (∫ x in unitCube d, u (slabMk x t) * spatialSecondFDerivL u
      (slabMk x t) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      - ∫ x in unitCube d, (spatialFDerivL u (slabMk x t) (EuclideanSpace.single i 1)) ^ 2 := by
    intro i; let du : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ spatialFDerivL u (slabMk x t) (EuclideanSpace.single i 1)
    have hdu_eq : du = fun x ↦ fderiv ℝ (fun y ↦ u (slabMk y t)) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ by simp [du, u.fderiv_eq]
    have hdu_fd : ∀ x, fderiv ℝ du x (EuclideanSpace.single i 1) = spatialSecondFDerivL u
        (slabMk x t) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun x ↦ by
      have hd := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
        (u.hasSpatialSecondFDerivAt t x)
      change HasFDerivAt du _ x at hd
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single i 1)) hd.fderiv
    have hibp := integral_unitCube_fderiv_mul_eq_neg (f := du) (g := fun x ↦ u (slabMk x t))
      (by rw [hdu_eq]; exact (hu_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      (hu_cd2.of_le (by norm_num))
      (by rw [hdu_eq]; exact hu_z.fderiv_apply (EuclideanSpace.single i 1)) hu_z i
    simp_rw [hdu_fd, u.fderiv_eq] at hibp
    rw [setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _, hibp]
    congr 1; exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by dsimp [du]; ring
  have hsum1 : ∀ i : Fin d, IntegrableOn (fun x ↦ u (slabMk x t) * spatialSecondFDerivL u
      (slabMk x t) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (unitCube d) volume :=
    fun i ↦ integrableOn_unitCube_of_cont (hvc.mul (continuous_spatialSecondFDeriv_apply u t _ _))
  have hsum2 : ∀ i : Fin d, IntegrableOn (fun x ↦
      (spatialFDerivL u (slabMk x t) (EuclideanSpace.single i 1)) ^ 2) (unitCube d) volume :=
    fun i ↦ integrableOn_unitCube_of_cont ((continuous_spatialFDeriv_apply u t _).pow 2)
  simp_rw [Finset.mul_sum]; rw [integral_finsetSum _ fun i _ ↦ hsum1 i]
  simp_rw [hterm, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hsum2 i]
  congr 1; exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦
    sum_sq_apply_single_eq_norm_sq (spatialFDerivL u (slabMk x t))
private lemma integral_fundamentalCube_transport_div_eq {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    {ht : t₀ < t₁} (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (t : Icc t₀ t₁) (hu_per : Dynamics.IsLatticePeriodic (fun x ↦ u (slabMk x t)))
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (hb_per : ∀ i, Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hb_cd : ∀ i, ContDiff ℝ 1 (fun x ↦ b i (slabMk x t)))
    (divb : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (hdiv : ∀ x, divb (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ b i (slabMk y t)) x (EuclideanSpace.single i 1)) :
    (∫ x in Dynamics.fundamentalCube d, (u (slabMk x t) * ∑ i : Fin d, b i (slabMk x t) *
        spatialFDerivL u (slabMk x t) (EuclideanSpace.single i 1) +
        divb (slabMk x t) * u (slabMk x t) ^ 2)) =
      (1 / 2 : ℝ) * ∫ x in Dynamics.fundamentalCube d, divb (slabMk x t) * u (slabMk x t) ^ 2 := by
  simp_rw [integral_fundamentalCube_eq_unitCube]
  let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ b i (slabMk x t))
  have hB_cd : ContDiff ℝ 1 B :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr hb_cd)
  have hibp := integral_unitCube_div_mul_eq_neg_sum hB_cd
    (((u.contDiff_spatialSlice t).of_le (by norm_num)).pow 2)
    (isZPeriodic_of_isLatticePeriodic (f := B) fun x k ↦ by ext i; exact hb_per i x k)
    ((isZPeriodic_of_isLatticePeriodic hu_per).comp (· ^ 2))
  have hdivB : ∀ x, (∑ k : Fin d, fderiv ℝ B x (EuclideanSpace.single k 1) k) =
      divb (slabMk x t) := fun x ↦ by
    rw [hdiv x]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
      (hB_cd.differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt (fun y ↦ b k (slabMk y t)) _ x at hd
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1))
      hd.fderiv).symm
  have hdu2 (k) (x) : fderiv ℝ (fun y ↦ u (slabMk y t) ^ 2) x (EuclideanSpace.single k 1) =
      2 * (u (slabMk x t) * spatialFDerivL u (slabMk x t) (EuclideanSpace.single k 1)) := by
    have hev := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single k 1)) ((u.hasSpatialFDerivAt t x).pow 2).fderiv
    simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul] at hev; rw [hev]; ring
  simp_rw [hdivB, hdu2, show ∀ x, ∑ k : Fin d, B x k * (2 * (u (slabMk x t) *
    spatialFDerivL u (slabMk x t) (EuclideanSpace.single k 1))) = 2 * (u (slabMk x t) * ∑ k : Fin d,
    b k (slabMk x t) * spatialFDerivL u (slabMk x t) (EuclideanSpace.single k 1)) from fun x ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [B]; ring] at hibp
  have hc := continuous_slabMk_right (E := EuclideanSpace ℝ (Fin d)) t
  have hvc := (valueL u).continuous.comp hc
  have hI1 : IntegrableOn (fun x ↦ u (slabMk x t) * ∑ i : Fin d, b i (slabMk x t) *
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single i 1)) (unitCube d) volume :=
    integrableOn_unitCube_of_cont (hvc.mul (continuous_finsetSum _ fun k _ ↦
      ((b k).continuous.comp hc).mul (continuous_spatialFDeriv_apply u t _)))
  have hI2 : IntegrableOn (fun x ↦ divb (slabMk x t) * u (slabMk x t) ^ 2) (unitCube d) volume :=
    integrableOn_unitCube_of_cont ((divb.continuous.comp hc).mul (hvc.pow 2))
  rw [integral_const_mul] at hibp; rw [integral_add hI1 hI2]; linarith
private lemma intervalIntegral_integral_fundamentalCube_mul_timeDerivL_eq {d : ℕ} {α : ℝ≥0}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) :
    (∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        u (slabMk x (projIcc t₀ t₁ ht.le t)) * timeDerivL u (slabMk x (projIcc t₀ t₁ ht.le t))) =
      (1 / 2 : ℝ) *
        ((∫ x in Dynamics.fundamentalCube d, u (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) ^ 2) -
          ∫ x in Dynamics.fundamentalCube d, u (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) ^ 2) := by
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ u (slabMk x (projIcc t₀ t₁ ht.le s))
  let wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ timeDerivL u (slabMk x (projIcc t₀ t₁ ht.le s))
  let E : ℝ → ℝ := fun s ↦ ∫ x in unitCube d, (w s x) ^ 2
  let E' : ℝ → ℝ := fun s ↦ 2 * ∫ x in unitCube d, w s x * wt s x
  have hCw (p) : |u p| ≤ ‖valueL u‖ := by
    simpa [Real.norm_eq_abs] using (valueL u).norm_coe_le_norm p
  have hCwt (p) : |timeDerivL u p| ≤ ‖timeDerivL u‖ := by
    simpa [Real.norm_eq_abs] using (timeDerivL u).norm_apply_le p
  have hslab := continuous_slabMk.comp (continuous_snd.prodMk ((continuous_projIcc
    (h := ht.le)).comp (continuous_fst (X := ℝ) (Y := EuclideanSpace ℝ (Fin d)))))
  have hw := (valueL u).continuous.comp hslab; have hwt := (timeDerivL u).continuous.comp hslab
  have hE_cont : ContinuousOn E (Icc t₀ t₁) := by
    simpa only [integral_fundamentalCube_eq_unitCube] using
      (continuous_integral_fundamentalCube_slab ht.le (fun p ↦ u p ^ 2)
        ((valueL u).continuous.pow 2) fun p ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCw p) 2).continuousOn
  have hE'_cont : ContinuousOn E' (Icc t₀ t₁) := by
    have hc := continuous_integral_fundamentalCube_slab ht.le (fun p ↦ u p * timeDerivL u p)
      ((valueL u).continuous.mul (timeDerivL u).continuous) (C := ‖valueL u‖ * ‖timeDerivL u‖)
      fun p ↦ by rw [abs_mul]; exact mul_le_mul (hCw p) (hCwt p) (abs_nonneg _) (norm_nonneg _)
    exact (continuous_const.mul (by simpa only [integral_fundamentalCube_eq_unitCube]
      using hc)).continuousOn
  have hE_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt E (E' s) s := fun s hs ↦ by
    have hwr (r : ℝ) : Continuous (w r) := hw.comp (continuous_const.prodMk continuous_id)
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (unitCube d))
      (F := fun r x ↦ w r x ^ 2) (F' := fun r x ↦ 2 * (w r x * wt r x))
      (Ioo_mem_nhds hs.1 hs.2) (Eventually.of_forall fun r ↦ ((hwr r).pow 2).aestronglyMeasurable)
      ((integrable_const (‖valueL u‖ ^ 2)).mono' ((hwr s).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCw _) 2))
      (continuous_const.mul ((hwr s).mul
        (hwt.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun x τ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hCw _) (hCwt _) (abs_nonneg _) (norm_nonneg _)) zero_le_two)
      (integrable_const (2 * (‖valueL u‖ * ‖timeDerivL u‖)))
      (Eventually.of_forall fun x τ hτ ↦ by
        have hd : HasDerivAt (fun r ↦ w r x) (wt τ x) τ := by
          simpa [w, wt, timeExtension_def, projIcc_of_mem ht.le (Ioo_subset_Icc_self hτ)] using
            (u.hasTimeDerivWithinAt x ⟨τ, Ioo_subset_Icc_self hτ⟩).hasDerivAt
              (Icc_mem_nhds hτ.1 hτ.2)
        exact (hd.pow 2).congr_deriv (by ring))).2).congr_deriv
      (by dsimp [E']; exact integral_const_mul 2 _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hE_cont hE_deriv
    (hE'_cont.intervalIntegrable_of_Icc ht.le)
  simp_rw [integral_fundamentalCube_eq_unitCube]
  rw [show (fun s ↦ ∫ x in unitCube d, w s x * wt s x) = fun s ↦ (1 / 2 : ℝ) * E' s from
    funext fun s ↦ by dsimp [E']; ring, intervalIntegral.integral_const_mul, hftc]; simp [E, w]
private lemma continuous_integral_div_mul_sq {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (divb : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) :
    Continuous (fun s : ℝ ↦ ∫ x in Dynamics.fundamentalCube d,
      divb (slabMk x (projIcc t₀ t₁ ht.le s)) * u (slabMk x (projIcc t₀ t₁ ht.le s)) ^ 2) :=
  continuous_integral_fundamentalCube_slab ht.le (fun p ↦ divb p * u p ^ 2)
    (divb.continuous.mul ((valueL u).continuous.pow 2)) fun p ↦ by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using divb.norm_apply_le p)
        (pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using (valueL u).norm_coe_le_norm p) 2)
        (sq_nonneg _) (norm_nonneg _)
private lemma isLatticePeriodic_div_of_eq {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (divb : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hdiv_eq : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divb (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ b i (slabMk y t)) x (EuclideanSpace.single i 1))
    (t : Icc t₀ t₁) : Dynamics.IsLatticePeriodic (fun x ↦ divb (slabMk x t)) := fun x k ↦ by
  dsimp only; rw [hdiv_eq t, hdiv_eq t]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Dynamics.intShift_def]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    ((isZPeriodic_of_isLatticePeriodic (hb_per i t)).fderiv x k)
end PeriodicEnergyIBP

/-! ### 4. Viscous Periodic Transport-Adjoint Solvers (Backward & Forward) -/
section PeriodicTransportAdjoint
/-- Scalar diagonal diffusion matrix `η δ_{ij}` in `HolderSpace α (slab t₀ t₁) ℝ`. -/
def parabolicDiffusionCoeff {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0} (η : ℝ) (i j : Fin d) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ :=
  HolderSpace.const ((η • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)

@[simp, grind =] theorem parabolicDiffusionCoeff_apply {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0}
    (η : ℝ) (i j : Fin d) (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    parabolicDiffusionCoeff (α := α) (t₀ := t₀) (t₁ := t₁) η i j p =
      if i = j then η else 0 := by by_cases h : i = j <;> simp [parabolicDiffusionCoeff, h]
theorem parabolicDiffusionCoeff_toQuadraticForm' {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0}
    (η : ℝ) (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ parabolicDiffusionCoeff (α := α) η i j p).toQuadraticForm' ξ =
      η * ‖ξ‖ ^ 2 := by
  have hM : (Matrix.of fun i j ↦ parabolicDiffusionCoeff (α := α) η i j p) =
      η • (1 : Matrix (Fin d) (Fin d) ℝ) := by ext i j; simp [parabolicDiffusionCoeff]
  rw [hM, Matrix.toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul, PDE.toQuadraticForm'_one]
private lemma isLatticePeriodic_parabolicDiffusionCoeff {d : ℕ} {t₀ t₁ : ℝ} {α : ℝ≥0}
    (η : ℝ) (i j : Fin d) (t : Icc t₀ t₁) :
    Dynamics.IsLatticePeriodic (fun x ↦ parabolicDiffusionCoeff (α := α) η i j (slabMk x t)) :=
  fun _ _ ↦ by simp [parabolicDiffusionCoeff]
private lemma periodic_diffusion_sum_eq {d : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (η : ℝ) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    (∑ i : Fin d, ∑ j : Fin d, parabolicDiffusionCoeff (α := α) η i j p *
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      η * ∑ i : Fin d, spatialSecondFDerivL u p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [parabolicDiffusionCoeff_apply]

/-! #### 4a. Backward conservative transport-adjoint solver -/
section BackwardAdjoint
variable {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) {η : ℝ} (hη : 0 < η)
  (b : Fin d → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
  (divb : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
  (ρT : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ)
/-- Unique classical solution `ρ ∈ C_b^{2+1/2, 1+1/4}` of
`∂ₜρ + η Δρ + ⟨b, ∇_x ρ⟩ + (div_x b) ρ = 0` on `ℝ^d × [t₀, t₁]` with `ρ(·, t₁) = ρT`. -/
def periodicBackwardAdjoint :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht :=
  (euclideanSlabTerminalDataCLE ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge)).symm (0, ρT)
theorem periodicBackwardAdjoint_def : periodicBackwardAdjoint ht hη b divb ρT =
    (euclideanSlabTerminalDataCLE ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
      (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge)).symm (0, ρT) := rfl
/-- `periodicBackwardAdjoint` solves the homogeneous backward parabolic operator equation. -/
theorem periodicBackwardAdjoint_pde :
    euclideanBackwardParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (parabolicDiffusionCoeff η) b divb (periodicBackwardAdjoint ht hη b divb ρT) = 0 :=
  ((euclideanSlabTerminalDataCLE_symm_eq_iff ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge) 0 ρT _).mp rfl).1
/-- Pointwise classical PDE `∂ₜρ + η Δρ + ⟨b, ∇_x ρ⟩ + (div_x b) ρ = 0`. -/
theorem periodicBackwardAdjoint_pde_laplacian (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁) :
    let ρ := periodicBackwardAdjoint ht hη b divb ρT
    timeDerivL ρ (slabMk x t) + η * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x +
      inner ℝ (WithLp.toLp 2 (fun i ↦ b i (slabMk x t))) (gradient (fun y ↦ ρ (slabMk y t)) x) +
      divb (slabMk x t) * ρ (slabMk x t) = 0 := by
  intro ρ; have hp := congrArg (fun f : HolderSpace (1 / 2 : ℝ≥0) _ ℝ ↦ f (slabMk x t))
    (periodicBackwardAdjoint_pde ht hη b divb ρT)
  simp only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply,
    periodic_diffusion_sum_eq] at hp
  rw [laplacian_spatialSlice_eq_sum, inner_gradient_spatialSlice_eq_sum]; simpa [add_assoc] using hp
@[simp] theorem periodicBackwardAdjoint_terminal (x : EuclideanSpace ℝ (Fin d)) :
    periodicBackwardAdjoint ht hη b divb ρT (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) = ρT x := by
  have htr := ((euclideanSlabTerminalDataCLE_symm_eq_iff ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge) 0 ρT _).mp rfl).2
  rw [periodicBackwardAdjoint_def]; simpa only [spatialTraceL_apply] using congrArg (· x) htr
/-- Uniqueness for `periodicBackwardAdjoint`. -/
theorem periodicBackwardAdjoint_unique
    {u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht}
    (hu_pde : euclideanBackwardParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (parabolicDiffusionCoeff η) b divb u = 0)
    (hu_term : ∀ x, u (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) = ρT x) :
    u = periodicBackwardAdjoint ht hη b divb ρT :=
  eq_of_euclideanBackwardParabolicOperatorL_eq (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).symm ▸
      mul_nonneg hη.le (sq_nonneg _))
    (hu_pde.trans (periodicBackwardAdjoint_pde ht hη b divb ρT).symm)
    (fun x ↦ (hu_term x).trans (periodicBackwardAdjoint_terminal ht hη b divb ρT x).symm)
/-- Spatial `ℤ^d`-periodicity of `periodicBackwardAdjoint` and all of its parabolic derivatives. -/
theorem isLatticePeriodic_periodicBackwardAdjoint
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hdiv_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ divb (slabMk x t)))
    (hρT_per : Dynamics.IsLatticePeriodic (ρT : EuclideanSpace ℝ (Fin d) → ℝ)) (t : Icc t₀ t₁) :
    let ρ := periodicBackwardAdjoint ht hη b divb ρT
    Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL ρ (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL ρ (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL ρ (slabMk x t)) :=
  isLatticePeriodic_euclideanSlabTerminalDataCLE_symm (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb 0 hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge)
    (isLatticePeriodic_parabolicDiffusionCoeff η) hb_per hdiv_per (fun _ _ _ ↦ rfl) ρT hρT_per t
/-- **Uniform $L^\infty$ bound for `periodicBackwardAdjoint`**, depending only on `C_div ≥ 0`, `M`,
and `t₁ - t`. -/
theorem abs_periodicBackwardAdjoint_le {C_div : ℝ} (hCdiv : 0 ≤ C_div)
    (hdiv_le : ∀ p, divb p ≤ C_div) {M : ℝ} (hM : ∀ x, |ρT x| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁) :
    |periodicBackwardAdjoint ht hη b divb ρT (slabMk x t)| ≤ Real.exp (C_div * (t₁ - t)) * M := by
  simpa using abs_le_exp_mul_mul_add_mul_of_abs_euclideanBackwardParabolicOperatorL_le
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (a := parabolicDiffusionCoeff η) (b := b) (c := divb)
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).symm ▸
      mul_nonneg hη.le (sq_nonneg _)) hdiv_le hCdiv (M := M) (K := 0)
    (periodicBackwardAdjoint ht hη b divb ρT)
    (fun q ↦ by rw [periodicBackwardAdjoint_pde, HolderSpace.zero_apply, abs_zero])
    (fun y ↦ by rw [periodicBackwardAdjoint_terminal]; exact hM y) (slabMk x t)
/-- **Exact $L^2(Q)$ energy identity for `periodicBackwardAdjoint`** over `[t₀, t₁]`. -/
theorem energy_identity_periodicBackwardAdjoint
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hb_cd : ∀ i (t : Icc t₀ t₁), ContDiff ℝ 1 (fun x ↦ b i (slabMk x t)))
    (hdiv_eq : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divb (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ b i (slabMk y t)) x (EuclideanSpace.single i 1))
    (hρT_per : Dynamics.IsLatticePeriodic (ρT : EuclideanSpace ℝ (Fin d) → ℝ)) :
    let ρ := periodicBackwardAdjoint ht hη b divb ρT
    (1 / 2 : ℝ) * (∫ x in Dynamics.fundamentalCube d,
        ρ (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) ^ 2) +
      η * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
          ‖spatialFDerivL ρ (slabMk x (projIcc t₀ t₁ ht.le t))‖ ^ 2 =
      (1 / 2 : ℝ) * (∫ x in Dynamics.fundamentalCube d, ρT x ^ 2) +
        (1 / 2 : ℝ) * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
          divb (slabMk x (projIcc t₀ t₁ ht.le t)) *
            ρ (slabMk x (projIcc t₀ t₁ ht.le t)) ^ 2 := by
  intro ρ
  have hρ_per (t : Icc t₀ t₁) : Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t)) :=
    (isLatticePeriodic_periodicBackwardAdjoint ht hη b divb ρT hb_per
      (isLatticePeriodic_div_of_eq b divb hb_per hdiv_eq) hρT_per t).1
  have hslice_eq (s : ℝ) : let t := projIcc t₀ t₁ ht.le s
      η * (∫ x in Dynamics.fundamentalCube d, ‖spatialFDerivL ρ (slabMk x t)‖ ^ 2) =
        (∫ x in Dynamics.fundamentalCube d, ρ (slabMk x t) * timeDerivL ρ (slabMk x t)) +
          (1 / 2 : ℝ) * ∫ x in Dynamics.fundamentalCube d,
            divb (slabMk x t) * ρ (slabMk x t) ^ 2 := by
    intro t; let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let F (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
      (ρ (slabMk x t) * timeDerivL ρ (slabMk x t) + η * (ρ (slabMk x t) *
        ∑ i : Fin d, spatialSecondFDerivL ρ (slabMk x t) (e i) (e i))) +
      (ρ (slabMk x t) * ∑ i : Fin d, b i (slabMk x t) * spatialFDerivL ρ (slabMk x t) (e i) +
        divb (slabMk x t) * ρ (slabMk x t) ^ 2)
    have hpde_int : (∫ x in unitCube d, F x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        have hp := congrArg (· (slabMk x t)) (periodicBackwardAdjoint_pde ht hη b divb ρT)
        simp only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply,
          periodic_diffusion_sum_eq] at hp
        rw [show F x = ρ (slabMk x t) * (timeDerivL ρ (slabMk x t) + (η * ∑ i,
          spatialSecondFDerivL ρ (slabMk x t) (e i) (e i) + ∑ i, b i (slabMk x t) *
          spatialFDerivL ρ (slabMk x t) (e i) + divb (slabMk x t) * ρ (slabMk x t))) by
          dsimp [F]; ring, hp, mul_zero]
    have hc := continuous_slabMk_right (E := EuclideanSpace ℝ (Fin d)) t
    have hvc := (valueL ρ).continuous.comp hc
    have ht0 : IntegrableOn (fun x ↦ ρ (slabMk x t) * timeDerivL ρ (slabMk x t))
        (unitCube d) volume :=
      integrableOn_unitCube_of_cont (hvc.mul ((timeDerivL ρ).continuous.comp hc))
    have hlap : IntegrableOn (fun x ↦ η * (ρ (slabMk x t) * ∑ i : Fin d,
        spatialSecondFDerivL ρ (slabMk x t) (e i) (e i))) (unitCube d) volume :=
      integrableOn_unitCube_of_cont (continuous_const.mul (hvc.mul (continuous_finsetSum _
        fun i _ ↦ continuous_spatialSecondFDeriv_apply ρ t (e i) (e i))))
    have htr : IntegrableOn (fun x ↦ ρ (slabMk x t) * ∑ i : Fin d, b i (slabMk x t) *
        spatialFDerivL ρ (slabMk x t) (e i) + divb (slabMk x t) * ρ (slabMk x t) ^ 2)
        (unitCube d) volume :=
      integrableOn_unitCube_of_cont ((hvc.mul (continuous_finsetSum _ fun i _ ↦
        ((b i).continuous.comp hc).mul (continuous_spatialFDeriv_apply ρ t (e i)))).add
        ((divb.continuous.comp hc).mul (hvc.pow 2)))
    have h12 := integral_add ht0 hlap; have h123 := integral_add (ht0.add hlap) htr
    dsimp only [Pi.add_apply] at h12 h123; dsimp only [F] at hpde_int
    rw [h123, h12, integral_const_mul] at hpde_int
    dsimp only [e] at hpde_int; simp_rw [← integral_fundamentalCube_eq_unitCube] at hpde_int
    rw [integral_fundamentalCube_mul_laplacian_eq_neg ρ t (hρ_per t),
      integral_fundamentalCube_transport_div_eq ρ t (hρ_per t) b (fun i ↦ hb_per i t)
        (fun i ↦ hb_cd i t) divb (hdiv_eq t)] at hpde_int; linarith
  have hcont_t := continuous_integral_fundamentalCube_slab ht.le (fun p ↦ ρ p * timeDerivL ρ p)
    ((valueL ρ).continuous.mul (timeDerivL ρ).continuous) fun p ↦ by
      rw [abs_mul]; exact mul_le_mul
        (by simpa [Real.norm_eq_abs] using (valueL ρ).norm_coe_le_norm p)
        (by simpa [Real.norm_eq_abs] using (timeDerivL ρ).norm_apply_le p) (abs_nonneg _)
        (norm_nonneg _)
  have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := t₀) (b := t₁) fun s _ ↦
    hslice_eq s
  have hi_add := intervalIntegral.integral_add (μ := volume) (hcont_t.intervalIntegrable t₀ t₁)
    (((continuous_integral_div_mul_sq divb ρ).intervalIntegrable t₀ t₁).const_mul (1 / 2 : ℝ))
  rw [intervalIntegral.integral_const_mul, hi_add, intervalIntegral.integral_const_mul,
    intervalIntegral_integral_fundamentalCube_mul_timeDerivL_eq ht ρ,
    show (∫ x in Dynamics.fundamentalCube d, ρ (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) ^ 2) =
      ∫ x in Dynamics.fundamentalCube d, ρT x ^ 2 from setIntegral_congr_fun
      Dynamics.measurableSet_fundamentalCube fun x _ ↦ by rw [periodicBackwardAdjoint_terminal]]
    at hint_eq; linarith
/-- **Sharp $L^2$ gradient dissipation bound for `periodicBackwardAdjoint`**:
`η * ∫_{t₀}^{t₁} ∫_Q ‖∇_x ρ‖² ≤ (1/2) M² + (1/2) C_div (t₁ - t₀) exp(2 C_div (t₁ - t₀)) M²`. -/
theorem l2_gradient_integral_periodicBackwardAdjoint_le
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hb_cd : ∀ i (t : Icc t₀ t₁), ContDiff ℝ 1 (fun x ↦ b i (slabMk x t)))
    (hdiv_eq : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divb (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ b i (slabMk y t)) x (EuclideanSpace.single i 1))
    {C_div : ℝ} (hCdiv : 0 ≤ C_div) (hdiv_le : ∀ p, divb p ≤ C_div)
    (hρT_per : Dynamics.IsLatticePeriodic (ρT : EuclideanSpace ℝ (Fin d) → ℝ))
    {M : ℝ} (hM : ∀ x, |ρT x| ≤ M) :
    let ρ := periodicBackwardAdjoint ht hη b divb ρT
    η * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        ‖spatialFDerivL ρ (slabMk x (projIcc t₀ t₁ ht.le t))‖ ^ 2 ≤
      (1 / 2 : ℝ) * M ^ 2 +
        (1 / 2 : ℝ) * C_div * (t₁ - t₀) * Real.exp (2 * C_div * (t₁ - t₀)) * M ^ 2 := by
  intro ρ
  have hid := energy_identity_periodicBackwardAdjoint ht hη b divb ρT hb_per hb_cd hdiv_eq hρT_per
  have h0_nonneg : 0 ≤ ∫ x in Dynamics.fundamentalCube d,
      ρ (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) ^ 2 :=
    setIntegral_nonneg Dynamics.measurableSet_fundamentalCube fun _ _ ↦ sq_nonneg _
  have hT_le : (∫ x in Dynamics.fundamentalCube d, ρT x ^ 2) ≤ M ^ 2 :=
    setIntegral_fundamentalCube_le_const (ρT.contDiff.continuous.pow 2) fun x ↦ by
      simpa only [Pi.pow_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  have hdiv_int_le : (∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
      divb (slabMk x (projIcc t₀ t₁ ht.le t)) * ρ (slabMk x (projIcc t₀ t₁ ht.le t)) ^ 2) ≤
      (t₁ - t₀) * (C_div * Real.exp (2 * C_div * (t₁ - t₀)) * M ^ 2) := by
    refine (intervalIntegral.integral_mono_on ht.le
      ((continuous_integral_div_mul_sq divb ρ).intervalIntegrable t₀ t₁)
      (intervalIntegrable_const (c := C_div * Real.exp (2 * C_div * (t₁ - t₀)) * M ^ 2))
      fun t htmem ↦ ?_).trans_eq (by simp [intervalIntegral.integral_const, smul_eq_mul]; ring)
    rw [projIcc_of_mem ht.le htmem]
    refine setIntegral_fundamentalCube_le_const ((divb.continuous.comp
      (continuous_slabMk_right _)).mul (((valueL ρ).continuous.comp
        (continuous_slabMk_right _)).pow 2)) fun x ↦ ?_
    have hρ_le : |ρ (slabMk x ⟨t, htmem⟩)| ≤ Real.exp (C_div * (t₁ - t₀)) * M :=
      (abs_periodicBackwardAdjoint_le ht hη b divb ρT hCdiv hdiv_le hM x _).trans
        (by have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0); gcongr; exact htmem.1)
    have hρ_sq : ρ (slabMk x ⟨t, htmem⟩) ^ 2 ≤ Real.exp (2 * C_div * (t₁ - t₀)) * M ^ 2 := by
      simpa [sq_abs, mul_pow, ← Real.exp_natCast_mul, mul_assoc] using
        pow_le_pow_left₀ (abs_nonneg _) hρ_le 2
    exact ((mul_le_mul_of_nonneg_right (hdiv_le _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hρ_sq hCdiv)).trans_eq (by ring)
  linarith
end BackwardAdjoint
private lemma exists_velocityHolder_bridge {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    (hb_per : ∀ t ∈ Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ b (x, t)))
    (hb_cd : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (fun x ↦ b (x, t)))
    (hb_hol : ∀ i : Fin d,
      MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        b ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) i))
    (hdiv_hol :
      MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        pointwiseDiv (fun y ↦ b (y, (slabTime p : ℝ)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space)) :
    ∃ (bH : Fin d → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
      (divbH : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ),
      (∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ bH i (slabMk x t))) ∧
      (∀ i (t : Icc t₀ t₁), ContDiff ℝ 1 (fun x ↦ bH i (slabMk x t))) ∧
      (∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divbH (slabMk x t) =
        ∑ i : Fin d, fderiv ℝ (fun y ↦ bH i (slabMk y t)) x (EuclideanSpace.single i 1)) ∧
      (∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ divbH (slabMk x t))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
        WithLp.toLp 2 (fun i ↦ bH i (slabMk x t)) = b (x, (t : ℝ))) ∧
      (∀ p, divbH p = pointwiseDiv (fun y ↦ b (y, (slabTime p : ℝ)))
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) ∧
      (∀ (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht)
          (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
        (∑ i : Fin d, bH i (slabMk x t) *
          spatialFDerivL u (slabMk x t) (EuclideanSpace.single i 1)) =
        inner ℝ (b (x, (t : ℝ))) (gradient (fun y ↦ u (slabMk y t)) x)) := by
  have hdiv_per_raw (t : Icc t₀ t₁) :
      Dynamics.IsLatticePeriodic (fun x ↦ pointwiseDiv (fun y ↦ b (y, (t : ℝ))) x) := fun x k ↦ by
    dsimp only; rw [pointwiseDiv_eq_sum ((hb_cd t t.property).differentiable one_ne_zero _),
      pointwiseDiv_eq_sum ((hb_cd t t.property).differentiable one_ne_zero _),
      Dynamics.intShift_def, Dynamics.intLatticeVec_def]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i 1)) ((isZPeriodic_of_isLatticePeriodic fun y m ↦
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hb_per t t.property y m)).fderiv x k)
  let bFun (i : Fin d) (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) : ℝ :=
    b ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) i
  let divFun (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) : ℝ :=
    pointwiseDiv (fun y ↦ b (y, (slabTime p : ℝ)))
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
  have hb_slab_per (i : Fin d) (t : Icc t₀ t₁) :
      Dynamics.IsLatticePeriodic (fun x ↦ bFun i (slabMk x t)) := fun x k ↦ by
    simpa [bFun, Dynamics.intShift_def] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hb_per t t.property x k)
  have hdiv_slab_per (t : Icc t₀ t₁) :
      Dynamics.IsLatticePeriodic (fun x ↦ divFun (slabMk x t)) := fun x k ↦ by
    simpa [divFun] using hdiv_per_raw t x k
  let bH := fun i ↦ holderSpaceOfPeriodicSlab (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (bFun i) (hb_slab_per i) (hb_hol i)
  let divbH := holderSpaceOfPeriodicSlab (by norm_num : (0 : ℝ≥0) < 1 / 2)
    divFun hdiv_slab_per hdiv_hol
  have hbH_eval (i) (p) : bH i p = bFun i p :=
    holderSpaceOfPeriodicSlab_apply (by norm_num : (0 : ℝ≥0) < 1 / 2) _ _ _ p
  have hdiv_eval (p) : divbH p = divFun p :=
    holderSpaceOfPeriodicSlab_apply (by norm_num : (0 : ℝ≥0) < 1 / 2) _ _ _ p
  have hslice (i) (t : Icc t₀ t₁) : (fun x ↦ bH i (slabMk x t)) = fun x ↦ b (x, (t : ℝ)) i :=
    funext fun x ↦ by simp [hbH_eval, bFun]
  refine ⟨bH, divbH, fun i t x k ↦ by
      rw [hslice]; simpa [Dynamics.intShift_def] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hb_per t t.property x k),
    fun i t ↦ by rw [hslice]; exact (EuclideanSpace.proj (𝕜 :=
        ℝ) i).contDiff.comp (hb_cd t t.property),
    fun t x ↦ by
      simp only [hdiv_eval, divFun, space_slabMk, slabTime_slabMk]
      rw [pointwiseDiv_eq_sum ((hb_cd t t.property).differentiable one_ne_zero x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hslice],
    fun t ↦ by
      simpa only [show (fun x ↦ divbH (slabMk x t)) = fun x ↦ pointwiseDiv
        (fun y ↦ b (y, (t : ℝ))) x from funext fun x ↦ by simp [hdiv_eval, divFun]]
        using hdiv_per_raw t,
    fun x t ↦ by ext i; simp [hbH_eval, bFun], hdiv_eval, fun u x t ↦ by
      rw [inner_gradient_spatialSlice_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hbH_eval, bFun]⟩
/-- **Unique periodic classical solver for the backward conservative transport-adjoint PDE**
`∂ₜρ + η Δρ + ⟨b, ∇_x ρ⟩ + (div_x b) ρ = 0` on `ℝ^d × [t₀, t₁]`. -/
theorem existsUnique_periodicBackwardAdjoint {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    (hb_per : ∀ t ∈ Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ b (x, t)))
    (hb_cd : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (fun x ↦ b (x, t)))
    (hb_hol : ∀ i : Fin d,
      MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        b ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) i))
    (hdiv_hol :
      MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        pointwiseDiv (fun y ↦ b (y, (slabTime p : ℝ)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space))
    {C_div : ℝ} (hCdiv : 0 ≤ C_div)
    (hdiv_le : ∀ x, ∀ t ∈ Icc t₀ t₁, pointwiseDiv (fun y ↦ b (y, t)) x ≤ C_div)
    (ρT : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ)
    (hρT_per : Dynamics.IsLatticePeriodic (ρT : EuclideanSpace ℝ (Fin d) → ℝ))
    {M : ℝ} (hM : ∀ x, |ρT x| ≤ M) :
    ∃! ρ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht,
      (∀ (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
        timeDerivL ρ (slabMk x t) + η * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x +
          inner ℝ (b (x, (t : ℝ))) (gradient (fun y ↦ ρ (slabMk y t)) x) +
          pointwiseDiv (fun y ↦ b (y, (t : ℝ))) x * ρ (slabMk x t) = 0) ∧
      (∀ x, ρ (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) = ρT x) ∧
      (∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t)) ∧
        Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL ρ (slabMk x t)) ∧
        Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL ρ (slabMk x t)) ∧
        Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL ρ (slabMk x t))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
        |ρ (slabMk x t)| ≤ Real.exp (C_div * (t₁ - t)) * M) ∧
      η * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
          ‖spatialFDerivL ρ (slabMk x (projIcc t₀ t₁ ht.le t))‖ ^ 2 ≤
        (1 / 2 : ℝ) * M ^ 2 +
          (1 / 2 : ℝ) * C_div * (t₁ - t₀) * Real.exp (2 * C_div * (t₁ - t₀)) * M ^ 2 := by
  obtain ⟨bH, divbH, hbH_per, hbH_cd, hdivH_sum, hdivH_per, hvec_eq, hdiv_eq, hinner_eq⟩ :=
    exists_velocityHolder_bridge (ht := ht) b hb_per hb_cd hb_hol hdiv_hol
  have hdivH_le (p) : divbH p ≤ C_div := hdiv_eq p ▸ hdiv_le _ _ (slabTime p).property
  refine ⟨periodicBackwardAdjoint ht hη bH divbH ρT, ⟨fun x t ↦ ?_,
    periodicBackwardAdjoint_terminal ht hη bH divbH ρT,
    isLatticePeriodic_periodicBackwardAdjoint ht hη bH divbH ρT hbH_per hdivH_per hρT_per,
    abs_periodicBackwardAdjoint_le ht hη bH divbH ρT hCdiv hdivH_le hM,
    l2_gradient_integral_periodicBackwardAdjoint_le ht hη bH divbH ρT
      hbH_per hbH_cd hdivH_sum hCdiv hdivH_le hρT_per hM⟩, ?_⟩
  · have hp := periodicBackwardAdjoint_pde_laplacian ht hη bH divbH ρT x t
    rwa [hvec_eq x t, hdiv_eq (slabMk x t), space_slabMk, slabTime_slabMk] at hp
  · rintro u ⟨hu_pde, hu_term, -, -, -⟩
    refine periodicBackwardAdjoint_unique ht hη bH divbH ρT ?_ hu_term
    ext p; obtain ⟨x, t, rfl⟩ := (⟨_, _, slabMk_space_slabTime p⟩ : ∃ x t, slabMk x t = p)
    simp only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply,
      periodic_diffusion_sum_eq]
    rw [← laplacian_spatialSlice_eq_sum, hinner_eq u x t, hdiv_eq (slabMk x t), space_slabMk,
      slabTime_slabMk]; simpa [add_assoc] using hu_pde x t

/-! #### 4b. Forward conservative transport-adjoint solver -/
section ForwardAdjoint
variable {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) {η : ℝ} (hη : 0 < η)
  (b : Fin d → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
  (divb : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
  (ρ₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ)
/-- Unique classical solution `ρ ∈ C_b^{2+1/2, 1+1/4}` of
`∂ₜρ - η Δρ - ⟨b, ∇_x ρ⟩ - (div_x b) ρ = 0` on `ℝ^d × [t₀, t₁]` with `ρ(·, t₀) = ρ₀`. -/
def periodicForwardAdjoint :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht :=
  (euclideanCauchyDataCLE ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge)).symm (0, ρ₀)
theorem periodicForwardAdjoint_def : periodicForwardAdjoint ht hη b divb ρ₀ =
    (euclideanCauchyDataCLE ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
      (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge)).symm (0, ρ₀) := rfl
/-- `periodicForwardAdjoint` solves the homogeneous forward parabolic operator equation. -/
theorem periodicForwardAdjoint_pde :
    euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (parabolicDiffusionCoeff η) b divb (periodicForwardAdjoint ht hη b divb ρ₀) = 0 :=
  ((euclideanCauchyDataCLE_symm_eq_iff ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge) 0 ρ₀ _).mp rfl).1
/-- Pointwise classical PDE `∂ₜρ - η Δρ - ⟨b, ∇_x ρ⟩ - (div_x b) ρ = 0`. -/
theorem periodicForwardAdjoint_pde_laplacian (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁) :
    let ρ := periodicForwardAdjoint ht hη b divb ρ₀
    timeDerivL ρ (slabMk x t) - η * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x -
      inner ℝ (WithLp.toLp 2 (fun i ↦ b i (slabMk x t))) (gradient (fun y ↦ ρ (slabMk y t)) x) -
      divb (slabMk x t) * ρ (slabMk x t) = 0 := by
  intro ρ; have hp := congrArg (fun f : HolderSpace (1 / 2 : ℝ≥0) _ ℝ ↦ f (slabMk x t))
    (periodicForwardAdjoint_pde ht hη b divb ρ₀)
  simp only [euclideanParabolicOperatorL_apply, HolderSpace.zero_apply,
    periodic_diffusion_sum_eq] at hp
  rw [laplacian_spatialSlice_eq_sum, inner_gradient_spatialSlice_eq_sum]; linarith
@[simp] theorem periodicForwardAdjoint_initial (x : EuclideanSpace ℝ (Fin d)) :
    periodicForwardAdjoint ht hη b divb ρ₀ (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = ρ₀ x := by
  have htr := ((euclideanCauchyDataCLE_symm_eq_iff ht (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge) 0 ρ₀ _).mp rfl).2
  rw [periodicForwardAdjoint_def]; simpa only [spatialTraceL_apply] using congrArg (· x) htr
/-- Uniqueness for `periodicForwardAdjoint`. -/
theorem periodicForwardAdjoint_unique
    {u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht}
    (hu_pde : euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (parabolicDiffusionCoeff η) b divb u = 0)
    (hu_init : ∀ x, u (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = ρ₀ x) :
    u = periodicForwardAdjoint ht hη b divb ρ₀ :=
  eq_of_euclideanParabolicOperatorL_eq (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).symm ▸
      mul_nonneg hη.le (sq_nonneg _))
    (hu_pde.trans (periodicForwardAdjoint_pde ht hη b divb ρ₀).symm)
    (fun x ↦ (hu_init x).trans (periodicForwardAdjoint_initial ht hη b divb ρ₀ x).symm)
/-- Time-reversal duality: `periodicForwardAdjoint` is the `t₀ + t₁` time reversal of
`periodicBackwardAdjoint` with time-reversed coefficients. -/
theorem periodicForwardAdjoint_eq_timeReverseLIE :
    let ha_eq : t₀ = t₀ + t₁ - t₁ := by ring
    let hb_eq : t₁ = t₀ + t₁ - t₀ := by ring
    let R := slabTimeReverse (E := EuclideanSpace ℝ (Fin d)) (t₀ + t₁) ha_eq hb_eq
    let bR := fun i ↦ HolderSpace.compLipschitzL _ R.isometry.lipschitzWith (b i)
    let divbR := HolderSpace.compLipschitzL _ R.isometry.lipschitzWith divb
    periodicForwardAdjoint ht hη b divb ρ₀ =
      timeReverseLIE (t₀ + t₁) ha_eq hb_eq (periodicBackwardAdjoint ht hη bR divbR ρ₀) := by
  intro ha_eq hb_eq R bR divbR
  refine (periodicForwardAdjoint_unique ht hη b divb ρ₀ ?_ fun x ↦ by
    rw [timeReverseLIE_apply, slabTimeReverse_slabMk,
      show iccTimeReverse (t₀ + t₁) ha_eq hb_eq ⟨t₀, left_mem_Icc.2 ht.le⟩ =
        ⟨t₁, right_mem_Icc.2 ht.le⟩ from Subtype.ext (by simp),
      periodicBackwardAdjoint_terminal]).symm
  have hrev := euclideanParabolicOperatorL_timeReverseLIE (T := t₀ + t₁) (ha := ha_eq)
    (hb := hb_eq) (A := parabolicDiffusionCoeff η) (B := bR) (C := divbR)
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (periodicBackwardAdjoint ht hη bR divbR ρ₀)
  have hcomp : ∀ (w : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ),
      HolderSpace.compLipschitzL _ R.isometry.lipschitzWith
        (HolderSpace.compLipschitzL _ R.isometry.lipschitzWith w) = w := fun w ↦ by
    ext p; simp [show R (R p) = p from Subtype.ext (ParabolicSpaceTime.ext (by simp [R])
      (by simp [R]))]
  have hA : (fun i j ↦ HolderSpace.compLipschitzL _ R.isometry.lipschitzWith
      (parabolicDiffusionCoeff (α := (1 / 2 : ℝ≥0)) (t₀ := t₀) (t₁ := t₁) η i j)) =
      parabolicDiffusionCoeff η := by ext i j p; simp [parabolicDiffusionCoeff]
  rw [hA, show (fun i ↦ HolderSpace.compLipschitzL _ R.isometry.lipschitzWith (bR i)) = b from
    funext fun i ↦ hcomp (b i), hcomp divb, periodicBackwardAdjoint_pde, map_zero, neg_zero] at hrev
  exact hrev
/-- Spatial `ℤ^d`-periodicity of `periodicForwardAdjoint` and all of its parabolic derivatives. -/
theorem isLatticePeriodic_periodicForwardAdjoint
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hdiv_per : ∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ divb (slabMk x t)))
    (hρ₀_per : Dynamics.IsLatticePeriodic (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)) (t : Icc t₀ t₁) :
    let ρ := periodicForwardAdjoint ht hη b divb ρ₀
    Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL ρ (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL ρ (slabMk x t)) ∧
    Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL ρ (slabMk x t)) :=
  isLatticePeriodic_euclideanCauchyDataCLE_symm (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) (parabolicDiffusionCoeff η) b divb 0 hη
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).ge)
    (isLatticePeriodic_parabolicDiffusionCoeff η) hb_per hdiv_per (fun _ _ _ ↦ rfl) ρ₀ hρ₀_per t

/-- **Uniform $L^\infty$ bound for `periodicForwardAdjoint`**, depending only on `C_div ≥ 0`, `M`,
and `t - t₀`. -/
theorem abs_periodicForwardAdjoint_le {C_div : ℝ} (hCdiv : 0 ≤ C_div)
    (hdiv_le : ∀ p, divb p ≤ C_div) {M : ℝ} (hM : ∀ x, |ρ₀ x| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁) :
    |periodicForwardAdjoint ht hη b divb ρ₀ (slabMk x t)| ≤ Real.exp (C_div * (t - t₀)) * M := by
  simpa using abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (a := parabolicDiffusionCoeff η) (b := b) (c := divb)
    (fun p ξ ↦ (parabolicDiffusionCoeff_toQuadraticForm' η p ξ).symm ▸
      mul_nonneg hη.le (sq_nonneg _)) hdiv_le hCdiv (M := M) (K := 0)
    (periodicForwardAdjoint ht hη b divb ρ₀)
    (fun q ↦ by rw [periodicForwardAdjoint_pde, HolderSpace.zero_apply, abs_zero])
    (fun y ↦ by rw [periodicForwardAdjoint_initial]; exact hM y) (slabMk x t)
private lemma timeReverse_double_integral_eq (F G : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ → ℝ)
    (hFG : ∀ x (s : Icc t₀ t₁),
      F (slabMk x s) =
          G (slabMk x ⟨t₀ + t₁ - s, by constructor <;> linarith [s.property.1, s.property.2]⟩)) :
    (∫ s in t₀..t₁, ∫ x in Dynamics.fundamentalCube d, F (slabMk x (projIcc t₀ t₁ ht.le s))) =
      ∫ s in t₀..t₁, ∫ x in Dynamics.fundamentalCube d, G (slabMk x (projIcc t₀ t₁ ht.le s)) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (a := t₀) (b := t₁) (f := fun s ↦
    ∫ x in Dynamics.fundamentalCube d, G (slabMk x (projIcc t₀ t₁ ht.le s))) (t₀ + t₁)
  rw [show t₀ + t₁ - t₁ = t₀ by ring, show t₀ + t₁ - t₀ = t₁ by ring] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr fun s hs ↦ setIntegral_congr_fun
    Dynamics.measurableSet_fundamentalCube fun x _ ↦ ?_
  have hs_icc : s ∈ Icc t₀ t₁ := by rwa [uIcc_of_le ht.le] at hs
  rw [projIcc_of_mem ht.le hs_icc,
    projIcc_of_mem ht.le ⟨by linarith [hs_icc.2], by linarith [hs_icc.1]⟩, hFG x ⟨s, hs_icc⟩]
private lemma forward_timeReverse_grad_aux
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hb_cd : ∀ i (t : Icc t₀ t₁), ContDiff ℝ 1 (fun x ↦ b i (slabMk x t)))
    (hdiv_eq : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divb (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ b i (slabMk y t)) x (EuclideanSpace.single i 1)) :
    let ha_eq : t₀ = t₀ + t₁ - t₁ := by ring
    let hb_eq : t₁ = t₀ + t₁ - t₀ := by ring
    let R := slabTimeReverse (E := EuclideanSpace ℝ (Fin d)) (t₀ + t₁) ha_eq hb_eq
    let bR := fun i ↦ HolderSpace.compLipschitzL _ R.isometry.lipschitzWith (b i)
    let divbR := HolderSpace.compLipschitzL _ R.isometry.lipschitzWith divb
    let ρ := periodicForwardAdjoint ht hη b divb ρ₀
    let ρR := periodicBackwardAdjoint ht hη bR divbR ρ₀
    ρ = timeReverseLIE (t₀ + t₁) ha_eq hb_eq ρR ∧
    (∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ bR i (slabMk x t))) ∧
    (∀ i (t : Icc t₀ t₁), ContDiff ℝ 1 (fun x ↦ bR i (slabMk x t))) ∧
    (∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divbR (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ bR i (slabMk y t)) x (EuclideanSpace.single i 1)) ∧
    (∫ s in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        ‖spatialFDerivL ρR (slabMk x (projIcc t₀ t₁ ht.le s))‖ ^ 2) =
      ∫ s in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        ‖spatialFDerivL ρ (slabMk x (projIcc t₀ t₁ ht.le s))‖ ^ 2 := by
  intro ha_eq hb_eq R bR divbR ρ ρR
  have hrev := periodicForwardAdjoint_eq_timeReverseLIE ht hη b divb ρ₀
  have hslice : ∀ i (t : Icc t₀ t₁), (fun x ↦ bR i (slabMk x t)) =
      fun x ↦ b i (slabMk x (iccTimeReverse (t₀ + t₁) ha_eq hb_eq t)) :=
    fun i t ↦ funext fun x ↦ by simp [bR, R]
  refine ⟨hrev, fun i t x k ↦ by rw [hslice]; exact hb_per i _ x k,
    fun i t ↦ by rw [hslice]; exact hb_cd i _, fun t x ↦ by
      simp only [divbR, HolderSpace.compLipschitzL_apply, R, slabTimeReverse_slabMk]
      rw [hdiv_eq _ x]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hslice],
    timeReverse_double_integral_eq ht (fun p ↦ ‖spatialFDerivL ρR p‖ ^ 2)
      (fun p ↦ ‖spatialFDerivL ρ p‖ ^ 2) fun x s ↦ by
        change ‖spatialFDerivL ρR (slabMk x s)‖ ^ 2 =
          ‖spatialFDerivL (periodicForwardAdjoint ht hη b divb ρ₀) _‖ ^ 2
        rw [hrev, spatialFDerivL_timeReverseLIE, slabTimeReverse_slabMk]
        exact congrArg (fun t ↦ ‖spatialFDerivL ρR (slabMk x t)‖ ^ 2) (Subtype.ext (by simp))⟩

/-- **Exact $L^2(Q)$ energy identity for `periodicForwardAdjoint`** over `[t₀, t₁]`. -/
theorem energy_identity_periodicForwardAdjoint
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hb_cd : ∀ i (t : Icc t₀ t₁), ContDiff ℝ 1 (fun x ↦ b i (slabMk x t)))
    (hdiv_eq : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divb (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ b i (slabMk y t)) x (EuclideanSpace.single i 1))
    (hρ₀_per : Dynamics.IsLatticePeriodic (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)) :
    let ρ := periodicForwardAdjoint ht hη b divb ρ₀
    (1 / 2 : ℝ) * (∫ x in Dynamics.fundamentalCube d,
        ρ (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) ^ 2) +
      η * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
          ‖spatialFDerivL ρ (slabMk x (projIcc t₀ t₁ ht.le t))‖ ^ 2 =
      (1 / 2 : ℝ) * (∫ x in Dynamics.fundamentalCube d, ρ₀ x ^ 2) +
        (1 / 2 : ℝ) * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
          divb (slabMk x (projIcc t₀ t₁ ht.le t)) *
            ρ (slabMk x (projIcc t₀ t₁ ht.le t)) ^ 2 := by
  intro ρ
  let R := slabTimeReverse (E := EuclideanSpace ℝ (Fin d)) (a := t₀) (b := t₁) (a' := t₀)
    (b' := t₁) (t₀ + t₁) (by ring) (by ring)
  let bR := fun i ↦ HolderSpace.compLipschitzL _ R.isometry.lipschitzWith (b i)
  let divbR := HolderSpace.compLipschitzL _ R.isometry.lipschitzWith divb
  obtain ⟨hrev, hbR_per, hbR_cd, hdivR_eq, hgrad_eq⟩ :=
    forward_timeReverse_grad_aux ht hη b divb ρ₀ hb_per hb_cd hdiv_eq
  have hid := energy_identity_periodicBackwardAdjoint ht hη bR divbR ρ₀ hbR_per hbR_cd
    hdivR_eq hρ₀_per
  have h01 : ∀ x, periodicBackwardAdjoint ht hη bR divbR ρ₀
      (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = ρ (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) := fun x ↦ by
    change _ = periodicForwardAdjoint ht hη b divb ρ₀ _
    rw [hrev, timeReverseLIE_apply, slabTimeReverse_slabMk]
    exact congrArg (fun t : Icc t₀ t₁ ↦ periodicBackwardAdjoint ht hη bR divbR ρ₀ (slabMk x t))
      (Subtype.ext (by simp))
  have hdiv_eq' := timeReverse_double_integral_eq ht
    (fun p ↦ divbR p * periodicBackwardAdjoint ht hη bR divbR ρ₀ p ^ 2)
    (fun p ↦ divb p * ρ p ^ 2) fun x s ↦ by
      change divbR (slabMk x s) * _ ^ 2 = divb _ * periodicForwardAdjoint ht hη b divb ρ₀ _ ^ 2
      rw [hrev, timeReverseLIE_apply]
      simp only [divbR, HolderSpace.compLipschitzL_apply, R, slabTimeReverse_slabMk,
        iccTimeReverse_apply]
      rw [show (⟨t₀ + t₁ - (t₀ + t₁ - (s : ℝ)), _⟩ : Icc t₀ t₁) = s from Subtype.ext (by ring)]
  dsimp only at hid hgrad_eq hdiv_eq'
  simp_rw [h01] at hid; rw [hgrad_eq, hdiv_eq'] at hid; exact hid

/-- **Sharp $L^2$ gradient dissipation bound for `periodicForwardAdjoint`**:
`η * ∫_{t₀}^{t₁} ∫_Q ‖∇_x ρ‖² ≤ (1/2) M² + (1/2) C_div (t₁ - t₀) exp(2 C_div (t₁ - t₀)) M²`. -/
theorem l2_gradient_integral_periodicForwardAdjoint_le
    (hb_per : ∀ i (t : Icc t₀ t₁), Dynamics.IsLatticePeriodic (fun x ↦ b i (slabMk x t)))
    (hb_cd : ∀ i (t : Icc t₀ t₁), ContDiff ℝ 1 (fun x ↦ b i (slabMk x t)))
    (hdiv_eq : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)), divb (slabMk x t) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ b i (slabMk y t)) x (EuclideanSpace.single i 1))
    {C_div : ℝ} (hCdiv : 0 ≤ C_div) (hdiv_le : ∀ p, divb p ≤ C_div)
    (hρ₀_per : Dynamics.IsLatticePeriodic (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ))
    {M : ℝ} (hM : ∀ x, |ρ₀ x| ≤ M) :
    let ρ := periodicForwardAdjoint ht hη b divb ρ₀
    η * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        ‖spatialFDerivL ρ (slabMk x (projIcc t₀ t₁ ht.le t))‖ ^ 2 ≤
      (1 / 2 : ℝ) * M ^ 2 +
        (1 / 2 : ℝ) * C_div * (t₁ - t₀) * Real.exp (2 * C_div * (t₁ - t₀)) * M ^ 2 := by
  intro ρ; obtain ⟨-, hbR_per, hbR_cd, hdivR_eq, hgrad_eq⟩ :=
    forward_timeReverse_grad_aux ht hη b divb ρ₀ hb_per hb_cd hdiv_eq
  have hbd := l2_gradient_integral_periodicBackwardAdjoint_le ht hη _ _ ρ₀
    hbR_per hbR_cd hdivR_eq hCdiv (fun p ↦ by simpa using hdiv_le _) hρ₀_per hM
  dsimp only at hbd hgrad_eq; rwa [hgrad_eq] at hbd
end ForwardAdjoint

/-- **Unique periodic classical solver for the forward conservative transport-adjoint PDE**
`∂ₜρ - η Δρ - ⟨b, ∇_x ρ⟩ - (div_x b) ρ = 0` on `ℝ^d × [t₀, t₁]`. -/
theorem existsUnique_periodicForwardAdjoint {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    (hb_per : ∀ t ∈ Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ b (x, t)))
    (hb_cd : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (fun x ↦ b (x, t)))
    (hb_hol : ∀ i : Fin d,
      MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        b ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space, (slabTime p : ℝ)) i))
    (hdiv_hol :
      MemHolder (1 / 2 : ℝ≥0) (fun p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ ↦
        pointwiseDiv (fun y ↦ b (y, (slabTime p : ℝ)))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space))
    {C_div : ℝ} (hCdiv : 0 ≤ C_div)
    (hdiv_le : ∀ x, ∀ t ∈ Icc t₀ t₁, pointwiseDiv (fun y ↦ b (y, t)) x ≤ C_div)
    (ρ₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ)
    (hρ₀_per : Dynamics.IsLatticePeriodic (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ))
    {M : ℝ} (hM : ∀ x, |ρ₀ x| ≤ M) :
    ∃! ρ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht,
      (∀ (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
        timeDerivL ρ (slabMk x t) - η * Laplacian.laplacian (fun y ↦ ρ (slabMk y t)) x -
          inner ℝ (b (x, (t : ℝ))) (gradient (fun y ↦ ρ (slabMk y t)) x) -
          pointwiseDiv (fun y ↦ b (y, (t : ℝ))) x * ρ (slabMk x t) = 0) ∧
      (∀ x, ρ (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = ρ₀ x) ∧
      (∀ t : Icc t₀ t₁, Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t)) ∧
        Dynamics.IsLatticePeriodic (fun x ↦ timeDerivL ρ (slabMk x t)) ∧
        Dynamics.IsLatticePeriodic (fun x ↦ spatialFDerivL ρ (slabMk x t)) ∧
        Dynamics.IsLatticePeriodic (fun x ↦ spatialSecondFDerivL ρ (slabMk x t))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (t : Icc t₀ t₁),
        |ρ (slabMk x t)| ≤ Real.exp (C_div * (t - t₀)) * M) ∧
      η * ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
          ‖spatialFDerivL ρ (slabMk x (projIcc t₀ t₁ ht.le t))‖ ^ 2 ≤
        (1 / 2 : ℝ) * M ^ 2 +
          (1 / 2 : ℝ) * C_div * (t₁ - t₀) * Real.exp (2 * C_div * (t₁ - t₀)) * M ^ 2 := by
  obtain ⟨bH, divbH, hbH_per, hbH_cd, hdivH_sum, hdivH_per, hvec_eq, hdiv_eq, hinner_eq⟩ :=
    exists_velocityHolder_bridge (ht := ht) b hb_per hb_cd hb_hol hdiv_hol
  have hdivH_le (p) : divbH p ≤ C_div := hdiv_eq p ▸ hdiv_le _ _ (slabTime p).property
  refine ⟨periodicForwardAdjoint ht hη bH divbH ρ₀, ⟨fun x t ↦ ?_,
    periodicForwardAdjoint_initial ht hη bH divbH ρ₀,
    isLatticePeriodic_periodicForwardAdjoint ht hη bH divbH ρ₀ hbH_per hdivH_per hρ₀_per,
    abs_periodicForwardAdjoint_le ht hη bH divbH ρ₀ hCdiv hdivH_le hM,
    l2_gradient_integral_periodicForwardAdjoint_le ht hη bH divbH ρ₀
      hbH_per hbH_cd hdivH_sum hCdiv hdivH_le hρ₀_per hM⟩, ?_⟩
  · have hp := periodicForwardAdjoint_pde_laplacian ht hη bH divbH ρ₀ x t
    rwa [hvec_eq x t, hdiv_eq (slabMk x t), space_slabMk, slabTime_slabMk] at hp
  · rintro u ⟨hu_pde, hu_init, -, -, -⟩
    refine periodicForwardAdjoint_unique ht hη bH divbH ρ₀ ?_ hu_init
    ext p; obtain ⟨x, t, rfl⟩ := (⟨_, _, slabMk_space_slabTime p⟩ : ∃ x t, slabMk x t = p)
    simp only [euclideanParabolicOperatorL_apply, HolderSpace.zero_apply, periodic_diffusion_sum_eq]
    rw [← laplacian_spatialSlice_eq_sum, hinner_eq u x t, hdiv_eq (slabMk x t), space_slabMk,
      slabTime_slabMk]; linarith [hu_pde x t]
end PeriodicTransportAdjoint

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`d = 1`) -/

section Witnesses
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev p1₀ : E1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
private local instance : NormedAddCommGroup (E1 →L[ℝ] E1 →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (E1 →L[ℝ] E1 →L[ℝ] ℝ) := inferInstance
private lemma h12_le : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
private lemma isLatticePeriodic_cos_fin1 :
    Dynamics.IsLatticePeriodic (fun x : E1 ↦ Real.cos (2 * Real.pi * x 0)) := fun x k ↦ by
  dsimp only; rw [Dynamics.intShift_apply, mul_add, mul_comm (2 * Real.pi) (k 0 : ℝ)]
  exact Real.cos_add_int_mul_two_pi (2 * Real.pi * x 0) (k 0)
private lemma isLatticePeriodic_sin_fin1 :
    Dynamics.IsLatticePeriodic (fun x : E1 ↦ Real.sin (2 * Real.pi * x 0)) := fun x k ↦ by
  dsimp only; rw [Dynamics.intShift_apply, mul_add, mul_comm (2 * Real.pi) (k 0 : ℝ)]
  exact Real.sin_add_int_mul_two_pi (2 * Real.pi * x 0) (k 0)
private def cos1CK : CkHolderSpace 2 (1 / 2 : ℝ≥0) E1 ℝ :=
  ckHolderSpaceOfPeriodicContDiff h12_le (fun x ↦ Real.cos (2 * Real.pi * x 0))
    (Real.contDiff_cos.comp (contDiff_const.mul p1₀.contDiff)) isLatticePeriodic_cos_fin1
private lemma cos1CK_per : Dynamics.IsLatticePeriodic (cos1CK : E1 → ℝ) :=
  fun x k ↦ by simpa [cos1CK] using isLatticePeriodic_cos_fin1 x k
private lemma cos1CK_abs_le (x : E1) : |cos1CK x| ≤ 1 := by
  rw [cos1CK, ckHolderSpaceOfPeriodicContDiff_apply]; exact Real.abs_cos_le_one _
private lemma cos1CK_half : cos1CK (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) = -1 := by
  rw [cos1CK, ckHolderSpaceOfPeriodicContDiff_apply, WithLp.ofLp_toLp]
  rw [show (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
private def one1CK : CkHolderSpace 2 (1 / 2 : ℝ≥0) E1 ℝ :=
  ckHolderSpaceOfPeriodicContDiff h12_le (fun _ ↦ (1 : ℝ))
    contDiff_const (Dynamics.isLatticePeriodic_const 1)
private def sinDrift1H : Fin 1 → HolderSpace (1 / 2 : ℝ≥0) (slab (E := E1) 0 1) ℝ :=
  fun _ ↦ holderSpaceOfPeriodicContDiffSlab (t₀ := 0) (t₁ := 1) h12_le
    (fun q : E1 × ℝ ↦ Real.sin (2 * Real.pi * q.1 0))
    (Real.contDiff_sin.comp (contDiff_const.mul (p1₀.contDiff.comp contDiff_fst)))
    (fun _ ↦ isLatticePeriodic_sin_fin1)
private def cosDiv1H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E1) 0 1) ℝ :=
  holderSpaceOfPeriodicContDiffSlab (t₀ := 0) (t₁ := 1) h12_le
    (fun q : E1 × ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * q.1 0))
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
      (p1₀.contDiff.comp contDiff_fst))))
    (fun _ x k ↦ congrArg (2 * Real.pi * ·) (isLatticePeriodic_cos_fin1 x k))
private lemma cosDiv1H_apply (p : slab (E := E1) 0 1) :
    cosDiv1H p = 2 * Real.pi * Real.cos (2 * Real.pi * (p : ParabolicSpaceTime E1).space 0) :=
  holderSpaceOfPeriodicContDiffSlab_apply _ _ _ _ p
private abbrev heatFactor (t : ℝ) : ℝ := Real.exp (-((2 * Real.pi) ^ 2) * (1 - t))
private lemma contDiff_heatFactor : ContDiff ℝ 1 heatFactor :=
  (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).of_le le_top
private lemma contDiff_cos1 : ContDiff ℝ 1 (fun x : E1 ↦ Real.cos (2 * Real.pi * x 0)) :=
  (Real.contDiff_cos.comp (contDiff_const.mul p1₀.contDiff)).of_le le_top
private lemma contDiff_sin1 : ContDiff ℝ 1 (fun x : E1 ↦ Real.sin (2 * Real.pi * x 0)) :=
  (Real.contDiff_sin.comp (contDiff_const.mul p1₀.contDiff)).of_le le_top
private def cosHeatU : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E1) 0 1) ℝ :=
  holderSpaceOfPeriodicContDiffSlab (t₀ := 0) (t₁ := 1) h12_le
    (fun q : E1 × ℝ ↦ heatFactor q.2 * Real.cos (2 * Real.pi * q.1 0))
    ((contDiff_heatFactor.comp contDiff_snd).mul (contDiff_cos1.comp contDiff_fst))
    (fun t x k ↦ congrArg (heatFactor t * ·) (isLatticePeriodic_cos_fin1 x k))
@[simp] private lemma cosHeatU_apply (p : slab (E := E1) 0 1) : cosHeatU p =
    heatFactor (slabTime p : ℝ) * Real.cos (2 * Real.pi * (p : ParabolicSpaceTime E1).space 0) :=
  holderSpaceOfPeriodicContDiffSlab_apply _ _ _ _ p
private def cosHeatUx : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E1) 0 1) (E1 →L[ℝ] ℝ) :=
  holderSpaceOfPeriodicContDiffSlab (t₀ := 0) (t₁ := 1) h12_le
    (fun q : E1 × ℝ ↦ (-(2 * Real.pi * heatFactor q.2 * Real.sin (2 * Real.pi * q.1 0))) • p1₀)
    (((contDiff_const.mul (contDiff_heatFactor.comp contDiff_snd)).mul
      (contDiff_sin1.comp contDiff_fst)).neg.smul contDiff_const)
    (fun t x k ↦ congrArg (fun z ↦ (-(2 * Real.pi * heatFactor t * z)) • p1₀)
      (isLatticePeriodic_sin_fin1 x k))
@[simp] private lemma cosHeatUx_apply (p : slab (E := E1) 0 1) : cosHeatUx p =
    (-(2 * Real.pi * heatFactor (slabTime p : ℝ) *
      Real.sin (2 * Real.pi * (p : ParabolicSpaceTime E1).space 0))) • p1₀ :=
  holderSpaceOfPeriodicContDiffSlab_apply _ _ _ _ p
private def cosHeatUxx : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E1) 0 1) (E1 →L[ℝ] E1 →L[ℝ] ℝ) :=
  holderSpaceOfPeriodicContDiffSlab (t₀ := 0) (t₁ := 1) h12_le
    (fun q : E1 × ℝ ↦ (-((2 * Real.pi) ^ 2) * heatFactor q.2 *
      Real.cos (2 * Real.pi * q.1 0)) • (p1₀.smulRight p1₀))
    (((contDiff_const.mul (contDiff_heatFactor.comp contDiff_snd)).mul
      (contDiff_cos1.comp contDiff_fst)).smul contDiff_const)
    (fun t x k ↦ congrArg (fun z ↦ (-((2 * Real.pi) ^ 2) * heatFactor t * z) • (p1₀.smulRight p1₀))
      (isLatticePeriodic_cos_fin1 x k))
@[simp] private lemma cosHeatUxx_apply (p : slab (E := E1) 0 1) : cosHeatUxx p =
    (-((2 * Real.pi) ^ 2) * heatFactor (slabTime p : ℝ) *
      Real.cos (2 * Real.pi * (p : ParabolicSpaceTime E1).space 0)) • (p1₀.smulRight p1₀) :=
  holderSpaceOfPeriodicContDiffSlab_apply _ _ _ _ p
private def cosHeatUt : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E1) 0 1) ℝ :=
  holderSpaceOfPeriodicContDiffSlab (t₀ := 0) (t₁ := 1) h12_le
    (fun q : E1 × ℝ ↦ (2 * Real.pi) ^ 2 * heatFactor q.2 * Real.cos (2 * Real.pi * q.1 0))
    ((contDiff_const.mul (contDiff_heatFactor.comp contDiff_snd)).mul
      (contDiff_cos1.comp contDiff_fst))
    (fun t x k ↦ congrArg (fun z ↦ (2 * Real.pi) ^ 2 * heatFactor t * z)
      (isLatticePeriodic_cos_fin1 x k))
@[simp] private lemma cosHeatUt_apply (p : slab (E := E1) 0 1) : cosHeatUt p =
    (2 * Real.pi) ^ 2 * heatFactor (slabTime p : ℝ) *
      Real.cos (2 * Real.pi * (p : ParabolicSpaceTime E1).space 0) :=
  holderSpaceOfPeriodicContDiffSlab_apply _ _ _ _ p
private def cosHeat1 : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E1 ℝ zero_lt_one :=
  ParabolicC2HolderSpace.mk cosHeatU.toBoundedContinuousFunction
    cosHeatUx.toBoundedContinuousFunction cosHeatUxx cosHeatUt
    (fun t x ↦ by
      rw [show (fun y ↦ cosHeatU.toBoundedContinuousFunction (slabMk y t)) =
        fun y ↦ heatFactor (t : ℝ) * Real.cos (2 * Real.pi * y 0) from funext fun y ↦ by simp]
      simpa using (((Real.hasDerivAt_cos (2 * Real.pi * x 0)).hasFDerivAt.comp x
        (p1₀.hasFDerivAt.const_mul (2 * Real.pi))).const_mul (heatFactor (t : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [p1₀]; ring))
    (fun t x ↦ by
      rw [show (fun y ↦ cosHeatUx.toBoundedContinuousFunction (slabMk y t)) = fun y ↦
        (-(2 * Real.pi * heatFactor (t : ℝ)) * Real.sin (2 * Real.pi * y 0)) • p1₀ from
        funext fun y ↦ by simp [mul_assoc]]
      exact ((((Real.hasDerivAt_sin (2 * Real.pi * x 0)).hasFDerivAt.comp x
        (p1₀.hasFDerivAt.const_mul (2 * Real.pi))).const_mul
          (-(2 * Real.pi * heatFactor (t : ℝ)))).smul_const p1₀).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by simp [p1₀]; ring))
    (fun x t ↦ by
      have hd1 : HasDerivAt heatFactor ((2 * Real.pi) ^ 2 * heatFactor (t : ℝ)) (t : ℝ) :=
        ((((hasDerivAt_id (t : ℝ)).const_sub 1).const_mul (-((2 * Real.pi) ^ 2))).exp).congr_deriv
          (by simp only [heatFactor, id_eq]; ring)
      exact (hd1.mul_const (Real.cos (2 * Real.pi * x 0))).hasDerivWithinAt.congr_of_mem
        (f₁ := timeExtension zero_le_one cosHeatU.toBoundedContinuousFunction x)
        (fun s hs ↦ by simp [timeExtension_def, projIcc_of_mem zero_le_one hs]) t.property
        |>.congr_deriv (by simp))
@[simp] private lemma cosHeat1_apply (p : slab (E := E1) 0 1) : cosHeat1 p =
    heatFactor (slabTime p : ℝ) * Real.cos (2 * Real.pi * (p : ParabolicSpaceTime E1).space 0) := by
  dsimp only [cosHeat1]; simp

/-- **Non-vacuity witness (`d = 1`, `b = 0`)**: explicit closed-form backward heat solution
`ρ(x, t) = exp(-(2π)² (1 - t)) cos(2π x₀)` with `‖ρ_T‖_∞ = 1`, `C_div = 0`, non-constant terminal
values `ρ(0, 1) = 1 ≠ -1 = ρ(1/2, 1)`, periodicity, and sharp `L^∞` and `L^2` gradient bounds. -/
theorem exists_nontrivial_periodicBackwardAdjoint_zero_drift :
    ∃ ρT : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 1)) ℝ,
      (∀ x, ρT x = Real.cos (2 * Real.pi * x 0)) ∧
      let ρ := periodicBackwardAdjoint (d := 1) zero_lt_one zero_lt_one 0 0 ρT
      (∀ (x : EuclideanSpace ℝ (Fin 1)) (t : Icc (0 : ℝ) 1),
        ρ (slabMk x t) = Real.exp (-(2 * Real.pi) ^ 2 * (1 - t)) * Real.cos (2 * Real.pi * x 0)) ∧
      ρ (slabMk 0 ⟨1, right_mem_Icc.2 zero_le_one⟩) = 1 ∧
      ρ (slabMk (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))
        ⟨1, right_mem_Icc.2 zero_le_one⟩) = -1 ∧
      (∀ t : Icc (0 : ℝ) 1, Dynamics.IsLatticePeriodic (fun x ↦ ρ (slabMk x t))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 1)) (t : Icc (0 : ℝ) 1), |ρ (slabMk x t)| ≤ 1) ∧
      (1 : ℝ) * ∫ t in (0 : ℝ)..1, ∫ x in Dynamics.fundamentalCube 1,
          ‖spatialFDerivL ρ (slabMk x (projIcc 0 1 zero_le_one t))‖ ^ 2 ≤ (1 / 2 : ℝ) := by
  refine ⟨cos1CK, fun x ↦ by simp [cos1CK], ?_⟩; intro ρ
  have hu_eq : cosHeat1 = ρ := periodicBackwardAdjoint_unique zero_lt_one zero_lt_one 0 0 cos1CK (by
    ext p; simp only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply,
      parabolicDiffusionCoeff_apply, Fin.sum_univ_one, ↓reduceIte, Pi.zero_apply, zero_mul,
      add_zero]
    dsimp only [cosHeat1]; simp) (fun x ↦ by simp [heatFactor, cos1CK])
  have hform (x : E1) (t : Icc (0 : ℝ) 1) :
      ρ (slabMk x t) = Real.exp (-(2 * Real.pi) ^ 2 * (1 - t)) * Real.cos (2 * Real.pi * x 0) := by
    rw [← hu_eq, cosHeat1_apply]; simp [heatFactor]
  have hlinf := abs_periodicBackwardAdjoint_le zero_lt_one zero_lt_one 0 0 cos1CK
    (C_div := 0) le_rfl (fun _ ↦ le_rfl) cos1CK_abs_le
  have hl2 := l2_gradient_integral_periodicBackwardAdjoint_le zero_lt_one zero_lt_one 0 0 cos1CK
    (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ contDiff_const) (fun _ _ ↦ by simp) (C_div := 0) le_rfl
    (fun _ ↦ le_rfl) cos1CK_per cos1CK_abs_le
  exact ⟨hform, by rw [hform]; simp, by rw [periodicBackwardAdjoint_terminal, cos1CK_half],
    fun t ↦ (isLatticePeriodic_periodicBackwardAdjoint zero_lt_one zero_lt_one 0 0 cos1CK
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) cos1CK_per t).1,
    fun x t ↦ by simpa using hlinf x t, by simpa using hl2⟩

/-- **Sharpness witness (`d = 1`, backward)**: with `b(x, t) = sin(2π x₀) e₀` (`C_div = 2π > 0`)
and constant terminal datum `ρ_T ≡ 1` (`M = 1`), `|ρ(0, t)| > exp(θ C_div (1 - t))` for every
`θ < 1` at some time `t ∈ [0, 1)`. -/
theorem exists_sharp_growth_periodicBackwardAdjoint :
    ∃ (bH : Fin 1 → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin 1)) 0 1) ℝ)
      (divH : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin 1)) 0 1) ℝ)
      (ρT : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 1)) ℝ),
      (∀ p, bH 0 p =
        Real.sin (2 * Real.pi * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0)) ∧
      (∀ p, divH p = 2 * Real.pi *
        Real.cos (2 * Real.pi * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0)) ∧
      (∀ x, ρT x = 1) ∧ (∀ p, divH p ≤ 2 * Real.pi) ∧ (∀ x, |ρT x| ≤ 1) ∧
      let ρ := periodicBackwardAdjoint (d := 1) zero_lt_one zero_lt_one bH divH ρT
      ∀ θ : ℝ, θ < 1 → ∃ (t : ℝ) (htmem : t ∈ Icc (0 : ℝ) 1), t < 1 ∧
        Real.exp (θ * (2 * Real.pi) * (1 - t)) < |ρ (slabMk 0 ⟨t, htmem⟩)| := by
  refine ⟨sinDrift1H, cosDiv1H, one1CK, fun p ↦ by simp [sinDrift1H], cosDiv1H_apply,
    fun x ↦ by simp [one1CK], fun p ↦ by
      rw [cosDiv1H_apply]; nlinarith [Real.pi_pos, (abs_le.mp (Real.abs_cos_le_one
        (2 * Real.pi * (p : ParabolicSpaceTime E1).space 0))).2],
    fun x ↦ by simp [one1CK], fun θ hθ ↦ ?_⟩
  let ρ := periodicBackwardAdjoint (d := 1) zero_lt_one zero_lt_one sinDrift1H cosDiv1H one1CK
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hslice : (fun y : E1 ↦ ρ (slabMk y t₁)) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ by rw [periodicBackwardAdjoint_terminal]; simp [one1CK]
  have hfd : spatialFDerivL ρ (slabMk 0 t₁) = 0 := by rw [← ρ.fderiv_eq t₁ 0, hslice]; simp
  have hsfd : spatialSecondFDerivL ρ (slabMk 0 t₁) = 0 := by
    rw [← ρ.fderiv_spatialFDeriv_eq t₁ 0, show (fun y ↦ spatialFDerivL ρ (slabMk y t₁)) =
      fun _ ↦ 0 from funext fun y ↦ by rw [← ρ.fderiv_eq t₁ y, hslice]; simp]; simp
  have hp := congrArg (· (slabMk 0 t₁))
    (periodicBackwardAdjoint_pde zero_lt_one zero_lt_one sinDrift1H cosDiv1H one1CK)
  simp only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply,
    periodic_diffusion_sum_eq] at hp
  have hρ1 : ρ (slabMk 0 t₁) = 1 := by rw [periodicBackwardAdjoint_terminal]; simp [one1CK]
  have hdt1 : timeDerivL ρ (slabMk 0 t₁) = -(2 * Real.pi) := by
    have hdiv1 : cosDiv1H (slabMk 0 t₁) = 2 * Real.pi := by rw [cosDiv1H_apply]; simp
    have hs1 : (∑ i : Fin 1, spatialSecondFDerivL ρ (slabMk 0 t₁) (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) = 0 := by rw [hsfd]; simp
    have hb1 : (∑ i : Fin 1, sinDrift1H i (slabMk 0 t₁) *
        spatialFDerivL ρ (slabMk 0 t₁) (EuclideanSpace.single i 1)) = 0 := by rw [hfd]; simp
    change timeDerivL ρ (slabMk 0 t₁) + (1 * (∑ i : Fin 1, spatialSecondFDerivL ρ (slabMk 0 t₁)
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) + (∑ i : Fin 1, sinDrift1H i
      (slabMk 0 t₁) * spatialFDerivL ρ (slabMk 0 t₁) (EuclideanSpace.single i 1)) +
      cosDiv1H (slabMk 0 t₁) * ρ (slabMk 0 t₁)) = 0 at hp
    rw [hs1, hb1, hρ1, hdiv1] at hp; linarith
  let φ (t : ℝ) : ℝ :=
    ρ (slabMk 0 (projIcc 0 1 zero_le_one t)) - Real.exp (θ * (2 * Real.pi) * (1 - t))
  have hφ1 : φ 1 = 0 := by
    dsimp only [φ]; rw [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
    change ρ (slabMk 0 t₁) - Real.exp (θ * (2 * Real.pi) * (1 - 1)) = 0; rw [hρ1]; simp
  have hd_φ : HasDerivWithinAt φ (-(2 * Real.pi) * (1 - θ)) (Icc 0 1) 1 :=
    ((by simpa [timeExtension_def, hdt1] using ρ.hasTimeDerivWithinAt 0 t₁ :
      HasDerivWithinAt (fun t ↦ ρ (slabMk 0 (projIcc 0 1 zero_le_one t)))
        (-(2 * Real.pi)) (Icc 0 1) 1).sub (by simpa using (((hasDerivAt_id (1 : ℝ)).const_sub
      1).const_mul (θ * (2 * Real.pi))).exp.hasDerivWithinAt)).congr_deriv (by ring)
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivWithinAt_iff_tendsto_slope.mp hd_φ).eventually (Iio_mem_nhds
      (by nlinarith [Real.pi_pos, sub_pos.2 hθ] : -(2 * Real.pi) * (1 - θ) < 0))))
  let m := min (1 / 2 : ℝ) (δ / 2); let t : ℝ := 1 - m
  have hm_pos : 0 < m := lt_min (by norm_num) (half_pos hδ)
  have hm_le : m ≤ 1 / 2 := min_le_left _ _; have hm_δ : m ≤ δ / 2 := min_le_right _ _
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hst := hmem (by rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]; linarith)
    ⟨ht_icc, (by linarith : t < 1).ne⟩
  rw [slope_def_field, hφ1, sub_zero] at hst
  have hφ_pos : 0 < φ t := by
    by_contra hle; push Not at hle
    exact absurd hst (not_lt.mpr (by linarith [div_nonneg_of_nonpos hle (by linarith : t - 1 ≤ 0)]))
  dsimp only [φ] at hφ_pos; rw [projIcc_of_mem zero_le_one ht_icc] at hφ_pos
  exact ⟨t, ht_icc, by linarith, (by linarith : Real.exp (θ * (2 * Real.pi) * (1 - t)) <
    ρ (slabMk 0 ⟨t, ht_icc⟩)).trans_le (le_abs_self _)⟩
/-- **Sharpness witness (`d = 1`, forward)**: with `b(x, t) = sin(2π x₀) e₀` (`C_div = 2π > 0`)
and constant initial datum `ρ_0 ≡ 1` (`M = 1`), `|ρ(0, t)| > exp(θ C_div t)` for every `θ < 1` at
some time `t ∈ (0, 1]`. -/
theorem exists_sharp_growth_periodicForwardAdjoint :
    ∃ (bH : Fin 1 → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin 1)) 0 1) ℝ)
      (divH : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin 1)) 0 1) ℝ)
      (ρ₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 1)) ℝ),
      (∀ p, bH 0 p =
        Real.sin (2 * Real.pi * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0)) ∧
      (∀ p, divH p = 2 * Real.pi *
        Real.cos (2 * Real.pi * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0)) ∧
      (∀ x, ρ₀ x = 1) ∧ (∀ p, divH p ≤ 2 * Real.pi) ∧ (∀ x, |ρ₀ x| ≤ 1) ∧
      let ρ := periodicForwardAdjoint (d := 1) zero_lt_one zero_lt_one bH divH ρ₀
      ∀ θ : ℝ, θ < 1 → ∃ (t : ℝ) (htmem : t ∈ Icc (0 : ℝ) 1), 0 < t ∧
        Real.exp (θ * (2 * Real.pi) * t) < |ρ (slabMk 0 ⟨t, htmem⟩)| := by
  obtain ⟨bH, divH, ρT, hbH, hdivH, hρT, hdiv_le, hρ_le, hsharp⟩ :=
    exists_sharp_growth_periodicBackwardAdjoint
  refine ⟨bH, divH, ρT, hbH, hdivH, hρT, hdiv_le, hρ_le, fun θ hθ ↦ ?_⟩
  let R := slabTimeReverse (E := E1) (a := 0) (b := 1) (a' := 0) (b' := 1) (0 + 1) (by ring)
    (by ring)
  obtain ⟨s, hsmem, hslt, hgt⟩ := hsharp θ hθ
  have hdivR : HolderSpace.compLipschitzL _ R.isometry.lipschitzWith divH = divH := by
    ext p; simp [hdivH, R]
  have hbR : (fun i ↦ HolderSpace.compLipschitzL _ R.isometry.lipschitzWith (bH i)) = bH := by
    ext i p; rw [Fin.eq_zero i]; simp [hbH, R]
  let t : ℝ := 1 - s
  have htmem : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hsmem.2], by linarith [hsmem.1]⟩
  have h1 := congrArg (· (slabMk 0 ⟨t, htmem⟩))
    (periodicForwardAdjoint_eq_timeReverseLIE zero_lt_one zero_lt_one bH divH ρT)
  rw [timeReverseLIE_apply, slabTimeReverse_slabMk, hdivR, hbR] at h1
  refine ⟨t, htmem, by linarith, ?_⟩
  rw [h1, show iccTimeReverse (0 + 1) _ _ ⟨t, htmem⟩ = ⟨s, hsmem⟩ from Subtype.ext (by simp [t])]
  simpa [t] using hgt
end Witnesses
end TauCeti.ParabolicC2HolderSpace
