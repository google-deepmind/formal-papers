module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Analysis.PDE.PeriodicHolder
public import PaperLib.Analysis.PDE.PeriodicPoisson
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PaperLib.Analysis.PDE.PeriodicPoissonSchauder

/-!
# Periodic Anti-Divergence Operators on `T^d` and `T^3`

Scalar gradient-of-inverse-Laplacian anti-divergence $\mathcal{G} = \nabla \Delta^{-1}$ on
`Torus d` and the symmetric trace-free matrix anti-divergence operator $\mathcal{R}$ on
`Torus3`, together with their complex counterparts, algebraic and divergence identities,
parametric space-time smoothness, and periodic Hölder-Schauder estimates. All results are
proved under standard Lean axioms.

## Main declarations

- **Hölder norm helpers**: `PeriodicPDE.holderNorm_clm_comp_le`,
  `PeriodicPDE.holderSeminorm_pDeriv_le`, `PeriodicPDE.holderNorm_pDeriv_le`,
  `PeriodicPDE.holderNorm_sum_le`, `PeriodicPDE.holderNorm_le_holderNorm_succ`,
  `PeriodicPDE.holderNorm_vec_le_sum_coords`, `PeriodicPDE.holderNorm_mat_le_sum_entries`,
  `PeriodicPDE.holderNorm_antiDivMat_re_le`.
- **Scalar anti-divergence**: `PeriodicPDE.antiDivGrad`, `PeriodicPDE.antiDivGradC`,
  `PeriodicPDE.antiDivGrad_re`, `PeriodicPDE.isPeriodicSmooth_antiDivGrad`,
  `PeriodicPDE.pDiv_antiDivGrad`, `PeriodicPDE.torusAvg_antiDivGrad`,
  `PeriodicPDE.contDiffOn_antiDivGrad_param`, `PeriodicPDE.derivWithin_antiDivGrad_param`,
  `PeriodicPDE.exists_holderNorm_one_antiDivGrad_le`,
  `PeriodicPDE.exists_holderNorm_antiDivGrad_le`,
  `PeriodicPDE.exists_holderNorm_antiDivGrad_pDiv_le`,
  `PeriodicPDE.exists_holderNorm_one_antiDivGradC_le`,
  `PeriodicPDE.exists_holderNorm_antiDivGradC_le`,
  `PeriodicPDE.exists_holderNorm_antiDivGradC_div_le`.
- **Matrix anti-divergence**: `PeriodicPDE.antiDivMat`, `PeriodicPDE.antiDivMatC`,
  `PeriodicPDE.antiDivMat_re`, `PeriodicPDE.isPeriodicSmooth_antiDivMat`,
  `PeriodicPDE.antiDivMat_symm`, `PeriodicPDE.antiDivMat_trace`,
  `PeriodicPDE.pMatDiv_antiDivMat`, `PeriodicPDE.torusAvg_antiDivMat`,
  `PeriodicPDE.contDiffOn_antiDivMat_param`, `PeriodicPDE.derivWithin_antiDivMat_param`,
  `PeriodicPDE.exists_holderNorm_antiDivMat_le`,
  `PeriodicPDE.exists_holderNorm_antiDivMat_pMatDiv_le`,
  `PeriodicPDE.exists_holderNorm_antiDivMatC_le`,
  `PeriodicPDE.exists_holderNorm_antiDivMatC_div_le`.

## References

* Tao Tao, Liqun Zhang, *On The Continuous Periodic Weak Solutions Of Boussinesq Equations*,
  arXiv:1511.03448 (2015) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ContDiff NNReal ENNReal Matrix.Norms.Frobenius
open MeasureTheory Set Filter Topology

namespace PeriodicPDE

section Helpers

variable {d : ℕ} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma holderWith_of_norm_sub {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {C : ℝ} (hC : 0 ≤ C) {α : ℝ} (hα : 0 ≤ α) {g : X → Y}
    (h : ∀ x y : X, ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α) : HolderWith C.toNNReal α.toNNReal g := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hC, Real.coe_toNNReal _ hα,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- Composing a periodic smooth field with a continuous linear map scales its Hölder norm by at
most the operator norm of the linear map. -/
theorem holderNorm_clm_comp_le (L : E →L[ℝ] G) (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → E} (hf : ContDiff ℝ (m + 1) (lift f)) :
    holderNorm m α (L ∘ f) ≤ ‖L‖ * holderNorm m α f := by
  have hlift : lift (L ∘ f) = L ∘ lift f := by ext x; simp [lift_apply]
  have hds : ∀ j ≤ m, derivSeminorm j (L ∘ f) ≤ ‖L‖ * derivSeminorm j f := fun j hj ↦
    (derivSeminorm_le_iff (by
      rw [hlift]; exact L.contDiff.comp (hf.of_le (by norm_cast; omega)))).mpr fun x ↦ by
      rw [hlift]
      exact (L.norm_iteratedFDeriv_comp_left
        ((hf.of_le (by norm_cast; omega)).contDiffAt) le_rfl).trans
        (mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_le_derivSeminorm (hf.of_le (by norm_cast; omega)) x)
          (norm_nonneg L))
  have hcm : cmNorm m (L ∘ f) ≤ ‖L‖ * cmNorm m f := by
    rw [cmNorm_def, cmNorm_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ hds j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hhs : holderSeminorm m α (L ∘ f) ≤ ‖L‖ * holderSeminorm m α f := by
    refine (holderSeminorm_le_of_holderWith (C := ‖L‖₊ * (holderSeminorm m α f).toNNReal)
      ?_).trans_eq (by simp [Real.coe_toNNReal _ (holderSeminorm_nonneg m α f)])
    have hcomp : iteratedFDeriv ℝ m (lift (L ∘ f)) =
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) E G L) ∘
          iteratedFDeriv ℝ m (lift f) := funext fun x ↦ by
      rw [hlift]
      exact L.iteratedFDeriv_comp_left ((hf.of_le (by exact_mod_cast m.le_succ)).contDiffAt) le_rfl
    rw [hcomp]
    let Φ := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) E G L
    have hΦ : ‖Φ‖₊ ≤ ‖L‖₊ := by
      change (‖Φ‖ : ℝ) ≤ (‖L‖ : ℝ)
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun M ↦
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le L M
    have hhw : HolderWith (‖Φ‖₊ * (holderSeminorm m α f).toNNReal ^ (1 : ℝ)) (1 * α.toNNReal)
        (Φ ∘ iteratedFDeriv ℝ m (lift f)) :=
      Φ.lipschitzWith.holderWith.comp (holderWith_iteratedFDeriv hα0 hα1 hf)
    rw [NNReal.rpow_one, one_mul] at hhw
    exact hhw.mono (mul_le_mul_of_nonneg_right hΦ zero_le)
  rw [holderNorm_def, holderNorm_def, mul_add]; exact add_le_add hcm hhs

/-- Differentiating once increases the Hölder seminorm order by at most one. -/
theorem holderSeminorm_pDeriv_le (m : ℕ) (i : Fin d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 2) (lift f)) :
    holderSeminorm m α (pDeriv i f) ≤ holderSeminorm (m + 1) α f := by
  have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp [EuclideanSpace.single]
  have hnn := holderSeminorm_nonneg (m + 1) α f
  refine (holderSeminorm_le_of_holderWith (holderWith_of_norm_sub hnn hα0 fun x y ↦ ?_)).trans_eq
    (Real.coe_toNNReal _ hnn)
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))
  have hpd : lift (pDeriv i f) = ev ∘ fderiv ℝ (lift f) :=
    funext fun z ↦ by rw [lift_pDeriv]; rfl
  have hcomp : ∀ z, iteratedFDeriv ℝ m (lift (pDeriv i f)) z =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ (lift f)) z) := fun z ↦ by
    rw [hpd, ev.iteratedFDeriv_comp_left
      ((hf.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)).of_le
        (by norm_cast; omega)).contDiffAt le_rfl]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [sub_apply, hcomp x, hcomp y]
  change ‖((iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
      iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y) v) (EuclideanSpace.single i (1 : ℝ))‖ ≤ _
  have hcurry : ∀ z, continuousMultilinearCurryRightEquiv' ℝ m (EuclideanSpace ℝ (Fin d)) F
      (iteratedFDeriv ℝ (m + 1) (lift f) z) = iteratedFDeriv ℝ m (fderiv ℝ (lift f)) z :=
    fun z ↦ by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
  have hnorm_sub : ‖iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
      iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y‖ ≤ holderSeminorm (m + 1) α f * ‖x - y‖ ^ α := by
    rw [← hcurry x, ← hcurry y, ← map_sub, LinearIsometryEquiv.norm_map]
    have hw := holderWith_iteratedFDeriv (m := m + 1) hα0 hα1 hf x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hα0,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0, ← ENNReal.ofReal_mul hnn] at hw
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hw
  calc ‖((iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
          iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y) v) (EuclideanSpace.single i (1 : ℝ))‖
      ≤ ‖(iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
          iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y) v‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
          iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y) v‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hsingle
    _ ≤ ‖iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
          iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y‖ * ∏ j : Fin m, ‖v j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (holderSeminorm (m + 1) α f * ‖x - y‖ ^ α) * ∏ j : Fin m, ‖v j‖ :=
        mul_le_mul_of_nonneg_right hnorm_sub (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Taking one spatial partial derivative is bounded from $C^{m+1,\alpha}$ to $C^{m,\alpha}$. -/
theorem holderNorm_pDeriv_le (m : ℕ) (i : Fin d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 2) (lift f)) :
    holderNorm m α (pDeriv i f) ≤ holderNorm (m + 1) α f := by
  have hcm : cmNorm m (pDeriv i f) ≤ cmNorm (m + 1) f := by
    rw [cmNorm_def, cmNorm_def]
    calc ∑ j ∈ Finset.range (m + 1), derivSeminorm j (pDeriv i f)
        ≤ ∑ j ∈ Finset.range (m + 1), derivSeminorm (j + 1) f :=
          Finset.sum_le_sum fun j hj ↦
            derivSeminorm_pDeriv_le j i
              (hf.of_le (by norm_cast; have := Finset.mem_range.mp hj; omega))
      _ ≤ ∑ j ∈ Finset.range (m + 1), derivSeminorm (j + 1) f + derivSeminorm 0 f :=
          le_add_of_nonneg_right (derivSeminorm_nonneg 0 f)
      _ = ∑ j ∈ Finset.range (m + 1 + 1), derivSeminorm j f :=
          (Finset.sum_range_succ' (fun j ↦ derivSeminorm j f) (m + 1)).symm
  rw [holderNorm_def, holderNorm_def]
  exact add_le_add hcm (holderSeminorm_pDeriv_le m i hα0 hα1 hf)

/-- Subadditivity of `holderNorm` over finite sums. -/
theorem holderNorm_sum_le {ι : Type*} (s : Finset ι) (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (g : ι → Torus d → F) (hg : ∀ j ∈ s, ContDiff ℝ (m + 1) (lift (g j))) :
    holderNorm m α (∑ j ∈ s, g j) ≤ ∑ j ∈ s, holderNorm m α (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hcd : ContDiff ℝ (m + 1) (lift (0 : Torus d → F)) := by
      rw [show lift (0 : Torus d → F) = fun _ ↦ 0 by ext x; simp [lift_apply]]
      exact contDiff_const
    have hz := holderNorm_smul hα0 hα1 (0 : ℝ) hcd
    simp only [norm_zero, zero_mul, zero_smul] at hz
    exact hz.le
  | @insert a s ha ih =>
    have ha_cd : ContDiff ℝ (m + 1) (lift (g a)) := hg a (Finset.mem_insert_self a s)
    have hs_cd : ContDiff ℝ (m + 1) (lift (∑ j ∈ s, g j)) := by
      have hl : lift (∑ j ∈ s, g j) = fun x ↦ ∑ j ∈ s, lift (g j) x := by
        ext x; simp [lift_apply]
      rw [hl]
      exact ContDiff.sum fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (holderNorm_add_le hα0 hα1 ha_cd hs_cd).trans
      (add_le_add (le_refl _) (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

private lemma holderNorm_clm_comp_le_one (L : E →L[ℝ] G) (hL : ∀ x : E, ‖L x‖ ≤ ‖x‖)
    (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : Torus d → E}
    (hf : ContDiff ℝ (m + 1) (lift f)) :
    holderNorm m α (L ∘ f) ≤ holderNorm m α f := by
  have h := (holderNorm_clm_comp_le L m hα0 hα1 hf).trans
    (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ by rw [one_mul]; exact hL x)
      (holderNorm_nonneg m α f))
  rwa [one_mul] at h

/-- The $C^{m,\alpha}$ norm is controlled by $3$ times the $C^{m+1,\alpha}$ norm. -/
theorem holderNorm_le_holderNorm_succ (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    holderNorm m α f ≤ 3 * holderNorm (m + 1) α f := by
  have hcm_eq : cmNorm (m + 1) f = cmNorm m f + derivSeminorm (m + 1) f := by
    rw [cmNorm_def, cmNorm_def, Finset.sum_range_succ (n := m + 1)]
  have hhs := holderSeminorm_le_two_mul_add hα0 hα1 hf
  have hdm : derivSeminorm m f ≤ cmNorm (m + 1) f := derivSeminorm_le_cmNorm (Nat.le_succ m) f
  have hcm_le := cmNorm_le_holderNorm (m + 1) α f
  rw [holderNorm_def]; linarith

private lemma isPeriodicSmooth_sum {ι : Type*} (s : Finset ι) (g : ι → Torus d → F)
    (hg : ∀ j ∈ s, IsPeriodicSmooth (g j)) : IsPeriodicSmooth (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsPeriodicSmooth.const (0 : F)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_clm_eq_of_continuous [CompleteSpace E] (L : E →L[ℝ] ℝ) {f : Torus d → E}
    (hf : Continuous f) : L (∫ x : Torus d, f x) = ∫ x : Torus d, L (f x) :=
  (L.integral_comp_comm
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

private lemma pDeriv_sum {ι : Type*} (s : Finset ι) (i : Fin d) (g : ι → Torus d → F)
    (hg : ∀ j ∈ s, Differentiable ℝ (lift (g j))) :
    pDeriv i (∑ j ∈ s, g j) = ∑ j ∈ s, pDeriv i (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp [pDeriv_apply, lift_def]
  | @insert a s ha ih =>
    have ha_d := hg a (Finset.mem_insert_self a s)
    have hs_d : Differentiable ℝ (lift (∑ j ∈ s, g j)) := by
      rw [show lift (∑ j ∈ s, g j) = ∑ j ∈ s, lift (g j) by ext x; simp [lift_apply]]
      exact Differentiable.sum fun j hj x ↦ (hg j (Finset.mem_insert_of_mem hj)) x
    ext x; rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change pDeriv i (g a + ∑ j ∈ s, g j) x = pDeriv i (g a) x + (∑ j ∈ s, pDeriv i (g j)) x
    rw [pDeriv_add i ha_d hs_d, Pi.add_apply, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj),
      Finset.sum_apply]

private lemma pDeriv_re (i : Fin d) {f : Torus d → ℂ} (hf : Differentiable ℝ (lift f))
    (x : Torus d) : pDeriv i (fun y ↦ (f y).re) x = (pDeriv i f x).re := by
  rw [pDeriv_apply, pDeriv_apply]
  have hcomp : lift (fun y ↦ (f y).re) = Complex.reCLM ∘ lift f := by ext y; simp [lift_apply]
  rw [hcomp, (Complex.reCLM.hasFDerivAt.comp (torusRepr x) (hf (torusRepr x)).hasFDerivAt).fderiv]
  rfl

private lemma torusAvg_coord {v : Torus d → EuclideanSpace ℝ (Fin d)} (hv : Continuous v)
    (i : Fin d) : torusAvg (fun y ↦ v y i) = (torusAvg v) i := by
  rw [torusAvg_def, torusAvg_def]
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hint : Integrable v :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  simpa [P, PiLp.smul_apply] using congrArg (((2 * Real.pi) ^ d)⁻¹ • ·) (P.integral_comp_comm hint)

private lemma torusAvg_pDeriv_eq_zero [CompleteSpace F] (i : Fin d) {f : Torus d → F}
    (hf : ContDiff ℝ 1 (lift f)) : torusAvg (pDeriv i f) = 0 := by
  rw [torusAvg_def, integral_pDeriv_eq_zero i hf, smul_zero]

private lemma torusAvg_pDiv_eq_zero {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 1 (lift v)) : torusAvg (pDiv v) = 0 := by
  rw [torusAvg_def, integral_pDiv_eq_zero hv, smul_zero]

private lemma differentiableWithinAt_param {a b : ℝ} {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] {H : EuclideanSpace ℝ (Fin d) × ℝ → K}
    (hH : ContDiffOn ℝ ∞ H (Set.univ ×ˢ Set.Icc a b)) (z : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    DifferentiableWithinAt ℝ (fun s ↦ H (z, s)) (Set.Icc a b) t :=
  (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hs ↦ ⟨Set.mem_univ _, hs⟩).differentiableOn (by simp) t ht

private lemma pDeriv_eq_fderivWithin_param {a b : ℝ} (_hab : a < b) {G : Torus d → ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b))
    (i : Fin d) {z : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : s ∈ Set.Icc a b) :
    pDeriv i (fun y ↦ G y s) (toTorus d z) =
      fderivWithin ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2)
        (Set.univ ×ˢ Set.Icc a b) (z, s) (EuclideanSpace.single i 1, 0) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Icc a b
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ G (toTorus d q.1) q.2
  have hH_fd : HasFDerivWithinAt H (fderivWithin ℝ H S (z, s)) S (z, s) :=
    (hG.differentiableOn (by simp) (z, s) ⟨Set.mem_univ z, hs⟩).hasFDerivWithinAt
  have hmaps : ∀ᶠ w in 𝓝 z, (w, s) ∈ S := Filter.Eventually.of_forall fun w ↦ ⟨Set.mem_univ w, hs⟩
  have hcomp := HasFDerivWithinAt.comp_hasFDerivAt z hH_fd
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z s) hmaps
  have hpd := congrFun (lift_pDeriv i (fun y ↦ G y s)) z
  rw [lift_apply] at hpd
  rw [hpd, show lift (fun y ↦ G y s) = H ∘ fun w ↦ (w, s) by ext w; simp [lift_apply, H],
    hcomp.fderiv]; rfl

private lemma contDiffOn_pDeriv_param {a b : ℝ} (hab : a < b) {G : Torus d → ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      pDeriv i (fun y ↦ G y q.2) (toTorus d q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Icc a b
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ G (toTorus d q.1) q.2
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  have hev : ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ H S q (EuclideanSpace.single i 1, 0)) S :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).contDiff
      |>.comp_contDiffOn (hG.fderivWithin hS_ud (by simp))
  exact hev.congr fun q hq ↦ pDeriv_eq_fderivWithin_param hab hG i hq.2

private lemma derivWithin_eq_fderivWithin_param {a b : ℝ} (hab : a < b) {G : Torus d → ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b))
    (z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun s ↦ G (toTorus d z) s) (Set.Icc a b) t =
      fderivWithin ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2)
        (Set.univ ×ˢ Set.Icc a b) (z, t) (0, 1) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Icc a b
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ G (toTorus d q.1) q.2
  have hH_fd : HasFDerivWithinAt H (fderivWithin ℝ H S (z, t)) S (z, t) :=
    (hG.differentiableOn (by simp) (z, t) ⟨Set.mem_univ z, ht⟩).hasFDerivWithinAt
  have hcomp : HasFDerivWithinAt (fun s : ℝ ↦ H (z, s))
      ((fderivWithin ℝ H S (z, t)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) (Set.Icc a b) t :=
    hH_fd.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) z t).hasFDerivWithinAt
      fun s hs ↦ ⟨Set.mem_univ z, hs⟩
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp.fderivWithin (uniqueDiffOn_Icc hab t ht))
  simpa only [fderivWithin_derivWithin, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using h1

private lemma derivWithin_pDeriv_param {a b : ℝ} (hab : a < b) {G : Torus d → ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b))
    (i : Fin d) (x : Torus d) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun s ↦ pDeriv i (fun y ↦ G y s) x) (Set.Icc a b) t =
      pDeriv i (fun y ↦ derivWithin (fun s ↦ G y s) (Set.Icc a b) t) x := by
  obtain ⟨z, rfl⟩ := surjective_toTorus d x
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Icc a b
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ G (toTorus d q.1) q.2
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  let D1 := fderivWithin ℝ H S; let D2 := fderivWithin ℝ D1 S
  have hD1 : ContDiffOn ℝ ∞ D1 S := hG.fderivWithin hS_ud (by simp)
  have hD2 : ContDiffOn ℝ ∞ D2 S := hD1.fderivWithin hS_ud (by simp)
  let ei : EuclideanSpace ℝ (Fin d) × ℝ := (EuclideanSpace.single i 1, 0)
  let et : EuclideanSpace ℝ (Fin d) × ℝ := (0, 1)
  have hfd1 : HasFDerivWithinAt D1 (D2 (z, t)) S (z, t) :=
    (hD1.differentiableOn (by simp) (z, t) ⟨Set.mem_univ z, ht⟩).hasFDerivWithinAt
  have hLHS : derivWithin (fun s ↦ pDeriv i (fun y ↦ G y s) (toTorus d z)) (Set.Icc a b) t =
      D2 (z, t) et ei := by
    have hcongr : Set.EqOn (fun s ↦ pDeriv i (fun y ↦ G y s) (toTorus d z))
        (fun s ↦ D1 (z, s) ei) (Set.Icc a b) := fun s hs ↦ pDeriv_eq_fderivWithin_param hab hG i hs
    rw [derivWithin_congr hcongr (hcongr ht)]
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp_hasFDerivWithinAt (z, t)
      hfd1).comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) z t).hasFDerivWithinAt
        fun s hs ↦ ⟨Set.mem_univ z, hs⟩
    simpa only [Function.comp_def, fderivWithin_derivWithin, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp.fderivWithin (uniqueDiffOn_Icc hab t ht))
  have hRHS : pDeriv i (fun y ↦ derivWithin (fun s ↦ G y s) (Set.Icc a b) t) (toTorus d z) =
      D2 (z, t) ei et := by
    have hpd := congrFun (lift_pDeriv i (fun y ↦ derivWithin (fun s ↦ G y s) (Set.Icc a b) t)) z
    rw [lift_apply] at hpd
    have hlift_eq : lift (fun y ↦ derivWithin (fun s ↦ G y s) (Set.Icc a b) t) =
        ((ContinuousLinearMap.apply ℝ ℝ et) ∘ D1) ∘ fun w ↦ (w, t) := funext fun w ↦ by
      rw [lift_apply]; exact derivWithin_eq_fderivWithin_param hab hG w ht
    have hmaps : ∀ᶠ w in 𝓝 z, (w, t) ∈ S := Filter.Eventually.of_forall fun w ↦ ⟨Set.mem_univ w, ht⟩
    have hcomp := HasFDerivWithinAt.comp_hasFDerivAt z
      ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp_hasFDerivWithinAt (z, t) hfd1)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t) hmaps
    rw [hpd, hlift_eq, hcomp.fderiv]; rfl
  rw [hLHS, hRHS]
  have hcont : ∀ (u v : EuclideanSpace ℝ (Fin d) × ℝ),
      ContinuousOn (fun s : ℝ ↦ D2 (z, s) u v) (Set.Icc a b) := fun u v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (ContinuousLinearMap.apply ℝ _ u).continuous).comp_continuousOn
      (hD2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨Set.mem_univ z, hs⟩)
  have hEq_Ioo : Set.EqOn (fun s ↦ D2 (z, s) et ei) (fun s ↦ D2 (z, s) ei et) (Set.Ioo a b) := by
    intro s hs; dsimp only
    have hmem : S ∈ 𝓝 (z, s) :=
      Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ z, hs⟩)
        (Set.prod_mono_right Set.Ioo_subset_Icc_self)
    have hD1_ev : D1 =ᶠ[𝓝 (z, s)] fderiv ℝ H :=
      Filter.eventually_of_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ z, hs⟩)
        fun q hq ↦ fderivWithin_of_mem_nhds
          (Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq)
            (Set.prod_mono_right Set.Ioo_subset_Icc_self))
    have hD2_eq : D2 (z, s) = fderiv ℝ (fderiv ℝ H) (z, s) := by
      rw [show D2 (z, s) = fderiv ℝ D1 (z, s) from fderivWithin_of_mem_nhds hmem]
      exact Filter.EventuallyEq.fderiv_eq hD1_ev
    rw [hD2_eq]; exact ((hG.contDiffAt hmem).isSymmSndFDerivAt (by simp)).eq et ei
  have hne : (𝓝[Set.Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
  exact tendsto_nhds_unique
    ((hcont et ei t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self))
    (((hcont ei et t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hEq_Ioo hs).symm))

end Helpers

/-! ## Section 1: Scalar Anti-Divergence `antiDivGrad` ($\mathcal{G} = \nabla \Delta^{-1}$) -/

section ScalarAntiDiv

variable {d : ℕ}

/-- Scalar periodic anti-divergence operator $\mathcal{G} b = \nabla \Delta^{-1} b$ on `Torus d`. -/
def antiDivGrad (b : Torus d → ℝ) (x : Torus d) : EuclideanSpace ℝ (Fin d) :=
  pGrad (poissonInv b) x

theorem antiDivGrad_def (b : Torus d → ℝ) :
    antiDivGrad b = fun x ↦ pGrad (poissonInv b) x := by rfl

@[simp] theorem antiDivGrad_apply (b : Torus d → ℝ) (x : Torus d) (i : Fin d) :
    antiDivGrad b x i = pDeriv i (poissonInv b) x := by
  rw [antiDivGrad_def, pGrad_apply]

/-- Complex scalar periodic anti-divergence operator on `Torus d`. -/
def antiDivGradC (b : Torus d → ℂ) (x : Torus d) : Fin d → ℂ :=
  fun i ↦ pDeriv i (poissonInvC b) x

theorem antiDivGradC_def (b : Torus d → ℂ) :
    antiDivGradC b = fun x i ↦ pDeriv i (poissonInvC b) x := by rfl

@[simp] theorem antiDivGradC_apply (b : Torus d → ℂ) (x : Torus d) (i : Fin d) :
    antiDivGradC b x i = pDeriv i (poissonInvC b) x := by rfl

/-- Real part of `antiDivGradC` equals `antiDivGrad` of the real part. -/
theorem antiDivGrad_re {b : Torus d → ℂ} (hb : IsPeriodicSmooth b) (x : Torus d) (i : Fin d) :
    antiDivGrad (fun y ↦ (b y).re) x i = (antiDivGradC b x i).re := by
  rw [antiDivGrad_apply, antiDivGradC_apply,
    show poissonInv (fun y ↦ (b y).re) = fun y ↦ (poissonInvC b y).re from
      funext (poissonInv_re hb),
    pDeriv_re i (isPeriodicSmooth_poissonInvC hb).differentiable x]

/-- Smoothness of each coordinate of `antiDivGradC`. -/
theorem isPeriodicSmooth_antiDivGradC {b : Torus d → ℂ} (hb : IsPeriodicSmooth b) (i : Fin d) :
    IsPeriodicSmooth (fun x ↦ antiDivGradC b x i) := (isPeriodicSmooth_poissonInvC hb).pDeriv i

@[simp] theorem antiDivGradC_const (c : ℂ) : antiDivGradC (fun _ : Torus d ↦ c) = 0 := by
  ext x i; simp [antiDivGradC_apply, poissonInvC_const, pDeriv_apply, lift_def]

@[simp] theorem antiDivGradC_zero : antiDivGradC (0 : Torus d → ℂ) = 0 := antiDivGradC_const 0

theorem antiDivGradC_add {a b : Torus d → ℂ} (ha : IsPeriodicSmooth a) (hb : IsPeriodicSmooth b) :
    antiDivGradC (a + b) = antiDivGradC a + antiDivGradC b := by
  ext x i; simp only [antiDivGradC_apply, Pi.add_apply, poissonInvC_add ha hb]
  rw [pDeriv_add i (isPeriodicSmooth_poissonInvC ha).differentiable
    (isPeriodicSmooth_poissonInvC hb).differentiable, Pi.add_apply]

theorem antiDivGradC_sub {a b : Torus d → ℂ} (ha : IsPeriodicSmooth a) (hb : IsPeriodicSmooth b) :
    antiDivGradC (a - b) = antiDivGradC a - antiDivGradC b := by
  ext x i; simp only [antiDivGradC_apply, Pi.sub_apply, poissonInvC_sub ha hb]
  rw [pDeriv_sub i (isPeriodicSmooth_poissonInvC ha).differentiable
    (isPeriodicSmooth_poissonInvC hb).differentiable, Pi.sub_apply]

theorem antiDivGradC_smul (c : ℂ) {b : Torus d → ℂ} (hb : IsPeriodicSmooth b) :
    antiDivGradC (c • b) = c • antiDivGradC b := by
  ext x i; simp only [antiDivGradC_apply, Pi.smul_apply, smul_eq_mul, poissonInvC_smul]
  rw [pDeriv_smul i c (isPeriodicSmooth_poissonInvC hb).differentiable, Pi.smul_apply, smul_eq_mul]

theorem antiDivGradC_neg {b : Torus d → ℂ} (hb : IsPeriodicSmooth b) :
    antiDivGradC (-b) = -antiDivGradC b := by simpa using antiDivGradC_smul (-1 : ℂ) hb

theorem torusAvg_antiDivGradC {b : Torus d → ℂ} (hb : IsPeriodicSmooth b) (i : Fin d) :
    torusAvg (fun x ↦ antiDivGradC b x i) = 0 :=
  torusAvg_pDeriv_eq_zero i ((isPeriodicSmooth_poissonInvC hb).contDiff 1)

theorem pDiv_antiDivGradC {b : Torus d → ℂ} (hb : IsPeriodicSmooth b) (x : Torus d) :
    ∑ i : Fin d, pDeriv i (fun y ↦ antiDivGradC b y i) x = b x - torusAvg b := by
  have h := congrFun (pLaplacian_poissonInvC hb) x
  rw [pLaplacian_apply] at h; simpa only [antiDivGradC_apply] using h

/-- Smoothness of `antiDivGrad`. -/
theorem isPeriodicSmooth_antiDivGrad {b : Torus d → ℝ} (hb : IsPeriodicSmooth b) :
    IsPeriodicSmooth (antiDivGrad b) := (isPeriodicSmooth_poissonInv hb).pGrad

@[simp] theorem antiDivGrad_const (c : ℝ) : antiDivGrad (fun _ : Torus d ↦ c) = 0 := by
  ext x i; simp [antiDivGrad_apply, poissonInv_const, pDeriv_apply, lift_def]

@[simp] theorem antiDivGrad_zero : antiDivGrad (0 : Torus d → ℝ) = 0 := antiDivGrad_const 0

theorem antiDivGrad_add {a b : Torus d → ℝ} (ha : IsPeriodicSmooth a) (hb : IsPeriodicSmooth b) :
    antiDivGrad (a + b) = antiDivGrad a + antiDivGrad b := by
  ext x i; simp only [antiDivGrad_apply, Pi.add_apply, PiLp.add_apply, poissonInv_add ha hb]
  rw [pDeriv_add i (isPeriodicSmooth_poissonInv ha).differentiable
    (isPeriodicSmooth_poissonInv hb).differentiable, Pi.add_apply]

theorem antiDivGrad_sub {a b : Torus d → ℝ} (ha : IsPeriodicSmooth a) (hb : IsPeriodicSmooth b) :
    antiDivGrad (a - b) = antiDivGrad a - antiDivGrad b := by
  ext x i; simp only [antiDivGrad_apply, Pi.sub_apply, PiLp.sub_apply, poissonInv_sub ha hb]
  rw [pDeriv_sub i (isPeriodicSmooth_poissonInv ha).differentiable
    (isPeriodicSmooth_poissonInv hb).differentiable, Pi.sub_apply]

theorem antiDivGrad_smul (c : ℝ) {b : Torus d → ℝ} (hb : IsPeriodicSmooth b) :
    antiDivGrad (c • b) = c • antiDivGrad b := by
  ext x i
  simp only [antiDivGrad_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, poissonInv_smul]
  rw [pDeriv_smul i c (isPeriodicSmooth_poissonInv hb).differentiable, Pi.smul_apply, smul_eq_mul]

theorem antiDivGrad_neg (b : Torus d → ℝ) : antiDivGrad (-b) = -antiDivGrad b := by
  ext x i; simp only [antiDivGrad_apply, Pi.neg_apply, PiLp.neg_apply, poissonInv_neg, pDeriv_neg]

/-- Divergence of `antiDivGrad b` recovers the mean-free part `b - torusAvg b`. -/
theorem pDiv_antiDivGrad {b : Torus d → ℝ} (hb : IsPeriodicSmooth b) :
    pDiv (antiDivGrad b) = fun x ↦ b x - torusAvg b := by
  ext x; have h := congrFun (pLaplacian_poissonInv hb) x
  rw [pLaplacian_apply] at h; simpa only [pDiv_apply, antiDivGrad_apply] using h

/-- `antiDivGrad b` has zero torus average. -/
theorem torusAvg_antiDivGrad {b : Torus d → ℝ} (hb : IsPeriodicSmooth b) :
    torusAvg (antiDivGrad b) = 0 := by
  ext i; rw [← torusAvg_coord (isPeriodicSmooth_antiDivGrad hb).continuous i, PiLp.zero_apply]
  have h := torusAvg_pDeriv_eq_zero i ((isPeriodicSmooth_poissonInv hb).contDiff 1)
  simpa only [antiDivGrad_apply] using h

/-- Smoothness on `Torus d × [a, b]` is preserved by `antiDivGrad`. -/
theorem contDiffOn_antiDivGrad_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      antiDivGrad (fun y ↦ F y q.2) (toTorus d q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  let U : Torus d → ℝ → ℝ := fun y s ↦ poissonInv (fun z ↦ F z s) y
  have hU : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ U (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b) := contDiffOn_poissonInv_param hab hF
  have hcomp : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        antiDivGrad (fun y ↦ F y q.2) (toTorus d q.1)) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘
        fun q i ↦ pDeriv i (fun y ↦ U y q.2) (toTorus d q.1) := by
    ext q i; simp only [Function.comp_apply, antiDivGrad_apply, U]; rfl
  rw [hcomp]
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff).comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pDeriv_param (G := U) hab hU i)

/-- Time differentiation commutes with `antiDivGrad` on `Torus d × [a, b]`. -/
theorem derivWithin_antiDivGrad_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b))
    (x : Torus d) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun s ↦ antiDivGrad (fun y ↦ F y s) x) (Set.Icc a b) t =
      antiDivGrad (fun y ↦ derivWithin (fun s ↦ F y s) (Set.Icc a b) t) x := by
  ext i; obtain ⟨z, rfl⟩ := surjective_toTorus d x
  let U : Torus d → ℝ → ℝ := fun y s ↦ poissonInv (fun w ↦ F w s) y
  have hU : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ U (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b) := contDiffOn_poissonInv_param hab hF
  have hdiff := differentiableWithinAt_param (contDiffOn_antiDivGrad_param hab hF) z ht
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hproj : (derivWithin (fun s ↦ antiDivGrad (fun y ↦ F y s) (toTorus d z))
        (Set.Icc a b) t) i =
      derivWithin (fun s ↦ pDeriv i (fun y ↦ U y s) (toTorus d z)) (Set.Icc a b) t := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((P.hasFDerivAt.comp_hasFDerivWithinAt t hdiff.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Icc hab t ht)).symm
    simpa only [P, U, Function.comp_def, fderivWithin_derivWithin, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, antiDivGrad_apply] using h
  rw [antiDivGrad_apply, hproj, derivWithin_pDeriv_param (G := U) hab hU i (toTorus d z) ht]
  congr 1; ext y; exact derivWithin_poissonInv_param hab hF y ht

/-- $C^{1,\alpha}$ Schauder bound for complex `antiDivGradC` on `Torus (n + 1)`. -/
theorem exists_holderNorm_one_antiDivGradC_le (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ b : Torus (n + 1) → ℂ, IsPeriodicSmooth b → ∀ i : Fin (n + 1),
      holderNorm 1 α (fun x ↦ antiDivGradC b x i) ≤ C * holderNorm 0 α b := by
  obtain ⟨C, hC, hsch⟩ := exists_periodic_schauder_two_complex n hα0 hα1
  exact ⟨C, hC, fun b hb i ↦
    (holderNorm_pDeriv_le 1 i hα0.le hα1.le ((isPeriodicSmooth_poissonInvC hb).contDiff 3)).trans
      (hsch b hb)⟩

/-- $C^{0,\alpha}$ Schauder bound for complex `antiDivGradC` on `Torus (n + 1)`. -/
theorem exists_holderNorm_antiDivGradC_le (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ b : Torus (n + 1) → ℂ, IsPeriodicSmooth b → ∀ i : Fin (n + 1),
      holderNorm 0 α (fun x ↦ antiDivGradC b x i) ≤ C * holderNorm 0 α b := by
  obtain ⟨C, hC, h1⟩ := exists_holderNorm_one_antiDivGradC_le n hα0 hα1
  exact ⟨3 * C, by positivity, fun b hb i ↦
    (holderNorm_le_holderNorm_succ 0 hα0.le hα1.le
      ((isPeriodicSmooth_antiDivGradC hb i).contDiff 1)).trans
      ((mul_le_mul_of_nonneg_left (h1 b hb i) (by positivity)).trans_eq (by ring))⟩

/-- Divergence-form $C^{0,\alpha}$ Schauder bound for complex `antiDivGradC` on `Torus (n + 1)`. -/
theorem exists_holderNorm_antiDivGradC_div_le (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (F : Torus (n + 1) → (Fin (n + 1) → ℂ)),
      (∀ j : Fin (n + 1), IsPeriodicSmooth (fun x ↦ F x j)) →
      ∀ i : Fin (n + 1),
        holderNorm 0 α (fun x ↦
          antiDivGradC (fun y ↦ ∑ j : Fin (n + 1), pDeriv j (fun z ↦ F z j) y) x i) ≤
        C * ∑ j : Fin (n + 1), holderNorm 0 α (fun x ↦ F x j) :=
  exists_periodic_schauder_pDeriv_div_complex n hα0 hα1

/-- The $C^{m,\alpha}$ norm of a vector field on `Torus d` is bounded by the sum of the
$C^{m,\alpha}$ norms of its coordinates. -/
theorem holderNorm_vec_le_sum_coords (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {v : Torus d → EuclideanSpace ℝ (Fin d)} (hv : IsPeriodicSmooth v) :
    holderNorm m α v ≤ ∑ i : Fin d, holderNorm m α (fun x ↦ v x i) := by
  let L : Fin d → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hvc : ∀ i : Fin d, IsPeriodicSmooth (fun x ↦ v x i) := fun i ↦
    hv.comp_smooth (EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff
  have hsum : v = ∑ i : Fin d, L i ∘ (fun x ↦ v x i) := by
    ext x k; rw [Finset.sum_apply]
    have hsumk : (∑ i : Fin d, L i (v x i)).ofLp k =
        ∑ i : Fin d, v x i * (Pi.single i (1 : ℝ) : Fin d → ℝ) k := by
      simp [L, EuclideanSpace.single]
    change v x k = _; simp only [Function.comp_apply]
    rw [hsumk, Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne (Ne.symm hik)])
      (fun h ↦ absurd (Finset.mem_univ k) h)]; simp
  conv_lhs => rw [hsum]
  exact (holderNorm_sum_le Finset.univ m hα0 hα1 _ fun i _ ↦
      (((hvc i).comp_smooth (L i).contDiff).contDiff (m + 1))).trans <|
    Finset.sum_le_sum fun i _ ↦ holderNorm_clm_comp_le_one (L i) (fun r ↦ by
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg r) (by simp [EuclideanSpace.single]))
      m hα0 hα1 ((hvc i).contDiff (m + 1))

/-- $C^{1,\alpha}$ Schauder bound for `antiDivGrad` on `Torus (n + 1)`. -/
theorem exists_holderNorm_one_antiDivGrad_le (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ b : Torus (n + 1) → ℝ, IsPeriodicSmooth b →
      holderNorm 1 α (antiDivGrad b) ≤ C * holderNorm 0 α b := by
  obtain ⟨C, hC, hsch⟩ := exists_periodic_schauder_two n hα0 hα1
  refine ⟨(n + 1 : ℝ) * C, by positivity, fun b hb ↦ ?_⟩
  have hu := isPeriodicSmooth_poissonInv hb
  refine (holderNorm_vec_le_sum_coords 1 hα0.le hα1.le (isPeriodicSmooth_antiDivGrad hb)).trans
    ((Finset.sum_le_sum fun i _ ↦ by
      simpa only [antiDivGrad_apply] using
        (holderNorm_pDeriv_le 1 i hα0.le hα1.le (hu.contDiff 3)).trans (hsch b hb)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]; ring

/-- $C^{0,\alpha}$ Schauder bound for `antiDivGrad` on `Torus (n + 1)`. -/
theorem exists_holderNorm_antiDivGrad_le (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ b : Torus (n + 1) → ℝ, IsPeriodicSmooth b →
      holderNorm 0 α (antiDivGrad b) ≤ C * holderNorm 0 α b := by
  obtain ⟨C, hC, h1⟩ := exists_holderNorm_one_antiDivGrad_le n hα0 hα1
  exact ⟨3 * C, by positivity, fun b hb ↦
    (holderNorm_le_holderNorm_succ 0 hα0.le hα1.le
      ((isPeriodicSmooth_antiDivGrad hb).contDiff 1)).trans
      ((mul_le_mul_of_nonneg_left (h1 b hb) (by positivity)).trans_eq (by ring))⟩

/-- Divergence-form $C^{0,\alpha}$ Schauder bound for `antiDivGrad ∘ pDiv` on `Torus (n + 1)`. -/
theorem exists_holderNorm_antiDivGrad_pDiv_le (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ F : Torus (n + 1) → EuclideanSpace ℝ (Fin (n + 1)), IsPeriodicSmooth F →
      holderNorm 0 α (antiDivGrad (pDiv F)) ≤ C * holderNorm 0 α F :=
  exists_periodic_schauder_grad_div n hα0 hα1

end ScalarAntiDiv

/-! ## Section 2: Matrix Anti-Divergence Operator `antiDivMat` ($\mathcal{R}$) -/

section MatrixAntiDiv

private lemma abs_entry_le_frobenius (i j : Fin 3) (M : Mat3) : ‖M i j‖ ≤ 1 * ‖M‖ := by
  rw [one_mul, Real.norm_eq_abs]
  have hsq : |M i j| ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [TauCeti.PDE.frobenius_norm_sq_eq_sum_sq, sq_abs]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  nlinarith [norm_nonneg M, abs_nonneg (M i j)]

private def matEntryCLM (i j : Fin 3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (abs_entry_le_frobenius i j)

private lemma matEntryCLM_apply (i j : Fin 3) (M : Mat3) : matEntryCLM i j M = M i j := rfl

private lemma norm_matSingle_le (i j : Fin 3) (r : ℝ) :
    ‖(Matrix.of fun a b : Fin 3 ↦ if a = i ∧ b = j then r else 0)‖ ≤ 1 * ‖r‖ := by
  rw [one_mul, Real.norm_eq_abs]
  have hsq : ‖(Matrix.of fun a b : Fin 3 ↦ if a = i ∧ b = j then r else 0)‖ ^ 2 = |r| ^ 2 := by
    rw [TauCeti.PDE.frobenius_norm_sq_eq_sum_sq, sq_abs,
      Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai]) (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  nlinarith [norm_nonneg (Matrix.of fun a b : Fin 3 ↦ if a = i ∧ b = j then r else 0),
    abs_nonneg r]

private def matSingleCLM (i j : Fin 3) : ℝ →L[ℝ] Mat3 :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ Matrix.of fun a b ↦ if a = i ∧ b = j then r else 0
      map_add' := fun r s ↦ by
        ext a b; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
      map_smul' := fun c r ↦ by
        ext a b; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1 (norm_matSingle_le i j)

private lemma matSingleCLM_apply (i j : Fin 3) (r : ℝ) (a b : Fin 3) :
    matSingleCLM i j r a b = if a = i ∧ b = j then r else 0 := rfl

private lemma mat_eq_sum_single (M : Mat3) :
    M = ∑ i : Fin 3, ∑ j : Fin 3, matSingleCLM i j (M i j) := by
  ext a b; simp only [Matrix.sum_apply, matSingleCLM_apply]
  rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hia])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [Ne.symm hjb])
    (fun h ↦ absurd (Finset.mem_univ b) h)]; simp

/-- Symmetric trace-free matrix anti-divergence operator $\mathcal{R}$ on `Torus3`. -/
def antiDivMat (v : Torus3 → Vec3) (x : Torus3) : Mat3 :=
  let u := poissonInvVec v
  let ψ := poissonInv (pDiv u)
  Matrix.of fun i j ↦
    pDeriv j (fun y ↦ u y i) x + pDeriv i (fun y ↦ u y j) x -
      (1 / 2 : ℝ) * pDeriv i (pDeriv j ψ) x -
      (1 / 2 : ℝ) * pDiv u x * (1 : Mat3) i j

theorem antiDivMat_def (v : Torus3 → Vec3) :
    antiDivMat v = fun x ↦
      let u := poissonInvVec v
      let ψ := poissonInv (pDiv u)
      Matrix.of fun i j ↦
        pDeriv j (fun y ↦ u y i) x + pDeriv i (fun y ↦ u y j) x -
          (1 / 2 : ℝ) * pDeriv i (pDeriv j ψ) x -
          (1 / 2 : ℝ) * pDiv u x * (1 : Mat3) i j := by rfl

@[simp] theorem antiDivMat_apply (v : Torus3 → Vec3) (x : Torus3) (i j : Fin 3) :
    antiDivMat v x i j =
      pDeriv j (fun y ↦ poissonInvVec v y i) x +
        pDeriv i (fun y ↦ poissonInvVec v y j) x -
        (1 / 2 : ℝ) * pDeriv i (pDeriv j (poissonInv (pDiv (poissonInvVec v)))) x -
        (1 / 2 : ℝ) * pDiv (poissonInvVec v) x * (1 : Mat3) i j := by rfl

/-- Complex symmetric trace-free matrix anti-divergence operator on `Torus3`. -/
def antiDivMatC (v : Torus3 → (Fin 3 → ℂ)) (x : Torus3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let u : Fin 3 → Torus3 → ℂ := fun k ↦ poissonInvC (fun y ↦ v y k)
  let divU : Torus3 → ℂ := fun y ↦ ∑ k : Fin 3, pDeriv k (u k) y
  let ψ : Torus3 → ℂ := poissonInvC divU
  Matrix.of fun i j ↦
    pDeriv j (u i) x + pDeriv i (u j) x -
      (1 / 2 : ℂ) * pDeriv i (pDeriv j ψ) x -
      (1 / 2 : ℂ) * divU x * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j

theorem antiDivMatC_def (v : Torus3 → (Fin 3 → ℂ)) :
    antiDivMatC v = fun x ↦
      let u : Fin 3 → Torus3 → ℂ := fun k ↦ poissonInvC (fun y ↦ v y k)
      let divU : Torus3 → ℂ := fun y ↦ ∑ k : Fin 3, pDeriv k (u k) y
      let ψ : Torus3 → ℂ := poissonInvC divU
      Matrix.of fun i j ↦
        pDeriv j (u i) x + pDeriv i (u j) x -
          (1 / 2 : ℂ) * pDeriv i (pDeriv j ψ) x -
          (1 / 2 : ℂ) * divU x * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by rfl

@[simp] theorem antiDivMatC_apply (v : Torus3 → (Fin 3 → ℂ)) (x : Torus3) (i j : Fin 3) :
    antiDivMatC v x i j =
      pDeriv j (poissonInvC (fun y ↦ v y i)) x +
        pDeriv i (poissonInvC (fun y ↦ v y j)) x -
        (1 / 2 : ℂ) * pDeriv i (pDeriv j (poissonInvC (fun y ↦
          ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) y))) x -
        (1 / 2 : ℂ) * (∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) x) *
          (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by rfl

private lemma isPeriodicSmooth_div_poissonInvC {v : Torus3 → Fin 3 → ℂ}
    (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j)) :
    IsPeriodicSmooth (fun y ↦ ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) y) := by
  rw [show (fun y ↦ ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) y) =
      ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) by ext y; simp]
  exact isPeriodicSmooth_sum Finset.univ _ fun k _ ↦ (isPeriodicSmooth_poissonInvC (hv k)).pDeriv k

private lemma isPeriodicSmooth_poissonInvVec_coord {v : Torus3 → Vec3}
    (hv : IsPeriodicSmooth v) (k : Fin 3) :
    IsPeriodicSmooth (fun y ↦ poissonInvVec v y k) :=
  (isPeriodicSmooth_poissonInvVec hv).comp_smooth (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff

/-- Real part of `antiDivMatC` equals `antiDivMat` of the real-part vector field. -/
theorem antiDivMat_re {v : Torus3 → (Fin 3 → ℂ)}
    (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j)) (x : Torus3) (i j : Fin 3) :
    antiDivMat (fun y ↦ WithLp.toLp 2 fun k ↦ (v y k).re) x i j =
      (antiDivMatC v x i j).re := by
  let u : Fin 3 → Torus3 → ℂ := fun k ↦ poissonInvC (fun y ↦ v y k)
  have hu : ∀ k, IsPeriodicSmooth (u k) := fun k ↦ isPeriodicSmooth_poissonInvC (hv k)
  let divU : Torus3 → ℂ := fun y ↦ ∑ k : Fin 3, pDeriv k (u k) y
  have hdivU : IsPeriodicSmooth divU := isPeriodicSmooth_div_poissonInvC hv
  have hu_re : ∀ k, (fun y ↦ poissonInvVec (fun z ↦ WithLp.toLp 2 fun r ↦ (v z r).re) y k) =
      fun y ↦ (u k y).re := fun k ↦ funext fun y ↦ by
    rw [poissonInvVec_apply]; exact poissonInv_re (hv k) y
  have hdiv_re : pDiv (poissonInvVec (fun z ↦ WithLp.toLp 2 fun r ↦ (v z r).re)) =
      fun y ↦ (divU y).re := funext fun y ↦ by
    rw [pDiv_apply]; simp only [divU, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hu_re k, pDeriv_re k (hu k).differentiable y]
  have hψ_re : poissonInv (pDiv (poissonInvVec (fun z ↦ WithLp.toLp 2 fun r ↦ (v z r).re))) =
      fun y ↦ (poissonInvC divU y).re := funext fun y ↦ by
    rw [hdiv_re]; exact poissonInv_re hdivU y
  have hψs := isPeriodicSmooth_poissonInvC hdivU
  have hpd_ij : pDeriv i (pDeriv j (fun y ↦ (poissonInvC divU y).re)) x =
      (pDeriv i (pDeriv j (poissonInvC divU)) x).re := by
    rw [show pDeriv j (fun y ↦ (poissonInvC divU y).re) = fun y ↦ (pDeriv j (poissonInvC divU) y).re
      from funext fun y ↦ pDeriv_re j hψs.differentiable y,
      pDeriv_re i (hψs.pDeriv j).differentiable x]
  simp only [antiDivMat_apply, antiDivMatC_apply, Complex.sub_re, Complex.add_re]
  rw [hψ_re, hdiv_re, hu_re i, hu_re j, hpd_ij, pDeriv_re j (hu i).differentiable x,
    pDeriv_re i (hu j).differentiable x,
    show ((1 / 2 : ℂ) * pDeriv i (pDeriv j (poissonInvC divU)) x).re =
      (1 / 2 : ℝ) * (pDeriv i (pDeriv j (poissonInvC divU)) x).re by norm_num [Complex.mul_re]]
  have h1 : ((1 / 2 : ℂ) * divU x * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j).re =
      (1 / 2 : ℝ) * (divU x).re * (1 : Mat3) i j := by
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  change _ - (1 / 2 : ℝ) * (divU x).re * (1 : Mat3) i j =
    _ - ((1 / 2 : ℂ) * divU x * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j).re
  rw [h1]

/-- Each entry of `antiDivMatC v` is smooth when every component of `v` is smooth. -/
theorem isPeriodicSmooth_antiDivMatC {v : Torus3 → (Fin 3 → ℂ)}
    (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j)) (i j : Fin 3) :
    IsPeriodicSmooth (fun x ↦ antiDivMatC v x i j) := by
  have hu : ∀ k, IsPeriodicSmooth (poissonInvC (fun y ↦ v y k)) := fun k ↦
    isPeriodicSmooth_poissonInvC (hv k)
  have hdivU := isPeriodicSmooth_div_poissonInvC hv
  have hψ := isPeriodicSmooth_poissonInvC hdivU
  exact ((((hu i).pDeriv j).add ((hu j).pDeriv i)).sub
    (((hψ.pDeriv j).pDeriv i).smul (1 / 2 : ℂ))).sub
    ((hdivU.smul (1 / 2 : ℂ)).mul
      (IsPeriodicSmooth.const ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)))

@[simp] theorem antiDivMatC_const (c : Fin 3 → ℂ) : antiDivMatC (fun _ : Torus3 ↦ c) = 0 := by
  ext x i j
  have h0 : ∀ k : Fin 3, pDeriv k (0 : Torus3 → ℂ) = 0 := fun k ↦ pDeriv_const k (0 : ℂ)
  have hz : (fun _ : Torus3 ↦ (0 : ℂ)) = 0 := rfl
  rw [antiDivMatC_apply, Pi.zero_apply, Matrix.zero_apply]
  simp only [poissonInvC_const, h0, Pi.zero_apply, Finset.sum_const_zero, hz, poissonInvC_zero]
  ring

@[simp] theorem antiDivMatC_zero :
    antiDivMatC (0 : Torus3 → (Fin 3 → ℂ)) = 0 := antiDivMatC_const 0

theorem antiDivMatC_add {v w : Torus3 → (Fin 3 → ℂ)}
    (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j))
    (hw : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ w x j)) :
    antiDivMatC (v + w) = antiDivMatC v + antiDivMatC w := by
  ext x i j
  have huv : ∀ k, IsPeriodicSmooth (poissonInvC (fun y ↦ v y k)) := fun k ↦
    isPeriodicSmooth_poissonInvC (hv k)
  have huw : ∀ k, IsPeriodicSmooth (poissonInvC (fun y ↦ w y k)) := fun k ↦
    isPeriodicSmooth_poissonInvC (hw k)
  have hadd_pd : ∀ a k, pDeriv a (poissonInvC (fun y ↦ v y k + w y k)) =
      pDeriv a (poissonInvC (fun y ↦ v y k)) + pDeriv a (poissonInvC (fun y ↦ w y k)) :=
    fun a k ↦ by
      rw [show (fun y ↦ v y k + w y k) = (fun y ↦ v y k) + (fun y ↦ w y k) from rfl,
        poissonInvC_add (hv k) (hw k), pDeriv_add a (huv k).differentiable (huw k).differentiable]
  have hdiv_v := isPeriodicSmooth_div_poissonInvC hv
  have hdiv_w := isPeriodicSmooth_div_poissonInvC hw
  have hdiv_eq : (fun y ↦ ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k + w z k)) y) =
      (fun y ↦ ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) y) +
      (fun y ↦ ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ w z k)) y) := by
    ext y; simp only [Pi.add_apply, hadd_pd, Finset.sum_add_distrib]
  simp only [Pi.add_apply, Matrix.add_apply, antiDivMatC_apply]
  rw [hadd_pd j i, hadd_pd i j, hdiv_eq, congrFun hdiv_eq x, poissonInvC_add hdiv_v hdiv_w,
    pDeriv_add j (isPeriodicSmooth_poissonInvC hdiv_v).differentiable
      (isPeriodicSmooth_poissonInvC hdiv_w).differentiable,
    pDeriv_add i ((isPeriodicSmooth_poissonInvC hdiv_v).pDeriv j).differentiable
      ((isPeriodicSmooth_poissonInvC hdiv_w).pDeriv j).differentiable]
  simp only [Pi.add_apply]; ring

theorem antiDivMatC_smul (c : ℂ) {v : Torus3 → (Fin 3 → ℂ)}
    (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j)) :
    antiDivMatC (c • v) = c • antiDivMatC v := by
  ext x i j
  have hu : ∀ k, IsPeriodicSmooth (poissonInvC (fun y ↦ v y k)) := fun k ↦
    isPeriodicSmooth_poissonInvC (hv k)
  have hsmul_pd : ∀ a k, pDeriv a (poissonInvC (fun y ↦ c * v y k)) =
      c • pDeriv a (poissonInvC (fun y ↦ v y k)) := fun a k ↦ by
    rw [show (fun y ↦ c * v y k) = c • (fun y ↦ v y k) from rfl,
      poissonInvC_smul c (fun y ↦ v y k), pDeriv_smul a c (hu k).differentiable]
  have hdiv := isPeriodicSmooth_div_poissonInvC hv
  have hdiv_eq : (fun y ↦ ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ c * v z k)) y) =
      c • (fun y ↦ ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) y) := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul, hsmul_pd, Finset.mul_sum]
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, antiDivMatC_apply]
  rw [hsmul_pd j i, hsmul_pd i j, hdiv_eq, congrFun hdiv_eq x, poissonInvC_smul,
    pDeriv_smul j c (isPeriodicSmooth_poissonInvC hdiv).differentiable,
    pDeriv_smul i c ((isPeriodicSmooth_poissonInvC hdiv).pDeriv j).differentiable]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem antiDivMatC_neg {v : Torus3 → (Fin 3 → ℂ)}
    (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j)) :
    antiDivMatC (-v) = -antiDivMatC v := by simpa using antiDivMatC_smul (-1 : ℂ) hv

theorem antiDivMatC_sub {v w : Torus3 → (Fin 3 → ℂ)}
    (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j))
    (hw : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ w x j)) :
    antiDivMatC (v - w) = antiDivMatC v - antiDivMatC w := by
  have hnw : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ (-w) x j) := fun j ↦ (hw j).neg
  rw [sub_eq_add_neg, antiDivMatC_add hv hnw, antiDivMatC_neg hw, ← sub_eq_add_neg]

private lemma isPeriodicSmooth_antiDivMat_entry {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v)
    (i j : Fin 3) : IsPeriodicSmooth (fun x ↦ antiDivMat v x i j) := by
  have hdiv := (isPeriodicSmooth_poissonInvVec hv).pDiv
  exact ((((isPeriodicSmooth_poissonInvVec_coord hv i).pDeriv j).add
    ((isPeriodicSmooth_poissonInvVec_coord hv j).pDeriv i)).sub
    ((((isPeriodicSmooth_poissonInv hdiv).pDeriv j).pDeriv i).smul (1 / 2 : ℝ))).sub
    ((hdiv.smul (1 / 2 : ℝ)).mul (IsPeriodicSmooth.const ((1 : Mat3) i j)))

/-- Smoothness of `antiDivMat`. -/
theorem isPeriodicSmooth_antiDivMat {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) :
    IsPeriodicSmooth (antiDivMat v) := by
  rw [show antiDivMat v = ∑ i : Fin 3, ∑ j : Fin 3, matSingleCLM i j ∘ (fun x ↦ antiDivMat v x i j)
    from funext fun x ↦ by
      simpa only [Finset.sum_apply, Function.comp_apply] using mat_eq_sum_single (antiDivMat v x)]
  exact isPeriodicSmooth_sum Finset.univ _ fun i _ ↦
    isPeriodicSmooth_sum Finset.univ _ fun j _ ↦
      (isPeriodicSmooth_antiDivMat_entry hv i j).comp_smooth (matSingleCLM i j).contDiff

/-- `antiDivMat v x` is a symmetric $3 \times 3$ matrix. -/
theorem antiDivMat_symm {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) (x : Torus3) :
    (antiDivMat v x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, antiDivMat_apply]
  have hψ := isPeriodicSmooth_poissonInv (isPeriodicSmooth_poissonInvVec hv).pDiv
  have h1 : (1 : Mat3) j i = (1 : Mat3) i j := by
    by_cases h : i = j <;> simp [h, eq_comm, Matrix.one_apply]
  rw [congrFun (pDeriv_comm j i (hψ.contDiff 2)) x, h1]; ring

/-- `antiDivMat v x` is trace-free. -/
theorem antiDivMat_trace {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) (x : Torus3) :
    (antiDivMat v x).trace = 0 := by
  have hu := isPeriodicSmooth_poissonInvVec hv
  have hLap : pLaplacian (poissonInv (pDiv (poissonInvVec v))) x = pDiv (poissonInvVec v) x := by
    have h := congrFun (pLaplacian_poissonInv hu.pDiv) x
    rw [torusAvg_pDiv_eq_zero (hu.contDiff 1), sub_zero] at h; exact h
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, antiDivMat_apply, Matrix.one_apply_eq, mul_one,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← pDiv_apply, ← pLaplacian_apply, hLap]; ring

/-- Row-wise divergence of `antiDivMat v` recovers `v - torusAvg v`. -/
theorem pMatDiv_antiDivMat {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) :
    pMatDiv (antiDivMat v) = fun x ↦ v x - torusAvg v := by
  have hu := isPeriodicSmooth_poissonInvVec hv
  have huc := isPeriodicSmooth_poissonInvVec_coord hv
  have hdiv := hu.pDiv
  have hψ := isPeriodicSmooth_poissonInv hdiv
  have hLap_ψ : pLaplacian (poissonInv (pDiv (poissonInvVec v))) = pDiv (poissonInvVec v) := by
    rw [pLaplacian_poissonInv hdiv, torusAvg_pDiv_eq_zero (hu.contDiff 1)]; ext y; simp
  ext x i; rw [pMatDiv_apply, PiLp.sub_apply]
  have hterm : ∀ j : Fin 3, pDeriv j (fun y ↦ antiDivMat v y i j) x =
      pDeriv j (pDeriv j (fun y ↦ poissonInvVec v y i)) x +
        pDeriv i (pDeriv j (fun y ↦ poissonInvVec v y j)) x -
        (1 / 2 : ℝ) * pDeriv i (pDeriv j (pDeriv j (poissonInv (pDiv (poissonInvVec v))))) x -
        (1 / 2 : ℝ) * (1 : Mat3) i j * pDeriv j (pDiv (poissonInvVec v)) x := fun j ↦ by
    have h1 := (huc i).pDeriv j; have h2 := (huc j).pDeriv i; have h3 := (hψ.pDeriv j).pDeriv i
    have hf : (fun y ↦ antiDivMat v y i j) =
        (pDeriv j (fun y ↦ poissonInvVec v y i) + pDeriv i (fun y ↦ poissonInvVec v y j)) -
          ((1 / 2 : ℝ) • pDeriv i (pDeriv j (poissonInv (pDiv (poissonInvVec v))))) -
          (((1 / 2 : ℝ) * (1 : Mat3) i j) • pDiv (poissonInvVec v)) := by
      ext y; simp only [antiDivMat_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hf, pDeriv_sub j ((h1.add h2).sub (h3.smul _)).differentiable (hdiv.smul _).differentiable,
      pDeriv_sub j (h1.add h2).differentiable (h3.smul _).differentiable,
      pDeriv_add j h1.differentiable h2.differentiable,
      pDeriv_smul j (1 / 2 : ℝ) h3.differentiable,
      pDeriv_smul j ((1 / 2 : ℝ) * (1 : Mat3) i j) hdiv.differentiable]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [pDeriv_comm j i ((huc j).contDiff 2), pDeriv_comm j i ((hψ.pDeriv j).contDiff 2)]
  simp_rw [hterm]
  have hcoord : ∀ j : Fin 3, pDeriv j (pDeriv j (poissonInvVec v)) x i =
      pDeriv j (pDeriv j (fun y ↦ poissonInvVec v y i)) x := fun j ↦ by
    have h1 : ∀ (f : Torus3 → Vec3), Differentiable ℝ (lift f) → ∀ y,
        pDeriv j f y i = pDeriv j (fun z ↦ f z i) y := fun f hf y ↦ by
      rw [pDeriv_apply, pDeriv_apply,
        show lift (fun z ↦ f z i) = (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ lift f by
          ext w; simp [lift_apply],
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp (torusRepr y)
          (hf (torusRepr y)).hasFDerivAt).fderiv]; rfl
    rw [h1 (pDeriv j (poissonInvVec v)) (hu.pDeriv j).differentiable x]
    congr 1; exact funext fun y ↦ h1 (poissonInvVec v) hu.differentiable y
  have hsum1 : ∑ j : Fin 3, pDeriv j (pDeriv j (fun y ↦ poissonInvVec v y i)) x =
      v x i - torusAvg v i := by
    have hL := congrArg (fun w : Vec3 ↦ w i) (congrFun (pLaplacian_poissonInvVec hv) x)
    rw [pLaplacian_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply] at hL
    simpa only [hcoord] using hL
  have hsum2 : ∑ j : Fin 3, pDeriv i (pDeriv j (fun y ↦ poissonInvVec v y j)) x =
      pDeriv i (pDiv (poissonInvVec v)) x := by
    rw [show pDiv (poissonInvVec v) = ∑ j : Fin 3, pDeriv j (fun y ↦ poissonInvVec v y j) by
        ext y; simp [pDiv_apply],
      pDeriv_sum Finset.univ i _ fun j _ ↦ ((huc j).pDeriv j).differentiable, Finset.sum_apply]
  have hsum3 : ∑ j : Fin 3, pDeriv i (pDeriv j (pDeriv j (poissonInv (pDiv (poissonInvVec v))))) x =
      pDeriv i (pDiv (poissonInvVec v)) x := by
    conv_rhs => rw [← hLap_ψ]
    rw [show pLaplacian (poissonInv (pDiv (poissonInvVec v))) =
        ∑ j : Fin 3, pDeriv j (pDeriv j (poissonInv (pDiv (poissonInvVec v)))) by
          ext y; simp [pLaplacian_apply],
      pDeriv_sum Finset.univ i _ fun j _ ↦ ((hψ.pDeriv j).pDeriv j).differentiable,
      Finset.sum_apply]
  have hsum4 : ∑ j : Fin 3, (1 / 2 : ℝ) * (1 : Mat3) i j * pDeriv j (pDiv (poissonInvVec v)) x =
      (1 / 2 : ℝ) * pDeriv i (pDiv (poissonInvVec v)) x := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2, hsum3, hsum4]; ring

/-- `antiDivMat v` has zero torus average. -/
theorem torusAvg_antiDivMat {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) :
    torusAvg (antiDivMat v) = 0 := by
  have huc := isPeriodicSmooth_poissonInvVec_coord hv
  have hdiv := (isPeriodicSmooth_poissonInvVec hv).pDiv
  have hψ := isPeriodicSmooth_poissonInv hdiv
  have hint_s : ∀ f : Torus3 → ℝ, IsPeriodicSmooth f → Integrable f := fun f hf ↦
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext i j
  rw [torusAvg_def, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
  have hcomm : (∫ x : Torus3, antiDivMat v x) i j = ∫ x : Torus3, antiDivMat v x i j :=
    integral_clm_eq_of_continuous (matEntryCLM i j) (isPeriodicSmooth_antiDivMat hv).continuous
  have havg : torusAvg (fun x ↦ antiDivMat v x i j) = 0 := by
    have h1 := hint_s _ ((huc i).pDeriv j); have h2 := hint_s _ ((huc j).pDeriv i)
    have h3 := hint_s _ (((hψ.pDeriv j).pDeriv i).smul (1 / 2 : ℝ))
    have h4 := hint_s _ (hdiv.smul ((1 / 2 : ℝ) * (1 : Mat3) i j))
    have hf : (fun x ↦ antiDivMat v x i j) =
        (pDeriv j (fun y ↦ poissonInvVec v y i) + pDeriv i (fun y ↦ poissonInvVec v y j)) +
          ((-1 : ℝ) • ((1 / 2 : ℝ) •
            pDeriv i (pDeriv j (poissonInv (pDiv (poissonInvVec v)))))) +
          ((-1 : ℝ) • (((1 / 2 : ℝ) * (1 : Mat3) i j) • pDiv (poissonInvVec v))) := by
      ext x; simp only [antiDivMat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hf, torusAvg_add ((h1.add h2).add (h3.smul (-1 : ℝ))) (h4.smul (-1 : ℝ)),
      torusAvg_add (h1.add h2) (h3.smul (-1 : ℝ)), torusAvg_add h1 h2,
      torusAvg_smul, torusAvg_smul, torusAvg_smul, torusAvg_smul,
      torusAvg_pDeriv_eq_zero j ((huc i).contDiff 1),
      torusAvg_pDeriv_eq_zero i ((huc j).contDiff 1),
      torusAvg_pDeriv_eq_zero i ((hψ.pDeriv j).contDiff 1),
      torusAvg_pDiv_eq_zero ((isPeriodicSmooth_poissonInvVec hv).contDiff 1)]; simp
  rw [hcomm]; simpa only [torusAvg_def, smul_eq_mul] using havg

@[simp] theorem antiDivMat_const (c : Vec3) : antiDivMat (fun _ : Torus3 ↦ c) = 0 := by
  ext x i j
  have h0 : ∀ k : Fin 3, pDeriv k (0 : Torus3 → ℝ) = 0 := fun k ↦ pDeriv_const k (0 : ℝ)
  have hdiv0 : pDiv (0 : Torus3 → Vec3) = 0 := by
    ext y; rw [pDiv_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hzk : (fun z : Torus3 ↦ ((0 : Torus3 → Vec3) z).ofLp k) = 0 := by ext z; simp
      rw [hzk, h0 k]; rfl
  have hz : (fun _ : Torus3 ↦ (0 : ℝ)) = 0 := rfl
  rw [antiDivMat_apply, Pi.zero_apply, Matrix.zero_apply]
  simp only [poissonInvVec_const, Pi.zero_apply, WithLp.ofLp_zero, hdiv0, poissonInv_zero, hz, h0]
  ring

@[simp] theorem antiDivMat_zero : antiDivMat (0 : Torus3 → Vec3) = 0 := antiDivMat_const 0

theorem antiDivMat_add {v w : Torus3 → Vec3} (hv : IsPeriodicSmooth v) (hw : IsPeriodicSmooth w) :
    antiDivMat (v + w) = antiDivMat v + antiDivMat w := by
  let vc : Torus3 → Fin 3 → ℂ := fun y k ↦ (v y k : ℂ)
  let wc : Torus3 → Fin 3 → ℂ := fun y k ↦ (w y k : ℂ)
  have hvc : ∀ k, IsPeriodicSmooth (fun y ↦ vc y k) := fun k ↦
    (hv.comp_smooth (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff).comp_smooth
      Complex.ofRealCLM.contDiff
  have hwc : ∀ k, IsPeriodicSmooth (fun y ↦ wc y k) := fun k ↦
    (hw.comp_smooth (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff).comp_smooth
      Complex.ofRealCLM.contDiff
  ext x i j
  have h1 := antiDivMat_re (v := vc + wc) (fun k ↦ (hvc k).add (hwc k)) x i j
  have h2 := antiDivMat_re (v := vc) hvc x i j
  have h3 := antiDivMat_re (v := wc) hwc x i j
  rw [show (fun y ↦ WithLp.toLp 2 fun k ↦ ((vc + wc) y k).re) = v + w by ext y k; simp [vc, wc],
    antiDivMatC_add hvc hwc] at h1
  rw [show (fun y ↦ WithLp.toLp 2 fun k ↦ (vc y k).re) = v by ext y k; simp [vc]] at h2
  rw [show (fun y ↦ WithLp.toLp 2 fun k ↦ (wc y k).re) = w by ext y k; simp [wc]] at h3
  rw [Pi.add_apply, Matrix.add_apply, h1, Pi.add_apply, Matrix.add_apply, Complex.add_re, h2, h3]

theorem antiDivMat_smul (c : ℝ) {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) :
    antiDivMat (c • v) = c • antiDivMat v := by
  let vc : Torus3 → Fin 3 → ℂ := fun y k ↦ (v y k : ℂ)
  have hvc : ∀ k, IsPeriodicSmooth (fun y ↦ vc y k) := fun k ↦
    (hv.comp_smooth (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff).comp_smooth
      Complex.ofRealCLM.contDiff
  ext x i j
  have h1 := antiDivMat_re (v := (c : ℂ) • vc) (fun k ↦ (hvc k).smul (c : ℂ)) x i j
  have h2 := antiDivMat_re (v := vc) hvc x i j
  rw [show (fun y ↦ WithLp.toLp 2 fun k ↦ (((c : ℂ) • vc) y k).re) = c • v by ext y k; simp [vc],
    antiDivMatC_smul (c : ℂ) hvc] at h1
  rw [show (fun y ↦ WithLp.toLp 2 fun k ↦ (vc y k).re) = v by ext y k; simp [vc]] at h2
  rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, h1, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h2]

theorem antiDivMat_neg {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) :
    antiDivMat (-v) = -antiDivMat v := by simpa using antiDivMat_smul (-1 : ℝ) hv

theorem antiDivMat_sub {v w : Torus3 → Vec3} (hv : IsPeriodicSmooth v) (hw : IsPeriodicSmooth w) :
    antiDivMat (v - w) = antiDivMat v - antiDivMat w := by
  rw [sub_eq_add_neg, antiDivMat_add hv hw.neg, antiDivMat_neg hw, ← sub_eq_add_neg]

private lemma contDiffOn_div_poissonInvVec_param {a b : ℝ} (hab : a < b) {F : Torus3 → ℝ → Vec3}
    (hF : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦
      pDiv (poissonInvVec (fun z ↦ F z q.2)) (toTorus 3 q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  let Uk : Fin 3 → Torus3 → ℝ → ℝ := fun k y s ↦ poissonInvVec (fun z ↦ F z s) y k
  have hUc : ∀ k : Fin 3, ContDiffOn ℝ ∞
      (fun q : Vec3 × ℝ ↦ Uk k (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b) := fun k ↦
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (contDiffOn_poissonInvVec_param hab hF)
  rw [show (fun q : Vec3 × ℝ ↦ pDiv (poissonInvVec (fun z ↦ F z q.2)) (toTorus 3 q.1)) =
      fun q ↦ ∑ k : Fin 3, pDeriv k (fun y ↦ Uk k y q.2) (toTorus 3 q.1) by
    ext q; simp [Uk, pDiv_apply]]
  exact ContDiffOn.sum fun k _ ↦ contDiffOn_pDeriv_param (G := Uk k) hab (hUc k) k

private lemma contDiffOn_antiDivMat_entry_param {a b : ℝ} (hab : a < b) {F : Torus3 → ℝ → Vec3}
    (hF : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b))
    (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦
      antiDivMat (fun y ↦ F y q.2) (toTorus 3 q.1) i j) (Set.univ ×ˢ Set.Icc a b) := by
  let Uk : Fin 3 → Torus3 → ℝ → ℝ := fun k y s ↦ poissonInvVec (fun z ↦ F z s) y k
  have hUc : ∀ k : Fin 3, ContDiffOn ℝ ∞
      (fun q : Vec3 × ℝ ↦ Uk k (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b) := fun k ↦
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (contDiffOn_poissonInvVec_param hab hF)
  let D : Torus3 → ℝ → ℝ := fun y s ↦ pDiv (poissonInvVec (fun z ↦ F z s)) y
  have hDiv : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ D (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b) :=
    contDiffOn_div_poissonInvVec_param hab hF
  let Ψ : Torus3 → ℝ → ℝ := fun y s ↦ poissonInv (fun z ↦ D z s) y
  have hΨ := contDiffOn_poissonInv_param hab hDiv
  let Ψj : Torus3 → ℝ → ℝ := fun y s ↦ pDeriv j (fun z ↦ Ψ z s) y
  have hΨj := contDiffOn_pDeriv_param (G := Ψ) hab hΨ j
  exact (((contDiffOn_pDeriv_param (G := Uk i) hab (hUc i) j).add
    (contDiffOn_pDeriv_param (G := Uk j) hab (hUc j) i)).sub
    (contDiffOn_const.mul (contDiffOn_pDeriv_param (G := Ψj) hab hΨj i))).sub
    ((contDiffOn_const.mul hDiv).mul contDiffOn_const)

/-- Smoothness on `Torus3 × [a, b]` is preserved by `antiDivMat`. -/
theorem contDiffOn_antiDivMat_param {a b : ℝ} (hab : a < b) {F : Torus3 → ℝ → Vec3}
    (hF : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦
      antiDivMat (fun y ↦ F y q.2) (toTorus 3 q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  rw [show (fun q : Vec3 × ℝ ↦ antiDivMat (fun y ↦ F y q.2) (toTorus 3 q.1)) =
      fun q ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        matSingleCLM i j (antiDivMat (fun y ↦ F y q.2) (toTorus 3 q.1) i j) from
    funext fun q ↦ mat_eq_sum_single _]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (matSingleCLM i j).contDiff.comp_contDiffOn (contDiffOn_antiDivMat_entry_param hab hF i j)

/-- Time differentiation commutes with `antiDivMat` on `Torus3 × [a, b]`. -/
theorem derivWithin_antiDivMat_param {a b : ℝ} (hab : a < b) {F : Torus3 → ℝ → Vec3}
    (hF : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b))
    (x : Torus3) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun s ↦ antiDivMat (fun y ↦ F y s) x) (Set.Icc a b) t =
      antiDivMat (fun y ↦ derivWithin (fun s ↦ F y s) (Set.Icc a b) t) x := by
  obtain ⟨z, rfl⟩ := surjective_toTorus 3 x
  have hU := contDiffOn_poissonInvVec_param hab hF
  let Uk : Fin 3 → Torus3 → ℝ → ℝ := fun k y s ↦ poissonInvVec (fun w ↦ F w s) y k
  have hUc : ∀ k : Fin 3, ContDiffOn ℝ ∞
      (fun q : Vec3 × ℝ ↦ Uk k (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b) := fun k ↦
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  let D : Torus3 → ℝ → ℝ := fun y s ↦ pDiv (poissonInvVec (fun w ↦ F w s)) y
  have hDiv : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ D (toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc a b) :=
    contDiffOn_div_poissonInvVec_param hab hF
  let Ψ : Torus3 → ℝ → ℝ := fun y s ↦ poissonInv (fun r ↦ D r s) y
  have hΨ := contDiffOn_poissonInv_param hab hDiv
  have hdw_U : ∀ y : Torus3, ∀ k : Fin 3,
      derivWithin (fun s ↦ Uk k y s) (Set.Icc a b) t =
        poissonInvVec (fun w ↦ derivWithin (fun s ↦ F w s) (Set.Icc a b) t) y k := fun y k ↦ by
    obtain ⟨w, rfl⟩ := surjective_toTorus 3 y
    have hdiff_u := differentiableWithinAt_param hU w ht; dsimp only at hdiff_u
    have hp : derivWithin (fun s ↦ Uk k (toTorus 3 w) s) (Set.Icc a b) t =
        (derivWithin (fun s ↦ poissonInvVec (fun r ↦ F r s) (toTorus 3 w)) (Set.Icc a b) t) k :=
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t
        hdiff_u.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)
    rw [hp, derivWithin_poissonInvVec_param hab hF (toTorus 3 w) ht]
  have hdw_div : ∀ y : Torus3, derivWithin (fun s ↦ D y s) (Set.Icc a b) t =
      pDiv (poissonInvVec (fun w ↦ derivWithin (fun s ↦ F w s) (Set.Icc a b) t)) y := fun y ↦ by
    obtain ⟨w, rfl⟩ := surjective_toTorus 3 y
    have hdiff_k : ∀ k : Fin 3, DifferentiableWithinAt ℝ
        (fun s ↦ pDeriv k (fun r ↦ Uk k r s) (toTorus 3 w)) (Set.Icc a b) t := fun k ↦
      differentiableWithinAt_param (contDiffOn_pDeriv_param (G := Uk k) hab (hUc k) k) w ht
    rw [show (fun s ↦ D (toTorus 3 w) s) =
        fun s ↦ ∑ k : Fin 3, pDeriv k (fun r ↦ Uk k r s) (toTorus 3 w) by
      ext s; simp [D, Uk, pDiv_apply], derivWithin_fun_sum (fun k _ ↦ hdiff_k k), pDiv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [derivWithin_pDeriv_param (G := Uk k) hab (hUc k) k (toTorus 3 w) ht]
    congr 1; ext r; exact hdw_U r k
  have hdw_ψ : ∀ y : Torus3, derivWithin (fun s ↦ Ψ y s) (Set.Icc a b) t =
      poissonInv (pDiv (poissonInvVec (fun w ↦ derivWithin (fun s ↦ F w s) (Set.Icc a b) t))) y :=
    fun y ↦ by rw [derivWithin_poissonInv_param hab hDiv y ht]; congr 1; ext r; exact hdw_div r
  have hdiff_M := differentiableWithinAt_param (contDiffOn_antiDivMat_param hab hF) z ht
  dsimp only at hdiff_M
  ext i j
  have hproj_M : (derivWithin (fun s ↦ antiDivMat (fun y ↦ F y s) (toTorus 3 z))
        (Set.Icc a b) t) i j =
      derivWithin (fun s ↦ antiDivMat (fun y ↦ F y s) (toTorus 3 z) i j) (Set.Icc a b) t :=
    (((matEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t
      hdiff_M.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)).symm
  rw [hproj_M, antiDivMat_apply]
  let Ψj : Torus3 → ℝ → ℝ := fun y s ↦ pDeriv j (fun r ↦ Ψ r s) y
  have hΨj := contDiffOn_pDeriv_param (G := Ψ) hab hΨ j
  have hd1 := differentiableWithinAt_param (contDiffOn_pDeriv_param (G := Uk i) hab (hUc i) j) z ht
  have hd2 := differentiableWithinAt_param (contDiffOn_pDeriv_param (G := Uk j) hab (hUc j) i) z ht
  have hd3 := differentiableWithinAt_param (contDiffOn_pDeriv_param (G := Ψj) hab hΨj i) z ht
  have hd4 := differentiableWithinAt_param hDiv z ht
  dsimp only at hd1 hd2 hd3 hd4
  have hstep1 : derivWithin (fun s ↦ antiDivMat (fun y ↦ F y s) (toTorus 3 z) i j) (Set.Icc a b) t =
      derivWithin (fun s ↦ pDeriv j (fun y ↦ Uk i y s) (toTorus 3 z)) (Set.Icc a b) t +
        derivWithin (fun s ↦ pDeriv i (fun y ↦ Uk j y s) (toTorus 3 z)) (Set.Icc a b) t -
        (1 / 2 : ℝ) *
          derivWithin (fun s ↦ pDeriv i (fun y ↦ Ψj y s) (toTorus 3 z)) (Set.Icc a b) t -
        (1 / 2 : ℝ) * derivWithin (fun s ↦ D (toTorus 3 z) s) (Set.Icc a b) t * (1 : Mat3) i j :=
    ((((hd1.hasDerivWithinAt.add hd2.hasDerivWithinAt).sub
        (hd3.hasDerivWithinAt.const_mul _)).sub
      ((hd4.hasDerivWithinAt.const_mul _).mul_const _)).derivWithin
        (uniqueDiffOn_Icc hab t ht))
  rw [hstep1,
    derivWithin_pDeriv_param (G := Uk i) hab (hUc i) j (toTorus 3 z) ht,
    derivWithin_pDeriv_param (G := Uk j) hab (hUc j) i (toTorus 3 z) ht,
    derivWithin_pDeriv_param (G := Ψj) hab hΨj i (toTorus 3 z) ht,
    hdw_div (toTorus 3 z)]
  congr 1; congr 1
  · congr 1
    · congr 1; ext y; exact hdw_U y i
    · congr 1; ext y; exact hdw_U y j
  · congr 2; ext y
    rw [derivWithin_pDeriv_param (G := Ψ) hab hΨ j y ht]; congr 1; ext r; exact hdw_ψ r

private lemma holderNorm_antiDivMatC_entry_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {v : Torus3 → Fin 3 → ℂ} (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j))
    (i₁ i₂ : Fin 3) :
    holderNorm 0 α (fun x ↦ antiDivMatC v x i₁ i₂) ≤
      holderNorm 0 α (pDeriv i₂ (poissonInvC (fun y ↦ v y i₁))) +
        holderNorm 0 α (pDeriv i₁ (poissonInvC (fun y ↦ v y i₂))) +
        (1 / 2 : ℝ) * holderNorm 0 α (pDeriv i₁ (pDeriv i₂ (poissonInvC (fun y ↦
          ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) y)))) +
        (1 / 2 : ℝ) * holderNorm 0 α (fun y ↦
          ∑ k : Fin 3, pDeriv k (poissonInvC (fun z ↦ v z k)) y) := by
  let u : Fin 3 → Torus3 → ℂ := fun k ↦ poissonInvC (fun y ↦ v y k)
  have hu : ∀ k, IsPeriodicSmooth (u k) := fun k ↦ isPeriodicSmooth_poissonInvC (hv k)
  let divU : Torus3 → ℂ := fun y ↦ ∑ k : Fin 3, pDeriv k (u k) y
  have hdivU_s : IsPeriodicSmooth divU := isPeriodicSmooth_div_poissonInvC hv
  have hψ := isPeriodicSmooth_poissonInvC hdivU_s
  rw [show (fun x ↦ antiDivMatC v x i₁ i₂) =
      (pDeriv i₂ (u i₁) + pDeriv i₁ (u i₂)) +
        ((-(1 / 2 : ℂ)) • pDeriv i₁ (pDeriv i₂ (poissonInvC divU))) +
        ((-(1 / 2 : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i₁ i₂) • divU) by
    ext x; simp only [antiDivMatC_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, divU]; ring]
  have hs12 := ((hu i₁).pDeriv i₂).add ((hu i₂).pDeriv i₁)
  have hs3 := ((hψ.pDeriv i₂).pDeriv i₁).smul (-(1 / 2 : ℂ))
  have hs4 := hdivU_s.smul (-(1 / 2 : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i₁ i₂)
  have hstep := (holderNorm_add_le hα0 hα1 ((hs12.add hs3).contDiff 1) (hs4.contDiff 1)).trans
    (add_le_add ((holderNorm_add_le hα0 hα1 (hs12.contDiff 1) (hs3.contDiff 1)).trans
      (add_le_add (holderNorm_add_le hα0 hα1 (((hu i₁).pDeriv i₂).contDiff 1)
        (((hu i₂).pDeriv i₁).contDiff 1)) le_rfl)) le_rfl)
  rw [holderNorm_smul hα0 hα1 _ (((hψ.pDeriv i₂).pDeriv i₁).contDiff 1),
    holderNorm_smul hα0 hα1 _ (hdivU_s.contDiff 1),
    show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hstep
  have hc2 : ‖-(1 / 2 : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i₁ i₂‖ ≤ 1 / 2 := by
    by_cases h : i₁ = i₂ <;> simp [h, Matrix.one_apply]
  have h4 := mul_le_mul_of_nonneg_right hc2 (holderNorm_nonneg 0 α divU)
  linarith

private lemma holderNorm_antiDivMatC_of_pDeriv_bound {α C₂ B : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hC₂ : 0 ≤ C₂)
    (hsch : ∀ f : Torus3 → ℂ, IsPeriodicSmooth f →
      holderNorm 2 α (poissonInvC f) ≤ C₂ * holderNorm 0 α f)
    {v : Torus3 → Fin 3 → ℂ} (hv : ∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j))
    {b : Fin 3 → ℝ} (hb_nn : ∀ k, 0 ≤ b k) (hb_sum : ∑ k : Fin 3, b k ≤ B)
    (hpd : ∀ a k : Fin 3, holderNorm 0 α (pDeriv a (poissonInvC (fun y ↦ v y k))) ≤ b k)
    (i₁ i₂ : Fin 3) :
    holderNorm 0 α (fun x ↦ antiDivMatC v x i₁ i₂) ≤ (2 + (1 / 2 : ℝ) * (C₂ + 1)) * B := by
  let u : Fin 3 → Torus3 → ℂ := fun k ↦ poissonInvC (fun y ↦ v y k)
  let divU : Torus3 → ℂ := fun y ↦ ∑ k : Fin 3, pDeriv k (u k) y
  have hdivU_s : IsPeriodicSmooth divU := isPeriodicSmooth_div_poissonInvC hv
  have hdivU_bd : holderNorm 0 α divU ≤ B := by
    rw [show divU = ∑ k : Fin 3, pDeriv k (u k) by ext y; simp [divU]]
    exact (holderNorm_sum_le Finset.univ 0 hα0 hα1 _ fun k _ ↦
      ((isPeriodicSmooth_poissonInvC (hv k)).pDeriv k).contDiff 1).trans
      ((Finset.sum_le_sum fun k _ ↦ hpd k k).trans hb_sum)
  have hψ := isPeriodicSmooth_poissonInvC hdivU_s
  have hψ_bd : holderNorm 0 α (pDeriv i₁ (pDeriv i₂ (poissonInvC divU))) ≤ C₂ * B :=
    (holderNorm_pDeriv_le 0 i₁ hα0 hα1 ((hψ.pDeriv i₂).contDiff 2)).trans
      ((holderNorm_pDeriv_le 1 i₂ hα0 hα1 (hψ.contDiff 3)).trans
        ((hsch divU hdivU_s).trans (mul_le_mul_of_nonneg_left hdivU_bd hC₂)))
  have hle_B : ∀ k, b k ≤ B := fun k ↦
    (Finset.single_le_sum (fun r _ ↦ hb_nn r) (Finset.mem_univ k)).trans hb_sum
  linarith [holderNorm_antiDivMatC_entry_le hα0 hα1 hv i₁ i₂,
    (hpd i₂ i₁).trans (hle_B i₁), (hpd i₁ i₂).trans (hle_B i₂)]

/-- $C^{0,\alpha}$ Schauder bound for complex `antiDivMatC` on `Torus3`. -/
theorem exists_holderNorm_antiDivMatC_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (v : Torus3 → (Fin 3 → ℂ)),
      (∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ v x j)) →
      ∀ i₁ i₂ : Fin 3,
        holderNorm 0 α (fun x ↦ antiDivMatC v x i₁ i₂) ≤
          C * ∑ j : Fin 3, holderNorm 0 α (fun x ↦ v x j) := by
  obtain ⟨C₂, hC₂, hsch⟩ := exists_periodic_schauder_two_complex 2 hα0 hα1
  refine ⟨(2 + (1 / 2 : ℝ) * (C₂ + 1)) * (3 * C₂), by positivity, fun v hv i₁ i₂ ↦ ?_⟩
  have hpd : ∀ a k, holderNorm 0 α (pDeriv a (poissonInvC (fun y ↦ v y k))) ≤
      3 * C₂ * holderNorm 0 α (fun y ↦ v y k) := fun a k ↦ by
    have hu := isPeriodicSmooth_poissonInvC (hv k)
    exact (holderNorm_le_holderNorm_succ 0 hα0.le hα1.le ((hu.pDeriv a).contDiff 1)).trans <|
      (mul_le_mul_of_nonneg_left
        ((holderNorm_pDeriv_le 1 a hα0.le hα1.le (hu.contDiff 3)).trans (hsch _ (hv k)))
        (by positivity)).trans_eq (by ring)
  simpa only [mul_assoc] using holderNorm_antiDivMatC_of_pDeriv_bound hα0.le hα1.le hC₂.le hsch hv
    (b := fun k ↦ 3 * C₂ * holderNorm 0 α (fun y ↦ v y k))
    (B := 3 * C₂ * ∑ j : Fin 3, holderNorm 0 α (fun x ↦ v x j))
    (fun k ↦ mul_nonneg (by positivity) (holderNorm_nonneg 0 α _))
    (by rw [← Finset.mul_sum]) hpd i₁ i₂

/-- Divergence-form $C^{0,\alpha}$ Schauder bound for complex `antiDivMatC` on `Torus3`. -/
theorem exists_holderNorm_antiDivMatC_div_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (F : Torus3 → Fin 3 → Fin 3 → ℂ),
      (∀ j r : Fin 3, IsPeriodicSmooth (fun x ↦ F x j r)) →
      ∀ i₁ i₂ : Fin 3,
        holderNorm 0 α (fun x ↦
          antiDivMatC (fun y j ↦ ∑ r : Fin 3, pDeriv r (fun z ↦ F z j r) y) x i₁ i₂) ≤
          C * ∑ j : Fin 3, ∑ r : Fin 3, holderNorm 0 α (fun x ↦ F x j r) := by
  obtain ⟨C₁, hC₁, hdiv⟩ := exists_periodic_schauder_pDeriv_div_complex 2 hα0 hα1
  obtain ⟨C₂, hC₂, hsch⟩ := exists_periodic_schauder_two_complex 2 hα0 hα1
  refine ⟨(2 + (1 / 2 : ℝ) * (C₂ + 1)) * C₁, by positivity, fun F hF i₁ i₂ ↦ ?_⟩
  have hv : ∀ j : Fin 3,
      IsPeriodicSmooth (fun y ↦ ∑ r : Fin 3, pDeriv r (fun z ↦ F z j r) y) := fun j ↦ by
    rw [show (fun y ↦ ∑ r : Fin 3, pDeriv r (fun z ↦ F z j r) y) =
        ∑ r : Fin 3, pDeriv r (fun z ↦ F z j r) by ext y; simp]
    exact isPeriodicSmooth_sum Finset.univ _ fun r _ ↦ (hF j r).pDeriv r
  simpa only [mul_assoc] using holderNorm_antiDivMatC_of_pDeriv_bound hα0.le hα1.le hC₂.le hsch hv
    (b := fun k ↦ C₁ * ∑ r : Fin 3, holderNorm 0 α (fun z ↦ F z k r))
    (B := C₁ * ∑ j : Fin 3, ∑ r : Fin 3, holderNorm 0 α (fun x ↦ F x j r))
    (fun k ↦ mul_nonneg hC₁.le (Finset.sum_nonneg fun r _ ↦ holderNorm_nonneg 0 α _))
    (by rw [← Finset.mul_sum]) (fun a k ↦ hdiv (fun z r ↦ F z k r) (fun r ↦ hF k r) a) i₁ i₂

/-- The $C^{m,\alpha}$ norm of a matrix field on `Torus3` is bounded by the sum of the
$C^{m,\alpha}$ norms of its entries. -/
theorem holderNorm_mat_le_sum_entries (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {M : Torus3 → Mat3} (hM : IsPeriodicSmooth M) :
    holderNorm m α M ≤ ∑ i : Fin 3, ∑ j : Fin 3, holderNorm m α (fun x ↦ M x i j) := by
  have hMc : ∀ i j : Fin 3, IsPeriodicSmooth (fun x ↦ M x i j) := fun i j ↦
    hM.comp_smooth (matEntryCLM i j).contDiff
  conv_lhs => rw [show M = ∑ i : Fin 3, ∑ j : Fin 3, matSingleCLM i j ∘ (fun x ↦ M x i j) from
    funext fun x ↦ by
      simpa only [Finset.sum_apply, Function.comp_apply] using mat_eq_sum_single (M x)]
  exact (holderNorm_sum_le Finset.univ m hα0 hα1 _ fun i _ ↦
      (isPeriodicSmooth_sum Finset.univ _ fun j _ ↦
        (hMc i j).comp_smooth (matSingleCLM i j).contDiff).contDiff (m + 1)).trans <|
    Finset.sum_le_sum fun i _ ↦ (holderNorm_sum_le Finset.univ m hα0 hα1 _ fun j _ ↦
      ((hMc i j).comp_smooth (matSingleCLM i j).contDiff).contDiff (m + 1)).trans <|
      Finset.sum_le_sum fun j _ ↦ holderNorm_clm_comp_le_one (matSingleCLM i j)
        (fun r ↦ by
          change ‖Matrix.of fun a b : Fin 3 ↦ if a = i ∧ b = j then r else 0‖ ≤ ‖r‖
          simpa only [one_mul] using norm_matSingle_le i j r)
        m hα0 hα1 ((hMc i j).contDiff (m + 1))

/-- The $C^{0,\alpha}$ norm of `antiDivMat` of a real-part field is bounded by the sum of the
$C^{0,\alpha}$ norms of the entries of `antiDivMatC`. -/
theorem holderNorm_antiDivMat_re_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {vc : Torus3 → Fin 3 → ℂ} (hvc : ∀ k, IsPeriodicSmooth (fun y ↦ vc y k))
    {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v)
    (hre : v = fun y ↦ WithLp.toLp 2 fun k ↦ (vc y k).re) :
    holderNorm 0 α (antiDivMat v) ≤
      ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, holderNorm 0 α (fun x ↦ antiDivMatC vc x i₁ i₂) :=
  (holderNorm_mat_le_sum_entries 0 hα0 hα1 (isPeriodicSmooth_antiDivMat hv)).trans <|
    Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ by
      rw [show (fun x ↦ antiDivMat v x i₁ i₂) = Complex.reCLM ∘ (fun x ↦ antiDivMatC vc x i₁ i₂)
        from funext fun x ↦ by rw [hre]; exact antiDivMat_re hvc x i₁ i₂]
      exact holderNorm_clm_comp_le_one Complex.reCLM
        (fun z ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z)
        0 hα0 hα1 ((isPeriodicSmooth_antiDivMatC hvc i₁ i₂).contDiff 1)

/-- $C^{0,\alpha}$ Schauder bound for `antiDivMat` on `Torus3`. -/
theorem exists_holderNorm_antiDivMat_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ v : Torus3 → Vec3, IsPeriodicSmooth v →
      holderNorm 0 α (antiDivMat v) ≤ C * holderNorm 0 α v := by
  obtain ⟨C, hC, hCbd⟩ := exists_holderNorm_antiDivMatC_le hα0 hα1
  refine ⟨27 * C, by positivity, fun v hv ↦ ?_⟩
  let vc : Torus3 → Fin 3 → ℂ := fun y k ↦ (v y k : ℂ)
  have hvc : ∀ k, IsPeriodicSmooth (fun y ↦ vc y k) := fun k ↦
    (hv.comp_smooth (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff).comp_smooth
      Complex.ofRealCLM.contDiff
  have hv_k : ∀ k : Fin 3, holderNorm 0 α (fun y ↦ vc y k) ≤ holderNorm 0 α v := fun k ↦
    (holderNorm_clm_comp_le_one Complex.ofRealCLM (fun r ↦ by simp [Complex.norm_real]) 0 hα0.le
      hα1.le ((hv.comp_smooth (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff).contDiff 1)).trans
      (holderNorm_clm_comp_le_one (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ)
        (fun w ↦ PiLp.norm_apply_le w k) 0 hα0.le hα1.le (hv.contDiff 1))
  refine (holderNorm_antiDivMat_re_le hα0.le hα1.le hvc hv (by ext y k; simp [vc])).trans
    ((Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ (hCbd vc hvc i₁ i₂).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hv_k k) hC.le)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Divergence-form $C^{0,\alpha}$ Schauder bound for `antiDivMat ∘ pMatDiv` on `Torus3`. -/
theorem exists_holderNorm_antiDivMat_pMatDiv_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ A : Torus3 → Mat3, IsPeriodicSmooth A →
      holderNorm 0 α (antiDivMat (pMatDiv A)) ≤ C * holderNorm 0 α A := by
  obtain ⟨C, hC, hCbd⟩ := exists_holderNorm_antiDivMatC_div_le hα0 hα1
  refine ⟨81 * C, by positivity, fun A hA ↦ ?_⟩
  let Fc : Torus3 → Fin 3 → Fin 3 → ℂ := fun y j r ↦ (A y j r : ℂ)
  have hFc : ∀ j r, IsPeriodicSmooth (fun y ↦ Fc y j r) := fun j r ↦
    (hA.comp_smooth (matEntryCLM j r).contDiff).comp_smooth Complex.ofRealCLM.contDiff
  have hdiv_re : pMatDiv A = fun y ↦ WithLp.toLp 2 fun j ↦
      (∑ r : Fin 3, pDeriv r (fun z ↦ Fc z j r) y).re := by
    ext y j; simp only [pMatDiv_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hre : (fun z ↦ (Fc z j r).re) = fun z ↦ A z j r := funext fun z ↦ rfl
      rw [← hre]; exact pDeriv_re r (hFc j r).differentiable y
  have hdiv_s : ∀ j : Fin 3,
      IsPeriodicSmooth (fun y ↦ ∑ r : Fin 3, pDeriv r (fun z ↦ Fc z j r) y) := fun j ↦ by
    rw [show (fun y ↦ ∑ r : Fin 3, pDeriv r (fun z ↦ Fc z j r) y) =
        ∑ r : Fin 3, pDeriv r (fun z ↦ Fc z j r) by ext y; simp]
    exact isPeriodicSmooth_sum Finset.univ _ fun r _ ↦ (hFc j r).pDeriv r
  have hA_jr : ∀ j r : Fin 3, holderNorm 0 α (fun y ↦ Fc y j r) ≤ holderNorm 0 α A := fun j r ↦
    (holderNorm_clm_comp_le_one Complex.ofRealCLM (fun s ↦ by simp [Complex.norm_real])
      0 hα0.le hα1.le ((hA.comp_smooth (matEntryCLM j r).contDiff).contDiff 1)).trans
      (holderNorm_clm_comp_le_one (matEntryCLM j r)
        (fun M ↦ by change ‖M j r‖ ≤ ‖M‖; simpa only [one_mul] using abs_entry_le_frobenius j r M)
        0 hα0.le hα1.le (hA.contDiff 1))
  refine (holderNorm_antiDivMat_re_le hα0.le hα1.le hdiv_s hA.pMatDiv hdiv_re).trans
    ((Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ (hCbd Fc hFc i₁ i₂).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
        hA_jr j r) hC.le)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end MatrixAntiDiv

end PeriodicPDE
