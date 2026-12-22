module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PDE.PeriodicHolder
public import PaperLib.Analysis.PDE.PeriodicPoisson

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.PDE.TorusGreen
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.WholeSpace

/-!
# Green $L^\infty$ Bounds and Global Periodic Schauder Estimates on `T^d`

Green-kernel $L^\infty$ estimates and global periodic $C^{m+2,\alpha}$ and divergence-form
Schauder estimates for the periodic Poisson inverse on the canonical $2\pi$-periodic torus
`Torus d = Fin d → AddCircle (2 * Real.pi)`. All results are proved under standard Lean axioms.

## Main declarations

- **$L^\infty$ Green-kernel estimate**: `PeriodicPDE.exists_supNorm_poissonInv_le`.
- **Global periodic $C^{2,\alpha}$ and $C^{m+2,\alpha}$ Schauder estimates**:
  `PeriodicPDE.exists_periodic_schauder_two`, `PeriodicPDE.exists_periodic_schauder_two_complex`,
  `PeriodicPDE.exists_periodic_schauder`, `PeriodicPDE.exists_periodic_schauder_complex`.
- **Divergence-form periodic Schauder estimates**:
  `PeriodicPDE.exists_periodic_schauder_pDeriv_div_complex`,
  `PeriodicPDE.exists_periodic_schauder_grad_div`.

## References

* Tao Tao, Liqun Zhang, *On The Continuous Periodic Weak Solutions Of Boussinesq Equations*,
  arXiv:1511.03448 (2015) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ContDiff NNReal ENNReal InnerProductSpace Gradient Laplacian Pointwise
open MeasureTheory Set Filter Topology

namespace PeriodicPDE

section PeriodicSchauder

private lemma continuous_toUnitTorus {d : ℕ} {G : Type*} [TopologicalSpace G] {f : Torus d → G}
    (hf : Continuous f) : Continuous (f ∘ (torusEquivUnitAddTorus d).symm) := by
  have hsymm : ⇑(torusEquivUnitAddTorus d).symm = ⇑(torusHomeomorphUnitAddTorus d).symm := by
    funext y; apply (torusEquivUnitAddTorus d).injective
    rw [AddEquiv.apply_symm_apply]
    have hfwd : ∀ x : Torus d,
        torusEquivUnitAddTorus d x = torusHomeomorphUnitAddTorus d x :=
      fun x ↦ by
        ext i; rw [torusEquivUnitAddTorus_apply, torusHomeomorphUnitAddTorus_apply]; rfl
    rw [hfwd, Homeomorph.apply_symm_apply]
  rw [hsymm]; exact hf.comp (torusHomeomorphUnitAddTorus d).symm.continuous

private lemma isPeriodicSmooth_ofReal {d : ℕ} {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (fun y ↦ (f y : ℂ)) :=
  hf.comp_smooth Complex.ofRealCLM.contDiff

private lemma isPeriodicSmooth_coord {d : ℕ} {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodicSmooth v) (i : Fin d) : IsPeriodicSmooth (fun y ↦ v y i) :=
  hv.comp_smooth (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

private lemma poissonInv_unitTorus_sub_integral (n : ℕ) {f : Torus (n + 1) → ℝ}
    (hf : IsPeriodicSmooth f) (z : UnitAddTorus (Fin (n + 1))) :
    poissonInv f ((torusEquivUnitAddTorus (n + 1)).symm z) =
      ∫ y : UnitAddTorus (Fin (n + 1)),
        UnitAddTorus.torusGreenKernel (n + 1) (z - y) *
          (-(2 * Real.pi) ^ 2 *
            (f ((torusEquivUnitAddTorus (n + 1)).symm y) - torusAvg f)) := by
  let uT : UnitAddTorus (Fin (n + 1)) → ℝ :=
    fun w ↦ poissonInv f ((torusEquivUnitAddTorus (n + 1)).symm w)
  let FT : UnitAddTorus (Fin (n + 1)) → ℝ :=
    fun w ↦ -(2 * Real.pi) ^ 2 * (f ((torusEquivUnitAddTorus (n + 1)).symm w) - torusAvg f)
  have hu_comp : (uT ∘ UnitAddTorus.ofEuclidean (n + 1)) =
      fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ lift (poissonInv f) ((2 * Real.pi) • x) := by
    ext x; simp [uT, lift_apply, torusEquivUnitAddTorus_symm_ofEuclidean]
  have hu_cd : ContDiff ℝ ∞ (uT ∘ UnitAddTorus.ofEuclidean (n + 1)) := by
    rw [hu_comp]
    exact ((isPeriodicSmooth_iff _).mp (isPeriodicSmooth_poissonInv hf)).comp
      (contDiff_id.const_smul (2 * Real.pi))
  have hF_eq : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      FT (UnitAddTorus.ofEuclidean (n + 1) x) = -Δ (uT ∘ UnitAddTorus.ofEuclidean (n + 1)) x := by
    intro x
    rw [hu_comp, TauCeti.laplacian_comp_smul_right (2 * Real.pi) (lift (poissonInv f)),
      ← lift_pLaplacian ((isPeriodicSmooth_poissonInv hf).contDiff 2)]
    simp only [FT, lift_apply, torusEquivUnitAddTorus_symm_ofEuclidean, smul_eq_mul,
      pLaplacian_poissonInv hf]; ring
  have hint0 : ∫ y : UnitAddTorus (Fin (n + 1)), uT y = 0 := by
    have h := integral_poissonInv hf
    rw [integral_torus_eq_unitAddTorus] at h
    exact (smul_eq_zero.mp h).resolve_left (by positivity)
  have hgreen := UnitAddTorus.sub_integral_eq_integral_torusGreenKernel hu_cd hF_eq z
  rw [hint0, sub_zero] at hgreen
  exact hgreen

/-- Uniform $L^\infty$ bound for the periodic Poisson inverse `poissonInv` via Green's kernel. -/
theorem exists_supNorm_poissonInv_le (n : ℕ) :
    ∃ C > 0, ∀ f : Torus (n + 1) → ℝ, IsPeriodicSmooth f →
      supNorm (poissonInv f) ≤ C * supNorm f := by
  let I : ℝ := ∫ z : UnitAddTorus (Fin (n + 1)), |UnitAddTorus.torusGreenKernel (n + 1) z|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨2 * (2 * Real.pi) ^ 2 * I + 1, by positivity, fun f hf ↦ ?_⟩
  refine (supNorm_le_iff (isPeriodicSmooth_poissonInv hf).continuous).mpr fun x ↦ ?_
  let z := torusEquivUnitAddTorus (n + 1) x
  have hx : x = (torusEquivUnitAddTorus (n + 1)).symm z := (AddEquiv.symm_apply_apply _ x).symm
  have hFbd : ∀ y : UnitAddTorus (Fin (n + 1)),
      |-(2 * Real.pi) ^ 2 * (f ((torusEquivUnitAddTorus (n + 1)).symm y) - torusAvg f)| ≤
        2 * (2 * Real.pi) ^ 2 * supNorm f := fun y ↦ by
    have h1 := norm_le_supNorm hf.continuous ((torusEquivUnitAddTorus (n + 1)).symm y)
    have h2 : |torusAvg f| ≤ supNorm f := norm_torusAvg_le (norm_le_supNorm hf.continuous)
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    calc (2 * Real.pi) ^ 2 * |f ((torusEquivUnitAddTorus (n + 1)).symm y) - torusAvg f|
        ≤ (2 * Real.pi) ^ 2 * (|f ((torusEquivUnitAddTorus (n + 1)).symm y)| + |torusAvg f|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)
      _ ≤ (2 * Real.pi) ^ 2 * (supNorm f + supNorm f) := by
          gcongr; simpa only [Real.norm_eq_abs] using h1
      _ = 2 * (2 * Real.pi) ^ 2 * supNorm f := by ring
  rw [Real.norm_eq_abs, hx, poissonInv_unitTorus_sub_integral n hf z]
  have hint : Integrable (fun y : UnitAddTorus (Fin (n + 1)) ↦
      UnitAddTorus.torusGreenKernel (n + 1) (z - y) *
        (-(2 * Real.pi) ^ 2 * (f ((torusEquivUnitAddTorus (n + 1)).symm y) - torusAvg f))) :=
    (UnitAddTorus.integrable_torusGreenKernel_sub_left (n + 1) z).norm.mul_const
      (2 * (2 * Real.pi) ^ 2 * supNorm f) |>.mono'
      (((UnitAddTorus.integrable_torusGreenKernel_sub_left (n + 1) z).aestronglyMeasurable).mul
        ((continuous_const.mul ((continuous_toUnitTorus hf.continuous).sub
          continuous_const)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hFbd y) (abs_nonneg _))
  calc |∫ y : UnitAddTorus (Fin (n + 1)), UnitAddTorus.torusGreenKernel (n + 1) (z - y) *
          (-(2 * Real.pi) ^ 2 * (f ((torusEquivUnitAddTorus (n + 1)).symm y) - torusAvg f))|
      ≤ ∫ y : UnitAddTorus (Fin (n + 1)), |UnitAddTorus.torusGreenKernel (n + 1) (z - y)| *
          (2 * (2 * Real.pi) ^ 2 * supNorm f) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm
          ((UnitAddTorus.integrable_torusGreenKernel_sub_left (n + 1) z).abs.mul_const _)
          fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hFbd y) (abs_nonneg _)
    _ = I * (2 * (2 * Real.pi) ^ 2 * supNorm f) := by
        rw [integral_mul_const, UnitAddTorus.integral_abs_torusGreenKernel_sub_left]
    _ ≤ (2 * (2 * Real.pi) ^ 2 * I + 1) * supNorm f := by
        have := supNorm_nonneg f; nlinarith

/-- Global periodic $C^{2,\alpha}$ Schauder estimate on `Torus (n + 1)` for real functions. -/
theorem exists_periodic_schauder_two (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ f : Torus (n + 1) → ℝ, IsPeriodicSmooth f →
      holderNorm 2 α (poissonInv f) ≤ C * holderNorm 0 α f := by
  let α₀ : ℝ≥0 := α.toNNReal
  have hα₀_coe : (α₀ : ℝ) = α := Real.coe_toNNReal α hα0.le
  obtain ⟨C₀, hC₀_pos, hsup⟩ := exists_supNorm_poissonInv_le n
  obtain ⟨C₁, hC₁⟩ :=
    TauCeti.PDE.exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv
      (n := n) (show (0 : ℝ≥0) < α₀ from by rw [← NNReal.coe_pos, hα₀_coe]; exact hα0)
      (show α₀ < 1 from by rw [← NNReal.coe_lt_coe, hα₀_coe]; exact hα1) 1 1 0
  refine ⟨max 1 (C₀ + 3 * (C₁ : ℝ) * (1 + C₀)), by positivity, fun f hf ↦ ?_⟩
  let u := poissonInv f
  have hu := isPeriodicSmooth_poissonInv hf
  have hL : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
          fderiv ℝ (fderiv ℝ (lift u)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        lift f x - torusAvg f := by
    intro x
    have hdiag : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
          fderiv ℝ (fderiv ℝ (lift u)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        fderiv ℝ (fderiv ℝ (lift u)) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
      fun i ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    simp_rw [hdiag]
    have hLap : Δ (lift u) x = ∑ i : Fin (n + 1),
        fderiv ℝ (fderiv ℝ (lift u)) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      have hdiff := ((hu.contDiff 2).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable
        one_ne_zero x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
        hdiff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [Function.comp_def, EuclideanSpace.basisFun_apply] using congrArg
        (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
          hdiff.hasFDerivAt).fderiv
    rw [← hLap, ← lift_pLaplacian (hu.contDiff 2), lift_apply, pLaplacian_poissonInv hf, lift_apply]
  let K : ℝ≥0 := (holderSeminorm 0 α f).toNNReal
  let N : ℝ≥0 := (C₀ * supNorm f).toNNReal
  have hK_coe : (K : ℝ) = holderSeminorm 0 α f :=
    Real.coe_toNNReal _ (holderSeminorm_nonneg 0 α f)
  have hN_coe : (N : ℝ) = C₀ * supNorm f :=
    Real.coe_toNNReal _ (mul_nonneg hC₀_pos.le (supNorm_nonneg f))
  have hK : HolderWith K α₀ (fun x ↦ ∑ i, ∑ j,
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
        fderiv ℝ (fderiv ℝ (lift u)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    simp_rw [hL]
    have hw := holderWith_iteratedFDeriv (m := 0) hα0.le hα1.le (hf.contDiff 1)
    intro x y
    have hh : ∀ z, (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (iteratedFDeriv ℝ 0 (lift f) z) = lift f z := fun z ↦ by
      simp [continuousMultilinearCurryFin0_apply]
    have h0 : ‖iteratedFDeriv ℝ 0 (lift f) x - iteratedFDeriv ℝ 0 (lift f) y‖ =
        ‖lift f x - lift f y‖ := by
      rw [← hh x, ← hh y, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa [α₀, edist_dist, dist_eq_norm, h0, sub_sub_sub_cancel_right] using hw x y
  have hN : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), |lift u x| ≤ N := fun x ↦ by
    rw [hN_coe]
    simpa only [Real.norm_eq_abs, lift_apply] using
      (norm_le_supNorm hu.continuous (toTorus (n + 1) x)).trans (hsup f hf)
  obtain ⟨hH2, h1, h2⟩ := hC₁ (TauCeti.PDE.uniformlyEllipticOn_const_one_one Set.univ)
    (fun _ _ ↦ HolderWith.const) (hu.contDiff 2) hN
    (memHolder_iteratedFDeriv (m := 2) hα0.le hα1.le (hu.contDiff 3)) hK
  have hds0 : derivSeminorm 0 u ≤ C₀ * supNorm f := by
    rw [derivSeminorm_zero_eq_supNorm]; exact hsup f hf
  have hds1 : derivSeminorm 1 u ≤ C₁ * (K + N) :=
    (derivSeminorm_le_iff (hu.contDiff 1)).mpr fun x ↦ by
      simpa only [norm_iteratedFDeriv_one] using h1 x
  have hds2 : derivSeminorm 2 u ≤ C₁ * (K + N) :=
    (derivSeminorm_le_iff (hu.contDiff 2)).mpr h2
  have hhs2 : holderSeminorm 2 α u ≤ C₁ * (K + N) := holderSeminorm_le_of_holderWith hH2
  have hs0 : supNorm f ≤ holderNorm 0 α f :=
    (supNorm_le_cmNorm 0 f).trans (cmNorm_le_holderNorm 0 α f)
  have hh0 : holderSeminorm 0 α f ≤ holderNorm 0 α f := by
    rw [holderNorm_def]; exact le_add_of_nonneg_left (cmNorm_nonneg 0 f)
  have hKN : (K : ℝ) + (N : ℝ) ≤ (1 + C₀) * holderNorm 0 α f := by
    rw [hK_coe, hN_coe]; nlinarith
  rw [holderNorm_def, cmNorm_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  calc derivSeminorm 0 u + derivSeminorm 1 u + derivSeminorm 2 u + holderSeminorm 2 α u
      ≤ C₀ * supNorm f + 3 * ((C₁ : ℝ) * ((K : ℝ) + (N : ℝ))) := by linarith
    _ ≤ C₀ * holderNorm 0 α f + 3 * ((C₁ : ℝ) * ((1 + C₀) * holderNorm 0 α f)) := by gcongr
    _ = (C₀ + 3 * (C₁ : ℝ) * (1 + C₀)) * holderNorm 0 α f := by ring
    _ ≤ max 1 (C₀ + 3 * (C₁ : ℝ) * (1 + C₀)) * holderNorm 0 α f :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (holderNorm_nonneg 0 α f)

private lemma holderNorm_clm_comp_le {d : ℕ} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {f : Torus d → E} (hf : ContDiff ℝ (m + 1) (lift f)) :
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
      (?_)).trans_eq (by simp [Real.coe_toNNReal _ (holderSeminorm_nonneg m α f)])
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

/-- Global periodic $C^{2,\alpha}$ Schauder estimate on `Torus (n + 1)` for complex functions. -/
theorem exists_periodic_schauder_two_complex (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ f : Torus (n + 1) → ℂ, IsPeriodicSmooth f →
      holderNorm 2 α (poissonInvC f) ≤ C * holderNorm 0 α f := by
  obtain ⟨C, hC, hsch⟩ := exists_periodic_schauder_two n hα0 hα1
  refine ⟨2 * C, by positivity, fun f hf ↦ ?_⟩
  have hfr : IsPeriodicSmooth (fun x ↦ (f x).re) := hf.comp_smooth Complex.reCLM.contDiff
  have hfi : IsPeriodicSmooth (fun x ↦ (f x).im) := hf.comp_smooth Complex.imCLM.contDiff
  have hf_eq : f = (fun x ↦ ((f x).re : ℂ)) + Complex.I • (fun x ↦ ((f x).im : ℂ)) := by
    ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  have hdecomp : poissonInvC f =
      (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) +
      (Complex.I • (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im))) := by
    conv_lhs => rw [hf_eq]
    rw [poissonInvC_add (isPeriodicSmooth_ofReal hfr)
        ((isPeriodicSmooth_ofReal hfi).smul Complex.I), poissonInvC_smul]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Complex.ofRealCLM_apply]
    rw [← poissonInv_ofReal hfr x, ← poissonInv_ofReal hfi x]
  have hu_re := isPeriodicSmooth_poissonInv hfr
  have hu_im := isPeriodicSmooth_poissonInv hfi
  have hofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [Complex.norm_real]
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have h_re_bd : holderNorm 2 α (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) ≤
      holderNorm 2 α (poissonInv (fun x ↦ (f x).re)) :=
    (holderNorm_clm_comp_le Complex.ofRealCLM 2 hα0.le hα1.le (hu_re.contDiff 3)).trans
      (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) hofReal_norm)
  have h_im_bd : holderNorm 2 α (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im)) ≤
      holderNorm 2 α (poissonInv (fun x ↦ (f x).im)) :=
    (holderNorm_clm_comp_le Complex.ofRealCLM 2 hα0.le hα1.le (hu_im.contDiff 3)).trans
      (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) hofReal_norm)
  have hf_re_bd : holderNorm 0 α (fun x ↦ (f x).re) ≤ holderNorm 0 α f :=
    (holderNorm_clm_comp_le Complex.reCLM 0 hα0.le hα1.le (hf.contDiff 1)).trans
      (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) hre_norm)
  have hf_im_bd : holderNorm 0 α (fun x ↦ (f x).im) ≤ holderNorm 0 α f :=
    (holderNorm_clm_comp_le Complex.imCLM 0 hα0.le hα1.le (hf.contDiff 1)).trans
      (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) him_norm)
  rw [hdecomp]
  calc holderNorm 2 α ((Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) +
        (Complex.I • (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im))))
      ≤ holderNorm 2 α (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) +
          holderNorm 2 α (Complex.I • (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im))) :=
        holderNorm_add_le hα0.le hα1.le
          ((hu_re.comp_smooth Complex.ofRealCLM.contDiff).contDiff 3)
          (((hu_im.comp_smooth Complex.ofRealCLM.contDiff).smul Complex.I).contDiff 3)
    _ ≤ holderNorm 2 α (poissonInv (fun x ↦ (f x).re)) +
          holderNorm 2 α (poissonInv (fun x ↦ (f x).im)) := by
        rw [holderNorm_smul hα0.le hα1.le Complex.I
            ((hu_im.comp_smooth Complex.ofRealCLM.contDiff).contDiff 3),
          Complex.norm_I, one_mul]
        exact add_le_add h_re_bd h_im_bd
    _ ≤ C * holderNorm 0 α (fun x ↦ (f x).re) + C * holderNorm 0 α (fun x ↦ (f x).im) :=
        add_le_add (hsch _ hfr) (hsch _ hfi)
    _ ≤ C * holderNorm 0 α f + C * holderNorm 0 α f := by gcongr
    _ = 2 * C * holderNorm 0 α f := by ring

private lemma holderWith_of_norm_sub {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {C : ℝ} (hC : 0 ≤ C) {α : ℝ} (hα : 0 ≤ α) {g : X → Y}
    (h : ∀ x y : X, ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α) : HolderWith C.toNNReal α.toNNReal g := by
  intro x y; rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hC, Real.coe_toNNReal _ hα,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x y)

private lemma norm_iteratedFDeriv_succ_le_sum_pDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {u : Torus d → F}
    (hu : ContDiff ℝ (m + 1) (lift u)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ (m + 1) (lift u) x‖ ≤
      (d : ℝ) * ∑ i : Fin d, ‖iteratedFDeriv ℝ m (lift (pDeriv i u)) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hrep : v (Fin.last m) =
      ∑ i : Fin d, (v (Fin.last m)).ofLp i • EuclideanSpace.single i 1 := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v (Fin.last m))).symm
  have hval : iteratedFDeriv ℝ (m + 1) (lift u) x v =
      ∑ i : Fin d, (v (Fin.last m)).ofLp i •
        iteratedFDeriv ℝ m (lift (pDeriv i u)) x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right]
    conv_lhs => rw [hrep]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    congr 1
    have hpd : lift (pDeriv i u) =
        (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ (lift u) :=
      funext fun y ↦ by rw [lift_pDeriv]; rfl
    rw [hpd, (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ)))
      |>.iteratedFDeriv_comp_left
      ((hu.fderiv_right (m := (m : ℕ)) (by norm_cast)).contDiffAt) le_rfl]
    rfl
  rw [hval]
  calc ‖∑ i : Fin d, (v (Fin.last m)).ofLp i •
          iteratedFDeriv ℝ m (lift (pDeriv i u)) x (Fin.init v)‖
      ≤ ∑ i : Fin d, ‖(v (Fin.last m)).ofLp i •
          iteratedFDeriv ℝ m (lift (pDeriv i u)) x (Fin.init v)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖v (Fin.last m)‖ *
          (‖iteratedFDeriv ℝ m (lift (pDeriv i u)) x‖ * ∏ j : Fin m, ‖Fin.init v j‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le (v (Fin.last m)) i)
          ((iteratedFDeriv ℝ m (lift (pDeriv i u)) x).le_opNorm (Fin.init v))
          (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i : Fin d, ‖iteratedFDeriv ℝ m (lift (pDeriv i u)) x‖) *
          ((∏ j : Fin m, ‖Fin.init v j‖) * ‖v (Fin.last m)‖) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ ≤ ((d : ℝ) * ∑ i : Fin d, ‖iteratedFDeriv ℝ m (lift (pDeriv i u)) x‖) *
          ∏ j : Fin (m + 1), ‖v j‖ := by
        rw [Fin.prod_univ_castSucc]; simp only [Fin.init]
        by_cases hd : d = 0
        · subst hd; simp [Finset.univ_eq_empty]
        · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
          have hS : 0 ≤ ∑ i : Fin d, ‖iteratedFDeriv ℝ m (lift (pDeriv i u)) x‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have hP : 0 ≤ (∏ j : Fin m, ‖v (Fin.castSucc j)‖) * ‖v (Fin.last m)‖ :=
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hS hd1) hP

private lemma holderSeminorm_succ_le_sum_pDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {u : Torus d → F} (hu : ContDiff ℝ (m + 2) (lift u)) :
    holderSeminorm (m + 1) α u ≤ (d : ℝ) * ∑ i : Fin d, holderSeminorm m α (pDeriv i u) := by
  have hCnn : 0 ≤ (d : ℝ) * ∑ i : Fin d, holderSeminorm m α (pDeriv i u) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg m α _)
  refine (holderSeminorm_le_of_holderWith (holderWith_of_norm_sub hCnn hα0 fun x y ↦ ?_)).trans_eq
    (Real.coe_toNNReal _ hCnn)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hrep : v (Fin.last m) =
      ∑ i : Fin d, (v (Fin.last m)).ofLp i • EuclideanSpace.single i 1 := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v (Fin.last m))).symm
  have hsub : (iteratedFDeriv ℝ (m + 1) (lift u) x - iteratedFDeriv ℝ (m + 1) (lift u) y) v =
      ∑ i : Fin d, (v (Fin.last m)).ofLp i •
        ((iteratedFDeriv ℝ m (lift (pDeriv i u)) x - iteratedFDeriv ℝ m (lift (pDeriv i u)) y)
          (Fin.init v)) := by
    rw [sub_apply, iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
    conv_lhs => rw [hrep]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, ← smul_sub]
    congr 1
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))
    have hpd : lift (pDeriv i u) = ev ∘ fderiv ℝ (lift u) :=
      funext fun z ↦ by rw [lift_pDeriv]; rfl
    have hcomp : ∀ z, iteratedFDeriv ℝ m (lift (pDeriv i u)) z =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ (lift u)) z) := fun z ↦ by
      rw [hpd, ev.iteratedFDeriv_comp_left
        ((hu.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)).of_le
          (by norm_cast; omega)).contDiffAt le_rfl]
    rw [sub_apply, hcomp x, hcomp y]; rfl
  rw [hsub]
  have hpdi : ∀ i : Fin d, ContDiff ℝ (m + 1) (lift (pDeriv i u)) := fun i ↦ by
    rw [lift_pDeriv]
    exact (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
      (hu.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast))
  have hhw : ∀ i : Fin d,
      ‖iteratedFDeriv ℝ m (lift (pDeriv i u)) x - iteratedFDeriv ℝ m (lift (pDeriv i u)) y‖ ≤
        holderSeminorm m α (pDeriv i u) * ‖x - y‖ ^ α := fun i ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal _ (holderSeminorm_nonneg m α _),
      Real.coe_toNNReal _ hα0] using
      (holderWith_iteratedFDeriv hα0 hα1 (hpdi i)).dist_le x y
  calc ‖∑ i : Fin d, (v (Fin.last m)).ofLp i •
          ((iteratedFDeriv ℝ m (lift (pDeriv i u)) x - iteratedFDeriv ℝ m (lift (pDeriv i u)) y)
            (Fin.init v))‖
      ≤ ∑ i : Fin d, ‖(v (Fin.last m)).ofLp i •
          ((iteratedFDeriv ℝ m (lift (pDeriv i u)) x - iteratedFDeriv ℝ m (lift (pDeriv i u)) y)
            (Fin.init v))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖v (Fin.last m)‖ *
          (holderSeminorm m α (pDeriv i u) * ‖x - y‖ ^ α * ∏ j : Fin m, ‖Fin.init v j‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le (v (Fin.last m)) i)
          (((iteratedFDeriv ℝ m (lift (pDeriv i u)) x -
            iteratedFDeriv ℝ m (lift (pDeriv i u)) y).le_opNorm (Fin.init v)).trans
            (mul_le_mul_of_nonneg_right (hhw i) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
          (norm_nonneg _) (norm_nonneg _)
    _ = ((∑ i : Fin d, holderSeminorm m α (pDeriv i u)) * ‖x - y‖ ^ α) *
          ((∏ j : Fin m, ‖Fin.init v j‖) * ‖v (Fin.last m)‖) := by
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ ≤ (((d : ℝ) * ∑ i : Fin d, holderSeminorm m α (pDeriv i u)) * ‖x - y‖ ^ α) *
          ∏ j : Fin (m + 1), ‖v j‖ := by
        rw [Fin.prod_univ_castSucc]; simp only [Fin.init]
        by_cases hd : d = 0
        · subst hd; simp [Finset.univ_eq_empty]
        · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
          have hS : 0 ≤ (∑ i : Fin d, holderSeminorm m α (pDeriv i u)) * ‖x - y‖ ^ α :=
            mul_nonneg (Finset.sum_nonneg fun i _ ↦ holderSeminorm_nonneg m α _)
              (Real.rpow_nonneg (norm_nonneg _) α)
          have hP : 0 ≤ (∏ j : Fin m, ‖v (Fin.castSucc j)‖) * ‖v (Fin.last m)‖ :=
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
          calc _ = ((∑ i : Fin d, holderSeminorm m α (pDeriv i u)) * ‖x - y‖ ^ α) *
                  ((∏ j : Fin m, ‖v (Fin.castSucc j)‖) * ‖v (Fin.last m)‖) := rfl
            _ ≤ ((d : ℝ) * (∑ i : Fin d, holderSeminorm m α (pDeriv i u)) * ‖x - y‖ ^ α) *
                  ((∏ j : Fin m, ‖v (Fin.castSucc j)‖) * ‖v (Fin.last m)‖) :=
                mul_le_mul_of_nonneg_right
                  (by rw [mul_assoc]; exact le_mul_of_one_le_left hS hd1) hP
            _ = _ := by ring

private lemma holderNorm_succ_le_sum_pDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {u : Torus d → F} (hu : ContDiff ℝ (m + 2) (lift u)) :
    holderNorm (m + 1) α u ≤
      supNorm u + (d : ℝ) * ∑ i : Fin d, holderNorm m α (pDeriv i u) := by
  have hcm : cmNorm (m + 1) u ≤
      supNorm u + (d : ℝ) * ∑ i : Fin d, cmNorm m (pDeriv i u) := by
    rw [cmNorm_def, Finset.sum_range_succ', derivSeminorm_zero_eq_supNorm, add_comm]
    refine add_le_add (le_refl _) ?_
    have hds : ∀ k : ℕ, k ∈ Finset.range (m + 1) →
        derivSeminorm (k + 1) u ≤ (d : ℝ) * ∑ i : Fin d, derivSeminorm k (pDeriv i u) :=
      fun k hk ↦ by
        have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        refine (derivSeminorm_le_iff (hu.of_le (by norm_cast; omega))).mpr fun x ↦ ?_
        refine (norm_iteratedFDeriv_succ_le_sum_pDeriv
          (hu.of_le (by norm_cast; omega)) x).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ norm_iteratedFDeriv_le_derivSeminorm (by
              rw [lift_pDeriv]
              exact (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
                (hu.fderiv_right (m := (k : ℕ)) (by norm_cast; omega))) x) (Nat.cast_nonneg _))
    calc ∑ k ∈ Finset.range (m + 1), derivSeminorm (k + 1) u
        ≤ ∑ k ∈ Finset.range (m + 1), (d : ℝ) * ∑ i : Fin d, derivSeminorm k (pDeriv i u) :=
          Finset.sum_le_sum hds
      _ = (d : ℝ) * ∑ i : Fin d, ∑ k ∈ Finset.range (m + 1), derivSeminorm k (pDeriv i u) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (d : ℝ) * ∑ i : Fin d, cmNorm m (pDeriv i u) := by
          simp_rw [← cmNorm_def]
  rw [holderNorm_def]
  calc cmNorm (m + 1) u + holderSeminorm (m + 1) α u
      ≤ (supNorm u + (d : ℝ) * ∑ i : Fin d, cmNorm m (pDeriv i u)) +
          (d : ℝ) * ∑ i : Fin d, holderSeminorm m α (pDeriv i u) :=
        add_le_add hcm (holderSeminorm_succ_le_sum_pDeriv hα0 hα1 hu)
    _ = supNorm u + (d : ℝ) * ∑ i : Fin d, holderNorm m α (pDeriv i u) := by
        simp_rw [holderNorm_def, Finset.sum_add_distrib, mul_add]; ring

private lemma holderNorm_pDeriv_le {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (i : Fin d) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {f : Torus d → F} (hf : ContDiff ℝ (m + 2) (lift f)) :
    holderNorm m α (pDeriv i f) ≤ holderNorm (m + 1) α f := by
  have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
    simp [EuclideanSpace.single]
  have hds : ∀ j ≤ m, derivSeminorm j (pDeriv i f) ≤ derivSeminorm (j + 1) f := fun j hj ↦
    derivSeminorm_pDeriv_le j i (hf.of_le (by norm_cast; omega))
  have hcm : cmNorm m (pDeriv i f) ≤ cmNorm (m + 1) f := by
    rw [cmNorm_def, cmNorm_def]
    calc ∑ j ∈ Finset.range (m + 1), derivSeminorm j (pDeriv i f)
        ≤ ∑ j ∈ Finset.range (m + 1), derivSeminorm (j + 1) f :=
          Finset.sum_le_sum fun j hj ↦ hds j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ ≤ ∑ j ∈ Finset.range (m + 1), derivSeminorm (j + 1) f + derivSeminorm 0 f :=
          le_add_of_nonneg_right (derivSeminorm_nonneg 0 f)
      _ = ∑ j ∈ Finset.range (m + 1 + 1), derivSeminorm j f :=
          (Finset.sum_range_succ' (fun j ↦ derivSeminorm j f) (m + 1)).symm
  have hhs : holderSeminorm m α (pDeriv i f) ≤ holderSeminorm (m + 1) α f := by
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
    have hhw : ‖iteratedFDeriv ℝ (m + 1) (lift f) x - iteratedFDeriv ℝ (m + 1) (lift f) y‖ ≤
        holderSeminorm (m + 1) α f * ‖x - y‖ ^ α := by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hα0] using
        (holderWith_iteratedFDeriv (m := m + 1) hα0 hα1 hf).dist_le x y
    calc ‖((iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
            iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y) v) (EuclideanSpace.single i (1 : ℝ))‖
        ≤ ‖(iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
            iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y) v‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x -
            iteratedFDeriv ℝ m (fderiv ℝ (lift f)) y‖ * ∏ j, ‖v j‖) * 1 :=
          mul_le_mul ((ContinuousMultilinearMap.le_opNorm _ _)) hsingle
            (norm_nonneg _) (by positivity)
      _ = ‖iteratedFDeriv ℝ (m + 1) (lift f) x - iteratedFDeriv ℝ (m + 1) (lift f) y‖ *
            ∏ j, ‖v j‖ := by
          rw [mul_one, ← hcurry x, ← hcurry y, ← map_sub, LinearIsometryEquiv.norm_map]
      _ ≤ (holderSeminorm (m + 1) α f * ‖x - y‖ ^ α) * ∏ j, ‖v j‖ :=
          mul_le_mul_of_nonneg_right hhw (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  rw [holderNorm_def, holderNorm_def]; exact add_le_add hcm hhs

/-- Higher-order global periodic $C^{m+2,\alpha}$ Schauder estimate on `Torus (n + 1)`
for real scalar functions. -/
theorem exists_periodic_schauder (n m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ f : Torus (n + 1) → ℝ, IsPeriodicSmooth f →
      holderNorm (m + 2) α (poissonInv f) ≤ C * holderNorm m α f := by
  induction m with
  | zero => exact exists_periodic_schauder_two n hα0 hα1
  | succ m ih =>
    obtain ⟨C, hC, hsch⟩ := ih
    obtain ⟨C₀, hC₀, hsup0⟩ := exists_supNorm_poissonInv_le n
    refine ⟨C₀ + ((n + 1 : ℝ)) ^ 2 * C, by positivity, fun f hf ↦ ?_⟩
    have hu := isPeriodicSmooth_poissonInv hf
    have hstep := holderNorm_succ_le_sum_pDeriv (m := m + 2) hα0.le hα1.le (hu.contDiff (m + 4))
    have hsup : supNorm (poissonInv f) ≤ C₀ * holderNorm (m + 1) α f :=
      (hsup0 f hf).trans (mul_le_mul_of_nonneg_left
        ((supNorm_le_cmNorm (m + 1) f).trans (cmNorm_le_holderNorm (m + 1) α f)) hC₀.le)
    have hpd : ∀ i : Fin (n + 1),
        holderNorm (m + 2) α (pDeriv i (poissonInv f)) ≤ C * holderNorm (m + 1) α f := fun i ↦ by
      rw [← poissonInv_pDeriv i hf]
      exact (hsch _ (hf.pDeriv i)).trans (mul_le_mul_of_nonneg_left
        (holderNorm_pDeriv_le m i hα0.le hα1.le (hf.contDiff (m + 2))) hC.le)
    calc holderNorm (m + 1 + 2) α (poissonInv f)
        = holderNorm (m + 2 + 1) α (poissonInv f) := by rfl
      _ ≤ supNorm (poissonInv f) +
            ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1),
              holderNorm (m + 2) α (pDeriv i (poissonInv f)) := hstep
      _ ≤ C₀ * holderNorm (m + 1) α f +
            ((n + 1 : ℕ) : ℝ) * ∑ _i : Fin (n + 1), (C * holderNorm (m + 1) α f) := by
          refine add_le_add hsup (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpd i)
            (Nat.cast_nonneg (n + 1)))
      _ = (C₀ + ((n + 1 : ℝ)) ^ 2 * C) * holderNorm (m + 1) α f := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]; ring

/-- Higher-order global periodic $C^{m+2,\alpha}$ Schauder estimate on `Torus (n + 1)`
for complex scalar functions. -/
theorem exists_periodic_schauder_complex (n m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ f : Torus (n + 1) → ℂ, IsPeriodicSmooth f →
      holderNorm (m + 2) α (poissonInvC f) ≤ C * holderNorm m α f := by
  obtain ⟨C, hC, hsch⟩ := exists_periodic_schauder n m hα0 hα1
  refine ⟨2 * C, by positivity, fun f hf ↦ ?_⟩
  have hfr : IsPeriodicSmooth (fun x ↦ (f x).re) := hf.comp_smooth Complex.reCLM.contDiff
  have hfi : IsPeriodicSmooth (fun x ↦ (f x).im) := hf.comp_smooth Complex.imCLM.contDiff
  have hf_eq : f = (fun x ↦ ((f x).re : ℂ)) + Complex.I • (fun x ↦ ((f x).im : ℂ)) := by
    ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  have hdecomp : poissonInvC f =
      (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) +
      (Complex.I • (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im))) := by
    conv_lhs => rw [hf_eq]
    rw [poissonInvC_add (isPeriodicSmooth_ofReal hfr)
        ((isPeriodicSmooth_ofReal hfi).smul Complex.I), poissonInvC_smul]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Complex.ofRealCLM_apply]
    rw [← poissonInv_ofReal hfr x, ← poissonInv_ofReal hfi x]
  have hu_re := isPeriodicSmooth_poissonInv hfr
  have hu_im := isPeriodicSmooth_poissonInv hfi
  have hofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Complex.norm_real]
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have h_re_bd : holderNorm (m + 2) α (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) ≤
      holderNorm (m + 2) α (poissonInv (fun x ↦ (f x).re)) :=
    (holderNorm_clm_comp_le Complex.ofRealCLM (m + 2) hα0.le hα1.le
      (hu_re.contDiff (m + 3))).trans (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) hofReal_norm)
  have h_im_bd : holderNorm (m + 2) α (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im)) ≤
      holderNorm (m + 2) α (poissonInv (fun x ↦ (f x).im)) :=
    (holderNorm_clm_comp_le Complex.ofRealCLM (m + 2) hα0.le hα1.le
      (hu_im.contDiff (m + 3))).trans (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) hofReal_norm)
  have hf_re_bd : holderNorm m α (fun x ↦ (f x).re) ≤ holderNorm m α f :=
    (holderNorm_clm_comp_le Complex.reCLM m hα0.le hα1.le (hf.contDiff (m + 1))).trans
      (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) hre_norm)
  have hf_im_bd : holderNorm m α (fun x ↦ (f x).im) ≤ holderNorm m α f :=
    (holderNorm_clm_comp_le Complex.imCLM m hα0.le hα1.le (hf.contDiff (m + 1))).trans
      (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) him_norm)
  rw [hdecomp]
  calc holderNorm (m + 2) α ((Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) +
        (Complex.I • (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im))))
      ≤ holderNorm (m + 2) α (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).re)) +
          holderNorm (m + 2) α (Complex.I • (Complex.ofRealCLM ∘ poissonInv (fun x ↦ (f x).im))) :=
        holderNorm_add_le hα0.le hα1.le
          ((hu_re.comp_smooth Complex.ofRealCLM.contDiff).contDiff (m + 3))
          (((hu_im.comp_smooth Complex.ofRealCLM.contDiff).smul Complex.I).contDiff (m + 3))
    _ ≤ holderNorm (m + 2) α (poissonInv (fun x ↦ (f x).re)) +
          holderNorm (m + 2) α (poissonInv (fun x ↦ (f x).im)) := by
        rw [holderNorm_smul hα0.le hα1.le Complex.I
            ((hu_im.comp_smooth Complex.ofRealCLM.contDiff).contDiff (m + 3)),
          Complex.norm_I, one_mul]
        exact add_le_add h_re_bd h_im_bd
    _ ≤ C * holderNorm m α (fun x ↦ (f x).re) + C * holderNorm m α (fun x ↦ (f x).im) :=
        add_le_add (hsch _ hfr) (hsch _ hfi)
    _ ≤ C * holderNorm m α f + C * holderNorm m α f := by gcongr
    _ = 2 * C * holderNorm m α f := by ring

private lemma isPeriodicSmooth_sum {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (g : ι → Torus d → F)
    (hg : ∀ j ∈ s, IsPeriodicSmooth (g j)) :
    IsPeriodicSmooth (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change IsPeriodicSmooth (fun _ : Torus d ↦ (0 : F))
    exact IsPeriodicSmooth.const (0 : F)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma pDeriv_sum {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (i : Fin d) (g : ι → Torus d → F)
    (hg : ∀ j ∈ s, Differentiable ℝ (lift (g j))) :
    pDeriv i (∑ j ∈ s, g j) = ∑ j ∈ s, pDeriv i (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp [pDeriv_apply, lift_def]
  | @insert a s ha ih =>
    have ha_d : Differentiable ℝ (lift (g a)) := hg a (Finset.mem_insert_self a s)
    have hs_d : Differentiable ℝ (lift (∑ j ∈ s, g j)) := by
      have hl : lift (∑ j ∈ s, g j) = ∑ j ∈ s, lift (g j) := by
        ext x; simp [lift_apply]
      rw [hl]
      exact Differentiable.sum fun j hj x ↦ (hg j (Finset.mem_insert_of_mem hj)) x
    ext x
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change pDeriv i (g a + ∑ j ∈ s, g j) x = pDeriv i (g a) x + (∑ j ∈ s, pDeriv i (g j)) x
    rw [pDeriv_add i ha_d hs_d, Pi.add_apply, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj),
      Finset.sum_apply]

private lemma holderNorm_sum_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (g : ι → Torus d → F) (hg : ∀ j ∈ s, ContDiff ℝ (m + 1) (lift (g j))) :
    holderNorm m α (∑ j ∈ s, g j) ≤ ∑ j ∈ s, holderNorm m α (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hcd : ContDiff ℝ (m + 1) (lift (0 : Torus d → F)) := by
      rw [show lift (0 : Torus d → F) = fun _ ↦ 0 by ext x; simp [lift_apply]]; exact contDiff_const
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

/-- Zero-order divergence-form periodic Schauder estimate on `Torus (n + 1)` for complex fields. -/
theorem exists_periodic_schauder_pDeriv_div_complex (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (F : Torus (n + 1) → (Fin (n + 1) → ℂ)),
      (∀ j : Fin (n + 1), IsPeriodicSmooth (fun x ↦ F x j)) →
      ∀ i : Fin (n + 1),
        holderNorm 0 α (pDeriv i (poissonInvC (fun x ↦ ∑ j : Fin (n + 1),
          pDeriv j (fun y ↦ F y j) x))) ≤
        C * ∑ j : Fin (n + 1), holderNorm 0 α (fun x ↦ F x j) := by
  obtain ⟨C, hC, hsch⟩ := exists_periodic_schauder_two_complex n hα0 hα1
  refine ⟨C, hC, fun F hF i ↦ ?_⟩
  have hsum_eq : poissonInvC (fun x ↦ ∑ j : Fin (n + 1), pDeriv j (fun y ↦ F y j) x) =
      ∑ j : Fin (n + 1), pDeriv j (poissonInvC (fun y ↦ F y j)) := by
    have hrec : ∀ S : Finset (Fin (n + 1)),
        poissonInvC (∑ j ∈ S, pDeriv j (fun y ↦ F y j)) =
          ∑ j ∈ S, pDeriv j (poissonInvC (fun y ↦ F y j)) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          poissonInvC_add ((hF a).pDeriv a) (isPeriodicSmooth_sum S _ fun j _ ↦ (hF j).pDeriv j),
          poissonInvC_pDeriv a (hF a), ih]
    rw [show (fun x ↦ ∑ j : Fin (n + 1), pDeriv j (fun y ↦ F y j) x) =
        ∑ j : Fin (n + 1), pDeriv j (fun y ↦ F y j) by ext x; simp]
    exact hrec Finset.univ
  have hpDeriv_eq : pDeriv i (poissonInvC (fun x ↦ ∑ j : Fin (n + 1),
      pDeriv j (fun y ↦ F y j) x)) =
      ∑ j : Fin (n + 1), pDeriv i (pDeriv j (poissonInvC (fun y ↦ F y j))) := by
    rw [hsum_eq]
    exact pDeriv_sum Finset.univ i _ fun j _ ↦
      ((isPeriodicSmooth_poissonInvC (hF j)).pDeriv j).differentiable
  have hbd : ∀ j : Fin (n + 1),
      holderNorm 0 α (pDeriv i (pDeriv j (poissonInvC (fun y ↦ F y j)))) ≤
        C * holderNorm 0 α (fun y ↦ F y j) := fun j ↦ by
    have hu := isPeriodicSmooth_poissonInvC (hF j)
    exact (holderNorm_pDeriv_le 0 i hα0.le hα1.le ((hu.pDeriv j).contDiff 2)).trans
      ((holderNorm_pDeriv_le 1 j hα0.le hα1.le (hu.contDiff 3)).trans (hsch _ (hF j)))
  rw [hpDeriv_eq]
  calc holderNorm 0 α (∑ j : Fin (n + 1), pDeriv i (pDeriv j (poissonInvC (fun y ↦ F y j))))
      ≤ ∑ j : Fin (n + 1), holderNorm 0 α (pDeriv i (pDeriv j (poissonInvC (fun y ↦ F y j)))) :=
        holderNorm_sum_le Finset.univ 0 hα0.le hα1.le _ fun j _ ↦
          (((isPeriodicSmooth_poissonInvC (hF j)).pDeriv j).pDeriv i).contDiff 1
    _ ≤ ∑ j : Fin (n + 1), C * holderNorm 0 α (fun y ↦ F y j) :=
        Finset.sum_le_sum fun j _ ↦ hbd j
    _ = C * ∑ j : Fin (n + 1), holderNorm 0 α (fun y ↦ F y j) := by rw [Finset.mul_sum]

/-- Zero-order divergence-form periodic Schauder estimate on `Torus (n + 1)` for real fields. -/
theorem exists_periodic_schauder_grad_div (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ F : Torus (n + 1) → EuclideanSpace ℝ (Fin (n + 1)), IsPeriodicSmooth F →
      holderNorm 0 α (pGrad (poissonInv (pDiv F))) ≤ C * holderNorm 0 α F := by
  obtain ⟨C, hC, hsch⟩ := exists_periodic_schauder_two n hα0 hα1
  refine ⟨(n + 1 : ℝ) ^ 2 * C, by positivity, fun F hF ↦ ?_⟩
  have hFc : ∀ j : Fin (n + 1), IsPeriodicSmooth (fun x ↦ F x j) := fun j ↦
    isPeriodicSmooth_coord hF j
  have hsum_eq : poissonInv (pDiv F) =
      ∑ j : Fin (n + 1), pDeriv j (poissonInv (fun y ↦ F y j)) := by
    have hrec : ∀ S : Finset (Fin (n + 1)),
        poissonInv (∑ j ∈ S, pDeriv j (fun y ↦ F y j)) =
          ∑ j ∈ S, pDeriv j (poissonInv (fun y ↦ F y j)) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          poissonInv_add ((hFc a).pDeriv a) (isPeriodicSmooth_sum S _ fun j _ ↦ (hFc j).pDeriv j),
          poissonInv_pDeriv a (hFc a), ih]
    rw [show pDiv F = ∑ j : Fin (n + 1), pDeriv j (fun y ↦ F y j) by ext x; simp [pDiv_apply]]
    exact hrec Finset.univ
  have hgrad_sum : pGrad (poissonInv (pDiv F)) =
      ∑ i : Fin (n + 1),
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) ∘
          pDeriv i (poissonInv (pDiv F)) := by
    ext x k
    rw [pGrad_apply, Finset.sum_apply]
    have hsumk : (∑ i : Fin (n + 1),
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
            (pDeriv i (poissonInv (pDiv F)) x)).ofLp k =
        ∑ i : Fin (n + 1),
          pDeriv i (poissonInv (pDiv F)) x * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k := by
      simp [EuclideanSpace.single]
    change pDeriv k (poissonInv (pDiv F)) x = _
    simp only [Function.comp_apply]
    rw [hsumk, Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne (Ne.symm hik)])
      (fun h ↦ absurd (Finset.mem_univ k) h)]; simp
  have hsmul_norm : ∀ i : Fin (n + 1),
      ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul, one_mul]
      have hs : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp [EuclideanSpace.single]
      exact mul_le_of_le_one_right (norm_nonneg r) hs
  have hcoord_bd : ∀ i : Fin (n + 1),
      holderNorm 0 α (pDeriv i (poissonInv (pDiv F))) ≤ (n + 1 : ℝ) * C * holderNorm 0 α F :=
    fun i ↦ by
      have hpdi : pDeriv i (poissonInv (pDiv F)) =
          ∑ j : Fin (n + 1), pDeriv i (pDeriv j (poissonInv (fun y ↦ F y j))) := by
        rw [hsum_eq]
        exact pDeriv_sum Finset.univ i _ fun j _ ↦
          ((isPeriodicSmooth_poissonInv (hFc j)).pDeriv j).differentiable
      rw [hpdi]
      have hterm : ∀ j : Fin (n + 1),
          holderNorm 0 α (pDeriv i (pDeriv j (poissonInv (fun y ↦ F y j)))) ≤
            C * holderNorm 0 α F := fun j ↦ by
        have hu := isPeriodicSmooth_poissonInv (hFc j)
        have hFj_bd : holderNorm 0 α (fun y ↦ F y j) ≤ holderNorm 0 α F := by
          have hpn : ‖(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              simpa using PiLp.norm_apply_le v j
          exact (holderNorm_clm_comp_le (EuclideanSpace.proj j) 0 hα0.le hα1.le
            (hF.contDiff 1)).trans (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) hpn)
        exact (holderNorm_pDeriv_le 0 i hα0.le hα1.le ((hu.pDeriv j).contDiff 2)).trans
          ((holderNorm_pDeriv_le 1 j hα0.le hα1.le (hu.contDiff 3)).trans
            ((hsch _ (hFc j)).trans (mul_le_mul_of_nonneg_left hFj_bd hC.le)))
      calc holderNorm 0 α (∑ j : Fin (n + 1), pDeriv i (pDeriv j (poissonInv (fun y ↦ F y j))))
          ≤ ∑ j : Fin (n + 1),
              holderNorm 0 α (pDeriv i (pDeriv j (poissonInv (fun y ↦ F y j)))) :=
            holderNorm_sum_le Finset.univ 0 hα0.le hα1.le _ fun j _ ↦
              (((isPeriodicSmooth_poissonInv (hFc j)).pDeriv j).pDeriv i).contDiff 1
        _ ≤ ∑ _j : Fin (n + 1), C * holderNorm 0 α F := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (n + 1 : ℝ) * C * holderNorm 0 α F := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]; ring
  rw [hgrad_sum]
  calc holderNorm 0 α (∑ i : Fin (n + 1),
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) ∘
          pDeriv i (poissonInv (pDiv F)))
      ≤ ∑ i : Fin (n + 1), holderNorm 0 α
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) ∘
            pDeriv i (poissonInv (pDiv F))) := by
        refine holderNorm_sum_le Finset.univ 0 hα0.le hα1.le _ fun i _ ↦ ?_
        rw [show lift (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) ∘
            pDeriv i (poissonInv (pDiv F))) =
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) ∘
            lift (pDeriv i (poissonInv (pDiv F))) by ext x; simp [lift_apply]]
        exact (ContinuousLinearMap.contDiff _).comp
          (((isPeriodicSmooth_poissonInv hF.pDiv).pDeriv i).contDiff 1)
    _ ≤ ∑ i : Fin (n + 1), holderNorm 0 α (pDeriv i (poissonInv (pDiv F))) :=
        Finset.sum_le_sum fun i _ ↦
          (holderNorm_clm_comp_le
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) 0 hα0.le
            hα1.le (((isPeriodicSmooth_poissonInv hF.pDiv).pDeriv i).contDiff 1)).trans
            (mul_le_of_le_one_left (holderNorm_nonneg _ _ _) (hsmul_norm i))
    _ ≤ ∑ _i : Fin (n + 1), (n + 1 : ℝ) * C * holderNorm 0 α F :=
        Finset.sum_le_sum fun i _ ↦ hcoord_bd i
    _ = (n + 1 : ℝ) ^ 2 * C * holderNorm 0 α F := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring

end PeriodicSchauder

end PeriodicPDE
