module

public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Sobolev.KatoPonce
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Periodic Integration by Parts and Discrete-Laplacian Sobolev Log-Convexity

This module proves boundary-free coordinate integration by parts on `periodicBox d L`
(`setIntegral_coordPartial_periodicBox_eq_zero`, `setIntegral_coordPartial_bilinear_periodicBox`,
`setIntegral_coordPartial_mul_periodicBox`, `setIntegral_inner_coordPartial_periodicBox`),
zero-mean persistence of spatial derivatives (`isPeriodicZeroMean_coordPartial`,
`isPeriodicZeroMean_multiPartialDeriv`), Laplacian energy and biharmonic Hessian identities
(`setIntegral_inner_laplacian_periodicBox`,
`setIntegral_multiPartialDeriv_inner_laplacian_periodicBox`,
`setIntegral_norm_laplacian_sq_periodicBox`), and multiplicative discrete-Laplacian log-convexity of
homogeneous Sobolev energies (`periodicSobolevEnergy_sq_le_mul`, `periodicSobolevEnergy_pow_le`).

## Main declarations

* `PeriodicBox.setIntegral_coordPartial_periodicBox_eq_zero`,
  `PeriodicBox.isPeriodicZeroMean_coordPartial`,
  `PeriodicBox.isPeriodicZeroMean_multiPartialDeriv`.
* `PeriodicBox.setIntegral_coordPartial_bilinear_periodicBox`,
  `PeriodicBox.setIntegral_coordPartial_mul_periodicBox`,
  `PeriodicBox.setIntegral_inner_coordPartial_periodicBox`.
* `PeriodicBox.setIntegral_inner_laplacian_periodicBox`,
  `PeriodicBox.setIntegral_multiPartialDeriv_inner_laplacian_periodicBox`,
  `PeriodicBox.setIntegral_norm_laplacian_sq_periodicBox`.
* `PeriodicBox.periodicSobolevEnergy_sq_le_mul`,
  `PeriodicBox.periodicSobolevEnergy_pow_le`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Periodic Integration by Parts and Discrete-Laplacian Log-Convexity -/

section PeriodicIBP

variable {d : ℕ}

theorem setIntegral_coordPartial_periodicBox_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_per : IsSpatiallyPeriodic L f)
    (hf_cd : ContDiff ℝ 1 f) (j : Fin d) :
    ∫ x in periodicBox d L, coordPartial j f x = 0 := by
  classical
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
    let Qn : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc 0 L
    have hpre : e ⁻¹' (Set.Icc 0 L ×ˢ Qn) = periodicBox (n + 1) L := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, mem_periodicBox_iff, Qn, e,
        MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
      refine ⟨fun ⟨hj, hrest⟩ i ↦ ?_, fun hx ↦ ⟨hx j, fun l ↦ hx (j.succAbove l)⟩⟩
      rcases eq_or_ne i j with rfl | hij
      · exact hj
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij; exact hrest l
    have hsymm_cont : Continuous (e.symm : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) := by
      have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ j.insertNth (α := fun _ ↦ ℝ) p.1 p.2) :=
        continuous_pi fun i ↦ by
          rcases eq_or_ne i j with rfl | hij
          · simpa using continuous_fst
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
            simp only [Fin.insertNth_apply_succAbove]
            exact (continuous_apply l).comp continuous_snd
      exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp h1
    let g := coordPartial j f
    have hg_cont : Continuous g :=
      (hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcomp_eq : ∫ x in periodicBox (n + 1) L, g x =
        ∫ p in Set.Icc 0 L ×ˢ Qn, g (e.symm p) := by
      simpa only [hpre, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
        hmp.setIntegral_preimage_emb e.measurableEmbedding (g ∘ e.symm) (Set.Icc 0 L ×ˢ Qn)
    have hint : IntegrableOn (fun p ↦ g (e.symm p)) (Set.Icc 0 L ×ˢ Qn) volume :=
      (hg_cont.comp hsymm_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    rw [hcomp_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
    rw [integral_prod_symm _ hint]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ e.symm (t, y)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single j 1 := fun t ↦ by
      ext i
      change j.insertNth (α := fun _ ↦ ℝ) t y i =
        j.insertNth (α := fun _ ↦ ℝ) 0 y i + t * (EuclideanSpace.single j 1) i
      rcases eq_or_ne i j with rfl | hij
      · simp [EuclideanSpace.single]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
        simp [EuclideanSpace.single, Fin.succAbove_ne j l]
    have hf_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) (g (γ t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ γ 0 + s • EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) t := by
        simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const (EuclideanSpace.single j 1)).const_add (γ 0)
      rw [show (fun s : ℝ ↦ γ 0 + s • EuclideanSpace.single j 1) = γ from
        funext fun s ↦ (hγ_eq s).symm] at hlin
      exact (hf_cd.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hlin
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf_deriv t)
        ((hg_cont.comp (hsymm_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
          0 L),
      hγ_eq L, hf_per (γ 0) j, sub_self]

theorem isPeriodicZeroMean_coordPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf_per : IsSpatiallyPeriodic L f) (hf_cd : ContDiff ℝ 1 f) (j : Fin d) :
    IsPeriodicZeroMean L (coordPartial j f) :=
  ⟨hf_per.coordPartial j, setIntegral_coordPartial_periodicBox_eq_zero hL hf_per hf_cd j⟩

theorem isPeriodicZeroMean_multiPartialDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → Fin d) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf_per : IsSpatiallyPeriodic L f) (hf_cd : ContDiff ℝ n f) :
    IsPeriodicZeroMean L (multiPartialDeriv α f) := by
  cases n with
  | zero => omega
  | succ m =>
    have htail_per : IsSpatiallyPeriodic L (multiPartialDeriv (Fin.tail α) f) :=
      hf_per.multiPartialDeriv (Fin.tail α)
    have htail_cd : ContDiff ℝ 1 (multiPartialDeriv (Fin.tail α) f) := by
      have h' : ContDiff ℝ ((1 : WithTop ℕ∞) + m) f := by
        have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + m := by norm_cast; omega
        exact hcast ▸ hf_cd
      exact h'.boxMultiPartialDeriv (Fin.tail α)
    exact isPeriodicZeroMean_coordPartial hL htail_per htail_cd (α 0)

theorem setIntegral_coordPartial_bilinear_periodicBox {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → E₁} {g : EuclideanSpace ℝ (Fin d) → E₂}
    (hf_per : IsSpatiallyPeriodic L f) (hg_per : IsSpatiallyPeriodic L g)
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (j : Fin d) :
    ∫ x in periodicBox d L, B (coordPartial j f x) (g x) =
      -∫ x in periodicBox d L, B (f x) (coordPartial j g x) := by
  have hprod_cd : ContDiff ℝ 1 (fun x ↦ B (f x) (g x)) := (B.contDiff.comp hf_cd).clm_apply hg_cd
  have hprod_per : IsSpatiallyPeriodic L (fun x ↦ B (f x) (g x)) := fun x k ↦ by
    dsimp only; rw [hf_per x k, hg_per x k]
  have hvanish := setIntegral_coordPartial_periodicBox_eq_zero hL hprod_per hprod_cd j
  have hderiv : ∀ x, coordPartial j (fun y ↦ B (f y) (g y)) x =
      B (coordPartial j f x) (g x) + B (f x) (coordPartial j g x) := fun x ↦ by
    have hcomp := (B.hasFDerivAt.comp x (hf_cd.differentiable one_ne_zero x).hasFDerivAt).clm_apply
      (hg_cd.differentiable one_ne_zero x).hasFDerivAt
    simpa [coordPartial_apply, add_comm] using congrArg
      (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] E₃ ↦ T (EuclideanSpace.single j 1)) hcomp.fderiv
  have hi1 : IntegrableOn (fun x ↦ B (coordPartial j f x) (g x)) (periodicBox d L) volume :=
    (B.isBoundedBilinearMap.continuous.comp
      (((hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).prodMk
        hg_cd.continuous)).continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  have hi2 : IntegrableOn (fun x ↦ B (f x) (coordPartial j g x)) (periodicBox d L) volume :=
    (B.isBoundedBilinearMap.continuous.comp
      (hf_cd.continuous.prodMk ((hg_cd.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))).continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  simp_rw [hderiv] at hvanish
  rw [integral_add hi1 hi2] at hvanish
  exact eq_neg_of_add_eq_zero_left hvanish

/-- Periodic integration by parts for a product of scalar `C¹` `L`-periodic functions. -/
theorem setIntegral_coordPartial_mul_periodicBox {L : ℝ} (hL : 0 < L)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsSpatiallyPeriodic L f)
    (hg_per : IsSpatiallyPeriodic L g) (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g)
    (j : Fin d) :
    ∫ x in periodicBox d L, coordPartial j f x * g x =
      -∫ x in periodicBox d L, f x * coordPartial j g x :=
  setIntegral_coordPartial_bilinear_periodicBox (ContinuousLinearMap.mul ℝ ℝ) hL
    hf_per hg_per hf_cd hg_cd j

/-- Periodic integration by parts for the inner product of `C¹` `L`-periodic vector fields. -/
theorem setIntegral_inner_coordPartial_periodicBox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} (hL : 0 < L)
    {u v : EuclideanSpace ℝ (Fin d) → H} (hu_per : IsSpatiallyPeriodic L u)
    (hv_per : IsSpatiallyPeriodic L v) (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v)
    (j : Fin d) :
    ∫ x in periodicBox d L, ⟪coordPartial j u x, v x⟫_ℝ =
      -∫ x in periodicBox d L, ⟪u x, coordPartial j v x⟫_ℝ :=
  setIntegral_coordPartial_bilinear_periodicBox (innerSL ℝ) hL hu_per hv_per hu_cd hv_cd j

theorem setIntegral_inner_laplacian_periodicBox {m : ℕ} {L : ℝ} (hL : 0 < L)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu_per : IsSpatiallyPeriodic L u) (hu_cd : ContDiff ℝ 2 u) :
    -∫ x in periodicBox d L, ⟪u x, Δ u x⟫_ℝ = periodicSobolevEnergy L 1 u := by
  have hΔ : ∀ x, ⟪u x, Δ u x⟫_ℝ = ∑ j : Fin d, ⟪u x, coordPartial j (coordPartial j u) x⟫_ℝ :=
    fun x ↦ by rw [laplacian_eq_sum_coordPartial hu_cd x, inner_sum]
  have hint : ∀ j : Fin d,
      IntegrableOn (fun x ↦ ⟪u x, coordPartial j (coordPartial j u) x⟫_ℝ)
        (periodicBox d L) volume := fun j ↦ by
    have hcd1 : ContDiff ℝ 1 (coordPartial j u) := hu_cd.coordPartial (by norm_num) j
    have hcd2 : ContDiff ℝ 0 (coordPartial j (coordPartial j u)) := hcd1.coordPartial le_rfl j
    exact (hu_cd.continuous.inner hcd2.continuous).continuousOn.integrableOn_compact
      (isCompact_periodicBox d L)
  have hint1 : ∀ j : Fin d,
      IntegrableOn (fun x ↦ ‖coordPartial j u x‖ ^ 2) (periodicBox d L) volume := fun j ↦ by
    have hcd1 : ContDiff ℝ 1 (coordPartial j u) := hu_cd.coordPartial (by norm_num) j
    exact (hcd1.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_periodicBox d L)
  simp_rw [hΔ]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j, ← Finset.sum_neg_distrib]
  have hibp : ∀ j : Fin d,
      -∫ x in periodicBox d L, ⟪u x, coordPartial j (coordPartial j u) x⟫_ℝ =
        ∫ x in periodicBox d L, ‖coordPartial j u x‖ ^ 2 := fun j ↦ by
    have hcd1 : ContDiff ℝ 1 (coordPartial j u) := hu_cd.coordPartial (by norm_num) j
    have h := setIntegral_inner_coordPartial_periodicBox hL
      (hu_per.coordPartial j) hu_per hcd1 (hu_cd.of_le one_le_two) j
    have heq : ∫ x in periodicBox d L, ⟪coordPartial j u x, coordPartial j u x⟫_ℝ =
        ∫ x in periodicBox d L, ‖coordPartial j u x‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ real_inner_self_eq_norm_sq _
    have hcomm : ∫ x in periodicBox d L, ⟪coordPartial j (coordPartial j u) x, u x⟫_ℝ =
        ∫ x in periodicBox d L, ⟪u x, coordPartial j (coordPartial j u) x⟫_ℝ :=
      setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ real_inner_comm _ _
    rw [heq, hcomm] at h
    exact (neg_eq_iff_eq_neg.mpr h)
  simp_rw [hibp, ← integral_finsetSum Finset.univ fun j _ ↦ hint1 j, periodicSobolevEnergy_def]
  congr 1 with x
  rw [iteratedGradHSNormSq_one]

theorem setIntegral_multiPartialDeriv_inner_laplacian_periodicBox {m : ℕ} {L : ℝ} (hL : 0 < L)
    (n : ℕ) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu_per : IsSpatiallyPeriodic L u) (hu_cd : ContDiff ℝ (n + 2 : ℕ) u) :
    -∫ x in periodicBox d L,
        ∑ α : Fin n → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ =
      periodicSobolevEnergy L (n + 1) u := by
  have hint : ∀ α : Fin n → Fin d,
      IntegrableOn (fun x ↦ ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ)
        (periodicBox d L) volume := fun α ↦ by
    have hcd2 : ContDiff ℝ 2 (multiPartialDeriv α u) := by
      have h' : ContDiff ℝ ((2 : WithTop ℕ∞) + n) u := by
        have hcast : ((n + 2 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + n := by norm_cast; omega
        exact hcast ▸ hu_cd
      exact h'.boxMultiPartialDeriv α
    exact (hcd2.continuous.inner hcd2.continuous_laplacian).continuousOn.integrableOn_compact
      (isCompact_periodicBox d L)
  have hint1 : ∀ α : Fin n → Fin d,
      IntegrableOn (fun x ↦ iteratedGradHSNormSq 1 (multiPartialDeriv α u) x)
        (periodicBox d L) volume := fun α ↦ by
    have hcd1 : ContDiff ℝ 1 (multiPartialDeriv α u) := by
      have h' : ContDiff ℝ ((1 : WithTop ℕ∞) + n) u := by
        have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
        exact hcast ▸ hu_cd.of_le (by norm_cast; omega)
      exact h'.boxMultiPartialDeriv α
    exact hcd1.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
      (isCompact_periodicBox d L)
  rw [integral_finsetSum Finset.univ fun α _ ↦ hint α, ← Finset.sum_neg_distrib]
  have heach : ∀ α : Fin n → Fin d,
      -∫ x in periodicBox d L, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ =
        ∫ x in periodicBox d L, iteratedGradHSNormSq 1 (multiPartialDeriv α u) x := fun α ↦ by
    have hcd2 : ContDiff ℝ 2 (multiPartialDeriv α u) := by
      have h' : ContDiff ℝ ((2 : WithTop ℕ∞) + n) u := by
        have hcast : ((n + 2 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + n := by norm_cast; omega
        exact hcast ▸ hu_cd
      exact h'.boxMultiPartialDeriv α
    exact setIntegral_inner_laplacian_periodicBox hL (hu_per.multiPartialDeriv α) hcd2
  simp_rw [heach, ← integral_finsetSum Finset.univ fun α _ ↦ hint1 α, periodicSobolevEnergy_def]
  congr 1 with x
  exact (iteratedGradHSNormSq_succ_left n u x).symm

private lemma isSpatiallyPeriodic_normed_convolution {m : ℕ} {L : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hv_per : IsSpatiallyPeriodic L v)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    IsSpatiallyPeriodic L
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) := fun x j ↦ by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  congr 1 with t
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, hv_per]

private lemma coordPartial_normed_convolution {m : ℕ} {L : ℝ} (hL : 0 < L)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hv_per : IsSpatiallyPeriodic L v)
    (hv_cd : ContDiff ℝ 1 v) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    coordPartial j (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) =
      ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] coordPartial j v := by
  ext x i
  have hloc : LocallyIntegrable v volume := hv_cd.continuous.locallyIntegrable
  have hf_per : IsSpatiallyPeriodic L (fderiv ℝ v) := fun y k ↦ by
    have hfun : (fun z ↦ v (z + L • EuclideanSpace.single k 1)) = v := funext fun z ↦ hv_per z k
    have hfd := congrArg (fun g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ g y) hfun
    rwa [fderiv_comp_add_right] at hfd
  have hfd_bdd : ∀ z, ‖fderiv ℝ v z‖ ≤
      sSup ((fun w ↦ ‖fderiv ℝ v w‖) '' periodicBox d L) := fun z ↦
    hf_per.norm_le_sSup_periodicBox hL (hv_cd.continuous_fderiv one_ne_zero) z
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    ρ.normed volume t * sSup ((fun w ↦ ‖fderiv ℝ v w‖) '' periodicBox d L)
  have hint_B : Integrable B volume := (ρ.integrable_normed (μ := volume)).mul_const _
  have hderiv :
      HasFDerivAt (fun y ↦ ∫ t, ρ.normed volume t • v (y - t))
        (∫ t, ρ.normed volume t • fderiv ℝ v (x - t)) x := by
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
      fun y t ↦ ρ.normed volume t • v (y - t)
    let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      fun y t ↦ ρ.normed volume t • fderiv ℝ v (y - t)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y ↦ (ρ.continuous_normed.smul
        (hv_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (ρ.hasCompactSupport_normed.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hloc x).integrable
      (ρ.continuous_normed.smul
        ((hv_cd.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun t y _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hfd_bdd _) (ρ.nonneg_normed t))
      hint_B
      (Eventually.of_forall fun t y _ ↦ by
        have h1 := ((hv_cd.differentiable one_ne_zero (y - t)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const t)).const_smul (ρ.normed volume t)
        have h3 : ρ.normed volume t • (fderiv ℝ v (y - t) ∘SL ContinuousLinearMap.id ℝ
            (EuclideanSpace ℝ (Fin d))) = ρ.normed volume t • fderiv ℝ v (y - t) := by
          ext w; simp
        change HasFDerivAt (fun z ↦ ρ.normed volume t • v (z - t)) (F' y t) y
        change F' y t = ρ.normed volume t • fderiv ℝ v (y - t) at h3
        rwa [show F' y t = ρ.normed volume t •
            (fderiv ℝ v (y - t) ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
          from h3.symm])
  have hconv_eq : (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) =
      fun y ↦ ∫ t, ρ.normed volume t • v (y - t) := funext fun _ ↦ rfl
  have hint_t : Integrable (fun t ↦ ρ.normed volume t • fderiv ℝ v (x - t)) volume :=
    hint_B.mono'
      (ρ.continuous_normed.smul ((hv_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hfd_bdd _) (ρ.nonneg_normed t))
  rw [coordPartial_apply, hconv_eq, hderiv.fderiv, ContinuousLinearMap.integral_apply hint_t]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_apply, coordPartial_apply]

/-- Exact `L²` Laplacian–Hessian identity for `C²` `L`-periodic fields `u`:
`∫_{V_{d,L}} ‖Δ u‖² = H_{2,L}(u)`. -/
theorem setIntegral_norm_laplacian_sq_periodicBox {m : ℕ} {L : ℝ} (hL : 0 < L)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu_per : IsSpatiallyPeriodic L u) (hu_cd : ContDiff ℝ 2 u) :
    ∫ x in periodicBox d L, ‖Δ u x‖ ^ 2 = periodicSobolevEnergy L 2 u := by
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ ContDiffBump.shrinking zero_lt_one k
  let u_k : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hu_k_cd : ∀ k, ContDiff ℝ 3 (u_k k) := fun k ↦ by
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (u_k k) :=
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ k).contDiff_normed hu_cd.continuous.locallyIntegrable
    exact hsm.of_le (by simp)
  have hu_k_per : ∀ k, IsSpatiallyPeriodic L (u_k k) := fun k ↦
    isSpatiallyPeriodic_normed_convolution hu_per (ρ k)
  have heq_k : ∀ k,
      ∫ x in periodicBox d L, ‖Δ (u_k k) x‖ ^ 2 = periodicSobolevEnergy L 2 (u_k k) := by
    intro k
    have hcd3 := hu_k_cd k
    have hcd2 : ContDiff ℝ 2 (u_k k) := hcd3.of_le (by norm_num)
    have h1 : ∀ x, ‖Δ (u_k k) x‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          ⟪coordPartial i (coordPartial i (u_k k)) x,
            coordPartial j (coordPartial j (u_k k)) x⟫_ℝ := fun x ↦ by
      rw [← real_inner_self_eq_norm_sq, laplacian_eq_sum_coordPartial hcd2 x, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    have hcd2' : ∀ i j : Fin d, ContDiff ℝ 1 (coordPartial i (coordPartial j (u_k k))) :=
      fun i j ↦ (hcd3.coordPartial (by norm_num) j).coordPartial le_rfl i
    have hint_ij : ∀ i j : Fin d,
        IntegrableOn (fun x ↦
          ⟪coordPartial i (coordPartial i (u_k k)) x,
            coordPartial j (coordPartial j (u_k k)) x⟫_ℝ)
          (periodicBox d L) volume := fun i j ↦
      ((hcd2' i i).continuous.inner (hcd2' j j).continuous).continuousOn.integrableOn_compact
        (isCompact_periodicBox d L)
    have hint_sq : ∀ j : Fin d,
        IntegrableOn (fun x ↦ iteratedGradHSNormSq 1 (coordPartial j (u_k k)) x)
          (periodicBox d L) volume := fun j ↦
      (hcd2.coordPartial (by norm_num) j).continuous_iteratedGradHSNormSq.continuousOn
        |>.integrableOn_compact (isCompact_periodicBox d L)
    have hibp : ∀ i j : Fin d,
        ∫ x in periodicBox d L,
          ⟪coordPartial i (coordPartial i (u_k k)) x,
            coordPartial j (coordPartial j (u_k k)) x⟫_ℝ =
        ∫ x in periodicBox d L,
          ⟪coordPartial j (coordPartial i (u_k k)) x,
            coordPartial j (coordPartial i (u_k k)) x⟫_ℝ := fun i j ↦ by
      have hdi : ContDiff ℝ 1 (coordPartial i (u_k k)) := hcd2.coordPartial (by norm_num) i
      have hstep1 := setIntegral_inner_coordPartial_periodicBox hL
        ((hu_k_per k).coordPartial i) (((hu_k_per k).coordPartial j).coordPartial j)
        hdi (hcd2' j j) i
      have hcomm : ∀ x, coordPartial i (coordPartial j (coordPartial j (u_k k))) x =
          coordPartial j (coordPartial i (coordPartial j (u_k k))) x := fun x ↦
        coordPartial_comm (hcd3.coordPartial (by norm_num) j) i j x
      have hcomm1 : coordPartial i (coordPartial j (u_k k)) =
          coordPartial j (coordPartial i (u_k k)) :=
        funext fun x ↦ coordPartial_comm hcd2 i j x
      have hstep2 := setIntegral_inner_coordPartial_periodicBox hL
        (((hu_k_per k).coordPartial i).coordPartial j) ((hu_k_per k).coordPartial i)
        (hcd2' j i) hdi j
      have heq1 : ∫ x in periodicBox d L,
          ⟪coordPartial i (u_k k) x,
            coordPartial i (coordPartial j (coordPartial j (u_k k))) x⟫_ℝ =
          ∫ x in periodicBox d L,
            ⟪coordPartial i (u_k k) x,
              coordPartial j (coordPartial j (coordPartial i (u_k k))) x⟫_ℝ :=
        setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ by
          rw [hcomm x, hcomm1]
      have heq2 : ∫ x in periodicBox d L,
          ⟪coordPartial j (coordPartial j (coordPartial i (u_k k))) x,
            coordPartial i (u_k k) x⟫_ℝ =
          ∫ x in periodicBox d L,
            ⟪coordPartial i (u_k k) x,
              coordPartial j (coordPartial j (coordPartial i (u_k k))) x⟫_ℝ :=
        setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ real_inner_comm _ _
      linarith [hstep1, hstep2, heq1, heq2]
    simp_rw [h1]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, hibp]
    have hsq : ∀ i j : Fin d,
        ∫ x in periodicBox d L,
          ⟪coordPartial j (coordPartial i (u_k k)) x,
            coordPartial j (coordPartial i (u_k k)) x⟫_ℝ =
        ∫ x in periodicBox d L, ‖coordPartial j (coordPartial i (u_k k)) x‖ ^ 2 := fun i j ↦
      setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ real_inner_self_eq_norm_sq _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hsum : ∀ j : Fin d,
        ∑ i : Fin d, ∫ x in periodicBox d L, ‖coordPartial j (coordPartial i (u_k k)) x‖ ^ 2 =
          ∫ x in periodicBox d L, iteratedGradHSNormSq 1 (coordPartial j (u_k k)) x := fun j ↦ by
      have hcomm_j : ∀ i x, ‖coordPartial j (coordPartial i (u_k k)) x‖ ^ 2 =
          ‖coordPartial i (coordPartial j (u_k k)) x‖ ^ 2 := fun i x ↦ by
        rw [coordPartial_comm hcd2 j i x]
      simp_rw [hcomm_j]
      have hsum_int :
          ∑ i : Fin d, ∫ x in periodicBox d L, ‖coordPartial i (coordPartial j (u_k k)) x‖ ^ 2 =
            ∫ x in periodicBox d L, ∑ i : Fin d, ‖coordPartial i (coordPartial j (u_k k)) x‖ ^ 2 :=
        (integral_finsetSum Finset.univ fun i _ ↦
          ((hcd2' i j).continuous.norm.pow 2).continuousOn.integrableOn_compact
            (isCompact_periodicBox d L)).symm
      rw [hsum_int]
      congr 1 with x
      exact (iteratedGradHSNormSq_one (coordPartial j (u_k k)) x).symm
    simp_rw [hsum, ← integral_finsetSum Finset.univ fun j _ ↦ hint_sq j, periodicSobolevEnergy_def]
    congr 1 with x
    exact (iteratedGradHSNormSq_succ_right 1 (u_k k) x).symm
  have hderiv2_eq : ∀ (k : ℕ) (i j : Fin d),
      coordPartial i (coordPartial j (u_k k)) =
        (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          coordPartial i (coordPartial j u) := fun k i j ↦ by
    rw [coordPartial_normed_convolution hL hu_per (hu_cd.of_le one_le_two) (ρ k) j,
      coordPartial_normed_convolution hL (hu_per.coordPartial j)
        (hu_cd.coordPartial (by norm_num) j) (ρ k) i]
  have hρ_lim : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hcd2_cont : ∀ i j : Fin d, Continuous (coordPartial i (coordPartial j u)) := fun i j ↦
    ((hu_cd.coordPartial (m := 1) le_rfl j).coordPartial (m := 0) le_rfl i).continuous
  have hconv_d2 : ∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun k ↦ coordPartial i (coordPartial j (u_k k)) x)
        atTop (𝓝 (coordPartial i (coordPartial j u) x)) := fun i j x ↦ by
    have ht := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hρ_lim
      (hcd2_cont i j) x
    simpa only [← hderiv2_eq] using ht
  have hbd_d2 : ∀ (k : ℕ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      ‖coordPartial i (coordPartial j (u_k k)) x‖ ≤
        sSup ((fun y ↦ ‖coordPartial i (coordPartial j u) y‖) '' periodicBox d L) :=
    fun k i j x ↦ by
      rw [hderiv2_eq k i j]
      exact (ρ k).norm_normed_convolution_le
        (ae_of_all _
          (((hu_per.coordPartial j).coordPartial i).norm_le_sSup_periodicBox hL (hcd2_cont i j))) x
  have tendsto_finset_sum_atTop :
      ∀ (s : Finset (Fin d)) {f : Fin d → ℕ → EuclideanSpace ℝ (Fin m)}
        {a : Fin d → EuclideanSpace ℝ (Fin m)},
        (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) →
          Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
    intro s f a hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have tendsto_finset_sum_real :
      ∀ (s : Finset (Fin 2 → Fin d)) {f : (Fin 2 → Fin d) → ℕ → ℝ}
        {a : (Fin 2 → Fin d) → ℝ},
        (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) →
          Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
    intro s f a hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hΔ_lim : Tendsto (fun k ↦ ∫ x in periodicBox d L, ‖Δ (u_k k) x‖ ^ 2)
      atTop (𝓝 (∫ x in periodicBox d L, ‖Δ u x‖ ^ 2)) := by
    let M : ℝ := ∑ j : Fin d,
      sSup ((fun y ↦ ‖coordPartial j (coordPartial j u) y‖) '' periodicBox d L)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun k ↦ ((hu_k_cd k).of_le (by norm_num)).continuous_laplacian.norm.pow 2
        |>.aestronglyMeasurable)
      (integrableOn_const (by rw [volume_periodicBox_eq d hL.le]; exact ENNReal.ofReal_lt_top.ne))
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _),
        laplacian_eq_sum_coordPartial ((hu_k_cd k).of_le (by norm_num)) x]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hbd_d2 k j j x)
    · have hpt : Tendsto (fun k ↦ Δ (u_k k) x) atTop (𝓝 (Δ u x)) := by
        simp_rw [fun k ↦ laplacian_eq_sum_coordPartial ((hu_k_cd k).of_le (by norm_num)) x,
          laplacian_eq_sum_coordPartial hu_cd x]
        exact tendsto_finset_sum_atTop Finset.univ (fun j _ ↦ hconv_d2 j j x)
      exact (hpt.norm.pow 2)
  have hH2_lim : Tendsto (fun k ↦ periodicSobolevEnergy L 2 (u_k k))
      atTop (𝓝 (periodicSobolevEnergy L 2 u)) := by
    let M : ℝ := ∑ α : Fin 2 → Fin d,
      sSup ((fun y ↦ ‖coordPartial (α 0) (coordPartial (α 1) u) y‖) '' periodicBox d L) ^ 2
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ ((hu_k_cd k).of_le (by norm_num)).continuous_iteratedGradHSNormSq
        |>.aestronglyMeasurable)
      (integrableOn_const (by rw [volume_periodicBox_eq d hL.le]; exact ENNReal.ofReal_lt_top.ne))
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (iteratedGradHSNormSq_nonneg 2 (u_k k) x), iteratedGradHSNormSq_def]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      have hα : multiPartialDeriv α (u_k k) x = coordPartial (α 0) (coordPartial (α 1) (u_k k)) x :=
        rfl
      rw [hα]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd_d2 k (α 0) (α 1) x) 2
    · simp only [iteratedGradHSNormSq_def]
      refine tendsto_finset_sum_real Finset.univ (fun α _ ↦ ?_)
      have hαk : ∀ k, multiPartialDeriv α (u_k k) x =
          coordPartial (α 0) (coordPartial (α 1) (u_k k)) x := fun _ ↦ rfl
      have hαu : multiPartialDeriv α u x = coordPartial (α 0) (coordPartial (α 1) u) x := rfl
      simp_rw [hαk, hαu]
      exact ((hconv_d2 (α 0) (α 1) x).norm.pow 2)
  exact tendsto_nhds_unique hΔ_lim (hH2_lim.congr fun k ↦ (heq_k k).symm)

private lemma sq_setIntegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f g : α → ℝ} (hf2 : IntegrableOn (fun x ↦ f x ^ 2) s μ)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) s μ)
    (hfg : IntegrableOn (fun x ↦ f x * g x) s μ) :
    (∫ x in s, f x * g x ∂μ) ^ 2 ≤ (∫ x in s, f x ^ 2 ∂μ) * (∫ x in s, g x ^ 2 ∂μ) := by
  set A : ℝ := ∫ x in s, f x ^ 2 ∂μ
  set B : ℝ := ∫ x in s, f x * g x ∂μ
  set C : ℝ := ∫ x in s, g x ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hpt : ∀ x, 0 ≤ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := fun x ↦ by
      have : t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 = (t * f x + g x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have h1 : 0 ≤ ∫ x in s, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) ∂μ :=
      integral_nonneg hpt
    have hsum : ∫ x in s, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) ∂μ =
        t ^ 2 * A + 2 * t * B + C := by
      have h12 : IntegrableOn (fun x ↦ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) s μ :=
        (hf2.const_mul _).add (hfg.const_mul _)
      change ∫ x in s, ((t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2) ∂μ = _
      rw [integral_add h12 hg2, integral_add (hf2.const_mul _) (hfg.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at h
      have heq : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp; ring
      linarith
    simp [hA0, hB0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-B / A)
    have heq : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp; ring
    rw [heq, le_div_iff₀ hA_pos] at h
    linarith

/-- `H_{r,L}(u)^2 ≤ H_{r-1,L}(u) * H_{r+1,L}(u)` for `1 ≤ r` and `C^{r+1}` `L`-periodic `u`. -/
theorem periodicSobolevEnergy_sq_le_mul {m : ℕ} {L : ℝ} (hL : 0 < L) {r : ℕ} (hr : 1 ≤ r)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu_per : IsSpatiallyPeriodic L u) (hu_cd : ContDiff ℝ (r + 1 : ℕ) u) :
    periodicSobolevEnergy L r u ^ 2 ≤
      periodicSobolevEnergy L (r - 1) u * periodicSobolevEnergy L (r + 1) u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one]
  have hu_k2 : ContDiff ℝ (k + 2 : ℕ) u := by simpa [Nat.add_assoc] using hu_cd
  have hid := setIntegral_multiPartialDeriv_inner_laplacian_periodicBox hL k hu_per hu_k2
  have hcd_α : ∀ α : Fin k → Fin d, ContDiff ℝ 2 (multiPartialDeriv α u) := fun α ↦ by
    have h' : ContDiff ℝ ((2 : WithTop ℕ∞) + k) u := by
      have hcast : ((k + 1 + 1 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + k := by norm_cast; omega
      exact hcast ▸ hu_cd
    exact h'.boxMultiPartialDeriv α
  have hpt : ∀ x, |∑ α : Fin k → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ| ≤
      iteratedGradHSNorm k u x *
        Real.sqrt (∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2) := fun x ↦ by
    calc |∑ α : Fin k → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ|
        ≤ ∑ α : Fin k → Fin d, |⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin k → Fin d, ‖multiPartialDeriv α u x‖ * ‖Δ (multiPartialDeriv α u) x‖ :=
          Finset.sum_le_sum fun α _ ↦ abs_real_inner_le_norm _ _
      _ ≤ iteratedGradHSNorm k u x *
            Real.sqrt (∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2) := by
          rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]
          exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  let F : EuclideanSpace ℝ (Fin d) → ℝ := iteratedGradHSNorm k u
  let G : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.sqrt (∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2)
  have hF_int : IntegrableOn (fun x ↦ F x ^ 2) (periodicBox d L) volume := by
    have hcd_k : ContDiff ℝ k u := hu_cd.of_le (by norm_cast; omega)
    simpa [F, sq_iteratedGradHSNorm] using
      hcd_k.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
        (isCompact_periodicBox d L)
  have hG_sq_int : IntegrableOn (fun x ↦ G x ^ 2) (periodicBox d L) volume := by
    have hcont : Continuous (fun x ↦ ∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2) :=
      continuous_finsetSum _ fun α _ ↦ (hcd_α α).continuous_laplacian.norm.pow 2
    have hsq : (fun x ↦ G x ^ 2) =
        fun x ↦ ∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2 := funext fun x ↦
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsq]
    exact hcont.continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  have hFG_int : IntegrableOn (fun x ↦ F x * G x) (periodicBox d L) volume := by
    have hF_c : Continuous F := (hu_cd.of_le (by norm_cast; omega)).continuous_iteratedGradHSNorm
    have hG_c : Continuous G :=
      (continuous_finsetSum _ fun α _ ↦ (hcd_α α).continuous_laplacian.norm.pow 2).sqrt
    exact (hF_c.mul hG_c).continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  have hinner_int : IntegrableOn
      (fun x ↦ ∑ α : Fin k → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ)
      (periodicBox d L) volume :=
    integrable_finsetSum Finset.univ fun α _ ↦
      ((hcd_α α).continuous.inner (hcd_α α).continuous_laplacian).continuousOn
        |>.integrableOn_compact (isCompact_periodicBox d L)
  have hle_abs : periodicSobolevEnergy L (k + 1) u ≤ ∫ x in periodicBox d L, F x * G x := by
    calc periodicSobolevEnergy L (k + 1) u
        = -∫ x in periodicBox d L,
            ∑ α : Fin k → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ :=
          hid.symm
      _ ≤ |-∫ x in periodicBox d L,
            ∑ α : Fin k → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ| :=
          le_abs_self _
      _ = ‖∫ x in periodicBox d L,
            ∑ α : Fin k → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ‖ := by
          rw [abs_neg, Real.norm_eq_abs]
      _ ≤ ∫ x in periodicBox d L,
            ‖∑ α : Fin k → Fin d, ⟪multiPartialDeriv α u x, Δ (multiPartialDeriv α u) x⟫_ℝ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in periodicBox d L, F x * G x :=
          integral_mono hinner_int.norm hFG_int
            (fun x ↦ by simpa only [Real.norm_eq_abs] using hpt x)
  have hsq_le : periodicSobolevEnergy L (k + 1) u ^ 2 ≤
      (∫ x in periodicBox d L, F x * G x) ^ 2 :=
    pow_le_pow_left₀ (periodicSobolevEnergy_nonneg L (k + 1) u) hle_abs 2
  have hcs := sq_setIntegral_mul_le hF_int hG_sq_int hFG_int
  have hF_eq : ∫ x in periodicBox d L, F x ^ 2 = periodicSobolevEnergy L k u := by
    simp [F, periodicSobolevEnergy_def]
  have hG_eq : ∫ x in periodicBox d L, G x ^ 2 = periodicSobolevEnergy L (k + 2) u := by
    have hsq : ∀ x, G x ^ 2 = ∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2 := fun x ↦
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcongr : ∫ x in periodicBox d L, G x ^ 2 =
        ∫ x in periodicBox d L, ∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ hsq x
    have hsum_int :
        ∫ x in periodicBox d L, ∑ α : Fin k → Fin d, ‖Δ (multiPartialDeriv α u) x‖ ^ 2 =
          ∑ α : Fin k → Fin d, ∫ x in periodicBox d L, ‖Δ (multiPartialDeriv α u) x‖ ^ 2 :=
      integral_finsetSum Finset.univ fun α _ ↦
        ((hcd_α α).continuous_laplacian.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_periodicBox d L)
    have heach : ∀ α : Fin k → Fin d,
        ∫ x in periodicBox d L, ‖Δ (multiPartialDeriv α u) x‖ ^ 2 =
          periodicSobolevEnergy L 2 (multiPartialDeriv α u) := fun α ↦
      setIntegral_norm_laplacian_sq_periodicBox hL (hu_per.multiPartialDeriv α) (hcd_α α)
    rw [hcongr, hsum_int]
    simp_rw [heach, periodicSobolevEnergy_def]
    rw [← integral_finsetSum Finset.univ fun α _ ↦
      (hcd_α α).continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
        (isCompact_periodicBox d L)]
    congr 1 with x
    exact (iteratedGradHSNormSq_add_two_eq_sum_two k u x).symm
  rw [hF_eq, hG_eq] at hcs
  exact hsq_le.trans hcs

theorem periodicSobolevEnergy_pow_le {m : ℕ} {L : ℝ} (hL : 0 < L) {r K : ℕ} (hrK : r ≤ K)
    (hK : 1 ≤ K) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu_per : IsSpatiallyPeriodic L u) (hu_cd : ContDiff ℝ K u) :
    periodicSobolevEnergy L r u ^ K ≤
      periodicSobolevEnergy L K u ^ r * periodicSobolevEnergy L 0 u ^ (K - r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · rcases hrK.eq_or_lt with rfl | hr_lt
    · simp
    · have hpow := TauCeti.pow_le_prod_mul_endpoint_of_sq_le (m := K) (k := r) hr_pos hr_lt
        (a := fun j ↦ periodicSobolevEnergy L j u) (c := fun _ ↦ 1)
        (fun j _ ↦ periodicSobolevEnergy_nonneg L j u) (fun _ _ _ ↦ zero_le_one)
        fun j hj1 hjK ↦ by
          simpa only [one_mul] using periodicSobolevEnergy_sq_le_mul hL hj1 hu_per
            (hu_cd.of_le (Nat.cast_le.mpr hjK))
      simp only [one_pow, Finset.prod_const_one, one_mul] at hpow
      simpa only [mul_comm] using hpow

end PeriodicIBP

end PeriodicBox
