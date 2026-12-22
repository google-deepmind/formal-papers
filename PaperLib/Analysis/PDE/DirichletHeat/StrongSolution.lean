/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletHeat.SpectralH2
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Strong $H^2$ Solutions to the Inhomogeneous 1D Dirichlet Heat Equation

Potential multiplication operator `lamMulLpL`/`lamMulLp` on $L^2((0, 1))$, canonical $L^2((0, 1))$
spatial slice embedding `spatialSliceLp`, strong $H^2((0, 1))$ solution predicate
`IsStrongDirichletHeatSol` for
$$\partial_t u(x, t) = \partial_x^2 u(x, t) + \lambda(x)\,u(x, t) + F(x, t),
  \qquad u(0, t) = 0, \quad u(1, t) = U(t),$$
exponential $L^2$ stability for homogeneous data, and global uniqueness on $[t_0, \infty)$ and
compact subintervals $[a, b]$.

## Main declarations

* `DirichletHeat.lamMulLpL`, `DirichletHeat.lamMulLp`, `DirichletHeat.spatialSliceLp`,
  `DirichletHeat.continuousOn_spatialSliceLp`.
* `DirichletHeat.IsStrongDirichletHeatSol`, `DirichletHeat.isStrongDirichletHeatSol_def`,
  `DirichletHeat.isStrongDirichletHeatSol_iff`, `DirichletHeat.IsStrongDirichletHeatSol.mono_Ici`,
  `DirichletHeat.IsStrongDirichletHeatSol.exp_decay_homogeneous`,
  `DirichletHeat.eqOn_Icc_of_dirichletHeat_deriv`,
  `DirichletHeat.IsStrongDirichletHeatSol.unique`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletHeat

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral TauCeti
open TauCeti.PDE (dirichletSineMode unitIntervalSineHilbertBasis
  unitIntervalSineHilbertBasis_repr_eq_intervalIntegral)
open scoped ENNReal InnerProductSpace Real

private lemma isFiniteMeasure_Ioo_zero_one :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma intervalIntegral_zero_one_eq_Ioo (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
  exact integral_congr_ae h

private lemma memLp_two_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM x (Ioo_subset_Icc_self hx))

/-! ### 1. Potential Multiplication and Spatial Slices in $L^2((0, 1))$ -/

section PotentialAndSlices

private lemma memLp_lam_mul {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (u : L2₀) :
    MemLp (fun x ↦ lam x * (u : ℝ → ℝ) x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ lam x * (u : ℝ → ℝ) x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((hlam.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self).mul
      (Lp.aestronglyMeasurable u)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam
  let M' : ℝ := max M 0
  have hbound : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖lam x * (u : ℝ → ℝ) x‖ ≤ M' * ‖(u : ℝ → ℝ) x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxM : |lam x| ≤ M' := (hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hxM (abs_nonneg _)
  exact ((Lp.memLp u).norm.const_mul M').mono' hmeas hbound

private lemma norm_toLp_lam_mul_le {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ Icc (0 : ℝ) 1, |lam x| ≤ M) (u : L2₀) :
    ‖(memLp_lam_mul hlam u).toLp (fun x ↦ lam x * (u : ℝ → ℝ) x)‖ ≤ M * ‖u‖ := by
  let v : L2₀ := (memLp_lam_mul hlam u).toLp (fun x ↦ lam x * (u : ℝ → ℝ) x)
  have hbound : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖(v : ℝ → ℝ) x‖ ≤ ‖((M • u : L2₀) : ℝ → ℝ) x‖ := by
    filter_upwards [(memLp_lam_mul hlam u).coeFn_toLp, Lp.coeFn_smul M u,
      ae_restrict_mem measurableSet_Ioo] with x hv hsm hx
    rw [hv, hsm, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
  have he : eLpNorm (v : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      eLpNorm ((M • u : L2₀) : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable v) hbound
  have hn : ‖v‖ ≤ ‖M • u‖ := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (M • u)) he
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM0] at hn

/-- Bounded multiplication operator $u \mapsto \lambda u$ on $L^2((0, 1))$ for
$\lambda \in C([0, 1])$. -/
def lamMulLpL (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) : L2₀ →L[ℝ] L2₀ :=
  let M : ℝ := max (Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hlam)) 0
  have hM0 : 0 ≤ M := le_max_right _ 0
  have hM : ∀ x ∈ Icc (0 : ℝ) 1, |lam x| ≤ M := fun x hx ↦
    (Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn hlam) x hx).trans
      (le_max_left _ 0)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_lam_mul hlam u).toLp (fun x ↦ lam x * (u : ℝ → ℝ) x)
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(memLp_lam_mul hlam (u + v)).coeFn_toLp,
          (memLp_lam_mul hlam u).coeFn_toLp, (memLp_lam_mul hlam v).coeFn_toLp,
          Lp.coeFn_add u v,
          Lp.coeFn_add ((memLp_lam_mul hlam u).toLp _) ((memLp_lam_mul hlam v).toLp _)] with
          x huv hu hv h1 h2
        rw [huv, h2, Pi.add_apply, hu, hv, h1, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        ext1
        filter_upwards [(memLp_lam_mul hlam (c • u)).coeFn_toLp,
          (memLp_lam_mul hlam u).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_lam_mul hlam u).toLp _)] with x hcu hu h1 h2
        dsimp only [RingHom.id_apply]
        rw [hcu, h2, Pi.smul_apply, smul_eq_mul, hu, h1, Pi.smul_apply, smul_eq_mul]
        ring }
    M (norm_toLp_lam_mul_le hlam hM0 hM)

/-- Multiplication by $\lambda \in C([0, 1])$ on $L^2((0, 1))$. -/
def lamMulLp (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (u : L2₀) : L2₀ :=
  lamMulLpL lam hlam u

/-- Definitional expansion of `DirichletHeat.lamMulLp`. -/
theorem lamMulLp_def (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) :
    lamMulLp lam hlam = fun u : L2₀ ↦ lamMulLpL lam hlam u := by rfl

/-- Application formula for `DirichletHeat.lamMulLpL`. -/
@[simp, grind =]
theorem lamMulLpL_apply (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (u : L2₀) :
    lamMulLpL lam hlam u = lamMulLp lam hlam u := by rfl

@[simp]
theorem lamMulLp_zero (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) :
    lamMulLp lam hlam 0 = 0 := by
  dsimp only [lamMulLp]; exact map_zero _

@[simp]
theorem lamMulLp_neg (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (u : L2₀) :
    lamMulLp lam hlam (-u) = -lamMulLp lam hlam u := by
  dsimp only [lamMulLp]; exact map_neg _ _

@[simp]
theorem lamMulLp_add (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (u v : L2₀) :
    lamMulLp lam hlam (u + v) = lamMulLp lam hlam u + lamMulLp lam hlam v := by
  dsimp only [lamMulLp]; exact map_add _ _ _

@[simp]
theorem lamMulLp_sub (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (u v : L2₀) :
    lamMulLp lam hlam (u - v) = lamMulLp lam hlam u - lamMulLp lam hlam v := by
  dsimp only [lamMulLp]; exact map_sub _ _ _

@[simp]
theorem lamMulLp_smul (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (c : ℝ) (u : L2₀) :
    lamMulLp lam hlam (c • u) = c • lamMulLp lam hlam u := by
  dsimp only [lamMulLp]; exact map_smul _ _ _

/-- Almost-everywhere representative of `DirichletHeat.lamMulLp lam hlam u` on $(0, 1)$. -/
theorem coeFn_lamMulLp {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1)) (u : L2₀) :
    (lamMulLp lam hlam u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ lam x * (u : ℝ → ℝ) x :=
  (memLp_lam_mul hlam u).coeFn_toLp

/-- Norm bound $\Vert \lambda u \Vert_{L^2} \le M \Vert u \Vert_{L^2}$ whenever
$|\lambda(x)| \le M$ on $[0, 1]$. -/
theorem norm_lamMulLp_le {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ Icc (0 : ℝ) 1, |lam x| ≤ M) (u : L2₀) :
    ‖lamMulLp lam hlam u‖ ≤ M * ‖u‖ :=
  norm_toLp_lam_mul_le hlam hM0 hM u

/-- Multiplication by the identically zero potential vanishes in $L^2((0, 1))$. -/
@[simp]
theorem lamMulLp_zero_eq_zero (u : L2₀) :
    lamMulLp (fun _ ↦ (0 : ℝ)) continuousOn_const u = 0 := by
  refine norm_le_zero_iff.1 ?_
  simpa using norm_lamMulLp_le (lam := fun _ ↦ (0 : ℝ)) continuousOn_const le_rfl
    (fun _ _ ↦ by simp) u

/-- Multiplication in $L^2((0, 1))$ depends only on the values of $\lambda$ on $[0, 1]$. -/
theorem lamMulLp_eq_of_eqOn {lam₁ lam₂ : ℝ → ℝ} (h₁ : ContinuousOn lam₁ (Icc (0 : ℝ) 1))
    (h₂ : ContinuousOn lam₂ (Icc (0 : ℝ) 1)) (heq : EqOn lam₁ lam₂ (Icc (0 : ℝ) 1)) (u : L2₀) :
    lamMulLp lam₁ h₁ u = lamMulLp lam₂ h₂ u := by
  ext1
  filter_upwards [coeFn_lamMulLp h₁ u, coeFn_lamMulLp h₂ u,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx
  rw [hx1, hx2, heq (Ioo_subset_Icc_self hx)]

/-- Canonical $L^2((0, 1))$ representative of a scalar spatial profile $f : \mathbb{R} \to
\mathbb{R}$ (taking $0$ if $f \notin L^2((0, 1))$). -/
def spatialSliceLp (f : ℝ → ℝ) : L2₀ :=
  @dite L2₀ (MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) (Classical.propDecidable _)
    (fun h ↦ h.toLp f) (fun _ ↦ 0)

/-- Characterization of `DirichletHeat.spatialSliceLp` on $L^2((0, 1))$ functions. -/
theorem spatialSliceLp_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    spatialSliceLp f = hf.toLp f := by
  classical
  dsimp only [spatialSliceLp]
  split_ifs with h
  · rfl
  · exact absurd hf h

/-- Characterization of `DirichletHeat.spatialSliceLp` off $L^2((0, 1))$. -/
theorem spatialSliceLp_of_not_memLp {f : ℝ → ℝ}
    (hf : ¬ MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    spatialSliceLp f = 0 := by
  classical
  dsimp only [spatialSliceLp]
  split_ifs with h
  · exact absurd h hf
  · rfl

/-- Almost-everywhere equality `(spatialSliceLp f : ℝ → ℝ) =ᵐ f` on $(0, 1)$ for $f \in C([0, 1])$.
-/
theorem coeFn_spatialSliceLp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (spatialSliceLp f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
  have hm := memLp_two_Ioo_of_continuousOn hf
  rw [spatialSliceLp_of_memLp hm]
  exact hm.coeFn_toLp

/-- $L^2((0, 1))$ inner product with `DirichletHeat.spatialSliceLp f` for $f \in C([0, 1])$. -/
theorem inner_spatialSliceLp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (g : L2₀) :
    ⟪spatialSliceLp f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae ((coeFn_spatialSliceLp hf).mono fun x hx ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Fourier sine coefficient of `DirichletHeat.spatialSliceLp f` for $f \in C([0, 1])$. -/
theorem repr_spatialSliceLp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (k : ℕ) :
    unitIntervalSineHilbertBasis.repr (spatialSliceLp f) k =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1, f x * dirichletSineMode k x := by
  rw [unitIntervalSineHilbertBasis_repr_eq_intervalIntegral]
  congr 1
  refine intervalIntegral_congr_ae_Ioo ((coeFn_spatialSliceLp hf).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, mul_comm]

/-- $L^2((0, 1))$ norm bound for `DirichletHeat.spatialSliceLp f` when $|f(x)| \le M$ on $[0, 1]$.
-/
theorem norm_spatialSliceLp_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    ‖spatialSliceLp f‖ ≤ M := by
  have hm := memLp_two_Ioo_of_continuousOn hf
  rw [spatialSliceLp_of_memLp hm, MeasureTheory.Lp.norm_toLp f hm]
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hb x (Ioo_subset_Icc_self hx)
  have he := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    hm.aestronglyMeasurable hae
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; norm_num
  rw [hvol, ENNReal.one_rpow, one_mul] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hM0)

@[simp]
theorem spatialSliceLp_zero : spatialSliceLp (fun _ ↦ (0 : ℝ)) = 0 := by
  rw [spatialSliceLp_of_memLp (memLp_two_Ioo_of_continuousOn continuousOn_const)]
  ext1
  filter_upwards [(memLp_two_Ioo_of_continuousOn continuousOn_const).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x h1 h2
  rw [h1, h2, Pi.zero_apply]

theorem spatialSliceLp_neg {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    spatialSliceLp (fun x ↦ -f x) = -spatialSliceLp f := by
  have hfn : ContinuousOn (fun x ↦ -f x) (Icc (0 : ℝ) 1) := hf.neg
  ext1
  filter_upwards [coeFn_spatialSliceLp hfn, coeFn_spatialSliceLp hf,
    Lp.coeFn_neg (spatialSliceLp f)] with x h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2]

theorem spatialSliceLp_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialSliceLp (fun x ↦ f x + g x) = spatialSliceLp f + spatialSliceLp g := by
  have hfa : ContinuousOn (fun x ↦ f x + g x) (Icc (0 : ℝ) 1) := hf.add hg
  ext1
  filter_upwards [coeFn_spatialSliceLp hfa, coeFn_spatialSliceLp hf,
    coeFn_spatialSliceLp hg, Lp.coeFn_add (spatialSliceLp f) (spatialSliceLp g)] with
    x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]

theorem spatialSliceLp_sub {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialSliceLp (fun x ↦ f x - g x) = spatialSliceLp f - spatialSliceLp g := by
  have hfs : ContinuousOn (fun x ↦ f x - g x) (Icc (0 : ℝ) 1) := hf.sub hg
  ext1
  filter_upwards [coeFn_spatialSliceLp hfs, coeFn_spatialSliceLp hf,
    coeFn_spatialSliceLp hg, Lp.coeFn_sub (spatialSliceLp f) (spatialSliceLp g)] with
    x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]

theorem spatialSliceLp_smul (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    spatialSliceLp (fun x ↦ c * f x) = c • spatialSliceLp f := by
  have hfm : ContinuousOn (fun x ↦ c * f x) (Icc (0 : ℝ) 1) := continuousOn_const.mul hf
  ext1
  filter_upwards [coeFn_spatialSliceLp hfm, coeFn_spatialSliceLp hf,
    Lp.coeFn_smul c (spatialSliceLp f)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]

/-- $L^2((0, 1))$ difference bound for `DirichletHeat.spatialSliceLp`. -/
theorem norm_spatialSliceLp_sub_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {M : ℝ} (hM0 : 0 ≤ M)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ M) :
    ‖spatialSliceLp f - spatialSliceLp g‖ ≤ M := by
  rw [← spatialSliceLp_sub hf hg]
  exact norm_spatialSliceLp_le (hf.sub hg) hM0 hb

/-- Joint continuity of $F(x, t)$ on $[0, 1] \times S$ induces continuity of
$t \mapsto \mathrm{spatialSliceLp}(F(\cdot, t))$ on $S$. -/
theorem continuousOn_spatialSliceLp {S : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ S)) :
    ContinuousOn (fun t ↦ spatialSliceLp (fun x ↦ F x t)) S := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hUnif : ∀ x : Icc (0 : ℝ) 1, ∃ δ > 0, ∀ x' ∈ Icc (0 : ℝ) 1, |x' - x.val| < δ →
      ∀ t ∈ S, |t - t₀| < δ → |F x' t - F x' t₀| < ε := fun x ↦ by
    obtain ⟨δ, hδ, hBall⟩ :=
      Metric.continuousOn_iff.1 hF (x.val, t₀) ⟨x.property, ht₀⟩ (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x' hx' hdx t ht hdt ↦ ?_⟩
    have hd1 : dist (x', t) (x.val, t₀) < δ :=
      max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
    have hd2 : dist (x', t₀) (x.val, t₀) < δ :=
      max_lt (by rwa [Real.dist_eq]) (by simpa [Real.dist_eq] using hδ)
    have hb1 := hBall (x', t) ⟨hx', ht⟩ hd1
    have hb2 := hBall (x', t₀) ⟨hx', ht₀⟩ hd2
    rw [Real.dist_eq] at hb1 hb2
    dsimp only [Function.uncurry] at hb1 hb2
    exact (abs_sub_le (F x' t) (F x.val t₀) (F x' t₀)).trans_lt
      (by linarith [abs_sub_comm (F x' t₀) (F x.val t₀)])
  choose δ hδpos hBnd using hUnif
  obtain ⟨c, hsub⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc (0 : ℝ) 1 ↦ Metric.ball x.val (δ x)) (fun _ ↦ Metric.isOpen_ball)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hδpos ⟨y, hy⟩)⟩
  have hcne : c.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have := hsub h0
    simp [hemp] at this
  let δ₀ : ℝ := c.inf' hcne δ
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hcne).2 fun x _ ↦ hδpos x
  refine ⟨δ₀, hδ₀, fun t ht hdt ↦ ?_⟩
  rw [Real.dist_eq] at hdt
  have hf_t : ContinuousOn (fun x ↦ F x t) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hf_t0 : ContinuousOn (fun x ↦ F x t₀) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht₀⟩
  change dist (spatialSliceLp fun x ↦ F x t) (spatialSliceLp fun x ↦ F x t₀) < ε
  rw [dist_eq_norm]
  have : ∃ M < ε, ∀ x' ∈ Icc (0 : ℝ) 1, |F x' t - F x' t₀| ≤ M := by
    have hcont : ContinuousOn (fun x' ↦ |F x' t - F x' t₀|) (Icc (0 : ℝ) 1) :=
      (hf_t.sub hf_t0).abs
    obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
    refine ⟨|F xm t - F xm t₀|, ?_, fun x' hx' ↦ hmax hx'⟩
    have hxm_cov := hsub hxm
    simp only [mem_iUnion] at hxm_cov
    obtain ⟨x, hxc, hxb⟩ := hxm_cov
    rw [Metric.mem_ball, Real.dist_eq] at hxb
    exact hBnd x xm hxm hxb t ht (hdt.trans_le (Finset.inf'_le δ hxc))
  obtain ⟨M, hMlt, hMbnd⟩ := this
  have hM0 : 0 ≤ M := (abs_nonneg (F 0 t - F 0 t₀)).trans (hMbnd 0 (by norm_num))
  exact (norm_spatialSliceLp_sub_le hf_t hf_t0 hM0 hMbnd).trans_lt hMlt

end PotentialAndSlices

/-! ### 2. Strong $H^2$ Solutions, Uniqueness, and Exponential Stability -/

section StrongSolutions

/-- Strong $H^2((0, 1))$ solution on $[t_0, \infty)$ to the inhomogeneous 1D Dirichlet heat PDE
$\partial_t u = u'' + \lambda(x) u + F(t)$ with $u(0, t) = 0$ and $u(1, t) = U(t)$. -/
structure IsStrongDirichletHeatSol (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (U : ℝ → ℝ) (F : ℝ → L2₀) (t₀ : ℝ) (u : ℝ → H2₀) : Prop where
  continuousOn_h2 : ContinuousOn u (Ici t₀)
  bc_left : ∀ t ≥ t₀, h2Rep (u t) ⟨0, by norm_num⟩ = 0
  bc_right : ∀ t ≥ t₀, h2Rep (u t) ⟨1, by norm_num⟩ = U t
  pde : ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ Wkp.value 2 (u s))
    (h2SecondDerivLp (u t) + lamMulLp lam hlam (Wkp.value 2 (u t)) + F t) (Ici t₀) t

/-- Definitional expansion of `DirichletHeat.IsStrongDirichletHeatSol`. -/
theorem isStrongDirichletHeatSol_def (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (U : ℝ → ℝ) (F : ℝ → L2₀) (t₀ : ℝ) (u : ℝ → H2₀) :
    IsStrongDirichletHeatSol lam hlam U F t₀ u =
      (ContinuousOn u (Ici t₀) ∧
       (∀ t ≥ t₀, h2Rep (u t) ⟨0, by norm_num⟩ = 0) ∧
       (∀ t ≥ t₀, h2Rep (u t) ⟨1, by norm_num⟩ = U t) ∧
       (∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ Wkp.value 2 (u s))
         (h2SecondDerivLp (u t) + lamMulLp lam hlam (Wkp.value 2 (u t)) + F t)
         (Ici t₀) t)) := by
  apply propext; constructor
  · intro h; exact ⟨h.continuousOn_h2, h.bc_left, h.bc_right, h.pde⟩
  · rintro ⟨hc, hl, hr, hp⟩; exact ⟨hc, hl, hr, hp⟩

/-- Characterization of `DirichletHeat.IsStrongDirichletHeatSol`. -/
theorem isStrongDirichletHeatSol_iff (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (U : ℝ → ℝ) (F : ℝ → L2₀) (t₀ : ℝ) (u : ℝ → H2₀) :
    IsStrongDirichletHeatSol lam hlam U F t₀ u ↔
      ContinuousOn u (Ici t₀) ∧
      (∀ t ≥ t₀, h2Rep (u t) ⟨0, by norm_num⟩ = 0) ∧
      (∀ t ≥ t₀, h2Rep (u t) ⟨1, by norm_num⟩ = U t) ∧
      (∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ Wkp.value 2 (u s))
        (h2SecondDerivLp (u t) + lamMulLp lam hlam (Wkp.value 2 (u t)) + F t)
        (Ici t₀) t) := by
  rw [isStrongDirichletHeatSol_def]

/-- Restriction of a strong solution from $[t_0, \infty)$ to a later subinterval $[t_1, \infty)$
($t_0 \le t_1$). -/
theorem IsStrongDirichletHeatSol.mono_Ici {lam : ℝ → ℝ} {hlam : ContinuousOn lam (Icc (0 : ℝ) 1)}
    {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ t₁ : ℝ} {u : ℝ → H2₀} (ht : t₀ ≤ t₁)
    (hu : IsStrongDirichletHeatSol lam hlam U F t₀ u) :
    IsStrongDirichletHeatSol lam hlam U F t₁ u :=
  { continuousOn_h2 := hu.continuousOn_h2.mono (Ici_subset_Ici.2 ht)
    bc_left := fun t ht₁ ↦ hu.bc_left t (ht.trans ht₁)
    bc_right := fun t ht₁ ↦ hu.bc_right t (ht.trans ht₁)
    pde := fun t ht₁ ↦ (hu.pde t (ht.trans ht₁)).mono (Ici_subset_Ici.2 ht) }

private lemma homogeneous_energy_decay_on_Icc {lam : ℝ → ℝ}
    {hlam : ContinuousOn lam (Icc (0 : ℝ) 1)} {a b M : ℝ} (_hab : a ≤ b)
    (hM0 : 0 ≤ M) (hlamM : ∀ x ∈ Icc (0 : ℝ) 1, |lam x| ≤ M) {w : ℝ → H2₀}
    (hc : ContinuousOn w (Icc a b))
    (hbc : ∀ t ∈ Icc a b, HasDirichletZeroBC (w t))
    (hpde : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ Wkp.value 2 (w s))
      (h2SecondDerivLp (w t) + lamMulLp lam hlam (Wkp.value 2 (w t))) (Ioo a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖Wkp.value 2 (w t)‖ ≤ Real.exp ((-Real.pi ^ 2 + M) * (t - a)) * ‖Wkp.value 2 (w a)‖ := by
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · simp
  let α : ℝ := 2 * (Real.pi ^ 2 - M)
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * (s - a)) * ‖Wkp.value 2 (w s)‖ ^ 2
  have hval_cont : ContinuousOn (fun s ↦ Wkp.value 2 (w s)) (Icc a t) :=
    ((Wkp.valueL (mu := volume) (Omega := Ω₀) (p := 2) 2).continuous.comp_continuousOn
      (hc.mono (Icc_subset_Icc_right ht.2))).congr fun s _ ↦ (Wkp.valueL_apply 2 (w s)).symm
  have hg_cont : ContinuousOn g (Icc a t) :=
    (Continuous.continuousOn (by fun_prop)).mul ((hval_cont.norm).pow 2)
  have hg_deriv : ∀ s ∈ Ioo a t, HasDerivWithinAt g
      (Real.exp (α * (s - a)) *
        (α * ‖Wkp.value 2 (w s)‖ ^ 2 +
          2 * ⟪h2SecondDerivLp (w s) + lamMulLp lam hlam (Wkp.value 2 (w s)),
            Wkp.value 2 (w s)⟫_ℝ))
      (Ioo a t) s := fun s hs ↦ by
    have hsab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hD := (hpde s hsab).mono (Ioo_subset_Ioo_right ht.2)
    have hnormSq : HasDerivWithinAt (fun r ↦ ‖Wkp.value 2 (w r)‖ ^ 2)
        (2 * ⟪h2SecondDerivLp (w s) + lamMulLp lam hlam (Wkp.value 2 (w s)),
          Wkp.value 2 (w s)⟫_ℝ)
        (Ioo a t) s := by
      have hi := HasDerivWithinAt.inner ℝ hD hD
      have hsame : (fun r ↦ ⟪Wkp.value 2 (w r), Wkp.value 2 (w r)⟫_ℝ) =
          fun r ↦ ‖Wkp.value 2 (w r)‖ ^ 2 := funext fun r ↦ real_inner_self_eq_norm_sq _
      rw [hsame] at hi
      exact hi.congr_deriv (by rw [real_inner_comm]; ring)
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (α * (r - a)))
        (Real.exp (α * (s - a)) * α) (Ioo a t) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ α * (r - a)) α s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul α
      exact (Real.hasDerivAt_exp (α * (s - a))).comp s hlin |>.hasDerivWithinAt
    convert hexp.mul hnormSq using 1
    ring
  have hg_nonpos : ∀ s ∈ Ioo a t,
      Real.exp (α * (s - a)) *
        (α * ‖Wkp.value 2 (w s)‖ ^ 2 +
          2 * ⟪h2SecondDerivLp (w s) + lamMulLp lam hlam (Wkp.value 2 (w s)),
            Wkp.value 2 (w s)⟫_ℝ) ≤ 0 := fun s hs ↦ by
    have h1 := inner_h2SecondDerivLp_value_le_of_hasDirichletZeroBC
      (hbc s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have h2 : ⟪lamMulLp lam hlam (Wkp.value 2 (w s)), Wkp.value 2 (w s)⟫_ℝ ≤
        M * ‖Wkp.value 2 (w s)‖ ^ 2 := by
      calc ⟪lamMulLp lam hlam (Wkp.value 2 (w s)), Wkp.value 2 (w s)⟫_ℝ
          ≤ ‖lamMulLp lam hlam (Wkp.value 2 (w s))‖ * ‖Wkp.value 2 (w s)‖ :=
            real_inner_le_norm _ _
        _ ≤ (M * ‖Wkp.value 2 (w s)‖) * ‖Wkp.value 2 (w s)‖ :=
            mul_le_mul_of_nonneg_right (norm_lamMulLp_le hlam hM0 hlamM _) (norm_nonneg _)
        _ = M * ‖Wkp.value 2 (w s)‖ ^ 2 := by ring
    rw [inner_add_left]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    dsimp only [α]
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hg_cont
    (by rwa [interior_Icc]) (by rwa [interior_Icc])
  have hgt : g t ≤ g a := hanti (left_mem_Icc.2 hta.le) (right_mem_Icc.2 hta.le) hta.le
  dsimp only [g, α] at hgt
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hgt
  have hsq : ‖Wkp.value 2 (w t)‖ ^ 2 ≤
      (Real.exp ((-Real.pi ^ 2 + M) * (t - a)) * ‖Wkp.value 2 (w a)‖) ^ 2 := by
    calc ‖Wkp.value 2 (w t)‖ ^ 2
        = Real.exp (-(2 * (Real.pi ^ 2 - M) * (t - a))) *
            (Real.exp (2 * (Real.pi ^ 2 - M) * (t - a)) * ‖Wkp.value 2 (w t)‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(2 * (Real.pi ^ 2 - M) * (t - a))) * ‖Wkp.value 2 (w a)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
      _ = (Real.exp ((-Real.pi ^ 2 + M) * (t - a)) * ‖Wkp.value 2 (w a)‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  rw [← abs_of_nonneg (norm_nonneg (Wkp.value 2 (w t))),
    ← abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg (Wkp.value 2 (w a))))]
  exact sq_le_sq.1 hsq

/-- Exponential $L^2$ stability bound for homogeneous-data solutions (`U = 0`, `F = 0`):
$\Vert u(t) \Vert_{L^2} \le \mathrm{e}^{(-\pi^2 + M)(t - t_0)} \Vert u(t_0) \Vert_{L^2}$ when
$|\lambda(x)| \le M$ on $[0, 1]$. -/
theorem IsStrongDirichletHeatSol.exp_decay_homogeneous {lam : ℝ → ℝ}
    {hlam : ContinuousOn lam (Icc (0 : ℝ) 1)} {t₀ : ℝ} {u : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol lam hlam (fun _ ↦ 0) (fun _ ↦ 0) t₀ u)
    {M : ℝ} (hM0 : 0 ≤ M) (hlamM : ∀ x ∈ Icc (0 : ℝ) 1, |lam x| ≤ M)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖Wkp.value 2 (u t)‖ ≤ Real.exp ((-Real.pi ^ 2 + M) * (t - t₀)) * ‖Wkp.value 2 (u t₀)‖ :=
  homogeneous_energy_decay_on_Icc ht hM0 hlamM
    (hu.continuousOn_h2.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hasDirichletZeroBC_iff _).2 ⟨hu.bc_left s hs.1, hu.bc_right s hs.1⟩)
    (fun s hs ↦ by
      have hp := (hu.pde s hs.1.le).mono
        ((Ioo_subset_Icc_self (a := t₀) (b := t)).trans Icc_subset_Ici_self)
      exact hp.congr_deriv (add_zero _))
    (right_mem_Icc.2 ht)

/-- Uniqueness on a compact time interval $[a, b]$ for $H^2((0, 1))$ solutions of
$\partial_t u = u'' + \lambda u + F(t)$ sharing boundary traces and initial value $u(a) = v(a)$. -/
theorem eqOn_Icc_of_dirichletHeat_deriv {lam : ℝ → ℝ} {hlam : ContinuousOn lam (Icc (0 : ℝ) 1)}
    {U : ℝ → ℝ} {F : ℝ → L2₀} {a b : ℝ} (hab : a ≤ b) {u v : ℝ → H2₀}
    (hu_cont : ContinuousOn u (Icc a b)) (hv_cont : ContinuousOn v (Icc a b))
    (hu_bc : ∀ t ∈ Icc a b, h2Rep (u t) ⟨0, by norm_num⟩ = 0 ∧ h2Rep (u t) ⟨1, by norm_num⟩ = U t)
    (hv_bc : ∀ t ∈ Icc a b, h2Rep (v t) ⟨0, by norm_num⟩ = 0 ∧ h2Rep (v t) ⟨1, by norm_num⟩ = U t)
    (hu_pde : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ Wkp.value 2 (u s))
      (h2SecondDerivLp (u t) + lamMulLp lam hlam (Wkp.value 2 (u t)) + F t) (Ioo a b) t)
    (hv_pde : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ Wkp.value 2 (v s))
      (h2SecondDerivLp (v t) + lamMulLp lam hlam (Wkp.value 2 (v t)) + F t) (Ioo a b) t)
    (h0 : u a = v a) : EqOn u v (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam
  let w : ℝ → H2₀ := fun s ↦ u s - v s
  have hbc : ∀ t ∈ Icc a b, HasDirichletZeroBC (w t) := fun t ht ↦ by
    rw [hasDirichletZeroBC_iff]
    dsimp only [w]
    rw [h2Rep_sub, sub_apply, sub_apply,
      (hu_bc t ht).1, (hv_bc t ht).1, (hu_bc t ht).2, (hv_bc t ht).2, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  have hpde : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ Wkp.value 2 (w s))
      (h2SecondDerivLp (w t) + lamMulLp lam hlam (Wkp.value 2 (w t))) (Ioo a b) t :=
    fun t ht ↦ by
      have hd := (hu_pde t ht).sub (hv_pde t ht)
      have hL : (fun s ↦ Wkp.value 2 (u s)) - (fun s ↦ Wkp.value 2 (v s)) =
          fun s ↦ Wkp.value 2 (w s) := funext fun s ↦ by
        dsimp only [w, Pi.sub_apply]
        simp_rw [← Wkp.valueL_apply 2]
        rw [map_sub]
      rw [hL] at hd
      refine hd.congr_deriv ?_
      dsimp only [w]
      rw [h2SecondDerivLp_sub]
      simp_rw [← Wkp.valueL_apply 2]
      rw [map_sub, Wkp.valueL_apply, Wkp.valueL_apply, lamMulLp_sub]
      abel
  intro t ht
  have hdec := homogeneous_energy_decay_on_Icc hab (le_max_right M 0)
    (fun x hx ↦ (hM x hx).trans (le_max_left M 0)) (hu_cont.sub hv_cont) hbc hpde ht
  have hw0 : Wkp.value 2 (w a) = 0 := by
    dsimp only [w]; rw [h0, sub_self, ← Wkp.valueL_apply 2, map_zero]
  change ‖Wkp.value 2 (w t)‖ ≤ _ * ‖Wkp.value 2 (w a)‖ at hdec
  rw [hw0, norm_zero, mul_zero] at hdec
  have hwt : Wkp.value 2 (w t) = 0 := norm_le_zero_iff.1 hdec
  have hw_zero : w t = 0 := Wkp.ext 2 (by simpa [← Wkp.valueL_apply 2] using hwt)
  exact sub_eq_zero.1 hw_zero

/-- Uniqueness of strong $H^2$ solutions to the inhomogeneous Dirichlet heat equation. -/
theorem IsStrongDirichletHeatSol.unique {lam : ℝ → ℝ} {hlam : ContinuousOn lam (Icc (0 : ℝ) 1)}
    {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ : ℝ} {u v : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol lam hlam U F t₀ u)
    (hv : IsStrongDirichletHeatSol lam hlam U F t₀ v)
    (h0 : u t₀ = v t₀) : ∀ t ≥ t₀, u t = v t := fun _t ht ↦
  eqOn_Icc_of_dirichletHeat_deriv ht
    (hu.continuousOn_h2.mono Icc_subset_Ici_self)
    (hv.continuousOn_h2.mono Icc_subset_Ici_self)
    (fun s hs ↦ ⟨hu.bc_left s hs.1, hu.bc_right s hs.1⟩)
    (fun s hs ↦ ⟨hv.bc_left s hs.1, hv.bc_right s hs.1⟩)
    (fun s hs ↦ (hu.pde s hs.1.le).mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
    (fun s hs ↦ (hv.pde s hs.1.le).mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
    h0 (right_mem_Icc.2 ht)

end StrongSolutions

end DirichletHeat

end
