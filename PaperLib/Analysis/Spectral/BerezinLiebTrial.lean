/-
Copyright (c) 2026 Formal Papers Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Project
-/
module

public import PaperLib.Analysis.Spectral.CoherentStates

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.PositiveTrace

/-!
# Berezin–Lieb Coherent-State Trial Density Matrices

This module constructs explicit semiclassical trial density matrices from Weyl–Heisenberg coherent
states on an arbitrary finite-dimensional real inner product space $E$ of dimension
$d = \dim_{\mathbb{R}} E$ with a general normalized real window function
$g \in L^2(E; \mathbb{R})$ (`‖g‖ = 1`, plus a Sobolev representative $u \in W^{1,2}(E; \mathbb{R})$
for kinetic energy), together with the three-dimensional $C_c^1$ radial-window specialization and
Siedentop's spin-block non-idempotency bound.

## Main definitions

* `PaperLib.Spectral.berezinLiebOp`: the single-spin Berezin–Lieb trial density matrix
  $\gamma_{g, \Omega} = A_{g, \Omega}^* A_{g, \Omega}$ associated to a normalized window `g` and
  a measurable phase-space region $\Omega \subset E \times E$ of finite volume.
* `PaperLib.Spectral.spinBerezinLiebOp`: the block-diagonal $q$-spin Berezin–Lieb trial density
  matrix $\Gamma_{q, g, \Omega} = \sum_{\sigma \in \mathrm{Fin}\,q} E_\sigma \gamma_{g, \Omega}
  S_\sigma$.

## Main results

* `PaperLib.Spectral.oneBodyDensity_adjoint_comp_hilbertSchmidtIntegralCLM`: exact trace and
  one-body density formula for $A^* A$ when $A = \mathcal{T}_K$ is a Hilbert–Schmidt integral
  operator.
* `PaperLib.Spectral.berezinLiebOp_properties`,
  `PaperLib.Spectral.berezinLiebOp_kineticEnergyENorm`: operator bounds $0 \le \gamma_{g, \Omega}
  \le 1$, exact trace $(2\pi)^{-d}\mathrm{vol}(\Omega)$, convolved one-body density, and exact
  kinetic energy $\mathrm{Tr}(-\Delta\gamma_{g, \Omega})$.
* `PaperLib.Spectral.spinDiagonalBlock_spinBerezinLiebOp`,
  `PaperLib.Spectral.spinBerezinLiebOp_admissible`: spin-diagonal reduction and admissibility,
  trace, one-body density, and non-relativistic kinetic energy
  $T(\Gamma) = \frac{1}{2}\mathrm{Tr}(-\Delta\Gamma)$ for `spinBerezinLiebOp q g Ω`.
* `PaperLib.Spectral.berezinLiebOp_scaledRadialWindow_properties`,
  `PaperLib.Spectral.spinBerezinLiebOp_scaledRadialWindow_admissible`: specialization to
  $E = \mathbb{R}^3$ and the $C_c^1$ radial window `PotentialTheory.scaledRadialWindow ℓ`.
* `PaperLib.Spectral.spin_nonIdempotency_le_sum_diagonal`: spin-block non-idempotency reduction
  $\mathrm{Tr}(\gamma(1 - \gamma)) \le \sum_{\sigma} \mathrm{Tr}(\gamma_{\sigma\sigma}(1 -
  \gamma_{\sigma\sigma}))$ on arbitrary $E$.

All results are proved under standard Lean axioms.

## References

* F. A. Berezin, *Covariant and contravariant symbols of operators*, Math. USSR Izv. 6 (1972),
  1117–1151, DOI: `10.1070/IM1972v006n05ABEH001913`.
* E. H. Lieb, *Thomas–Fermi and related theories of atoms and molecules*, Rev. Mod. Phys. 53
  (1981), 603–641, Section V, DOI: `10.1103/RevModPhys.53.603`.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press, 2009, DOI: `10.1017/cbo9780511819681`.
* H. Siedentop, *The asymptotic behaviour of the ground state energy of the Müller functional for
  heavy atoms*, J. Phys. A: Math. Theor. 42 (2009), 085201,
  DOI: `10.1088/1751-8113/42/8/085201`.
-/

public section

open scoped ENNReal NNReal InnerProductSpace Real ComplexConjugate
open MeasureTheory Metric Set Filter Topology
open LiebThirring

namespace PaperLib.Spectral

private lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma isPositive_comp_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ A ∘L A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have hs := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have heq : ⟪(A ∘L A) ψ, ψ⟫_ℂ = ⟪A ψ, A ψ⟫_ℂ := by
    change ⟪(A : H →ₗ[ℂ] H) (A ψ), ψ⟫_ℂ = ⟪A ψ, (A : H →ₗ[ℂ] H) ψ⟫_ℂ
    exact hs (A ψ) ψ
  rw [heq]
  refine ⟨?_, by rw [inner_self_eq_norm_sq (𝕜 := ℂ)]; exact sq_nonneg _⟩
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq_to_K]
  simp

private lemma integral_norm_sq_eq_norm_sq_lp {𝕜 : Type*} [RCLike 𝕜] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (f : Lp 𝕜 2 μ) :
    ∫ x : α, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h : ⟪f, f⟫_𝕜 = ∫ x : α, ⟪f x, f x⟫_𝕜 ∂μ := L2.inner_def f f
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) f).symm
  rw [hre, h, ← integral_re (L2.integrable_inner f f)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (inner_self_eq_norm_sq (𝕜 := 𝕜) (f x)).symm

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {𝕜 : Type*} [RCLike 𝕜] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (f : Lp 𝕜 2 μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← integral_norm_sq_eq_norm_sq_lp f]
  have hint : Integrable (fun x : α ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma enorm_sq_eq_ofReal_norm_sq {F : Type*} [NormedAddCommGroup F] (x : F) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma c2pi_inv_dim_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ 2 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  congr 1; ring

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

private lemma norm_exp_neg_I_mul_real (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  have : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I (-t)

/-! ### General One-Body Density Formula for `A^* A` with Hilbert–Schmidt Integral Kernel -/

section HilbertSchmidtDensity

private noncomputable def spatialIndicatorCLM {E : Type*} [MeasureSpace E]
    (s : Set E) (hs : MeasurableSet s) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))
            (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g)),
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg'
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx, hfg', Pi.add_apply]
        · simp [hx]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)),
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c f] with x hcf hsm hf hcf'
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx, hcf', Pi.smul_apply]
        · simp [hx] }
    1 (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp]
      exact eLpNorm_indicator_le (f : E → ℂ) hs.nullMeasurableSet)

private lemma coeFn_spatialIndicatorCLM {E : Type*} [MeasureSpace E]
    (s : Set E) (hs : MeasurableSet s) (f : Lp ℂ 2 (volume : Measure E)) :
    (spatialIndicatorCLM s hs f : E → ℂ) =ᵐ[volume] s.indicator f :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

private lemma isSelfAdjoint_spatialIndicatorCLM {E : Type*} [MeasureSpace E]
    (s : Set E) (hs : MeasurableSet s) :
    IsSelfAdjoint (spatialIndicatorCLM s hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spatialIndicatorCLM s hs f, coeFn_spatialIndicatorCLM s hs g] with x hf hg
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [hf, hg]
  by_cases hx : x ∈ s <;> simp [hx]

/-- **One-body density and trace formula for $A^* A$**: for any Hilbert–Schmidt integral operator
$A = \mathcal{T}_K : L^2(E; \mathbb{C}) \to L^2(X, \mu; \mathbb{C})$ with kernel
$K \in L^2(\mu \otimes \mathrm{vol}_E; \mathbb{C})$, the operator $A^* A$ is positive and
trace class with $\mathrm{Tr}(A^* A) = \|K\|_{L^2}^2$ and one-body density
$\rho_{A^* A}(y) = \int_X |K(z, y)|^2\,d\mu(z)$ for almost every $y \in E$. -/
theorem oneBodyDensity_adjoint_comp_hilbertSchmidtIntegralCLM
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (K : Lp ℂ 2 (μ.prod (volume : Measure E))) :
    0 ≤ (MeasureTheory.hilbertSchmidtIntegralCLM K).adjoint ∘L
        MeasureTheory.hilbertSchmidtIntegralCLM K ∧
    ((MeasureTheory.hilbertSchmidtIntegralCLM K).adjoint ∘L
        MeasureTheory.hilbertSchmidtIntegralCLM K).nuclearENorm =
      ENNReal.ofReal (‖K‖ ^ 2) ∧
    LiebThirring.oneBodyDensity
        ((MeasureTheory.hilbertSchmidtIntegralCLM K).adjoint ∘L
          MeasureTheory.hilbertSchmidtIntegralCLM K) =ᵐ[volume]
      fun y : E ↦ ∫ z : α, ‖K (z, y)‖ ^ 2 ∂μ := by
  let A := MeasureTheory.hilbertSchmidtIntegralCLM K
  let γ := A.adjoint ∘L A
  change 0 ≤ γ ∧ γ.nuclearENorm = ENNReal.ofReal (‖K‖ ^ 2) ∧
    LiebThirring.oneBodyDensity γ =ᵐ[volume] fun y : E ↦ ∫ z : α, ‖K (z, y)‖ ^ 2 ∂μ
  have hγ_pos : 0 ≤ γ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro ψ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    refine ⟨?_, by rw [inner_self_eq_norm_sq (𝕜 := ℂ)]; exact sq_nonneg _⟩
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq_to_K]
    simp
  have hA_hs : A.IsHilbertSchmidt :=
    MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K
  have hAadj_hs : A.adjoint.IsHilbertSchmidt := by
    rw [MeasureTheory.adjoint_hilbertSchmidtIntegralCLM K]
    exact MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _
  have hγ_tr : γ.nuclearENorm ≠ ∞ := (hAadj_hs.nuclearENorm_comp_lt_top hA_hs).ne
  obtain ⟨φ, lam, hlam_nn, hφ_norm, -, hφ_orth, -, -, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  have hset_eq (s : Set E) (hs : MeasurableSet s) :
      ∫⁻ y in s, ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) =
      ∫⁻ y in s, ∫⁻ z : α, ‖K (z, y)‖ₑ ^ 2 ∂μ := by
    let Ms := spatialIndicatorCLM s hs
    have hK_s_mem : MemLp (fun p : α × E ↦ s.indicator (fun y ↦ K (p.1, y)) p.2) 2
        (μ.prod (volume : Measure E)) := by
      have hmeas : MeasurableSet ((Set.univ : Set α) ×ˢ s) := MeasurableSet.univ.prod hs
      have heq : (fun p : α × E ↦ s.indicator (fun y ↦ K (p.1, y)) p.2) =
          ((Set.univ : Set α) ×ˢ s).indicator K := by
        ext ⟨z, y⟩; by_cases hy : y ∈ s <;> simp [hy]
      rw [heq]
      exact (Lp.memLp K).indicator hmeas.nullMeasurableSet
    let Ks : Lp ℂ 2 (μ.prod (volume : Measure E)) := hK_s_mem.toLp _
    have hcomp_eq : A ∘L Ms = MeasureTheory.hilbertSchmidtIntegralCLM Ks := by
      ext f : 1
      apply Lp.ext
      filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K (Ms f),
        MeasureTheory.coeFn_hilbertSchmidtIntegralCLM Ks f,
        Measure.ae_ae_of_ae_prod hK_s_mem.coeFn_toLp] with z h1 h2 h3
      rw [ContinuousLinearMap.comp_apply, h1, h2]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_spatialIndicatorCLM s hs f, h3] with y hy hKy
      rw [hy, hKy]
      by_cases hys : y ∈ s <;> simp [hys]
    have hhs_energy : ∑' i : ι, ‖A (Ms (b i))‖ₑ ^ 2 =
        ∫⁻ y in s, ∫⁻ z : α, ‖K (z, y)‖ₑ ^ 2 ∂μ := by
      have he : ∑' i : ι, ‖A (Ms (b i))‖ₑ ^ 2 = (A ∘L Ms).hilbertSchmidtEnergy b := by
        rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
        rfl
      rw [he, hcomp_eq,
        MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq b Ks,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← lintegral_enorm_sq_eq_ofReal_norm_sq Ks]
      have hcongr : ∫⁻ p : α × E, ‖Ks p‖ₑ ^ 2 ∂(μ.prod volume) =
          ∫⁻ p : α × E, s.indicator (fun y ↦ ‖K (p.1, y)‖ₑ ^ 2) p.2 ∂(μ.prod volume) := by
        refine lintegral_congr_ae (hK_s_mem.coeFn_toLp.mono fun ⟨z, y⟩ hzy ↦ ?_)
        dsimp only at hzy ⊢
        rw [hzy]
        by_cases hy : y ∈ s <;> simp [hy]
      rw [hcongr, lintegral_prod_symm _ (by
        have h1 : MeasurableSet ((Set.univ : Set α) ×ˢ s) := MeasurableSet.univ.prod hs
        have hfn : (fun p : α × E ↦ s.indicator (fun y ↦ ‖K (p.1, y)‖ₑ ^ 2) p.2) =
            ((Set.univ : Set α) ×ˢ s).indicator (fun p ↦ ‖K p‖ₑ ^ 2) := by
          ext ⟨z, y⟩; by_cases hy : y ∈ s <;> simp [hy]
        rw [hfn]
        exact ((Lp.aestronglyMeasurable K).eNorm.pow_const 2).indicator h1)]
      rw [← lintegral_indicator hs]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ s <;> simp [hy]
    have hspec_energy : ∑' i : ι, ‖A (Ms (b i))‖ₑ ^ 2 =
        ∫⁻ y in s, ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) := by
      have hterm_i (i : ι) : ‖A (Ms (b i))‖ₑ ^ 2 =
          ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪Ms (φ n), b i⟫_ℂ‖ₑ ^ 2 := by
        have hq := hquad (Ms (b i))
        have hre : (⟪Ms (b i), γ (Ms (b i))⟫_ℂ).re = ‖A (Ms (b i))‖ ^ 2 := by
          dsimp [γ]
          rw [ContinuousLinearMap.adjoint_inner_right]
          exact re_inner_self_eq_norm_sq _
        rw [hre] at hq
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← hq.tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hlam_nn n) (sq_nonneg _)) hq.summable]
        refine tsum_congr fun n ↦ ?_
        rw [ENNReal.ofReal_mul (hlam_nn n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ← ContinuousLinearMap.adjoint_inner_left,
          (isSelfAdjoint_spatialIndicatorCLM s hs).adjoint_eq]
      simp_rw [hterm_i]
      rw [tsum_comm]
      have hterm_n (n : ℕ) : (∑' i : ι, ENNReal.ofReal (lam n) * ‖⟪Ms (φ n), b i⟫_ℂ‖ₑ ^ 2) =
          ENNReal.ofReal (lam n) * ∫⁻ y in s, ‖φ n y‖ₑ ^ 2 := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        have hsym_in : (fun i : ι ↦ ‖⟪Ms (φ n), b i⟫_ℂ‖ₑ ^ 2) =
            fun i ↦ ‖⟪b i, Ms (φ n)⟫_ℂ‖ₑ ^ 2 := by
          ext i; rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]
        rw [hsym_in, b.tsum_eNorm_inner_sq (Ms (φ n)), ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← lintegral_enorm_sq_eq_ofReal_norm_sq (Ms (φ n)),
          ← lintegral_indicator hs]
        refine lintegral_congr_ae ((coeFn_spatialIndicatorCLM s hs (φ n)).mono fun y hy ↦ ?_)
        dsimp only at hy ⊢; rw [hy]
        by_cases hys : y ∈ s <;> simp [hys]
      simp_rw [hterm_n]
      have hlhs_w := LiebThirring.lintegral_mul_oneBodyDensity_eq_tsum hγ_pos hγ_tr
        hlam_nn hφ_norm hφ_orth hquad (W := s.indicator 1)
        (measurable_const.indicator hs).aemeasurable
      have h1 : (∫⁻ y : E, s.indicator 1 y * ENNReal.ofReal (LiebThirring.oneBodyDensity γ y)) =
          ∫⁻ y in s, ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) := by
        rw [← lintegral_indicator hs]
        refine lintegral_congr fun y ↦ by by_cases hy : y ∈ s <;> simp [hy]
      have h2 (n : ℕ) : (∫⁻ y : E, s.indicator 1 y * ‖φ n y‖ₑ ^ 2) =
          ∫⁻ y in s, ‖φ n y‖ₑ ^ 2 := by
        rw [← lintegral_indicator hs]
        refine lintegral_congr fun y ↦ by by_cases hy : y ∈ s <;> simp [hy]
      rw [← h1, hlhs_w]
      refine tsum_congr fun n ↦ by rw [h2 n]
    rw [← hspec_energy, hhs_energy]
  have htr_eq : γ.nuclearENorm = ENNReal.ofReal (‖K‖ ^ 2) := by
    have huniv := hset_eq Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at huniv
    rw [← ofReal_integral_eq_lintegral_ofReal
      (LiebThirring.integrable_oneBodyDensity hγ_pos hγ_tr)
      (ae_of_all _ fun y ↦ LiebThirring.oneBodyDensity_nonneg γ y),
      LiebThirring.integral_oneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr,
      ENNReal.ofReal_toReal hγ_tr] at huniv
    rw [huniv, ← lintegral_prod_symm _ ((Lp.aestronglyMeasurable K).eNorm.pow_const 2),
      lintegral_enorm_sq_eq_ofReal_norm_sq K]
  have hK2_int : Integrable (fun p : α × E ↦ ‖K p‖ ^ 2) (μ.prod volume) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  have hrhs_int : Integrable (fun y : E ↦ ∫ z : α, ‖K (z, y)‖ ^ 2 ∂μ) volume :=
    hK2_int.integral_prod_right
  refine ⟨hγ_pos, htr_eq, ?_⟩
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ ↦ (LiebThirring.integrable_oneBodyDensity hγ_pos hγ_tr).integrableOn)
    (fun s _ _ ↦ hrhs_int.integrableOn) (fun s hs _ ↦ ?_)
  have h1 := hset_eq s hs
  have hL : ∫⁻ y in s, ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) =
      ENNReal.ofReal (∫ y in s, LiebThirring.oneBodyDensity γ y) :=
    (ofReal_integral_eq_lintegral_ofReal
      (LiebThirring.integrable_oneBodyDensity hγ_pos hγ_tr).integrableOn
      (ae_of_all _ fun y ↦ LiebThirring.oneBodyDensity_nonneg γ y)).symm
  have hR : ∫⁻ y in s, ∫⁻ z : α, ‖K (z, y)‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ y in s, ∫ z : α, ‖K (z, y)‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int.integrableOn
      (ae_of_all _ fun y ↦ integral_nonneg fun z ↦ sq_nonneg _)]
    have hae_int : ∀ᵐ y : E ∂volume, Integrable (fun z : α ↦ ‖K (z, y)‖ ^ 2) μ :=
      hK2_int.prod_left_ae
    refine lintegral_congr_ae (ae_restrict_of_ae (hae_int.mono fun y hy ↦ ?_))
    dsimp only
    rw [ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hL, hR] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun y ↦ LiebThirring.oneBodyDensity_nonneg γ y)
    (integral_nonneg fun y ↦ integral_nonneg fun z ↦ sq_nonneg _)).mp h1

end HilbertSchmidtDensity

/-! ### Berezin–Lieb Trial Density Matrices -/

section BerezinLiebTrial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma quasiMeasurePreserving_snd_sub_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {proj : α → E} (hproj : Measurable proj) :
    QuasiMeasurePreserving (fun p : α × E ↦ p.2 - proj p.1)
      (μ.prod (volume : Measure E)) (volume : Measure E) := by
  have hm : Measurable (fun p : α × E ↦ p.2 - proj p.1) :=
    measurable_snd.sub (hproj.comp measurable_fst)
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have hzero (z : α) :
      (volume : Measure E) (Prod.mk z ⁻¹' ((fun p : α × E ↦ p.2 - proj p.1) ⁻¹' s)) = 0 := by
    change (volume : Measure E) ((fun y : E ↦ y - proj z) ⁻¹' s) = 0
    rwa [(measurePreserving_sub_right (volume : Measure E) (proj z)).measure_preimage
      hs.nullMeasurableSet]
  simp [hzero]

private lemma lintegral_prod_indicator_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hΩ_meas : MeasurableSet Ω)
    {proj : α → E} (hproj : Measurable proj)
    {φ : E → ℝ≥0∞} (hφ : AEMeasurable φ volume) :
    ∫⁻ p : α × E, Ω.indicator (fun w ↦ φ (p.2 - proj w)) p.1 ∂(μ.prod volume) =
      (∫⁻ y : E, φ y) * μ Ω := by
  have hmeas : AEMeasurable (fun p : α × E ↦
      Ω.indicator (fun w ↦ φ (p.2 - proj w)) p.1) (μ.prod volume) := by
    have hEq : (fun p : α × E ↦ Ω.indicator (fun w ↦ φ (p.2 - proj w)) p.1) =
        (Ω ×ˢ (Set.univ : Set E)).indicator (fun p : α × E ↦ φ (p.2 - proj p.1)) := by
      ext ⟨z, y⟩; by_cases hz : z ∈ Ω <;> simp [hz]
    rw [hEq]
    exact (hφ.comp_quasiMeasurePreserving (quasiMeasurePreserving_snd_sub_comp hproj)).indicator
      (hΩ_meas.prod MeasurableSet.univ)
  rw [lintegral_prod _ hmeas]
  have hinner (z : α) :
      (∫⁻ y : E, Ω.indicator (fun w ↦ φ (y - proj w)) z) =
        Ω.indicator (fun _ ↦ ∫⁻ y : E, φ y) z := by
    by_cases hz : z ∈ Ω
    · simp only [Set.indicator_of_mem hz]
      exact MeasureTheory.lintegral_sub_right_eq_self φ (proj z)
    · simp [hz]
  simp_rw [hinner]
  rw [lintegral_indicator hΩ_meas, setLIntegral_const, mul_comm]

private lemma memLp_berezinLiebKernel (g : Lp ℝ 2 (volume : Measure E))
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    MemLp (fun p : (E × E) × E ↦
      Ω.indicator (fun z ↦
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          star (coherentStateFun g z.1 z.2 p.2)) p.1) 2
      ((volume : Measure (E × E)).prod (volume : Measure E)) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let c2 : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))
  let f : (E × E) × E → ℂ := fun p ↦
    Ω.indicator (fun z ↦ (c : ℂ) * star (coherentStateFun g z.1 z.2 p.2)) p.1
  have hc_nn : 0 ≤ c := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hmeas_g : AEStronglyMeasurable (fun p : (E × E) × E ↦ ((g (p.2 - p.1.1) : ℝ) : ℂ))
      (volume.prod volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_snd_sub_comp measurable_fst))
  have hexp_cont : Continuous (fun p : (E × E) × E ↦
      Complex.exp (Complex.I * (⟪p.2, p.1.2⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_snd.inner (continuous_snd.comp continuous_fst))))
  have hcs_meas : AEStronglyMeasurable (fun p : (E × E) × E ↦
      (c : ℂ) * star (coherentStateFun g p.1.1 p.1.2 p.2)) (volume.prod volume) := by
    have heq : (fun p : (E × E) × E ↦ star (coherentStateFun g p.1.1 p.1.2 p.2)) =
        fun p ↦ star (Complex.exp (Complex.I * (⟪p.2, p.1.2⟫_ℝ : ℂ)) *
          ((g (p.2 - p.1.1) : ℝ) : ℂ)) :=
      funext fun p ↦ congrArg star (coherentStateFun_def g p.1.1 p.1.2 p.2)
    refine aestronglyMeasurable_const.mul ?_
    rw [heq]
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      (hexp_cont.aestronglyMeasurable.mul hmeas_g)
  have hf_meas : AEStronglyMeasurable f (volume.prod volume) := by
    have hEq : f = (Ω ×ˢ (Set.univ : Set E)).indicator
        (fun p : (E × E) × E ↦ (c : ℂ) * star (coherentStateFun g p.1.1 p.1.2 p.2)) := by
      ext ⟨z, y⟩; by_cases hz : z ∈ Ω <;> simp [f, hz]
    rw [hEq]
    exact hcs_meas.indicator (hΩ_meas.prod MeasurableSet.univ)
  rw [memLp_two_iff_integrable_sq_norm hf_meas]
  refine ⟨hf_meas.norm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun p : (E × E) × E ↦ ‖‖f p‖ ^ 2‖ₑ) = fun p ↦
      ENNReal.ofReal c2 * Ω.indicator (fun w ↦ ‖(g : E → ℝ) (p.2 - w.1)‖ₑ ^ 2) p.1 := by
    ext ⟨z, y⟩
    by_cases hz : z ∈ Ω
    · rw [Real.eNorm_eq_ofReal (sq_nonneg _), ← enorm_sq_eq_ofReal_norm_sq]
      dsimp only [f]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, enorm_sq_eq_ofReal_norm_sq,
        norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hc_nn,
        coherentStateFun_def, norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_real,
        mul_pow, ← c2pi_inv_dim_eq E, ENNReal.ofReal_mul hc2_nn, ← enorm_sq_eq_ofReal_norm_sq]
    · simp [f, hz]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod_indicator_sub hΩ_meas measurable_fst
      ((Lp.aestronglyMeasurable g).eNorm.pow_const 2),
    lintegral_enorm_sq_eq_ofReal_norm_sq g]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_fin)

private noncomputable def berezinLiebKernel (g : Lp ℝ 2 (volume : Measure E))
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    Lp ℂ 2 ((volume : Measure (E × E)).prod (volume : Measure E)) :=
  (memLp_berezinLiebKernel g hΩ_meas hΩ_fin).toLp _

/-- The single-spin Berezin–Lieb trial density matrix
$\gamma_{g, \Omega} = A_{g, \Omega}^* A_{g, \Omega}$ associated to a normalized real window
$g \in L^2(E; \mathbb{R})$ (`‖g‖ = 1`) and a measurable phase-space region
$\Omega \subset E \times E$ of finite measure (and `0` outside this domain). -/
noncomputable def berezinLiebOp (g : Lp ℝ 2 (volume : Measure E)) (Ω : Set (E × E)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) := by
  classical
  exact if h : ‖g‖ = 1 ∧ MeasurableSet Ω ∧ volume Ω < ∞ then
    let A := MeasureTheory.hilbertSchmidtIntegralCLM
      (berezinLiebKernel g h.right.left h.right.right)
    A.adjoint ∘L A
  else 0

private lemma berezinLiebKernel_ae (g : Lp ℝ 2 (volume : Measure E))
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    (berezinLiebKernel g hΩ_meas hΩ_fin : (E × E) × E → ℂ) =ᵐ[volume.prod volume] fun p ↦
      Ω.indicator (fun z ↦
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          star (coherentStateFun g z.1 z.2 p.2)) p.1 :=
  (memLp_berezinLiebKernel g hΩ_meas hΩ_fin).coeFn_toLp

private lemma berezinLiebKernel_norm_sq {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    ‖berezinLiebKernel g hΩ_meas hΩ_fin‖ ^ 2 =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω := by
  let K := berezinLiebKernel g hΩ_meas hΩ_fin
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let c2 : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))
  have hc_nn : 0 ≤ c := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hK_ae := berezinLiebKernel_ae g hΩ_meas hΩ_fin
  have h1 : ENNReal.ofReal (‖K‖ ^ 2) = ENNReal.ofReal c2 * volume Ω := by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq K]
    have hcongr : ∫⁻ p : (E × E) × E, ‖K p‖ₑ ^ 2 ∂(volume.prod volume) =
        ∫⁻ p : (E × E) × E,
          ENNReal.ofReal c2 * Ω.indicator (fun w ↦ ‖(g : E → ℝ) (p.2 - w.1)‖ₑ ^ 2) p.1
            ∂(volume.prod volume) := by
      refine lintegral_congr_ae (hK_ae.mono fun ⟨z, y⟩ hzy ↦ ?_)
      dsimp only at hzy ⊢; rw [hzy]
      by_cases hz : z ∈ Ω
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, enorm_sq_eq_ofReal_norm_sq,
          norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hc_nn,
          coherentStateFun_def, norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_real,
          mul_pow, ← c2pi_inv_dim_eq E, ENNReal.ofReal_mul hc2_nn, ← enorm_sq_eq_ofReal_norm_sq]
      · simp [hz]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_indicator_sub hΩ_meas measurable_fst
        ((Lp.aestronglyMeasurable g).eNorm.pow_const 2),
      lintegral_enorm_sq_eq_ofReal_norm_sq g, hg, one_pow, ENNReal.ofReal_one, one_mul]
  have hprod_nn : 0 ≤ c2 * volume.real Ω := mul_nonneg hc2_nn ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hΩ_fin.ne, ← ENNReal.ofReal_mul hc2_nn, ← Measure.real_def] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) hprod_nn).mp h1

private lemma berezinLiebOp_le_one {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    let A := MeasureTheory.hilbertSchmidtIntegralCLM (berezinLiebKernel g hΩ_meas hΩ_fin)
    A.adjoint ∘L A ≤ 1 := by
  let K := berezinLiebKernel g hΩ_meas hΩ_fin
  let A := MeasureTheory.hilbertSchmidtIntegralCLM K
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let c2 : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))
  have hK_ae := berezinLiebKernel_ae g hΩ_meas hΩ_fin
  have hc_nn : 0 ≤ c := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  change A.adjoint ∘L A ≤ 1
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have hsub : (1 - A.adjoint ∘L A) ψ = ψ - A.adjoint (A ψ) := rfl
  rw [hsub, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  have him : (⟪ψ, ψ⟫_ℂ - ⟪A ψ, A ψ⟫_ℂ).im = 0 := by
    have h1 : (⟪ψ, ψ⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) ψ
    have h2 : (⟪A ψ, A ψ⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) (A ψ)
    rw [Complex.sub_im, h1, h2, sub_self]
  refine ⟨Complex.ext (by simp) (by simpa using him.symm), ?_⟩
  change 0 ≤ (⟪ψ, ψ⟫_ℂ - ⟪A ψ, A ψ⟫_ℂ).re
  rw [Complex.sub_re, re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq, sub_nonneg]
  have hAψ : (A ψ : E × E → ℂ) =ᵐ[volume] fun z ↦
      Ω.indicator (fun w ↦ (c : ℂ) * ⟪coherentState g w.1 w.2, ψ⟫_ℂ) z := by
    filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K ψ,
      Measure.ae_ae_of_ae_prod hK_ae] with z h1 h2
    rw [h1]
    by_cases hz : z ∈ Ω
    · rw [Set.indicator_of_mem hz, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h2, coherentState_ae g z.1 z.2] with y hKy hcs
      rw [hKy, Set.indicator_of_mem hz, hcs, RCLike.inner_apply, ← RCLike.star_def]
      dsimp only [c]; ring
    · rw [Set.indicator_of_notMem hz]
      have hzero : (fun y : E ↦ K (z, y) * ψ y) =ᵐ[volume] fun _ ↦ 0 :=
        h2.mono fun y hKy ↦ by simp [K, hKy, hz]
      rw [integral_congr_ae hzero, integral_zero]
  have hnorm_le : ENNReal.ofReal (‖A ψ‖ ^ 2) ≤ ENNReal.ofReal (‖ψ‖ ^ 2) := by
    have hle_z : ∀ z : E × E,
        ‖Ω.indicator (fun w ↦ (c : ℂ) * ⟪coherentState g w.1 w.2, ψ⟫_ℂ) z‖ₑ ^ 2 ≤
        ENNReal.ofReal c2 * ‖⟪coherentState g z.1 z.2, ψ⟫_ℂ‖ₑ ^ 2 := by
      intro z
      by_cases hz : z ∈ Ω
      · rw [Set.indicator_of_mem hz, enorm_sq_eq_ofReal_norm_sq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hc_nn, mul_pow, ← c2pi_inv_dim_eq E, ENNReal.ofReal_mul hc2_nn,
          ← enorm_sq_eq_ofReal_norm_sq]
      · simp [hz]
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq (A ψ),
      ← lintegral_norm_sq_coherentState_inner_one hg ψ]
    calc ∫⁻ z : E × E, ‖(A ψ : E × E → ℂ) z‖ₑ ^ 2
        = ∫⁻ z : E × E, ‖Ω.indicator (fun w ↦ (c : ℂ) * ⟪coherentState g w.1 w.2, ψ⟫_ℂ) z‖ₑ ^ 2 :=
          lintegral_congr_ae (hAψ.mono fun z hz ↦ by dsimp only; rw [hz])
      _ ≤ ∫⁻ z : E × E, ENNReal.ofReal c2 * ‖⟪coherentState g z.1 z.2, ψ⟫_ℂ‖ₑ ^ 2 :=
          lintegral_mono hle_z
      _ = ENNReal.ofReal c2 * ∫⁻ x : E, ∫⁻ p : E, ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
            lintegral_prod _ ((((continuous_coherentState g).inner
              continuous_const).measurable.eNorm).pow_const 2).aemeasurable]
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hnorm_le

private lemma berezinLiebOp_oneBodyDensity (g : Lp ℝ 2 (volume : Measure E))
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    let A := MeasureTheory.hilbertSchmidtIntegralCLM (berezinLiebKernel g hΩ_meas hΩ_fin)
    LiebThirring.oneBodyDensity (A.adjoint ∘L A) =ᵐ[volume] fun y : E ↦
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * ∫ z in Ω, (g : E → ℝ) (y - z.1) ^ 2 := by
  let K := berezinLiebKernel g hΩ_meas hΩ_fin
  let A := MeasureTheory.hilbertSchmidtIntegralCLM K
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hρ_K : LiebThirring.oneBodyDensity (A.adjoint ∘L A) =ᵐ[volume]
      fun y : E ↦ ∫ z : E × E, ‖K (z, y)‖ ^ 2 :=
    (oneBodyDensity_adjoint_comp_hilbertSchmidtIntegralCLM (α := E × E) (μ := volume) K).2.2
  have hK_ae := berezinLiebKernel_ae g hΩ_meas hΩ_fin
  have hc_nn : 0 ≤ c := by positivity
  have hae_swap : ∀ᵐ y : E ∂volume, ∀ᵐ z : E × E ∂volume,
      K (z, y) = Ω.indicator (fun w ↦ (c : ℂ) * star (coherentStateFun g w.1 w.2 y)) z :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hK_ae)
  filter_upwards [hρ_K, hae_swap] with y hy hKy
  rw [hy]
  have hcongr : (fun z : E × E ↦ ‖K (z, y)‖ ^ 2) =ᵐ[volume]
      fun z ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        Ω.indicator (fun w ↦ (g : E → ℝ) (y - w.1) ^ 2) z := by
    filter_upwards [hKy] with z hz
    rw [hz]
    by_cases hmem : z ∈ Ω
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul, norm_star,
        Complex.norm_real, Real.norm_of_nonneg hc_nn, coherentStateFun_def, norm_mul,
        norm_exp_I_mul_real, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
        ← c2pi_inv_dim_eq E]
    · simp [hmem]
  rw [integral_congr_ae hcongr, integral_const_mul, integral_indicator hΩ_meas]

private lemma momentumOperator_adjoint_comp_eq
    {A AHat : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure (E × E))}
    (h : ∀ ψ, A ((Lp.bochnerPlancherelEquiv E ℂ).symm ψ) = AHat ψ) :
    LiebThirring.momentumOperator (A.adjoint ∘L A) = AHat.adjoint ∘L AHat := by
  let F := Lp.bochnerPlancherelEquiv E ℂ
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  have h1 : ⟪φ, LiebThirring.momentumOperator (A.adjoint ∘L A) ψ⟫_ℂ =
      ⟪F.symm φ, (A.adjoint ∘L A) (F.symm ψ)⟫_ℂ := by
    rw [LiebThirring.momentumOperator_apply]
    exact (congrArg (fun u ↦ ⟪u, F ((A.adjoint ∘L A) (F.symm ψ))⟫_ℂ)
      (F.apply_symm_apply φ)).symm.trans
      (F.inner_map_map (F.symm φ) ((A.adjoint ∘L A) (F.symm ψ)))
  have h2 : ⟪F.symm φ, (A.adjoint ∘L A) (F.symm ψ)⟫_ℂ = ⟪A (F.symm φ), A (F.symm ψ)⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right A (F.symm φ) (A (F.symm ψ))
  have h3 : ⟪φ, (AHat.adjoint ∘L AHat) ψ⟫_ℂ = ⟪AHat φ, AHat ψ⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right AHat φ (AHat ψ)
  exact h1.trans (h2.trans ((congrArg₂ (⟪·, ·⟫_ℂ) (h φ) (h ψ)).trans h3.symm))

private noncomputable def berezinLiebHatFun (g : Lp ℝ 2 (volume : Measure E))
    (Ω : Set (E × E)) (p : (E × E) × E) : ℂ :=
  Ω.indicator (fun z ↦
    (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      star (Complex.exp (-Complex.I * (⟪z.1, p.2 - z.2⟫_ℝ : ℂ)) *
        (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g) : E → ℂ) (p.2 - z.2))) p.1

private lemma memLp_berezinLiebHatFun (g : Lp ℝ 2 (volume : Measure E))
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    MemLp (berezinLiebHatFun g Ω) 2 ((volume : Measure (E × E)).prod (volume : Measure E)) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let c2 : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))
  let gHatLp : Lp ℂ 2 (volume : Measure E) := Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)
  have hc_nn : 0 ≤ c := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hexp_cont : Continuous (fun p : (E × E) × E ↦
      Complex.exp (-Complex.I * (⟪p.1.1, p.2 - p.1.2⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_fst).inner
        (continuous_snd.sub (continuous_snd.comp continuous_fst)))))
  have hgHat_meas : AEStronglyMeasurable (fun p : (E × E) × E ↦ (gHatLp : E → ℂ) (p.2 - p.1.2))
      (volume.prod volume) :=
    (Lp.aestronglyMeasurable gHatLp).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_snd_sub_comp measurable_snd)
  have hfHat_meas : AEStronglyMeasurable (berezinLiebHatFun g Ω) (volume.prod volume) := by
    have hEq : berezinLiebHatFun g Ω = (Ω ×ˢ (Set.univ : Set E)).indicator
        (fun p : (E × E) × E ↦ (c : ℂ) * star (Complex.exp (-Complex.I *
          (⟪p.1.1, p.2 - p.1.2⟫_ℝ : ℂ)) * (gHatLp : E → ℂ) (p.2 - p.1.2))) := by
      ext ⟨z, ξ⟩; by_cases hz : z ∈ Ω <;> simp [berezinLiebHatFun, gHatLp, c, hz]
    rw [hEq]
    exact (aestronglyMeasurable_const.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (hexp_cont.aestronglyMeasurable.mul hgHat_meas))).indicator
      (hΩ_meas.prod MeasurableSet.univ)
  rw [memLp_two_iff_integrable_sq_norm hfHat_meas]
  refine ⟨hfHat_meas.norm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun p : (E × E) × E ↦ ‖‖berezinLiebHatFun g Ω p‖ ^ 2‖ₑ) = fun p ↦
      ENNReal.ofReal c2 * Ω.indicator (fun z ↦ ‖(gHatLp : E → ℂ) (p.2 - z.2)‖ₑ ^ 2) p.1 := by
    ext ⟨z, ξ⟩
    by_cases hz : z ∈ Ω
    · rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      dsimp only [berezinLiebHatFun, gHatLp]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, norm_mul, norm_star, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hc_nn, norm_exp_neg_I_mul_real, one_mul, mul_pow,
        ← c2pi_inv_dim_eq E, ENNReal.ofReal_mul hc2_nn, ← enorm_sq_eq_ofReal_norm_sq]
    · simp [berezinLiebHatFun, hz]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod_indicator_sub hΩ_meas measurable_snd
      ((Lp.aestronglyMeasurable gHatLp).eNorm.pow_const 2),
    lintegral_enorm_sq_eq_ofReal_norm_sq gHatLp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_fin)

private lemma berezinLiebOp_apply_plancherel_symm (g : Lp ℝ 2 (volume : Measure E))
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞)
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    MeasureTheory.hilbertSchmidtIntegralCLM (berezinLiebKernel g hΩ_meas hΩ_fin)
        ((Lp.bochnerPlancherelEquiv E ℂ).symm ψ) =
      MeasureTheory.hilbertSchmidtIntegralCLM
        ((memLp_berezinLiebHatFun g hΩ_meas hΩ_fin).toLp (berezinLiebHatFun g Ω)) ψ := by
  let K := berezinLiebKernel g hΩ_meas hΩ_fin
  let KHat := (memLp_berezinLiebHatFun g hΩ_meas hΩ_fin).toLp (berezinLiebHatFun g Ω)
  let F := Lp.bochnerPlancherelEquiv E ℂ
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hK_ae := berezinLiebKernel_ae g hΩ_meas hΩ_fin
  have hKHat_ae : (KHat : (E × E) × E → ℂ) =ᵐ[volume.prod volume] berezinLiebHatFun g Ω :=
    (memLp_berezinLiebHatFun g hΩ_meas hΩ_fin).coeFn_toLp
  apply Lp.ext
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K (F.symm ψ),
    MeasureTheory.coeFn_hilbertSchmidtIntegralCLM KHat ψ,
    Measure.ae_ae_of_ae_prod hK_ae,
    Measure.ae_ae_of_ae_prod hKHat_ae] with z h1 h2 hKz hKHz
  rw [h1, h2]
  by_cases hz : z ∈ Ω
  · have hL : ∫ y : E, K (z, y) * (F.symm ψ) y =
        (c : ℂ) * ⟪coherentState g z.1 z.2, F.symm ψ⟫_ℂ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hKz, coherentState_ae g z.1 z.2] with y hKy hcs
      rw [hKy, Set.indicator_of_mem hz, hcs, RCLike.inner_apply, ← RCLike.star_def]
      dsimp only [c]; ring
    have hR : ∫ ξ : E, KHat (z, ξ) * ψ ξ =
        (c : ℂ) * ⟪F (coherentState g z.1 z.2), ψ⟫_ℂ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hKHz, bochnerPlancherel_coherentState_ae g z.1 z.2] with ξ hKH hFcs
      rw [hKH]
      dsimp only [berezinLiebHatFun, F, c]
      rw [Set.indicator_of_mem hz, hFcs, RCLike.inner_apply, ← RCLike.star_def]; ring
    rw [hL, hR]
    congr 1
    have hF := F.inner_map_map (coherentState g z.1 z.2) (F.symm ψ)
    have hψ : F (F.symm ψ) = ψ := F.apply_symm_apply ψ
    rw [hψ] at hF
    exact hF.symm
  · have hL0 : ∫ y : E, K (z, y) * (F.symm ψ) y = 0 := by
      have hzero : (fun y : E ↦ K (z, y) * (F.symm ψ) y) =ᵐ[volume] fun _ ↦ 0 :=
        hKz.mono fun y hKy ↦ by
          dsimp only [K]; rw [hKy, Set.indicator_of_notMem hz, zero_mul]
      rw [integral_congr_ae hzero, integral_zero]
    have hR0 : ∫ ξ : E, KHat (z, ξ) * ψ ξ = 0 := by
      have hzero : (fun ξ : E ↦ KHat (z, ξ) * ψ ξ) =ᵐ[volume] fun _ ↦ 0 :=
        hKHz.mono fun ξ hKH ↦ by
          dsimp only [KHat]
          rw [hKH]; simp only [berezinLiebHatFun, Set.indicator_of_notMem hz, zero_mul]
      rw [integral_congr_ae hzero, integral_zero]
    rw [hL0, hR0]

/-- Single-spin Berezin–Lieb trial operator properties: $0 \le \gamma_{g, \Omega} \le 1$, exact
trace $(2\pi)^{-d}\mathrm{vol}(\Omega)$, and exact convolved one-body density
$(2\pi)^{-d} \iint_\Omega g(y - x)^2\,dx\,dp$. -/
theorem berezinLiebOp_properties
    {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    let γ := berezinLiebOp g Ω
    0 ≤ γ ∧
    γ ≤ 1 ∧
    γ.nuclearENorm =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω) ∧
    (LiebThirring.oneBodyDensity γ =ᵐ[volume] fun y : E ↦
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * ∫ z in Ω, (g : E → ℝ) (y - z.1) ^ 2) := by
  let K := berezinLiebKernel g hΩ_meas hΩ_fin
  let A := MeasureTheory.hilbertSchmidtIntegralCLM K
  have hdef : berezinLiebOp g Ω = A.adjoint ∘L A := by
    unfold berezinLiebOp; dsimp only; exact dite_eq_left ⟨hg, hΩ_meas, hΩ_fin⟩
  dsimp only
  rw [hdef]
  have hres :=
    oneBodyDensity_adjoint_comp_hilbertSchmidtIntegralCLM (α := E × E) (μ := volume) K
  exact ⟨hres.1, berezinLiebOp_le_one hg hΩ_meas hΩ_fin,
    hres.2.1.trans (congrArg ENNReal.ofReal (berezinLiebKernel_norm_sq hg hΩ_meas hΩ_fin)),
    berezinLiebOp_oneBodyDensity g hΩ_meas hΩ_fin⟩

/-- Exact kinetic energy $\mathrm{Tr}(-\Delta\gamma_{g, \Omega})$ of the single-spin
Berezin–Lieb trial operator associated to a $W^{1,2}(E; \mathbb{R})$ window `u` with
`w12RealToL2 u = g` and `‖g‖ = 1`. -/
theorem berezinLiebOp_kineticEnergyENorm
    {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2) (hu : w12RealToL2 u = g)
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞)
    (hΩ_kin : IntegrableOn (fun z : E × E ↦ ‖z.2‖ ^ 2) Ω volume) :
    LiebThirring.kineticEnergyENorm (berezinLiebOp g Ω) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * (∫ z in Ω, ‖z.2‖ ^ 2) +
        (∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω)) := by
  let A := MeasureTheory.hilbertSchmidtIntegralCLM (berezinLiebKernel g hΩ_meas hΩ_fin)
  let KHat := (memLp_berezinLiebHatFun g hΩ_meas hΩ_fin).toLp (berezinLiebHatFun g Ω)
  let AHat := MeasureTheory.hilbertSchmidtIntegralCLM KHat
  let gHatLp : Lp ℂ 2 (volume : Measure E) := Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let c2 : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))
  have hc_nn : 0 ≤ c := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hdef : berezinLiebOp g Ω = A.adjoint ∘L A := by
    unfold berezinLiebOp; dsimp only; exact dite_eq_left ⟨hg, hΩ_meas, hΩ_fin⟩
  rw [hdef, LiebThirring.kineticEnergyENorm_def,
    momentumOperator_adjoint_comp_eq (berezinLiebOp_apply_plancherel_symm g hΩ_meas hΩ_fin)]
  have hKHat_ae : (KHat : (E × E) × E → ℂ) =ᵐ[volume.prod volume] berezinLiebHatFun g Ω :=
    (memLp_berezinLiebHatFun g hΩ_meas hΩ_fin).coeFn_toLp
  have hKHat2_int : Integrable (fun p : (E × E) × E ↦ ‖KHat p‖ ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable KHat)).mp (Lp.memLp KHat)
  have hρ_mom :=
    (oneBodyDensity_adjoint_comp_hilbertSchmidtIntegralCLM (α := E × E) (μ := volume) KHat).2.2
  have hae_swap := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hKHat_ae)
  have hintegrand_ae :
      (fun ξ : E ↦ ENNReal.ofReal (‖ξ‖ ^ 2) *
          ENNReal.ofReal (LiebThirring.oneBodyDensity (AHat.adjoint ∘L AHat) ξ)) =ᵐ[volume]
        fun ξ : E ↦ ENNReal.ofReal c2 * ∫⁻ z : E × E,
          Ω.indicator (fun w ↦
            ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(gHatLp : E → ℂ) (ξ - w.2)‖ₑ ^ 2) z := by
    filter_upwards [hρ_mom, hae_swap, hKHat2_int.prod_left_ae] with ξ hξ hKHξ hintξ
    rw [hξ, ofReal_integral_eq_lintegral_ofReal hintξ (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simp_rw [← enorm_sq_eq_ofReal_norm_sq (KHat _)]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcongr : (fun z : E × E ↦ ENNReal.ofReal (‖ξ‖ ^ 2) * ‖KHat (z, ξ)‖ₑ ^ 2) =ᵐ[volume]
        fun z ↦ ENNReal.ofReal c2 * Ω.indicator (fun w ↦
          ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(gHatLp : E → ℂ) (ξ - w.2)‖ₑ ^ 2) z := by
      filter_upwards [hKHξ] with z hz
      dsimp only [Prod.swap] at hz
      rw [hz]
      by_cases hmem : z ∈ Ω
      · dsimp only [berezinLiebHatFun, gHatLp]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          mul_left_comm (ENNReal.ofReal c2)]
        congr 1
        rw [enorm_sq_eq_ofReal_norm_sq, norm_mul, norm_star, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hc_nn, norm_exp_neg_I_mul_real, one_mul, mul_pow,
          ← c2pi_inv_dim_eq E, ENNReal.ofReal_mul hc2_nn, ← enorm_sq_eq_ofReal_norm_sq]
      · simp [berezinLiebHatFun, hmem]
    rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_congr_ae hintegrand_ae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hqmp_swap : QuasiMeasurePreserving (fun p : E × (E × E) ↦ p.1 - p.2.2)
      ((volume : Measure E).prod (volume : Measure (E × E))) (volume : Measure E) :=
    (quasiMeasurePreserving_snd_sub_comp measurable_snd).comp
      Measure.measurePreserving_swap.quasiMeasurePreserving
  have hmeas_swap : AEMeasurable (fun p : E × (E × E) ↦
      Ω.indicator (fun w ↦
        ENNReal.ofReal (‖p.1‖ ^ 2) * ‖(gHatLp : E → ℂ) (p.1 - w.2)‖ₑ ^ 2) p.2)
      (volume.prod volume) := by
    have hEq : (fun p : E × (E × E) ↦ Ω.indicator (fun w ↦
            ENNReal.ofReal (‖p.1‖ ^ 2) * ‖(gHatLp : E → ℂ) (p.1 - w.2)‖ₑ ^ 2) p.2) =
        ((Set.univ : Set E) ×ˢ Ω).indicator (fun p : E × (E × E) ↦
          ENNReal.ofReal (‖p.1‖ ^ 2) * ‖(gHatLp : E → ℂ) (p.1 - p.2.2)‖ₑ ^ 2) := by
      ext ⟨ξ, z⟩; by_cases hz : z ∈ Ω <;> simp [hz]
    rw [hEq]
    exact (((ENNReal.continuous_ofReal.measurable.comp
      ((continuous_fst.norm).pow 2).measurable).aemeasurable).mul
      (((Lp.aestronglyMeasurable gHatLp).eNorm.pow_const 2).comp_quasiMeasurePreserving
        hqmp_swap)).indicator (MeasurableSet.univ.prod hΩ_meas)
  rw [lintegral_lintegral_swap hmeas_swap]
  let D : ℝ := ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2
  have hinner_z (z : E × E) :
      (∫⁻ ξ : E, Ω.indicator (fun w ↦
          ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(gHatLp : E → ℂ) (ξ - w.2)‖ₑ ^ 2) z) =
        Ω.indicator (fun w ↦ ENNReal.ofReal (‖w.2‖ ^ 2 + D)) z := by
    by_cases hz : z ∈ Ω
    · simp only [Set.indicator_of_mem hz]
      have hneg := (Measure.measurePreserving_sub_left (volume : Measure E) z.2)
        |>.quasiMeasurePreserving.ae_eq_comp (norm_bochnerPlancherel_ofRealLp_neg_ae g)
      have hsym : (fun ξ : E ↦
          ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(gHatLp : E → ℂ) (ξ - z.2)‖ₑ ^ 2) =ᵐ[volume]
          fun ξ ↦ ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(gHatLp : E → ℂ) (z.2 - ξ)‖ₑ ^ 2 :=
        hneg.mono fun ξ hξ ↦ by
          dsimp only [Function.comp_apply, gHatLp] at hξ ⊢
          rw [show ξ - z.2 = -(z.2 - ξ) by abel,
            enorm_sq_eq_ofReal_norm_sq ((Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)) (-(z.2 - ξ))),
            hξ,
            ← enorm_sq_eq_ofReal_norm_sq ((Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)) (z.2 - ξ))]
      rw [lintegral_congr_ae hsym,
        show (fun ξ : E ↦ ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(gHatLp : E → ℂ) (z.2 - ξ)‖ₑ ^ 2) =
          fun ξ ↦ ENNReal.ofReal (‖ξ‖ ^ 2) *
            ‖(Lp.bochnerPlancherelEquiv E ℂ (ofRealLp (w12RealToL2 u)) : E → ℂ) (z.2 - ξ)‖ₑ ^ 2
          by simp only [gHatLp, hu],
        lintegral_norm_sq_mul_bochnerPlancherel_shift u z.2, hu, hg, one_pow, mul_one]
    · simp [hz]
  simp_rw [hinner_z]
  have hsum_int : IntegrableOn (fun w : E × E ↦ ‖w.2‖ ^ 2 + D) Ω volume :=
    hΩ_kin.add (integrableOn_const hΩ_fin.ne)
  rw [lintegral_indicator hΩ_meas,
    ← ofReal_integral_eq_lintegral_ofReal hsum_int
      (ae_of_all _ fun w ↦ add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)),
    integral_add hΩ_kin (integrableOn_const hΩ_fin.ne), setIntegral_const, smul_eq_mul,
    ← ENNReal.ofReal_mul hc2_nn]
  congr 1; dsimp only [c2, D]; ring

/-- The block-diagonal $q$-spin Berezin–Lieb trial density matrix
$\Gamma_{q, g, \Omega} = \sum_{\sigma \in \mathrm{Fin}\,q}
E_\sigma \gamma_{g, \Omega} S_\sigma$. -/
noncomputable def spinBerezinLiebOp (q : ℕ) (g : Lp ℝ 2 (volume : Measure E))
    (Ω : Set (E × E)) :
    Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q) :=
  ∑ σ : Fin q, spinEmbedCLM σ ∘L berezinLiebOp g Ω ∘L spinSliceCLM σ

/-- The diagonal blocks of `spinBerezinLiebOp q g Ω` are all equal to `berezinLiebOp g Ω`. -/
theorem spinDiagonalBlock_spinBerezinLiebOp (q : ℕ) (g : Lp ℝ 2 (volume : Measure E))
    (Ω : Set (E × E)) (σ : Fin q) :
    spinDiagonalBlock σ (spinBerezinLiebOp q g Ω) = berezinLiebOp g Ω := by
  ext f
  simp only [spinDiagonalBlock_def, spinBerezinLiebOp, ContinuousLinearMap.comp_apply,
    sum_apply, map_sum]
  rw [Finset.sum_eq_single σ]
  · rw [spinSliceCLM_spinEmbedCLM_self, spinSliceCLM_spinEmbedCLM_self]
  · intro τ _ hτ
    simp [spinSliceCLM_spinEmbedCLM_of_ne (Ne.symm hτ)]
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma sum_spinEmbed_comp_nonneg (q : ℕ)
    {T : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hT : 0 ≤ T) :
    0 ≤ ∑ σ : Fin q, spinEmbedCLM σ ∘L T ∘L spinSliceCLM σ := by
  have hT' := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have hsum : ⟪(∑ σ : Fin q, spinEmbedCLM σ ∘L T ∘L spinSliceCLM σ) ψ, ψ⟫_ℂ =
      ∑ σ : Fin q, ⟪T (spinSliceCLM σ ψ), spinSliceCLM σ ψ⟫_ℂ := by
    rw [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← adjoint_spinSliceCLM σ, ContinuousLinearMap.adjoint_inner_left]
  rw [hsum, map_sum, Complex.ofReal_sum]
  exact ⟨Finset.sum_congr rfl fun σ _ ↦ (hT' (spinSliceCLM σ ψ)).1,
    Finset.sum_nonneg fun σ _ ↦ (hT' (spinSliceCLM σ ψ)).2⟩

private lemma sum_spinEmbed_comp_le_one (q : ℕ)
    {T : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hT : T ≤ 1) :
    (∑ σ : Fin q, spinEmbedCLM σ ∘L T ∘L spinSliceCLM σ) ≤ 1 := by
  have hT' := (ContinuousLinearMap.isPositive_iff_complex (1 - T)).mp
    (ContinuousLinearMap.le_def.mp hT)
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have hG : ⟪(∑ σ : Fin q, spinEmbedCLM σ ∘L T ∘L spinSliceCLM σ) ψ, ψ⟫_ℂ =
      ∑ σ : Fin q, ⟪T (spinSliceCLM σ ψ), spinSliceCLM σ ψ⟫_ℂ := by
    rw [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← adjoint_spinSliceCLM σ, ContinuousLinearMap.adjoint_inner_left]
  have hsum : ⟪(1 - ∑ σ : Fin q, spinEmbedCLM σ ∘L T ∘L spinSliceCLM σ) ψ, ψ⟫_ℂ =
      ∑ σ : Fin q, ⟪(1 - T) (spinSliceCLM σ ψ), spinSliceCLM σ ψ⟫_ℂ := by
    have hsub1 : (1 - ∑ σ : Fin q, spinEmbedCLM σ ∘L T ∘L spinSliceCLM σ) ψ =
        ψ - (∑ σ : Fin q, spinEmbedCLM σ ∘L T ∘L spinSliceCLM σ) ψ := rfl
    rw [hsub1, inner_sub_left, inner_eq_sum_spinSliceCLM ψ ψ, hG, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsub2 : (1 - T) (spinSliceCLM σ ψ) = spinSliceCLM σ ψ - T (spinSliceCLM σ ψ) := rfl
    rw [hsub2, inner_sub_left]
  rw [hsum, map_sum, Complex.ofReal_sum]
  exact ⟨Finset.sum_congr rfl fun σ _ ↦ (hT' (spinSliceCLM σ ψ)).1,
    Finset.sum_nonneg fun σ _ ↦ (hT' (spinSliceCLM σ ψ)).2⟩

/-- **Berezin–Lieb $q$-spin trial density matrix theorem**: for every $q \in \mathbb{N}$,
normalized window $g \in L^2(E; \mathbb{R})$ represented by $u \in W^{1,2}(E; \mathbb{R})$, and
measurable $\Omega \subset E \times E$ of finite volume with integrable $\|p\|^2$ on $\Omega$,
`spinBerezinLiebOp q g Ω` is an admissible $q$-spin density matrix with exact trace, one-body
density, and non-relativistic kinetic energy. -/
theorem spinBerezinLiebOp_admissible (q : ℕ)
    {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2) (hu : w12RealToL2 u = g)
    {Ω : Set (E × E)} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞)
    (hΩ_kin : IntegrableOn (fun z : E × E ↦ ‖z.2‖ ^ 2) Ω volume) :
    let Γ := spinBerezinLiebOp q g Ω
    IsAdmissibleDensityMatrix Γ ∧
    Γ.nuclearENorm.toReal =
      (q : ℝ) * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω) ∧
    (spinOneBodyDensity Γ =ᵐ[volume] fun y : E ↦
      (q : ℝ) * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ z in Ω, (g : E → ℝ) (y - z.1) ^ 2)) ∧
    spinKineticEnergy Γ =
      (q : ℝ) * ((1 / 2 : ℝ) * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
          ∫ z in Ω, ‖z.2‖ ^ 2) +
        ((1 / 2 : ℝ) * ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω)) := by
  intro Γ
  obtain ⟨hpos0, hle0, htr0, hρ0⟩ := berezinLiebOp_properties hg hΩ_meas hΩ_fin
  have hkin0 := berezinLiebOp_kineticEnergyENorm hg u hu hΩ_meas hΩ_fin hΩ_kin
  have hΓ_pos : 0 ≤ Γ := sum_spinEmbed_comp_nonneg q hpos0
  have hΓ_le : Γ ≤ 1 := sum_spinEmbed_comp_le_one q hle0
  have hΓ_tr_fin : Γ.nuclearENorm ≠ ∞ := by
    have hle_sum : Γ.nuclearENorm ≤
        ∑ σ : Fin q, (spinEmbedCLM σ ∘L berezinLiebOp g Ω ∘L spinSliceCLM σ).nuclearENorm := by
      dsimp [Γ, spinBerezinLiebOp]
      exact ContinuousLinearMap.nuclearENorm_sum_le _ _
    have hfin_each (σ : Fin q) :
        (spinEmbedCLM σ ∘L berezinLiebOp g Ω ∘L spinSliceCLM σ).nuclearENorm < ⊤ := by
      calc (spinEmbedCLM σ ∘L berezinLiebOp g Ω ∘L spinSliceCLM σ).nuclearENorm
          ≤ ‖spinEmbedCLM (E := E) σ‖ₑ * (berezinLiebOp g Ω).nuclearENorm *
              ‖spinSliceCLM (E := E) σ‖ₑ :=
            ContinuousLinearMap.nuclearENorm_comp_comp_le _ _ _
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_ne_top.lt_top
            (htr0 ▸ ENNReal.ofReal_lt_top)) eNorm_ne_top.lt_top
    exact (hle_sum.trans_lt (ENNReal.sum_lt_top.mpr fun σ _ ↦ hfin_each σ)).ne
  have htr_nn : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω :=
    mul_nonneg (by positivity) MeasureTheory.measureReal_nonneg
  have hΓ_tr : Γ.nuclearENorm.toReal =
      (q : ℝ) * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω) := by
    rw [nuclearENorm_eq_sum_spinDiagonalBlock hΓ_pos hΓ_tr_fin]
    dsimp only [Γ]
    simp_rw [spinDiagonalBlock_spinBerezinLiebOp, htr0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal htr_nn]
  have hΓ_kin_enorm : spinKineticEnergyENorm Γ =
      ENNReal.ofReal ((q : ℝ) * ((1 / 2 : ℝ) * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
          ∫ z in Ω, ‖z.2‖ ^ 2) +
        ((1 / 2 : ℝ) * ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω))) := by
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [spinKineticEnergyENorm_def]
    dsimp only [Γ]
    simp_rw [spinDiagonalBlock_spinBerezinLiebOp, hkin0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg q), hhalf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  have hΓ_kin_fin : spinKineticEnergyENorm Γ ≠ ∞ := by
    rw [hΓ_kin_enorm]; exact ENNReal.ofReal_ne_top
  have hΓ_adm : IsAdmissibleDensityMatrix Γ :=
    (isAdmissibleDensityMatrix_iff Γ).mpr ⟨hΓ_pos, hΓ_le, hΓ_tr_fin, hΓ_kin_fin⟩
  have hΓ_ρ : spinOneBodyDensity Γ =ᵐ[volume] fun y : E ↦
      (q : ℝ) * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ z in Ω, (g : E → ℝ) (y - z.1) ^ 2) := by
    have hsum_ae : ∀ᵐ y : E ∂volume,
        ∀ σ : Fin q, LiebThirring.oneBodyDensity (spinDiagonalBlock σ Γ) y =
          (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
            ∫ z in Ω, (g : E → ℝ) (y - z.1) ^ 2 :=
      ae_all_iff.mpr fun σ ↦ by rw [spinDiagonalBlock_spinBerezinLiebOp]; exact hρ0
    filter_upwards [hsum_ae] with y hy
    rw [spinOneBodyDensity_def]
    simp_rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hΓ_kin : spinKineticEnergy Γ =
      (q : ℝ) * ((1 / 2 : ℝ) * ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
          ∫ z in Ω, ‖z.2‖ ^ 2) +
        ((1 / 2 : ℝ) * ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω)) := by
    rw [spinKineticEnergy_def, hΓ_kin_enorm, ENNReal.toReal_ofReal]
    exact mul_nonneg (Nat.cast_nonneg q)
      (add_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))
        (mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
          (mul_nonneg (by positivity) MeasureTheory.measureReal_nonneg)))
  exact ⟨hΓ_adm, hΓ_tr, hΓ_ρ, hΓ_kin⟩

end BerezinLiebTrial

/-! ### Three-Dimensional Radial-Window Specialization -/

section RadialWindow

private lemma setIntegral_scaledRadialWindowLp_sub_sq {ℓ : ℝ} (hℓ : 0 < ℓ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ z in Ω, (scaledRadialWindowLp ℓ hℓ : EuclideanSpace ℝ (Fin 3) → ℝ) (y - z.1) ^ 2 =
      ∫ z in Ω, PotentialTheory.scaledRadialWindow ℓ (y - z.1) ^ 2 := by
  have hqmp : QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ y - z.1)
      volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin 3))) y)
      |>.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_fst
  exact integral_congr_ae (ae_restrict_of_ae
    ((hqmp.ae_eq_comp (scaledRadialWindowLp_ae ℓ hℓ)).mono fun z hz ↦ by
      dsimp only [Function.comp_apply] at hz ⊢; rw [hz]))

/-- Specialization of `berezinLiebOp_properties` and `berezinLiebOp_kineticEnergyENorm` to
$E = \mathbb{R}^3$ and the normalized $C_c^1$ radial window `scaledRadialWindowLp ℓ hℓ` with
Dirichlet energy $11 / \ell^2$. -/
theorem berezinLiebOp_scaledRadialWindow_properties {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞)
    (hΩ_kin : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖z.2‖ ^ 2) Ω volume) :
    let γ := berezinLiebOp (scaledRadialWindowLp ℓ hℓ) Ω
    0 ≤ γ ∧
    γ ≤ 1 ∧
    γ.nuclearENorm = ENNReal.ofReal ((2 * Real.pi) ^ (-3 : ℝ) * volume.real Ω) ∧
    (LiebThirring.oneBodyDensity γ =ᵐ[volume] fun y : EuclideanSpace ℝ (Fin 3) ↦
      (2 * Real.pi) ^ (-3 : ℝ) *
        ∫ z in Ω, PotentialTheory.scaledRadialWindow ℓ (y - z.1) ^ 2) ∧
    LiebThirring.kineticEnergyENorm γ =
      ENNReal.ofReal ((2 * Real.pi) ^ (-3 : ℝ) * (∫ z in Ω, ‖z.2‖ ^ 2) +
        (11 / ℓ ^ 2) * ((2 * Real.pi) ^ (-3 : ℝ) * volume.real Ω)) := by
  obtain ⟨u, hu, hgrad⟩ := exists_w1p_scaledRadialWindow hℓ
  obtain ⟨hpos, hle, htr, hρ⟩ :=
    berezinLiebOp_properties (norm_scaledRadialWindowLp ℓ hℓ) hΩ_meas hΩ_fin
  have hkin := berezinLiebOp_kineticEnergyENorm (norm_scaledRadialWindowLp ℓ hℓ)
    u hu hΩ_meas hΩ_fin hΩ_kin
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hfinrank] at htr hρ hkin
  simp only [Nat.cast_ofNat] at htr hρ hkin
  rw [hgrad] at hkin
  refine ⟨hpos, hle, htr, ?_, hkin⟩
  filter_upwards [hρ] with y hy
  rw [hy, setIntegral_scaledRadialWindowLp_sub_sq hℓ Ω y]

/-- Specialization of `spinBerezinLiebOp_admissible` to $E = \mathbb{R}^3$ and the normalized
$C_c^1$ radial window `scaledRadialWindowLp ℓ hℓ`. -/
theorem spinBerezinLiebOp_scaledRadialWindow_admissible (q : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞)
    (hΩ_kin : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖z.2‖ ^ 2) Ω volume) :
    let Γ := spinBerezinLiebOp q (scaledRadialWindowLp ℓ hℓ) Ω
    IsAdmissibleDensityMatrix Γ ∧
    Γ.nuclearENorm.toReal = (q : ℝ) * ((2 * Real.pi) ^ (-3 : ℝ) * volume.real Ω) ∧
    (spinOneBodyDensity Γ =ᵐ[volume] fun y : EuclideanSpace ℝ (Fin 3) ↦
      (q : ℝ) * ((2 * Real.pi) ^ (-3 : ℝ) *
        ∫ z in Ω, PotentialTheory.scaledRadialWindow ℓ (y - z.1) ^ 2)) ∧
    spinKineticEnergy Γ =
      (q : ℝ) * ((1 / 2 : ℝ) * ((2 * Real.pi) ^ (-3 : ℝ) * ∫ z in Ω, ‖z.2‖ ^ 2) +
        (11 / (2 * ℓ ^ 2)) * ((2 * Real.pi) ^ (-3 : ℝ) * volume.real Ω)) := by
  obtain ⟨u, hu, hgrad⟩ := exists_w1p_scaledRadialWindow hℓ
  obtain ⟨hadm, htr, hρ, hkin⟩ := spinBerezinLiebOp_admissible q
    (norm_scaledRadialWindowLp ℓ hℓ) u hu hΩ_meas hΩ_fin hΩ_kin
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hfinrank] at htr hρ hkin
  simp only [Nat.cast_ofNat] at htr hρ hkin
  rw [hgrad] at hkin
  refine ⟨hadm, htr, ?_, ?_⟩
  · filter_upwards [hρ] with y hy
    rw [hy, setIntegral_scaledRadialWindowLp_sub_sq hℓ Ω y]
  · rw [hkin]; ring

end RadialWindow

section SpinNonIdempotency

private lemma nuclearENorm_eq_comp_one_sub_add_comp_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA_pos : 0 ≤ A) (hA_le : A ≤ 1) (hA_tr : A.nuclearENorm ≠ ∞) :
    A.nuclearENorm.toReal =
      (A ∘L (1 - A)).nuclearENorm.toReal + (A ∘L A).nuclearENorm.toReal := by
  have hA1_pos : 0 ≤ A ∘L (1 - A) := LiebThirring.comp_one_sub_nonneg hA_pos hA_le
  have hA1_tr : (A ∘L (1 - A)).nuclearENorm < ⊤ :=
    (LiebThirring.nuclearENorm_comp_one_sub_le hA_pos hA_le).trans_lt hA_tr.lt_top
  have hA2_pos : 0 ≤ A ∘L A := isPositive_comp_self hA_pos
  have hA2_le : A ∘L A ≤ A := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro ψ
    have h1 : A - A ∘L A = A ∘L (1 - A) := by
      ext x; simp [ContinuousLinearMap.comp_apply]
    rw [h1]
    exact (ContinuousLinearMap.isPositive_iff_complex _).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hA1_pos) ψ
  have hA2_tr : (A ∘L A).nuclearENorm < ⊤ :=
    (ContinuousLinearMap.nuclearENorm_le_of_nonneg_of_le hA2_pos hA2_le).trans_lt hA_tr.lt_top
  have hmem1 : A ∘L (1 - A) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact hA1_tr
  have hmem2 : A ∘L A ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact hA2_tr
  have hadd_op : A = A ∘L (1 - A) + A ∘L A := by
    ext x; simp [ContinuousLinearMap.comp_apply]
  rw [← PaperLib.ContinuousLinearMap.re_operatorTrace_eq_nuclearENorm_of_isPositive
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_pos) hA_tr.lt_top,
    ← PaperLib.ContinuousLinearMap.re_operatorTrace_eq_nuclearENorm_of_isPositive
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hA1_pos) hA1_tr,
    ← PaperLib.ContinuousLinearMap.re_operatorTrace_eq_nuclearENorm_of_isPositive
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hA2_pos) hA2_tr]
  have htr_add : (A ∘L (1 - A) + A ∘L A).operatorTrace =
      (A ∘L (1 - A)).operatorTrace + (A ∘L A).operatorTrace := by
    have hsub := PaperLib.ContinuousLinearMap.operatorTrace_sub_of_mem_traceClass
      (S := A ∘L (1 - A) + A ∘L A) (T := A ∘L A)
      (Submodule.add_mem _ hmem1 hmem2) hmem2
    rw [add_sub_cancel_right] at hsub
    linear_combination -hsub
  conv_lhs => rw [hadd_op]
  rw [htr_add, map_add]

private lemma spinDiagonalBlock_comp_self_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : ℕ} (σ : Fin q)
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) :
    spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ ≤ spinDiagonalBlock σ (γ ∘L γ) := by
  have hsym_γ (u v : Lp ℂ 2 (spinMeasure E q)) : ⟪γ u, v⟫_ℂ = ⟪u, γ v⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hγ_pos).isSymmetric u v
  have hsym_d (u v : Lp ℂ 2 (volume : Measure E)) :
      ⟪spinDiagonalBlock σ γ u, v⟫_ℂ = ⟪u, spinDiagonalBlock σ γ v⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (spinDiagonalBlock_nonneg σ hγ_pos)).isSymmetric u v
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro f
  have hl : ⟪(spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ) f, f⟫_ℂ =
      ⟪spinSliceCLM σ (γ (spinEmbedCLM σ f)), spinSliceCLM σ (γ (spinEmbedCLM σ f))⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, hsym_d (spinDiagonalBlock σ γ f) f,
      spinDiagonalBlock_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hr : ⟪spinDiagonalBlock σ (γ ∘L γ) f, f⟫_ℂ =
      ⟪γ (spinEmbedCLM σ f), γ (spinEmbedCLM σ f)⟫_ℂ := by
    rw [spinDiagonalBlock_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← adjoint_spinEmbedCLM σ, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, hsym_γ (γ (spinEmbedCLM σ f)) (spinEmbedCLM σ f)]
  have hn1 : ⟪γ (spinEmbedCLM σ f), γ (spinEmbedCLM σ f)⟫_ℂ =
      ((‖γ (spinEmbedCLM σ f)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_pow]
    rfl
  have hn2 : ⟪spinSliceCLM σ (γ (spinEmbedCLM σ f)),
      spinSliceCLM σ (γ (spinEmbedCLM σ f))⟫_ℂ =
      ((‖spinSliceCLM σ (γ (spinEmbedCLM σ f))‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_pow]
    rfl
  have hval : ⟪(spinDiagonalBlock σ (γ ∘L γ) -
      spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ) f, f⟫_ℂ =
      (((‖γ (spinEmbedCLM σ f)‖ ^ 2 -
        ‖spinSliceCLM σ (γ (spinEmbedCLM σ f))‖ ^ 2 : ℝ) : ℂ)) := by
    have hsub_app : (spinDiagonalBlock σ (γ ∘L γ) -
        spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ) f =
        spinDiagonalBlock σ (γ ∘L γ) f -
          (spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ) f := rfl
    have h1 := inner_sub_left (𝕜 := ℂ) (spinDiagonalBlock σ (γ ∘L γ) f)
      ((spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ) f) f
    have h2 : ⟪spinDiagonalBlock σ (γ ∘L γ) f, f⟫_ℂ =
        ((‖γ (spinEmbedCLM σ f)‖ ^ 2 : ℝ) : ℂ) := hr.trans hn1
    have h3 : ⟪(spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ) f, f⟫_ℂ =
        ((‖spinSliceCLM σ (γ (spinEmbedCLM σ f))‖ ^ 2 : ℝ) : ℂ) := hl.trans hn2
    exact (congrArg (fun u ↦ ⟪u, f⟫_ℂ) hsub_app).trans
      (h1.trans ((congrArg₂ (· - ·) h2 h3).trans (Complex.ofReal_sub _ _).symm))
  rw [hval]
  have hle_n : ‖spinSliceCLM σ (γ (spinEmbedCLM σ f))‖ ≤ ‖γ (spinEmbedCLM σ f)‖ := by
    calc ‖spinSliceCLM σ (γ (spinEmbedCLM σ f))‖
        ≤ ‖spinSliceCLM (E := E) σ‖ * ‖γ (spinEmbedCLM σ f)‖ := (spinSliceCLM σ).le_opNorm _
      _ ≤ 1 * ‖γ (spinEmbedCLM σ f)‖ :=
          mul_le_mul_of_nonneg_right (norm_spinSliceCLM_le_one (E := E) σ) (norm_nonneg _)
      _ = ‖γ (spinEmbedCLM σ f)‖ := one_mul _
  refine ⟨by norm_cast, ?_⟩
  change 0 ≤ (((‖γ (spinEmbedCLM σ f)‖ ^ 2 -
    ‖spinSliceCLM σ (γ (spinEmbedCLM σ f))‖ ^ 2 : ℝ) : ℂ)).re
  rw [Complex.ofReal_re, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) hle_n 2

/-- **Spin-$q$ non-idempotency diagonal reduction**: for any $q$-spin density matrix
$0 \le \gamma \le 1$ with finite trace on $L^2(E \times \mathrm{Fin}\,q; \mathbb{C})$,
$$\mathrm{Tr}(\gamma(1 - \gamma))
  \le \sum_{\sigma \in \mathrm{Fin}\,q}
    \mathrm{Tr}(\gamma_{\sigma\sigma}(1 - \gamma_{\sigma\sigma})).$$ -/
theorem spin_nonIdempotency_le_sum_diagonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    (γ ∘L (1 - γ)).nuclearENorm.toReal ≤
      ∑ σ : Fin q,
        (spinDiagonalBlock σ γ ∘L (1 - spinDiagonalBlock σ γ)).nuclearENorm.toReal := by
  have hdiag_pos (σ : Fin q) : 0 ≤ spinDiagonalBlock σ γ := spinDiagonalBlock_nonneg σ hγ_pos
  have hdiag_le (σ : Fin q) : spinDiagonalBlock σ γ ≤ 1 := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro f
    have hinner : ⟪(1 - spinDiagonalBlock σ γ) f, f⟫_ℂ =
        ⟪(1 - γ) (spinEmbedCLM σ f), spinEmbedCLM σ f⟫_ℂ := by
      have hsub1 : (1 - spinDiagonalBlock σ γ) f = f - spinDiagonalBlock σ γ f := rfl
      have hsub2 : (1 - γ) (spinEmbedCLM σ f) =
          spinEmbedCLM σ f - γ (spinEmbedCLM σ f) := rfl
      rw [hsub1, hsub2, inner_sub_left, inner_sub_left, spinDiagonalBlock_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← adjoint_spinEmbedCLM σ, ContinuousLinearMap.adjoint_inner_left]
      congr 1
      have hnorm := norm_spinEmbedCLM_apply σ f
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]
    rw [hinner]
    exact (ContinuousLinearMap.isPositive_iff_complex (1 - γ)).mp
      (ContinuousLinearMap.le_def.mp hγ_le) _
  have hdiag_tr (σ : Fin q) : (spinDiagonalBlock σ γ).nuclearENorm ≠ ∞ :=
    ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
  have hγ2_pos : 0 ≤ γ ∘L γ := isPositive_comp_self hγ_pos
  have hγ2_le : γ ∘L γ ≤ γ := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro ψ
    have h1 : γ - γ ∘L γ = γ ∘L (1 - γ) := by
      ext x; simp [ContinuousLinearMap.comp_apply]
    rw [h1]
    exact (ContinuousLinearMap.isPositive_iff_complex _).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (LiebThirring.comp_one_sub_nonneg hγ_pos hγ_le)) ψ
  have hγ2_tr : (γ ∘L γ).nuclearENorm ≠ ∞ :=
    ((ContinuousLinearMap.nuclearENorm_le_of_nonneg_of_le hγ2_pos hγ2_le).trans_lt hγ_tr.lt_top).ne
  have hsq_le (σ : Fin q) :
      (spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ).nuclearENorm.toReal ≤
        (spinDiagonalBlock σ (γ ∘L γ)).nuclearENorm.toReal :=
    ENNReal.toReal_mono
      ((nuclearENorm_spinDiagonalBlock_le σ (γ ∘L γ)).trans_lt hγ2_tr.lt_top).ne
      (ContinuousLinearMap.nuclearENorm_le_of_nonneg_of_le
        (isPositive_comp_self (hdiag_pos σ)) (spinDiagonalBlock_comp_self_le σ hγ_pos))
  have hsum_tr : γ.nuclearENorm.toReal =
      ∑ σ : Fin q, (spinDiagonalBlock σ γ).nuclearENorm.toReal := by
    rw [nuclearENorm_eq_sum_spinDiagonalBlock hγ_pos hγ_tr,
      ENNReal.toReal_sum fun σ _ ↦ hdiag_tr σ]
  have hsum_tr2 : (γ ∘L γ).nuclearENorm.toReal =
      ∑ σ : Fin q, (spinDiagonalBlock σ (γ ∘L γ)).nuclearENorm.toReal := by
    rw [nuclearENorm_eq_sum_spinDiagonalBlock hγ2_pos hγ2_tr,
      ENNReal.toReal_sum fun σ _ ↦
        ((nuclearENorm_spinDiagonalBlock_le σ (γ ∘L γ)).trans_lt hγ2_tr.lt_top).ne]
  have hsplit_all := nuclearENorm_eq_comp_one_sub_add_comp_self hγ_pos hγ_le hγ_tr
  have hsplit_sum : ∑ σ : Fin q, (spinDiagonalBlock σ γ).nuclearENorm.toReal =
      (∑ σ : Fin q, (spinDiagonalBlock σ γ ∘L (1 - spinDiagonalBlock σ γ)).nuclearENorm.toReal) +
      ∑ σ : Fin q, (spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ).nuclearENorm.toReal := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦
      nuclearENorm_eq_comp_one_sub_add_comp_self (hdiag_pos σ) (hdiag_le σ) (hdiag_tr σ)
  have hsum_sq_le :
      ∑ σ : Fin q, (spinDiagonalBlock σ γ ∘L spinDiagonalBlock σ γ).nuclearENorm.toReal ≤
      (γ ∘L γ).nuclearENorm.toReal := by
    rw [hsum_tr2]; exact Finset.sum_le_sum fun σ _ ↦ hsq_le σ
  linarith

end SpinNonIdempotency

end PaperLib.Spectral

end
