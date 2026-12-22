/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.HartreeFockMuller

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Rank Hartree–Fock Energy Expansion

This module proves the exact quadratic expansion of the fermionic Hartree–Fock energy functional
$\mathcal{E}_Z^{\mathrm{HF}}(\gamma)$ on any finite-rank positive density matrix
$$\gamma = \sum_{k=0}^{M-1} \lambda_k |\varphi_k\rangle\langle\varphi_k|$$
built from orthonormal $W^{1,2}$ spin-orbitals $\varphi_0, \dots, \varphi_{M-1}$ with nonnegative
occupation numbers $\lambda_k \ge 0$, together with the $W^{1,2}$ integrability of pairwise direct
and exchange Coulomb integrands and admissibility criteria for finite-rank density matrices.

## Main declarations

* `PaperLib.LiebThirring.integrable_coulomb_pair_w12`,
  `PaperLib.LiebThirring.integrable_exchange_pair_w12`: joint integrability of pairwise direct
  and exchange Coulomb integrands for $W^{1,2}$ spin-orbitals via the Hardy inequality.
* `PaperLib.LiebThirring.isAdmissibleDensityMatrix_sum_rankOne`,
  `PaperLib.LiebThirring.spinKineticEnergy_sum_rankOne`: admissibility and exact kinetic energy
  formula for finite-rank combinations $\sum_k \lambda_k |\varphi_k\rangle\langle\varphi_k|$.
* `PaperLib.LiebThirring.hartreeFockEnergy_sum_rankOne`: exact quadratic expansion of
  $\mathcal{E}_Z^{\mathrm{HF}}(\sum_k \lambda_k |\varphi_k\rangle\langle\varphi_k|)$.

## References

* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  457–459.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
open LiebThirring

namespace PaperLib.LiebThirring

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private lemma aestronglyMeasurable_spinMeasure {q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : SpinSpace R3 q → E}
    (hf : ∀ σ : Fin q, AEStronglyMeasurable (fun x : R3 ↦ f (x, σ)) volume) :
    AEStronglyMeasurable f (spinMeasure R3 q) := by
  have hpiece (σ : Fin q) : AEStronglyMeasurable
      (fun p : SpinSpace R3 q ↦ if p.2 = σ then f (p.1, σ) else (0 : E))
      (spinMeasure R3 q) := by
    have hg : AEStronglyMeasurable (fun p : SpinSpace R3 q ↦ f (p.1, σ)) (spinMeasure R3 q) := by
      rw [spinMeasure_def]
      exact (hf σ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hmeas_set : MeasurableSet {p : SpinSpace R3 q | p.2 = σ} :=
      (measurableSet_singleton σ).preimage measurable_snd
    exact (hg.indicator hmeas_set).congr (ae_of_all _ fun p ↦ by simp [Set.indicator])
  have hsum : ∀ S : Finset (Fin q), AEStronglyMeasurable
      (fun p : SpinSpace R3 q ↦ ∑ σ ∈ S, if p.2 = σ then f (p.1, σ) else (0 : E))
      (spinMeasure R3 q) := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => simpa using aestronglyMeasurable_const
    | cons σ S hσ ih =>
      exact ((hpiece σ).add ih).congr
        (ae_of_all _ fun p ↦ by simp only [Finset.sum_cons, Pi.add_apply])
  refine (hsum Finset.univ).congr (ae_of_all _ fun p ↦ ?_)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma integrable_spinMeasure_of_forall {q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : SpinSpace R3 q → E} (hf : ∀ σ : Fin q, Integrable (fun x : R3 ↦ f (x, σ)) volume) :
    Integrable f (spinMeasure R3 q) := by
  have hmeas : AEStronglyMeasurable f (spinMeasure R3 q) :=
    aestronglyMeasurable_spinMeasure fun σ ↦ (hf σ).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  change (∫⁻ p, ‖f p‖ₑ ∂spinMeasure R3 q) < ∞
  rw [lintegral_spinMeasure _ hmeas.eNorm]
  exact ENNReal.sum_lt_top.mpr fun σ _ ↦ (hf σ).hasFiniteIntegral

private lemma ae_ofReal_oneBodyDensity_eq_finsetSum {M : ℕ}
    {γ₀ : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hγ₀_pos : 0 ≤ γ₀) (hγ₀_tr : γ₀.nuclearENorm ≠ ∞)
    {g : Fin M → Lp ℂ 2 (volume : Measure R3)} {lam : Fin M → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k)
    (hquad : ∀ f, (⟪f, γ₀ f⟫_ℂ).re = ∑ k : Fin M, lam k * ‖⟪g k, f⟫_ℂ‖ ^ 2) :
    (fun x : R3 ↦ ENNReal.ofReal (oneBodyDensity γ₀ x)) =ᵐ[volume]
      fun x : R3 ↦ ∑ k : Fin M, ENNReal.ofReal (lam k) * ‖g k x‖ₑ ^ 2 := by
  obtain ⟨φ, μ, hμ_nn, hφ_norm, -, hφ_orth, -, -, -, hφ_quad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ₀_pos hγ₀_tr
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure R3))
  have hm_lhs : AEMeasurable (fun x : R3 ↦ ENNReal.ofReal (oneBodyDensity γ₀ x)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (integrable_oneBodyDensity hγ₀_pos hγ₀_tr).aestronglyMeasurable.aemeasurable
  have hm_rhs : AEMeasurable (fun x : R3 ↦ ∑ k : Fin M, ENNReal.ofReal (lam k) * ‖g k x‖ₑ ^ 2)
      volume :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      ((Lp.aestronglyMeasurable (g k)).eNorm.pow_const 2).const_mul _
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hm_lhs hm_rhs fun A hA _ ↦ ?_
  let ind (f : Lp ℂ 2 (volume : Measure R3)) : Lp ℂ 2 (volume : Measure R3) :=
    ((Lp.memLp f).indicator hA.nullMeasurableSet).toLp (A.indicator f)
  have hind_norm (f : Lp ℂ 2 (volume : Measure R3)) :
      ENNReal.ofReal (‖ind f‖ ^ 2) = ∫⁻ x in A, ‖f x‖ₑ ^ 2 := by
    have h1 : RCLike.re ⟪ind f, ind f⟫_ℂ = ‖ind f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ind f)
    rw [L2.inner_def, ← integral_re (L2.integrable_inner (ind f) (ind f))] at h1
    have h2 : ∫ x : R3, ‖(ind f) x‖ ^ 2 = ∫ x : R3, RCLike.re ⟪(ind f) x, (ind f) x⟫_ℂ :=
      integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) ((ind f) x)).symm)
    rw [← h1, ← h2, ofReal_integral_eq_lintegral_ofReal (Lp.memLp (ind f)).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _), ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp] with x hx
    rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    by_cases hxA : x ∈ A <;> simp [Set.indicator, hxA]
  have hind_inner (f₁ f₂ : Lp ℂ 2 (volume : Measure R3)) :
      ⟪ind f₁, f₂⟫_ℂ = ⟪f₁, ind f₂⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((Lp.memLp f₁).indicator hA.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp f₂).indicator hA.nullMeasurableSet).coeFn_toLp] with x h1 h2
    rw [h1, h2]
    by_cases hxA : x ∈ A <;> simp [hxA]
  have hparseval (f : Lp ℂ 2 (volume : Measure R3)) :
      ∑' i, ENNReal.ofReal (‖⟪f, ind (b i)⟫_ℂ‖ ^ 2) = ∫⁻ x in A, ‖f x‖ₑ ^ 2 := by
    rw [← hind_norm f]
    have hsum0 := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner (ind f) (ind f))
    have hsum' : HasSum (fun i ↦ ‖⟪f, ind (b i)⟫_ℂ‖ ^ 2) (‖ind f‖ ^ 2) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (ind f)]
      refine hsum0.congr_fun fun i ↦ ?_
      change ‖⟪f, ind (b i)⟫_ℂ‖ ^ 2 = (⟪ind f, b i⟫_ℂ * ⟪b i, ind f⟫_ℂ).re
      rw [← inner_conj_symm (ind f) (b i), Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, ← hind_inner (b i) f, ← inner_conj_symm, RCLike.norm_conj]
    rw [← hsum'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum'.summable]
  have hlhs : (∫⁻ x in A, ENNReal.ofReal (oneBodyDensity γ₀ x)) =
      ∑' i, ENNReal.ofReal (⟪ind (b i), γ₀ (ind (b i))⟫_ℂ).re := by
    rw [← lintegral_indicator hA]
    have heq : A.indicator (fun x : R3 ↦ ENNReal.ofReal (oneBodyDensity γ₀ x)) =
        fun x : R3 ↦ A.indicator (fun _ : R3 ↦ (1 : ℝ≥0∞)) x *
          ENNReal.ofReal (oneBodyDensity γ₀ x) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [heq, lintegral_mul_oneBodyDensity_eq_tsum hγ₀_pos hγ₀_tr hμ_nn hφ_norm hφ_orth hφ_quad
      (measurable_const.indicator hA).aemeasurable]
    have hterm (m : ℕ) : (∫⁻ x : R3, A.indicator (fun _ : R3 ↦ (1 : ℝ≥0∞)) x * ‖φ m x‖ₑ ^ 2) =
        ∫⁻ x in A, ‖φ m x‖ₑ ^ 2 := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A <;> simp [hx]
    simp_rw [hterm, ← hparseval, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun i ↦ ?_
    have hqi := hφ_quad (ind (b i))
    rw [← hqi.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (hμ_nn m) (sq_nonneg _)) hqi.summable]
    exact tsum_congr fun m ↦ (ENNReal.ofReal_mul (hμ_nn m)).symm
  rw [hlhs, lintegral_finsetSum' (μ := volume.restrict A) Finset.univ
    (f := fun k x ↦ ENNReal.ofReal (lam k) * ‖g k x‖ₑ ^ 2) fun k _ ↦
      (((Lp.aestronglyMeasurable (g k)).eNorm.pow_const 2).const_mul _).restrict]
  simp_rw [hquad, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hlam_nn k) (sq_nonneg _)),
    ENNReal.ofReal_mul (hlam_nn _)]
  calc ∑' i, ∑ k : Fin M, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖⟪g k, ind (b i)⟫_ℂ‖ ^ 2)
      = ∑' i, ∑' k : Fin M, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖⟪g k, ind (b i)⟫_ℂ‖ ^ 2) :=
        tsum_congr fun i ↦ (tsum_fintype _).symm
    _ = ∑' k : Fin M, ∑' i, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖⟪g k, ind (b i)⟫_ℂ‖ ^ 2) :=
        tsum_comm
    _ = ∑ k : Fin M, ∑' i, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖⟪g k, ind (b i)⟫_ℂ‖ ^ 2) :=
        tsum_fintype _
    _ = ∑ k : Fin M, ∫⁻ x in A, ENNReal.ofReal (lam k) * ‖g k x‖ₑ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.tsum_mul_left, hparseval (g k), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma sum_rankOne_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : ℕ} (φ : Fin M → H) {lam : Fin M → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) :
    (0 : H →L[ℂ] H) ≤ ∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k) := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ?_
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have hinner :
      ⟪(∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)) ψ, ψ⟫_ℂ =
        ((∑ k : Fin M, lam k * ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sum_apply, smul_apply, rankOne_apply, sum_inner, inner_smul_left,
      Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam_nn k) (sq_nonneg _)⟩

private lemma nuclearENorm_finsetSum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (s : Finset ι) (T : ι → H →L[ℂ] H) :
    (∑ i ∈ s, T i).nuclearENorm ≤ ∑ i ∈ s, (T i).nuclearENorm := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (nuclearENorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma sum_rankOne_nuclearENorm_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : ℕ} (φ : Fin M → H) (lam : Fin M → ℝ) :
    (∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)).nuclearENorm ≠ ∞ := by
  have hle := nuclearENorm_finsetSum_le (Finset.univ : Finset (Fin M))
    (fun k ↦ (lam k : ℂ) • rankOne ℂ (φ k) (φ k))
  refine (hle.trans_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)).ne
  rw [nuclearENorm_smul, nuclearENorm_rankOne]
  exact ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)

/-- Exact kinetic energy formula and finiteness for a finite-rank positive operator
$\gamma = \sum_{k=0}^{M-1} \lambda_k |\varphi_k\rangle\langle\varphi_k|$ with $W^{1,2}$ spin
slices `w k σ`. -/
theorem spinKineticEnergy_sum_rankOne {M q : ℕ}
    {φ : Fin M → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    {w : Fin M → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hw : ∀ k σ, w12ToL2 (w k σ) = spinSliceCLM σ (φ k))
    {lam : Fin M → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) :
    let γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) :=
      ∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)
    spinKineticEnergyENorm γ ≠ ∞ ∧
      spinKineticEnergy γ =
        (1 / 2 : ℝ) * ∑ k : Fin M, lam k * ∑ σ : Fin q, dirichletEnergy (w k σ) := by
  intro γ
  have hγ_pos : 0 ≤ γ := sum_rankOne_nonneg φ hlam_nn
  have hγ_tr : γ.nuclearENorm ≠ ∞ := sum_rankOne_nuclearENorm_ne_top φ lam
  have hquad_γ (ψ : Lp ℂ 2 (spinMeasure R3 q)) :
      (⟪ψ, γ ψ⟫_ℂ).re = ∑ k : Fin M, lam k * ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 := by
    simp only [γ, sum_apply, smul_apply, rankOne_apply, inner_sum, inner_smul_right,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← inner_conj_symm (φ k) ψ, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.norm_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hkin_σ (σ : Fin q) :
      kineticEnergyENorm (spinDiagonalBlock σ γ) =
        ∑ k : Fin M, ENNReal.ofReal (lam k) * ENNReal.ofReal (dirichletEnergy (w k σ)) := by
    let F := Lp.bochnerPlancherelEquiv R3 ℂ
    let γ_σ := spinDiagonalBlock σ γ
    have hb_pos : 0 ≤ γ_σ := spinDiagonalBlock_nonneg σ hγ_pos
    have hb_tr : γ_σ.nuclearENorm ≠ ∞ :=
      ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
    have hmom_pos : 0 ≤ momentumOperator γ_σ := momentumOperator_nonneg hb_pos
    have hmom_tr : (momentumOperator γ_σ).nuclearENorm ≠ ∞ := by
      rwa [nuclearENorm_momentumOperator]
    have hF_quad (f : Lp ℂ 2 (volume : Measure R3)) :
        (⟪f, momentumOperator γ_σ f⟫_ℂ).re =
          ∑ k : Fin M, lam k * ‖⟪F (spinSliceCLM σ (φ k)), f⟫_ℂ‖ ^ 2 := by
      have h1 : ⟪f, momentumOperator γ_σ f⟫_ℂ =
          ⟪spinEmbedCLM σ (F.symm f), γ (spinEmbedCLM σ (F.symm f))⟫_ℂ := by
        rw [momentumOperator_apply]
        have hF_in := F.inner_map_map (F.symm f) (γ_σ (F.symm f))
        rw [LinearIsometryEquiv.apply_symm_apply] at hF_in
        change ⟪f, F (γ_σ (F.symm f))⟫_ℂ = _
        rw [hF_in]
        simp only [γ_σ, spinDiagonalBlock_def, comp_apply, ← adjoint_inner_left,
          adjoint_spinSliceCLM]
      rw [h1, hquad_γ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 : ⟪F (spinSliceCLM σ (φ k)), f⟫_ℂ = ⟪φ k, spinEmbedCLM σ (F.symm f)⟫_ℂ := by
        have hF2 := F.inner_map_map (spinSliceCLM σ (φ k)) (F.symm f)
        rw [LinearIsometryEquiv.apply_symm_apply] at hF2
        rw [hF2, ← adjoint_inner_right, adjoint_spinSliceCLM]
      rw [h2]
    have hae := ae_ofReal_oneBodyDensity_eq_finsetSum hmom_pos hmom_tr hlam_nn hF_quad
    rw [kineticEnergyENorm_def]
    have hae_mul : (fun p : R3 ↦ ENNReal.ofReal (‖p‖ ^ 2) *
        ENNReal.ofReal (oneBodyDensity (momentumOperator γ_σ) p)) =ᵐ[volume]
        fun p : R3 ↦ ∑ k : Fin M, ENNReal.ofReal (lam k) *
          (ENNReal.ofReal (‖p‖ ^ 2) * ‖F (spinSliceCLM σ (φ k)) p‖ₑ ^ 2) := by
      filter_upwards [hae] with p hp
      rw [hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hW : AEMeasurable (fun p : R3 ↦ ENNReal.ofReal (‖p‖ ^ 2)) volume :=
      (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).aemeasurable
    rw [lintegral_congr_ae hae_mul, lintegral_finsetSum' (μ := volume) Finset.univ
      (f := fun k p ↦ ENNReal.ofReal (lam k) *
        (ENNReal.ofReal (‖p‖ ^ 2) * ‖F (spinSliceCLM σ (φ k)) p‖ₑ ^ 2)) fun k _ ↦
        (hW.mul ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hw k σ,
      lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy (w k σ)]
  have hkin_enorm : spinKineticEnergyENorm γ =
      (1 / 2 : ℝ≥0∞) *
        ENNReal.ofReal (∑ k : Fin M, lam k * ∑ σ : Fin q, dirichletEnergy (w k σ)) := by
    rw [spinKineticEnergyENorm_def]
    congr 1
    simp_rw [hkin_σ]
    rw [Finset.sum_comm]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (hlam_nn k) (Finset.sum_nonneg fun _ _ ↦ dirichletEnergy_nonneg _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (hlam_nn k),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dirichletEnergy_nonneg _), Finset.mul_sum]
  refine ⟨by rw [hkin_enorm]; exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top, ?_⟩
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [spinKineticEnergy_def, hkin_enorm, ENNReal.toReal_mul, hhalf,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hlam_nn k) (Finset.sum_nonneg fun _ _ ↦ dirichletEnergy_nonneg _))]

/-- Admissibility and nuclear trace of a finite-rank operator
$\gamma = \sum_{k=0}^{M-1} \lambda_k |\varphi_k\rangle\langle\varphi_k|$ with orthonormal $W^{1,2}$
spin-orbitals and $0 \le \lambda_k \le 1$. -/
theorem isAdmissibleDensityMatrix_sum_rankOne {M q : ℕ}
    {φ : Fin M → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} (hφ_orth : Orthonormal ℂ φ)
    {w : Fin M → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hw : ∀ k σ, w12ToL2 (w k σ) = spinSliceCLM σ (φ k))
    {lam : Fin M → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ 1) :
    let γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) :=
      ∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)
    IsAdmissibleDensityMatrix γ ∧ γ.nuclearENorm.toReal = ∑ k : Fin M, lam k := by
  intro γ
  have hγ_pos : 0 ≤ γ := sum_rankOne_nonneg φ hlam_nn
  have hγ_le : γ ≤ 1 := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro ψ
    have hinner : ⟪(1 - γ) ψ, ψ⟫_ℂ =
        ((‖ψ‖ ^ 2 - ∑ k : Fin M, lam k * ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_self_eq_norm_sq_to_K]
      simp only [γ, sum_apply, smul_apply, rankOne_apply, sum_inner, inner_smul_left,
        RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, Complex.ofReal_sub,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.conj_mul']
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hbessel : ∑ k : Fin M, ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      simpa only [Finset.sum_coe_sort] using hφ_orth.sum_inner_products_le ψ
    have hle1 : ∑ k : Fin M, lam k * ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 ≤ ∑ k : Fin M, ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ by nlinarith [hlam_le k, sq_nonneg ‖⟪φ k, ψ⟫_ℂ‖]
    linarith
  have hγ_tr : γ.nuclearENorm ≠ ∞ := sum_rankOne_nuclearENorm_ne_top φ lam
  have hkin := (spinKineticEnergy_sum_rankOne hw hlam_nn).1
  refine ⟨(isAdmissibleDensityMatrix_iff γ).mpr ⟨hγ_pos, hγ_le, hγ_tr, hkin⟩, ?_⟩
  let ξ : ℕ → Lp ℂ 2 (spinMeasure R3 q) := fun n ↦ if h : n < M then φ ⟨n, h⟩ else 0
  let μ : ℕ → ℝ := fun n ↦ if h : n < M then lam ⟨n, h⟩ else 0
  have hμ_nn (n : ℕ) : 0 ≤ μ n := by dsimp only [μ]; split_ifs; exacts [hlam_nn _, le_rfl]
  have hξ_norm (n : ℕ) (hn : μ n ≠ 0) : ‖ξ n‖ = 1 := by
    dsimp only [ξ, μ] at hn ⊢
    split_ifs at hn ⊢ with h
    · exact hφ_orth.1 ⟨n, h⟩
    · exact absurd rfl hn
  have hξ_orth (i j : ℕ) (hij : i ≠ j) : ⟪ξ i, ξ j⟫_ℂ = 0 := by
    dsimp only [ξ]
    split_ifs with hi hj
    · exact hφ_orth.2 fun heq ↦ hij (congrArg Fin.val heq)
    all_goals simp
  have hquad (ψ : Lp ℂ 2 (spinMeasure R3 q)) :
      HasSum (fun n ↦ μ n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re := by
    have hre : (⟪ψ, γ ψ⟫_ℂ).re = ∑ k : Fin M, lam k * ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 := by
      simp only [γ, sum_apply, smul_apply, rankOne_apply, inner_sum, inner_smul_right,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← inner_conj_symm (φ k) ψ, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.norm_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    have hfin : HasSum (fun n ↦ μ n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2)
        (∑ n ∈ Finset.range M, μ n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        simp [μ, show ¬ n < M by simpa using hn]
    convert hfin using 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [μ, ξ, k.isLt]
  rw [← integral_spinOneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr]
  have hrho_ae : spinOneBodyDensity γ =ᵐ[volume]
      fun x : R3 ↦ ∑ k : Fin M, lam k * ∑ σ : Fin q, ‖φ k (x, σ)‖ ^ 2 := by
    filter_upwards [spinOneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hμ_nn hξ_norm
      hξ_orth hquad] with x hx
    rw [hx, tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
      simp [μ, show ¬ n < M by simpa using hn], ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [μ, ξ, k.isLt, Finset.mul_sum]
  have hint_k (k : Fin M) : Integrable (fun x : R3 ↦ ∑ σ : Fin q, ‖φ k (x, σ)‖ ^ 2) volume :=
    integrable_finsetSum _ fun σ _ ↦ by
      have hae : (fun x : R3 ↦ ‖φ k (x, σ)‖ ^ 2) =ᵐ[volume]
          fun x : R3 ↦ ‖spinSliceCLM σ (φ k) x‖ ^ 2 :=
        (coeFn_spinSliceCLM σ (φ k)).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
      exact (Lp.memLp (spinSliceCLM σ (φ k))).norm.integrable_sq.congr hae.symm
  rw [integral_congr_ae hrho_ae, integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  have hnorm1 : (∫ x : R3, ∑ σ : Fin q, ‖φ k (x, σ)‖ ^ 2) = 1 := by
    have hsq : ∫ z : SpinSpace R3 q, ‖φ k z‖ ^ 2 ∂spinMeasure R3 q = ‖φ k‖ ^ 2 := by
      have hre : ‖φ k‖ ^ 2 = RCLike.re ⟪φ k, φ k⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply', Complex.conj_mul', RCLike.re_to_complex, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [← integral_spinMeasure_eq_integral_sum _ (Lp.memLp (φ k)).norm.integrable_sq, hsq,
      hφ_orth.1 k, one_pow]
  rw [hnorm1, mul_one]

/-- Joint integrability of the pairwise direct Coulomb integrand
`‖φ₁ z₁‖² * ‖φ₂ z₂‖² / ‖z₁.1 - z₂.1‖` on `(spinMeasure R3 q).prod (spinMeasure R3 q)` when
`φ₁` has $W^{1,2}$ spin slices `w₁`. -/
theorem integrable_coulomb_pair_w12 {q : ℕ}
    {φ₁ φ₂ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    {w₁ : Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hw₁ : ∀ σ, w12ToL2 (w₁ σ) = spinSliceCLM σ φ₁) :
    let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
    Integrable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) (μq.prod μq) := by
  intro μq
  have hmeas : AEStronglyMeasurable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) (μq.prod μq) := by
    have h1 := ((Lp.aestronglyMeasurable φ₁).norm.pow 2).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq))
    have h2 := ((Lp.aestronglyMeasurable φ₂).norm.pow 2).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq))
    have h3 : AEStronglyMeasurable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
        ‖p.1.1 - p.2.1‖) (μq.prod μq) :=
      ((continuous_fst.fst.sub continuous_snd.fst).norm).aestronglyMeasurable
    exact ((h1.aemeasurable.mul h2.aemeasurable).div h3.aemeasurable).aestronglyMeasurable
  let C : ℝ := ∑ σ : Fin q, (4 * dirichletEnergy (w₁ σ) + (1 / 4 : ℝ) * ‖w12ToL2 (w₁ σ)‖ ^ 2)
  rw [integrable_prod_iff' hmeas]
  have hinner (z₂ : SpinSpace R3 q) :
      Integrable (fun z₁ : SpinSpace R3 q ↦ (‖φ₁ z₁‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖) μq ∧
        (∫ z₁ : SpinSpace R3 q, ‖(‖φ₁ z₁‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖‖ ∂μq) ≤
          C * ‖φ₂ z₂‖ ^ 2 := by
    have hslice (σ : Fin q) :
        Integrable (fun x : R3 ↦ (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖x - z₂.1‖) volume ∧
          (∫ x : R3, (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖x - z₂.1‖) ≤
            (4 * dirichletEnergy (w₁ σ) + (1 / 4 : ℝ) * ‖w12ToL2 (w₁ σ)‖ ^ 2) * ‖φ₂ z₂‖ ^ 2 := by
      have hh := integrable_and_integral_div_norm_w12Complex_le z₂.1 one_pos (w₁ σ)
      have hae : (fun x : R3 ↦ (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖x - z₂.1‖) =ᵐ[volume]
          fun x : R3 ↦ (‖w12ToL2 (w₁ σ) x‖ ^ 2 / ‖x - z₂.1‖) * ‖φ₂ z₂‖ ^ 2 := by
        filter_upwards [coeFn_spinSliceCLM σ φ₁] with x hx
        rw [← hx, ← hw₁ σ]; ring
      refine ⟨(hh.1.mul_const _).congr hae.symm, ?_⟩
      rw [integral_congr_ae hae, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (by simpa using hh.2) (sq_nonneg _)
    have hint_z₁ : Integrable (fun z₁ : SpinSpace R3 q ↦
        (‖φ₁ z₁‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖) μq :=
      integrable_spinMeasure_of_forall fun σ ↦ (hslice σ).1
    refine ⟨hint_z₁, ?_⟩
    have hnn : ∀ z₁ : SpinSpace R3 q,
        ‖(‖φ₁ z₁‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖‖ =
          (‖φ₁ z₁‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖ := fun z₁ ↦
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _))
    simp_rw [hnn]
    rw [integral_spinMeasure _ hint_z₁, Finset.sum_mul]
    exact Finset.sum_le_sum fun σ _ ↦ (hslice σ).2
  refine ⟨ae_of_all _ fun z₂ ↦ (hinner z₂).1, ?_⟩
  have hdom : Integrable (fun z₂ : SpinSpace R3 q ↦ C * ‖φ₂ z₂‖ ^ 2) μq :=
    ((Lp.memLp φ₂).norm.integrable_sq).const_mul C
  have hmeas_int : AEStronglyMeasurable (fun z₂ : SpinSpace R3 q ↦
      ∫ z₁ : SpinSpace R3 q, ‖(‖φ₁ z₁‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖‖ ∂μq) μq :=
    (hmeas.norm.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := μq) (ν := μq))).integral_prod_right'
  refine hdom.mono' hmeas_int (ae_of_all _ fun z₂ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (hinner z₂).2

/-- Joint integrability of the pairwise exchange Coulomb integrand for $W^{1,2}$ spin-orbitals
`φ₁`, `φ₂`. -/
theorem integrable_exchange_pair_w12 {q : ℕ}
    {φ₁ φ₂ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    {w₁ w₂ : Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hw₁ : ∀ σ, w12ToL2 (w₁ σ) = spinSliceCLM σ φ₁)
    (hw₂ : ∀ σ, w12ToL2 (w₂ σ) = spinSliceCLM σ φ₂) :
    let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
    Integrable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ)) (μq.prod μq) := by
  intro μq
  have h1 := integrable_coulomb_pair_w12 hw₁ (φ₂ := φ₂)
  have h2 := integrable_coulomb_pair_w12 hw₂ (φ₂ := φ₁)
  have hdom : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (1 / 2 : ℝ) * ((‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ +
        (‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖)) (μq.prod μq) :=
    (h1.add h2).const_mul (1 / 2)
  have hmeas : AEStronglyMeasurable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ)) (μq.prod μq) := by
    have ha1 := (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable φ₁)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq))
    have ha2 := (Lp.aestronglyMeasurable φ₂).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq))
    have hb2 := (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable φ₂)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq))
    have hb1 := (Lp.aestronglyMeasurable φ₁).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq))
    have hd : AEStronglyMeasurable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
        (‖p.1.1 - p.2.1‖ : ℂ)) (μq.prod μq) :=
      (Complex.continuous_ofReal.comp
        ((continuous_fst.fst.sub continuous_snd.fst).norm)).aestronglyMeasurable
    exact ((((ha1.aemeasurable.mul ha2.aemeasurable).mul hb2.aemeasurable).mul
      hb1.aemeasurable).div hd.aemeasurable).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
    norm_mul, Complex.norm_conj, Complex.norm_conj]
  have ham : ‖φ₁ p.1‖ * ‖φ₂ p.1‖ * ‖φ₂ p.2‖ * ‖φ₁ p.2‖ ≤
      (1 / 2 : ℝ) * (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2 + ‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖φ₁ p.1‖ * ‖φ₂ p.2‖ - ‖φ₂ p.1‖ * ‖φ₁ p.2‖)]
  have hdiv := div_le_div_of_nonneg_right ham (norm_nonneg (p.1.1 - p.2.1))
  simpa [mul_div_assoc, add_div] using hdiv

private lemma coeFn_finsetSum_lp_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : ℕ} (f : Fin M → Lp ℂ 2 μ) :
    ((∑ k : Fin M, f k : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ k : Fin M, f k x := by
  have haux : ∀ s : Finset (Fin M),
      ((∑ k ∈ s, f k : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ k ∈ s, f k x := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℂ 2 μ).trans (ae_of_all _ fun _ ↦ rfl)
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_cons]
  exact haux Finset.univ

private lemma inner_spin_coulomb_eq {q : ℕ}
    {φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)}
    {w₂ : Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw₂ : ∀ τ, w12ToL2 (w₂ τ) = spinSliceCLM τ φ₂) (x : R3) :
    (∑ σ : Fin q, ∫ z₂ : SpinSpace R3 q,
        (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖x - z₂.1‖ ∂spinMeasure R3 q) =
      ∫ y : R3, ((∑ σ : Fin q, ‖φ₁ (x, σ)‖ ^ 2) *
        (∑ τ : Fin q, ‖φ₂ (y, τ)‖ ^ 2)) / ‖x - y‖ := by
  have hslice_int (σ τ : Fin q) :
      Integrable (fun y : R3 ↦ (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ (y, τ)‖ ^ 2) / ‖x - y‖) volume := by
    have hh := integrable_and_integral_div_norm_w12Complex_le x one_pos (w₂ τ)
    have hae : (fun y : R3 ↦ (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ (y, τ)‖ ^ 2) / ‖x - y‖) =ᵐ[volume]
        fun y : R3 ↦ ‖φ₁ (x, σ)‖ ^ 2 * (‖w12ToL2 (w₂ τ) y‖ ^ 2 / ‖y - x‖) := by
      filter_upwards [coeFn_spinSliceCLM τ φ₂] with y hy
      rw [← hy, ← hw₂ τ, norm_sub_rev]; ring
    exact (hh.1.const_mul _).congr hae.symm
  have hstep (σ : Fin q) :
      (∫ z₂ : SpinSpace R3 q,
          (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖x - z₂.1‖ ∂spinMeasure R3 q) =
        ∫ y : R3, ∑ τ : Fin q, (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ (y, τ)‖ ^ 2) / ‖x - y‖ :=
    integral_spinMeasure_eq_integral_sum _ (integrable_spinMeasure_of_forall fun τ ↦ hslice_int σ τ)
  simp_rw [hstep]
  rw [← integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hslice_int σ τ]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_comm

private lemma isHilbertSchmidt_finsetSum {ι α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) (T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ i ∈ s, (T i).IsHilbertSchmidt) :
    (∑ i ∈ s, T i).IsHilbertSchmidt := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHilbertSchmidt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private lemma hilbertSchmidtKernel_finsetSum {ι α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [SigmaFinite μ]
    (s : Finset ι) (T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ i ∈ s, (T i).IsHilbertSchmidt) :
    hilbertSchmidtKernel (∑ i ∈ s, T i) = ∑ i ∈ s, hilbertSchmidtKernel (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hilbertSchmidtKernel_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_hs := hT a (Finset.mem_insert_self a s)
    have hs_hs := isHilbertSchmidt_finsetSum s T fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    rw [hilbertSchmidtKernel_add ha_hs hs_hs, ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)]

private lemma isHilbertSchmidt_rankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u : H) :
    (rankOne ℂ u u).IsHilbertSchmidt := by
  have hpos : (0 : H →L[ℂ] H) ≤ rankOne ℂ u u := by
    have h := sum_rankOne_nonneg (M := 1) (fun _ : Fin 1 ↦ u) (lam := fun _ ↦ 1)
      (fun _ ↦ zero_le_one)
    simpa using h
  have htr : (rankOne ℂ u u).nuclearENorm ≠ ∞ := by
    rw [nuclearENorm_rankOne]
    exact ENNReal.mul_ne_top eNorm_lt_top.ne eNorm_lt_top.ne
  exact isHilbertSchmidt_of_nonneg_traceClass hpos htr

private lemma spinOneBodyDensity_sum_rankOne {M q : ℕ}
    {φ : Fin M → Lp ℂ 2 (spinMeasure R3 q)} (hφ_orth : Orthonormal ℂ φ)
    {lam : Fin M → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k)
    (γ : Lp ℂ 2 (spinMeasure R3 q) →L[ℂ] Lp ℂ 2 (spinMeasure R3 q))
    (hγ : γ = ∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)) :
    spinOneBodyDensity γ =ᵐ[volume]
      fun x : R3 ↦ ∑ k : Fin M, lam k * ∑ σ : Fin q, ‖φ k (x, σ)‖ ^ 2 := by
  subst hγ
  let μq := spinMeasure R3 q
  have hγ_pos : 0 ≤ ∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k) :=
    sum_rankOne_nonneg φ hlam_nn
  have hγ_tr : (∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)).nuclearENorm ≠ ∞ :=
    sum_rankOne_nuclearENorm_ne_top φ lam
  let ξ : ℕ → Lp ℂ 2 μq := fun n ↦ if h : n < M then φ ⟨n, h⟩ else 0
  let μ : ℕ → ℝ := fun n ↦ if h : n < M then lam ⟨n, h⟩ else 0
  have hμ_nn (n : ℕ) : 0 ≤ μ n := by dsimp only [μ]; split_ifs; exacts [hlam_nn _, le_rfl]
  have hξ_norm (n : ℕ) (hn : μ n ≠ 0) : ‖ξ n‖ = 1 := by
    dsimp only [ξ, μ] at hn ⊢
    split_ifs at hn ⊢ with h
    · exact hφ_orth.1 ⟨n, h⟩
    · exact absurd rfl hn
  have hξ_orth (i j : ℕ) (hij : i ≠ j) : ⟪ξ i, ξ j⟫_ℂ = 0 := by
    dsimp only [ξ]
    split_ifs with hi hj
    · exact hφ_orth.2 fun heq ↦ hij (congrArg Fin.val heq)
    all_goals simp
  have hquad (ψ : Lp ℂ 2 μq) :
      HasSum (fun n ↦ μ n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2)
        (⟪ψ, (∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)) ψ⟫_ℂ).re := by
    have hre : (⟪ψ, (∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)) ψ⟫_ℂ).re =
        ∑ k : Fin M, lam k * ‖⟪φ k, ψ⟫_ℂ‖ ^ 2 := by
      simp only [sum_apply, smul_apply, rankOne_apply, inner_sum, inner_smul_right,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← inner_conj_symm (φ k) ψ, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.norm_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    have hfin : HasSum (fun n ↦ μ n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2)
        (∑ n ∈ Finset.range M, μ n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        simp [μ, show ¬ n < M by simpa using hn]
    convert hfin using 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [μ, ξ, k.isLt]
  filter_upwards [spinOneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hμ_nn hξ_norm
    hξ_orth hquad] with x hx
  rw [hx, tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
    simp [μ, show ¬ n < M by simpa using hn], ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [μ, ξ, k.isLt, Finset.mul_sum]

private lemma spinNuclearAttraction_of_density_ae {M q : ℕ} (Z : ℝ)
    {φ : Fin M → Lp ℂ 2 (spinMeasure R3 q)}
    {w : Fin M → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw : ∀ k σ, w12ToL2 (w k σ) = spinSliceCLM σ (φ k))
    (lam : Fin M → ℝ)
    (γ : Lp ℂ 2 (spinMeasure R3 q) →L[ℂ] Lp ℂ 2 (spinMeasure R3 q))
    (hrho : spinOneBodyDensity γ =ᵐ[volume]
      fun x : R3 ↦ ∑ k : Fin M, lam k * ∑ σ : Fin q, ‖φ k (x, σ)‖ ^ 2) :
    spinNuclearAttraction Z γ =
      Z * ∑ k : Fin M, lam k * ∑ σ : Fin q, ∫ x : R3, ‖w12ToL2 (w k σ) x‖ ^ 2 / ‖x‖ := by
  let g : Fin M → Fin q → R3 → ℂ := fun k σ ↦ (w12ToL2 (w k σ) : R3 → ℂ)
  have hslice_ae (k : Fin M) (σ : Fin q) : g k σ =ᵐ[volume] fun x ↦ φ k (x, σ) := by
    dsimp only [g]
    rw [hw k σ]
    exact coeFn_spinSliceCLM σ (φ k)
  have hrho_w12 : spinOneBodyDensity γ =ᵐ[volume]
      fun x : R3 ↦ ∑ k : Fin M, lam k * ∑ σ : Fin q, ‖g k σ x‖ ^ 2 := by
    filter_upwards [hrho,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun σ ↦ hslice_ae k σ] with x hx hslice
    rw [hx]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (lam k * ·) ?_
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [hslice k σ]
  have hsub0 (k : Fin M) (σ : Fin q) :
      Integrable (fun x : R3 ↦ ‖g k σ x‖ ^ 2 / ‖x‖) volume := by
    have h := (integrable_and_integral_div_norm_w12Complex_le (0 : R3) one_pos (w k σ)).1
    exact h.congr (ae_of_all _ fun x ↦ by dsimp only [g]; rw [sub_zero])
  have hterm_int (k : Fin M) :
      Integrable (fun x : R3 ↦ lam k * ∑ σ : Fin q, ‖g k σ x‖ ^ 2 / ‖x‖) volume :=
    (integrable_finsetSum _ fun σ _ ↦ hsub0 k σ).const_mul (lam k)
  have hae : (fun x : R3 ↦ spinOneBodyDensity γ x / ‖x‖) =ᵐ[volume]
      fun x : R3 ↦ ∑ k : Fin M, lam k * ∑ σ : Fin q, ‖g k σ x‖ ^ 2 / ‖x‖ := by
    filter_upwards [hrho_w12] with x hx
    rw [hx, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_assoc]
    exact congrArg (lam k * ·) (Finset.sum_div Finset.univ (fun σ : Fin q ↦ ‖g k σ x‖ ^ 2) ‖x‖)
  rw [spinNuclearAttraction_def]
  congr 1
  change (∫ x : R3, spinOneBodyDensity γ x / ‖x‖) =
    ∑ k : Fin M, lam k * ∑ σ : Fin q, ∫ x : R3, ‖g k σ x‖ ^ 2 / ‖x‖
  rw [integral_congr_ae hae, integral_finsetSum _ fun k _ ↦ hterm_int k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hsub0 k σ]

private lemma directCoulombEnergy_of_density_ae {M q : ℕ}
    {φ : Fin M → Lp ℂ 2 (spinMeasure R3 q)}
    {w : Fin M → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw : ∀ k σ, w12ToL2 (w k σ) = spinSliceCLM σ (φ k))
    (lam : Fin M → ℝ) (ρ : R3 → ℝ)
    (hrho_ae : ρ =ᵐ[volume] fun x : R3 ↦ ∑ k : Fin M, lam k * ∑ σ : Fin q, ‖φ k (x, σ)‖ ^ 2) :
    let μq := spinMeasure R3 q
    directCoulombEnergy ρ =
      (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j : Fin M, lam i * lam j *
        ∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq) := by
  intro μq
  rw [directCoulombEnergy_def]
  congr 1
  have hpair_eq (i j : Fin M) :
      (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq)) =
        ∫ x : R3, ∫ y : R3,
          ((∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) * (∑ τ : Fin q, ‖φ j (y, τ)‖ ^ 2)) / ‖x - y‖ := by
    have hint_ij := integrable_coulomb_pair_w12 (hw i) (φ₂ := φ j)
    rw [integral_prod _ hint_ij, integral_spinMeasure_eq_integral_sum _ hint_ij.integral_prod_left]
    exact integral_congr_ae (ae_of_all _ fun x ↦ inner_spin_coulomb_eq (hw j) x)
  have hint_xy (i j : Fin M) : Integrable (fun x : R3 ↦ ∫ y : R3,
      ((∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) * (∑ τ : Fin q, ‖φ j (y, τ)‖ ^ 2)) / ‖x - y‖) volume := by
    have hint_ij := integrable_coulomb_pair_w12 (hw i) (φ₂ := φ j)
    have h1 : Integrable (fun z₁ : SpinSpace R3 q ↦ ∫ z₂ : SpinSpace R3 q,
        (‖φ i z₁‖ ^ 2 * ‖φ j z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖ ∂μq)
        ((volume : Measure R3).prod Measure.count) := by
      rw [← spinMeasure_def]
      exact hint_ij.integral_prod_left
    have h2 : Integrable (fun x : R3 ↦ ∑ σ : Fin q, ∫ z₂ : SpinSpace R3 q,
        (‖φ i (x, σ)‖ ^ 2 * ‖φ j z₂‖ ^ 2) / ‖x - z₂.1‖ ∂μq) volume := by
      have h3 := (integrable_prod_iff h1.aestronglyMeasurable).mp h1
      refine h3.2.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_count]
      exact Finset.sum_congr rfl fun σ _ ↦
        Real.norm_of_nonneg (integral_nonneg fun z₂ ↦
          div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _))
    exact h2.congr (ae_of_all _ fun x ↦ inner_spin_coulomb_eq (hw j) x)
  have houter_ae : (fun x : R3 ↦ ∫ y : R3, (ρ x * ρ y) / ‖x - y‖) =ᵐ[volume]
      fun x : R3 ↦ ∑ i : Fin M, ∑ j : Fin M, lam i * lam j *
        ∫ y : R3, ((∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) *
          (∑ τ : Fin q, ‖φ j (y, τ)‖ ^ 2)) / ‖x - y‖ := by
    filter_upwards [hrho_ae] with x hx
    have hinner_ae : (fun y : R3 ↦ (ρ x * ρ y) / ‖x - y‖) =ᵐ[volume]
        fun y : R3 ↦ ∑ i : Fin M, ∑ j : Fin M, lam i * lam j *
          (((∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) *
            (∑ τ : Fin q, ‖φ j (y, τ)‖ ^ 2)) / ‖x - y‖) := by
      filter_upwards [hrho_ae] with y hy
      rw [hx, hy, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hint_ij_y (i j : Fin M) : Integrable (fun y : R3 ↦
        ((∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) *
          (∑ τ : Fin q, ‖φ j (y, τ)‖ ^ 2)) / ‖x - y‖) volume := by
      have hsplit : (fun y : R3 ↦ ((∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) *
          (∑ τ : Fin q, ‖φ j (y, τ)‖ ^ 2)) / ‖x - y‖) =
          fun y : R3 ↦ ∑ τ : Fin q, (∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) *
            (‖φ j (y, τ)‖ ^ 2 / ‖x - y‖) := by
        ext y; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit]
      refine integrable_finsetSum _ fun τ _ ↦ ?_
      have hh := integrable_and_integral_div_norm_w12Complex_le x one_pos (w j τ)
      have hae : (fun y : R3 ↦ (∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) *
          (‖φ j (y, τ)‖ ^ 2 / ‖x - y‖)) =ᵐ[volume]
          fun y : R3 ↦ (∑ σ : Fin q, ‖φ i (x, σ)‖ ^ 2) *
            (‖w12ToL2 (w j τ) y‖ ^ 2 / ‖y - x‖) := by
        filter_upwards [coeFn_spinSliceCLM τ (φ j)] with y hy
        rw [← hy, ← hw j τ, norm_sub_rev]
      exact (hh.1.const_mul _).congr hae.symm
    rw [integral_congr_ae hinner_ae, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_ij_y i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_ij_y i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [integral_congr_ae houter_ae, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint_xy i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint_xy i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hpair_eq i j]

private lemma exchangeEnergy_sum_rankOne {M q : ℕ}
    {φ : Fin M → Lp ℂ 2 (spinMeasure R3 q)}
    {w : Fin M → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw : ∀ k σ, w12ToL2 (w k σ) = spinSliceCLM σ (φ k))
    (lam : Fin M → ℝ)
    (γ : Lp ℂ 2 (spinMeasure R3 q) →L[ℂ] Lp ℂ 2 (spinMeasure R3 q))
    (hγ : γ = ∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)) :
    let μq := spinMeasure R3 q
    exchangeEnergy γ =
      (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j : Fin M, lam i * lam j *
        (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)).re := by
  intro μq
  let ν := μq.prod μq
  have hK_eq : hilbertSchmidtKernel γ =
      ∑ k : Fin M, (lam k : ℂ) • hilbertSchmidtKernel (rankOne ℂ (φ k) (φ k)) := by
    rw [hγ]
    refine (hilbertSchmidtKernel_finsetSum (μ := μq) Finset.univ
      (fun k ↦ (lam k : ℂ) • rankOne ℂ (φ k) (φ k))
      (fun k _ ↦ (isHilbertSchmidt_rankOne_self (φ k)).smul _)).trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ hilbertSchmidtKernel_smul (lam k : ℂ) _
  have hK_ae : (hilbertSchmidtKernel γ : SpinSpace R3 q × SpinSpace R3 q → ℂ) =ᵐ[ν]
      fun p ↦ ∑ k : Fin M, (lam k : ℂ) * φ k p.1 * star (φ k p.2) := by
    rw [hK_eq]
    have hterm (k : Fin M) :
        (((lam k : ℂ) • hilbertSchmidtKernel (rankOne ℂ (φ k) (φ k)) : Lp ℂ 2 ν) :
          SpinSpace R3 q × SpinSpace R3 q → ℂ) =ᵐ[ν]
          fun p ↦ (lam k : ℂ) * φ k p.1 * star (φ k p.2) := by
      filter_upwards [Lp.coeFn_smul (lam k : ℂ)
          (hilbertSchmidtKernel (rankOne ℂ (φ k) (φ k))),
        coeFn_hilbertSchmidtKernel_rankOne (φ k) (φ k)] with p h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]; ring
    filter_upwards [coeFn_finsetSum_lp_fin
        (fun k ↦ (lam k : ℂ) • hilbertSchmidtKernel (rankOne ℂ (φ k) (φ k))),
      ae_all_iff.mpr hterm] with p hsum hts
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ ↦ hts k
  have hK_sq_ae : (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      ‖hilbertSchmidtKernel γ p‖ ^ 2 / ‖p.1.1 - p.2.1‖) =ᵐ[ν]
      fun p ↦ (∑ i : Fin M, ∑ j : Fin M, (lam i : ℂ) * (lam j : ℂ) *
        ((starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ))).re := by
    filter_upwards [hK_ae] with p hp
    rw [hp]
    have hsq : ((‖∑ k : Fin M, (lam k : ℂ) * φ k p.1 * star (φ k p.2)‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (∑ i : Fin M, (lam i : ℂ) * φ i p.1 * star (φ i p.2)) *
          (∑ j : Fin M, (lam j : ℂ) * φ j p.1 * star (φ j p.2)) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hdiv : ((‖∑ k : Fin M, (lam k : ℂ) * φ k p.1 * star (φ k p.2)‖ ^ 2 /
        ‖p.1.1 - p.2.1‖ : ℝ) : ℂ) =
        ∑ i : Fin M, ∑ j : Fin M, (lam i : ℂ) * (lam j : ℂ) *
          ((starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ)) := by
      rw [Complex.ofReal_div, hsq, map_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re hdiv
  have hint_ex_ij (i j : Fin M) : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (lam i : ℂ) * (lam j : ℂ) *
        ((starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ))) ν :=
    (integrable_exchange_pair_w12 (hw i) (hw j)).const_mul _
  have hint_K : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      ‖hilbertSchmidtKernel γ p‖ ^ 2 / ‖p.1.1 - p.2.1‖) ν :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_ex_ij i j).re.congr hK_sq_ae.symm
  have hnn_K : ∀ p : SpinSpace R3 q × SpinSpace R3 q,
      0 ≤ ‖hilbertSchmidtKernel γ p‖ ^ 2 / ‖p.1.1 - p.2.1‖ := fun _ ↦
    div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hne_ae : ∀ᵐ p ∂ν, p.1.1 ≠ p.2.1 := by
    refine (Measure.ae_prod_iff_ae_ae (μ := μq) (ν := μq)
      (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).compl).mpr ?_
    refine ae_of_all _ fun z₁ ↦ ?_
    have hqmp : QuasiMeasurePreserving (Prod.fst : SpinSpace R3 q → R3) μq volume := by
      dsimp only [μq]; rw [spinMeasure_def]; exact Measure.quasiMeasurePreserving_fst
    have hne1 : ∀ᵐ y : R3 ∂volume, z₁.1 ≠ y := by
      rw [ae_iff]; simp
    exact hqmp.ae hne1
  have hlint : (∫⁻ p, ENNReal.ofReal (‖hilbertSchmidtKernel γ p‖ ^ 2) /
        ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν) =
      ENNReal.ofReal (∫ p, ‖hilbertSchmidtKernel γ p‖ ^ 2 / ‖p.1.1 - p.2.1‖ ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_K (.of_forall hnn_K)]
    refine lintegral_congr_ae (hne_ae.mono fun p hp ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_div_of_pos (norm_sub_pos_iff.mpr hp)]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  have hsum_eq : (∫ p, ‖hilbertSchmidtKernel γ p‖ ^ 2 / ‖p.1.1 - p.2.1‖ ∂ν) =
      ∑ i : Fin M, ∑ j : Fin M, lam i * lam j *
        (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ) ∂ν).re := by
    have hint_tot : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
        ∑ i : Fin M, ∑ j : Fin M, (lam i : ℂ) * (lam j : ℂ) *
          ((starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ))) ν :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ex_ij i j
    rw [integral_congr_ae hK_sq_ae]
    change (∫ p, Complex.reCLM (∑ i : Fin M, ∑ j : Fin M, (lam i : ℂ) * (lam j : ℂ) *
        ((starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ))) ∂ν) = _
    rw [Complex.reCLM.integral_comp_comm hint_tot,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ex_ij i j]
    change (∑ i : Fin M, ∫ p, ∑ j : Fin M, (lam i : ℂ) * (lam j : ℂ) *
        ((starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ)) ∂ν).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ex_ij i j, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [exchangeEnergy_def, exchangeEnergyENorm_def]
  change ((1 / 2 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖hilbertSchmidtKernel γ p‖ ^ 2) /
      ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν).toReal = _
  rw [hlint, ENNReal.toReal_mul, hhalf, ENNReal.toReal_ofReal (integral_nonneg hnn_K), hsum_eq]

/-- **Finite-rank Hartree–Fock energy expansion**: for any orthonormal family
`φ : Fin M → L²(ℝ³ × Fin q; ℂ)` with $W^{1,2}$ spin slices `w k σ` and nonnegative weights
`lam : Fin M → ℝ`, the Hartree–Fock energy of
$\gamma = \sum_{k=0}^{M-1} \lambda_k |\varphi_k\rangle\langle\varphi_k|$ expands into kinetic,
nuclear attraction, direct Coulomb, and exchange sums. -/
theorem hartreeFockEnergy_sum_rankOne {M q : ℕ} (Z : ℝ)
    {φ : Fin M → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} (hφ_orth : Orthonormal ℂ φ)
    {w : Fin M → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hw : ∀ k σ, w12ToL2 (w k σ) = spinSliceCLM σ (φ k))
    {lam : Fin M → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) :
    let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
    let γ : Lp ℂ 2 μq →L[ℂ] Lp ℂ 2 μq := ∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)
    hartreeFockEnergy Z γ =
      (1 / 2 : ℝ) * (∑ k : Fin M, lam k * ∑ σ : Fin q, dirichletEnergy (w k σ)) -
        Z * (∑ k : Fin M, lam k *
          ∑ σ : Fin q, ∫ x : EuclideanSpace ℝ (Fin 3), ‖w12ToL2 (w k σ) x‖ ^ 2 / ‖x‖) +
        (1 / 2 : ℝ) * (∑ i : Fin M, ∑ j : Fin M, lam i * lam j *
          ∫ p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q × SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
            (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq)) -
        (1 / 2 : ℝ) * (∑ i : Fin M, ∑ j : Fin M, lam i * lam j *
          (∫ p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q × SpinSpace (EuclideanSpace ℝ (Fin 3)) q,
            (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
              (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)).re) := by
  intro μq γ
  have hkin0 := (spinKineticEnergy_sum_rankOne hw hlam_nn).2
  change hartreeFockEnergy Z (∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)) = _
  generalize hγ : (∑ k : Fin M, (lam k : ℂ) • rankOne ℂ (φ k) (φ k)) = γ'
  have hkin : spinKineticEnergy γ' =
      (1 / 2 : ℝ) * ∑ k : Fin M, lam k * ∑ σ : Fin q, dirichletEnergy (w k σ) := hγ ▸ hkin0
  have hrho := spinOneBodyDensity_sum_rankOne hφ_orth hlam_nn γ' hγ.symm
  have hnuc := spinNuclearAttraction_of_density_ae Z hw lam γ' hrho
  have hdir := directCoulombEnergy_of_density_ae hw lam (spinOneBodyDensity γ') hrho
  have hex := exchangeEnergy_sum_rankOne hw lam γ' hγ.symm
  rw [hartreeFockEnergy_def]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) hkin hnuc) hdir)
    hex

end PaperLib.LiebThirring

end
