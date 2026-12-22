module

public import PaperLib.Probability.CentralLimitTheorem.MDependentCLT
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

/-!
# Multivariate Stationary $m$-Dependent Central Limit Theorem

This module lifts the scalar stationary $m$-dependent central limit theorem from
`PaperLib.Probability.CentralLimitTheorem.MDependentCLT` to finite-dimensional Euclidean
spaces `EuclideanSpace ℝ ι` via the Gaussian Cramér–Wold device in
`PaperLib.Probability.CentralLimitTheorem.MultivariateDelta`:

1. **Positive semidefiniteness of the truncated long-run covariance matrix**:
   - Given a strictly stationary $m$-dependent $L^2$ process
     $X : \mathbb{Z} \to \Omega \to \mathbb{R}^\iota$, the matrix
     $S_{a,b} = \sum_{r = -m}^m \mathrm{Cov}_\mu(X_{r,a}, X_{0,b})$ is symmetric positive
     semidefinite (`ProbabilityTheory.posSemidef_sum_cov_Icc_of_isMDependentProcess`).
2. **Multivariate stationary $m$-dependent central limit theorem**:
   - Under $\mathbb{E}_\mu[X_0] = 0$, the normalized partial sums
     $N^{-1/2} \sum_{t=1}^N X_t$ converge in distribution to `multivariateGaussian 0 S`
     (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_Icc_of_isMDependentProcess`),
     allowing singular covariance matrices $S$.
3. **Non-vacuity and sharpness witnesses**:
   - Positive witness on `ℤ → Bool` into `EuclideanSpace ℝ (Fin 2)` combining
     `maOneCoordProcess` and `rademacherCoordProcess` (`S 0 0 = 4`, `S 1 1 = 1`, `S ≠ 0`,
     singular `S` of rank $1$, strictly $1$-dependent and not $0$-dependent).
   - Sharpness witness on `Bool` into `EuclideanSpace ℝ (Fin 2)` failing $m$-dependence for
     every $m \in \mathbb{N}$ and failing multivariate Gaussian weak convergence for every
     positive semidefinite `S`.

## Main declarations

* `ProbabilityTheory.posSemidef_sum_cov_Icc_of_isMDependentProcess`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_Icc_of_isMDependentProcess`.
* `ProbabilityTheory.exists_nontrivial_multivariateMDependentCLT_witness`,
  `ProbabilityTheory.exists_nontrivial_multivariate_nonGaussian_without_mDependence`.

## References

* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Multivariate Stationary $m$-Dependent Central Limit Theorem -/

section MultivariateMDependentCLT

private lemma isIntStationaryProcess_postcomp {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : ℤ → Ω → α} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) {f : α → β} (hf : Measurable f) :
    IsIntStationaryProcess (fun t ω ↦ f (X t ω)) μ := by
  rw [isIntStationaryProcess_iff]
  refine ⟨fun t ↦ hf.comp_aemeasurable (hX.aemeasurable t), ?_⟩
  let Φ : (ℤ → α) → (ℤ → β) := fun y t ↦ f (y t)
  have hΦ : Measurable Φ := Measurable.of_eval fun t ↦ hf.comp (measurable_pi_apply t)
  have hcomm : Φ ∘ intShift α = intShift β ∘ Φ := by ext y t; rfl
  have hpath : AEMeasurable (fun ω t ↦ X t ω) μ := AEMeasurable.of_eval hX.aemeasurable
  have hcomp : (fun ω t ↦ f (X t ω)) = Φ ∘ (fun ω t ↦ X t ω) := rfl
  have hmap : μ.map (fun ω t ↦ f (X t ω)) = (μ.map (fun ω t ↦ X t ω)).map Φ := by
    rw [hcomp, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hpath]
  refine ⟨measurable_intShift, ?_⟩
  rw [hmap, Measure.map_map measurable_intShift hΦ, ← hcomm,
    ← Measure.map_map hΦ measurable_intShift, hX.measurePreserving_intShift.map_eq]

private lemma isMDependentProcess_postcomp {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : ℤ → Ω → α} {μ : Measure Ω} {m : ℕ}
    (hX : IsMDependentProcess X μ m) {f : α → β} (hf : Measurable f) :
    IsMDependentProcess (fun t ω ↦ f (X t ω)) μ m := by
  rw [isMDependentProcess_iff]
  intro a b c d hab hcd hsep
  have hle (S : Set ℤ) : TauCeti.Probability.blockSigma (fun t ω ↦ f (X t ω)) S ≤
      TauCeti.Probability.blockSigma X S := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro t ht
    exact hf.comp (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) ht)
  exact indep_of_indep_of_le (hX.indep_blockSigma hab hcd hsep) (hle _) (hle _)

private lemma dotProduct_mulVec_eq_sum_autocovariance_inner
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → EuclideanSpace ℝ ι} {m : ℕ}
    (hstat : IsIntStationaryProcess X μ) (hL2 : MemLp (X 0) 2 μ) (S : Matrix ι ι ℝ)
    (hS : ∀ a b : ι,
      S a b = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ])
    (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ S.mulVec u.ofLp =
      ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        autocovariance (fun t ω ↦ ⟪X t ω, u⟫) μ r := by
  let Xu : ℤ → Ω → ℝ := fun t ω ↦ ⟪X t ω, u⟫
  have hX_mem : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦ (hstat.identDistrib_coord 0 t).memLp_snd hL2
  have hcoord_mem : ∀ (t : ℤ) (a : ι), MemLp (fun ω ↦ X t ω a) 2 μ := fun t a ↦
    (EuclideanSpace.proj a : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' (hX_mem t)
  have hXu_eq : ∀ t : ℤ, Xu t = fun ω ↦ ∑ a : ι, u a * X t ω a := fun t ↦ by
    ext ω
    simp only [Xu, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hXu_mem : ∀ t : ℤ, MemLp (Xu t) 2 μ := fun t ↦ by
    have h1 : Xu t = ⇑(innerSL ℝ u) ∘ X t := by
      ext ω; exact real_inner_comm u (X t ω)
    rw [h1]
    exact (innerSL ℝ u).comp_memLp' (hX_mem t)
  have hautocov (r : ℤ) :
      autocovariance Xu μ r =
        ∑ a : ι, ∑ b : ι, u a * u b * cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ] := by
    rw [autocovariance_apply, hXu_eq r,
      covariance_fun_sum_left (fun a ↦ (hcoord_mem r a).const_mul (u a)) (hXu_mem 0)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hXu_eq 0,
      covariance_fun_sum_right (fun b ↦ (hcoord_mem 0 b).const_mul (u b))
        ((hcoord_mem r a).const_mul (u a))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  calc u.ofLp ⬝ᵥ S.mulVec u.ofLp
      = ∑ a : ι, ∑ b : ι, u a * u b * S a b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ a : ι, ∑ b : ι,
          ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            u a * u b * cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ] := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hS a b, Finset.mul_sum]
    _ = ∑ a : ι, ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          ∑ b : ι, u a * u b * cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ] :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          ∑ a : ι, ∑ b : ι, u a * u b * cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ] :=
          Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance Xu μ r := by
          refine Finset.sum_congr rfl fun r _ ↦ (hautocov r).symm

/-- For a strictly stationary, $m$-dependent, $L^2(\mu)$ Euclidean process
$X : \mathbb{Z} \to \Omega \to \mathbb{R}^\iota$, the truncated long-run covariance matrix
$S_{a,b} = \sum_{r = -m}^m \mathrm{Cov}_\mu(X_{r,a}, X_{0,b})$ is symmetric positive
semidefinite. -/
theorem posSemidef_sum_cov_Icc_of_isMDependentProcess
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → EuclideanSpace ℝ ι} {m : ℕ}
    (hstat : IsIntStationaryProcess X μ)
    (hmdep : IsMDependentProcess X μ m)
    (hL2 : MemLp (X 0) 2 μ)
    (S : Matrix ι ι ℝ)
    (hS : ∀ a b : ι,
      S a b = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ]) :
    S.PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian.ext_iff]
    intro a b
    simp only [star_trivial]
    have hcov_symm (r : ℤ) :
        cov[fun ω ↦ X r ω b, fun ω ↦ X 0 ω a; μ] =
          cov[fun ω ↦ X (-r) ω a, fun ω ↦ X 0 ω b; μ] := by
      let ψ : (ℤ → EuclideanSpace ℝ ι) → ℝ × ℝ := fun y ↦ (y r b, y 0 a)
      have hψ : Measurable ψ :=
        ((EuclideanSpace.proj b).continuous.measurable.comp (measurable_pi_apply r)).prodMk
          ((EuclideanSpace.proj a).continuous.measurable.comp (measurable_pi_apply 0))
      have hid := (hstat.identDistrib_shift (-r)).comp hψ
      have hL : (ψ ∘ fun ω t ↦ X (t + (-r)) ω) = fun ω ↦ (X 0 ω b, X (-r) ω a) := by
        ext ω <;> simp [ψ]
      have hR : (ψ ∘ fun ω t ↦ X t ω) = fun ω ↦ (X r ω b, X 0 ω a) := rfl
      rw [hL, hR] at hid
      have hmap :
          cov[fun ω ↦ X 0 ω b, fun ω ↦ X (-r) ω a; μ] =
            cov[fun ω ↦ X r ω b, fun ω ↦ X 0 ω a; μ] := by
        rw [← covariance_map_fun continuous_fst.measurable.aestronglyMeasurable
            continuous_snd.measurable.aestronglyMeasurable hid.aemeasurable_fst,
          hid.map_eq,
          covariance_map_fun continuous_fst.measurable.aestronglyMeasurable
            continuous_snd.measurable.aestronglyMeasurable hid.aemeasurable_snd]
      rw [← hmap, covariance_comm]
    rw [hS b a, hS a b]
    simp_rw [hcov_symm]
    refine Finset.sum_equiv (Equiv.neg ℤ) (fun r ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Equiv.neg_apply, Finset.mem_Icc]
    omega
  · intro x
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    let Xu : ℤ → Ω → ℝ := fun t ω ↦ ⟪X t ω, u⟫
    have hproj_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) :=
      (continuous_id.inner continuous_const).measurable
    have hXu_stat : IsIntStationaryProcess Xu μ :=
      isIntStationaryProcess_postcomp hstat hproj_meas
    have hXu_mdep : IsMDependentProcess Xu μ m :=
      isMDependentProcess_postcomp hmdep hproj_meas
    have hXu_L2 : MemLp (Xu 0) 2 μ := by
      have h1 : Xu 0 = ⇑(innerSL ℝ u) ∘ X 0 := by
        ext ω; exact real_inner_comm u (X 0 ω)
      rw [h1]
      exact (innerSL ℝ u).comp_memLp' hL2
    have hquad :
        star x ⬝ᵥ S.mulVec x = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance Xu μ r := by
      simpa only [star_trivial] using
        dotProduct_mulVec_eq_sum_autocovariance_inner hstat hL2 S hS u
    rw [hquad]
    have hXu_weak := hXu_stat.isWeaklyStationary hXu_L2
    exact hXu_weak.sum_Icc_autocovariance_nonneg_of_isMDependentProcess hXu_mdep

/-- **Multivariate stationary $m$-dependent central limit theorem**: if
$X : \mathbb{Z} \to \Omega \to \mathbb{R}^\iota$ is strictly stationary, $m$-dependent, centered
($\mathbb{E}_\mu[X_0] = 0$), and $X_0 \in L^2(\mu)$ on a probability space $(\Omega, \mu)$, then
$N^{-1/2} \sum_{t=1}^N X_t$ converges in distribution as $N \to \infty$ to any random vector
$Z$ with law `multivariateGaussian 0 S`, where
$S_{a,b} = \sum_{r = -m}^m \mathrm{Cov}_\mu(X_{r,a}, X_{0,b})$ (including singular $S$). -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_Icc_of_isMDependentProcess
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℤ → Ω → EuclideanSpace ℝ ι} {m : ℕ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hstat : IsIntStationaryProcess X μ)
    (hmdep : IsMDependentProcess X μ m)
    (hL2 : MemLp (X 0) 2 μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (S : Matrix ι ι ℝ)
    (hS : ∀ a b : ι,
      S a b = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ])
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ (Real.sqrt N)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
      atTop Z (fun _ ↦ μ) P' := by
  have hS_psd : S.PosSemidef :=
    posSemidef_sum_cov_Icc_of_isMDependentProcess hstat hmdep hL2 S hS
  have hmeas (N : ℕ) :
      AEMeasurable (fun ω ↦ (Real.sqrt N)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω) μ :=
    (measurable_const_smul (Real.sqrt N)⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun t _ ↦ hstat.aemeasurable t)
  rw [tendstoInDistribution_multivariateGaussian_iff hS_psd hmeas hZ]
  intro u
  let Xu : ℤ → Ω → ℝ := fun t ω ↦ ⟪X t ω, u⟫
  have hproj_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hXu_stat : IsIntStationaryProcess Xu μ :=
    isIntStationaryProcess_postcomp hstat hproj_meas
  have hXu_mdep : IsMDependentProcess Xu μ m :=
    isMDependentProcess_postcomp hmdep hproj_meas
  have hXu_L2 : MemLp (Xu 0) 2 μ := by
    have h1 : Xu 0 = ⇑(innerSL ℝ u) ∘ X 0 := by
      ext ω; exact real_inner_comm u (X 0 ω)
    rw [h1]
    exact (innerSL ℝ u).comp_memLp' hL2
  have hXu_mean : ∫ ω, Xu 0 ω ∂μ = 0 := by
    have h1 : (fun ω ↦ Xu 0 ω) = fun ω ↦ innerSL ℝ u (X 0 ω) := by
      ext ω; exact real_inner_comm u (X 0 ω)
    rw [h1, (innerSL ℝ u).integral_comp_comm (hL2.integrable one_le_two), hmean, map_zero]
  have h1d := tendstoInDistribution_inv_sqrt_mul_sum_Icc_of_isMDependentProcess
    hXu_stat hXu_mdep hXu_L2 hXu_mean
  have hv_eq :
      Real.toNNReal (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance Xu μ r) =
        NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) (hS_psd.dotProduct_mulVec_nonneg u.ofLp) := by
    apply NNReal.eq
    have hnn : 0 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp := by
      simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg u.ofLp
    rw [← dotProduct_mulVec_eq_sum_autocovariance_inner hstat hL2 S hS u,
      Real.coe_toNNReal _ hnn]
    rfl
  have hpt (N : ℕ) (ω : Ω) :
      (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Xu t ω =
        ⟪(Real.sqrt N)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω, u⟫ := by
    rw [real_inner_smul_left, sum_inner]
  simpa only [inner_zero_left, hpt, hv_eq] using h1d

end MultivariateMDependentCLT

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` non-vacuity witness for the multivariate stationary $m$-dependent CLT:
on `ℤ → Bool`, the process `X t ω = toLp 2 ![maOneCoordProcess t ω, rademacherCoordProcess t ω]`
is strictly stationary, centered, $1$-dependent, and not $0$-dependent, with nonzero singular
long-run covariance matrix `S` (`S 0 0 = 4`, `S 1 1 = 1`), and its normalized partial sums
converge in distribution to `multivariateGaussian 0 S`. -/
theorem exists_nontrivial_multivariateMDependentCLT_witness :
    Nontrivial (ℤ → Bool) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (μ : Measure (ℤ → Bool)) (X : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 2))
        (S : Matrix (Fin 2) (Fin 2) ℝ) (_ : IsProbabilityMeasure μ),
        IsIntStationaryProcess X μ ∧
        IsMDependentProcess X μ 1 ∧
        ¬ IsMDependentProcess X μ 0 ∧
        S.PosSemidef ∧
        S ≠ 0 ∧
        S 0 0 = 4 ∧
        S 1 1 = 1 ∧
        (∀ a b : Fin 2,
          S a b = ∑ r ∈ Finset.Icc (-1 : ℤ) 1,
            cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ]) ∧
        TendstoInDistribution
          (fun N : ℕ ↦ fun ω ↦ (Real.sqrt N)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ μ) (multivariateGaussian 0 S) := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let X : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
    toLp 2 ![maOneCoordProcess t ω, rademacherCoordProcess t ω]
  let S : Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦
    ∑ r ∈ Finset.Icc (-1 : ℤ) 1, cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ]
  have hntE : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hmeas_vec : ∀ t : ℤ,
      Measurable fun ω : ℤ → Bool ↦ ![maOneCoordProcess t ω, rademacherCoordProcess t ω] := by
    intro t
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact (hφ.comp (measurable_pi_apply t)).add (hφ.comp (measurable_pi_apply (t - 1)))
    · exact hφ.comp (measurable_pi_apply t)
  have hmeas : ∀ t : ℤ, Measurable (X t) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp (hmeas_vec t)
  have hstat : IsIntStationaryProcess X μ := by
    rw [isIntStationaryProcess_iff]
    refine ⟨fun t ↦ (hmeas t).aemeasurable, ?_⟩
    let F : (ℤ → Bool) → (ℤ → EuclideanSpace ℝ (Fin 2)) := fun ω t ↦ X t ω
    have hF : Measurable F := Measurable.of_eval hmeas
    have hcomm : F ∘ intShift Bool = intShift (EuclideanSpace ℝ (Fin 2)) ∘ F := by
      ext ω t i
      fin_cases i <;>
        simp only [Function.comp_apply, F, X, intShift_apply, PiLp.toLp_apply,
          maOneCoordProcess_apply, rademacherCoordProcess_apply, sub_add_cancel,
          add_sub_cancel_right] <;>
        rfl
    have hmp := measurePreserving_intShift_infinitePi_const fairCoinMeasure
    refine ⟨measurable_intShift, ?_⟩
    change (μ.map F).map (intShift (EuclideanSpace ℝ (Fin 2))) = μ.map F
    rw [Measure.map_map measurable_intShift hF, ← hcomm,
      ← Measure.map_map hF measurable_intShift, show Measure.map (intShift Bool) μ = μ from
        hmp.map_eq]
  have hmdep1 : IsMDependentProcess X μ 1 := by
    rw [isMDependentProcess_iff]
    intro a b c d _ _ hsep
    let Z : ℤ → (ℤ → Bool) → Bool := fun s ω ↦ ω s
    have hZ_indep : iIndepFun Z μ :=
      iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure) (fun _ : ℤ ↦ measurable_id)
    have hsub (u v : ℤ) :
        TauCeti.Probability.blockSigma X (Set.Icc u v) ≤
          TauCeti.Probability.blockSigma Z (Set.Icc (u - 1) v) := by
      rw [TauCeti.Probability.blockSigma_le_iff]
      intro t ht
      simp only [Set.mem_Icc] at ht
      let mZ : MeasurableSpace (ℤ → Bool) := TauCeti.Probability.blockSigma Z (Set.Icc (u - 1) v)
      have ht0 : Measurable[mZ] (Z t) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_Icc.mpr ⟨by omega, ht.2⟩)
      have ht1 : Measurable[mZ] (Z (t - 1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hε0 : Measurable[mZ] (rademacherCoordProcess t) := fun _ hs ↦ ht0 (hφ hs)
      have hε1 : Measurable[mZ] (rademacherCoordProcess (t - 1)) := fun _ hs ↦ ht1 (hφ hs)
      have hma : Measurable[mZ] (maOneCoordProcess t) := hε0.add hε1
      have hvec : Measurable[mZ]
          (fun ω : ℤ → Bool ↦ ![maOneCoordProcess t ω, rademacherCoordProcess t ω]) :=
        (@measurable_pi_iff (ℤ → Bool) (Fin 2) (fun _ ↦ ℝ) mZ _ _).mpr fun i ↦ by
          fin_cases i
          · exact hma
          · exact hε0
      exact fun _ hs ↦ hvec ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable hs)
    have hdisj : Disjoint (Set.Icc (a - 1) b) (Set.Icc (c - 1) d) := by
      rw [Set.disjoint_left]
      intro s hs1 hs2
      simp only [Set.mem_Icc] at hs1 hs2
      omega
    exact indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep
        (fun s ↦ measurable_pi_apply s) hdisj)
      (hsub a b) (hsub c d)
  have hnot0 : ¬ IsMDependentProcess X μ 0 := by
    intro hm0
    have hma0 : IsMDependentProcess maOneCoordProcess μ 0 := by
      have heq : (fun t ω ↦ (EuclideanSpace.proj (0 : Fin 2)) (X t ω)) = maOneCoordProcess := rfl
      rw [← heq]
      exact isMDependentProcess_postcomp hm0
        (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    exact not_isMDependentProcess_zero_maOneCoordProcess hma0
  have hL2 : MemLp (X 0) 2 μ := by
    refine MemLp.of_bound (hmeas 0).aestronglyMeasurable 3 (.of_forall fun ω ↦ ?_)
    have hnorm_sq : ‖X 0 ω‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : |maOneCoordProcess 0 ω| ≤ 2 := by
        rw [maOneCoordProcess_apply, rademacherCoordProcess_apply, rademacherCoordProcess_apply]
        by_cases h0b : ω 0 <;> by_cases h1b : ω (-1) <;> simp [h0b, h1b] <;> norm_num
      have h1 : |rademacherCoordProcess 0 ω| ≤ 1 := by
        rw [rademacherCoordProcess_apply]
        by_cases h0b : ω 0 <;> simp [h0b]
      have hsq0 : (X 0 ω 0) ^ 2 ≤ 4 := by
        have h := sq_le_sq.mpr (show |X 0 ω 0| ≤ |2| by simpa [X] using h0)
        linarith
      have hsq1 : (X 0 ω 1) ^ 2 ≤ 1 := by
        have h := sq_le_sq.mpr (show |X 0 ω 1| ≤ |1| by simpa [X] using h1)
        linarith
      linarith
    exact (abs_le_of_sq_le_sq' hnorm_sq (by norm_num)).2
  have hmean : ∫ ω, X 0 ω ∂μ = 0 := by
    ext i
    have hcomm := (EuclideanSpace.proj i).integral_comp_comm (hL2.integrable one_le_two)
    change (EuclideanSpace.proj i) (∫ ω, X 0 ω ∂μ) = 0
    rw [← hcomm]
    fin_cases i
    · exact integral_maOneCoordProcess 0
    · exact isWhiteNoise_rademacherCoordProcess.integral_eq_zero 0
  have hS : ∀ a b : Fin 2,
      S a b = ∑ r ∈ Finset.Icc (-1 : ℤ) 1, cov[fun ω ↦ X r ω a, fun ω ↦ X 0 ω b; μ] :=
    fun _ _ ↦ rfl
  have hS_psd : S.PosSemidef :=
    posSemidef_sum_cov_Icc_of_isMDependentProcess hstat hmdep1 hL2 S hS
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hS00 : S 0 0 = 4 := by
    have hcoord0 (r : ℤ) : (fun ω ↦ X r ω 0) = maOneCoordProcess r := rfl
    simp only [S, hcoord0, hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hneg1 : cov[maOneCoordProcess (-1), maOneCoordProcess 0; μ] = 1 := by
      rw [← autocovariance_apply, isWeaklyStationary_maOneCoordProcess.autocovariance_neg 1,
        autocovariance_apply, cov_maOneCoordProcess_one_zero]
    have h0 : cov[maOneCoordProcess 0, maOneCoordProcess 0; μ] = 2 := by
      rw [covariance_self (isWeaklyStationary_maOneCoordProcess.memLp 0).aemeasurable,
        variance_maOneCoordProcess 0]
    rw [hneg1, h0, cov_maOneCoordProcess_one_zero]
    norm_num
  have hS11 : S 1 1 = 1 := by
    have hcoord1 (r : ℤ) : (fun ω ↦ X r ω 1) = rademacherCoordProcess r := rfl
    simp only [S, hcoord1, hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hε := isWhiteNoise_rademacherCoordProcess
    rw [hε.cov_eq_zero (by decide : (-1 : ℤ) ≠ 0),
      covariance_self (hε.memLp 0).aemeasurable, hε.variance_eq 0,
      hε.cov_eq_zero (by decide : (1 : ℤ) ≠ 0)]
    norm_num
  have hS_ne : S ≠ 0 := fun h ↦ by
    have h1 : S 1 1 = 0 := by rw [h]; rfl
    linarith [hS11]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_Icc_of_isMDependentProcess
    (Z := id) hstat hmdep1 hL2 hmean S hS HasLaw.id
  exact ⟨inferInstance, hntE, μ, X, S, instIsProbabilityMeasureInfinitePiFairCoinMeasure,
    hstat, hmdep1, hnot0, hS_psd, hS_ne, hS00, hS11, hS, hclt⟩

/-- Sharpness witness on `Bool` into `EuclideanSpace ℝ (Fin 2)`: embedding the constant-in-time
Rademacher process from `exists_nontrivial_isIntStationary_nonGaussian_without_mDependence` along
`EuclideanSpace.single 0 1` yields a strictly stationary, centered, unit-coordinate-variance
$L^2$ process that fails $m$-dependence for every $m \in \mathbb{N}$ and fails to converge in
distribution to `multivariateGaussian 0 S` for every positive semidefinite matrix `S`. -/
theorem exists_nontrivial_multivariate_nonGaussian_without_mDependence :
    Nontrivial Bool ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (Y : ℤ → Bool → EuclideanSpace ℝ (Fin 2)),
        IsIntStationaryProcess Y fairCoinMeasure ∧
        MemLp (Y 0) 2 fairCoinMeasure ∧
        (∫ b, Y 0 b ∂fairCoinMeasure = 0) ∧
        (Var[fun b ↦ Y 0 b 0; fairCoinMeasure] = 1) ∧
        (∀ m : ℕ, ¬ IsMDependentProcess Y fairCoinMeasure m) ∧
        (∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef →
          ¬ TendstoInDistribution
            (fun N : ℕ ↦ fun b ↦
              (Real.sqrt N)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Y t b)
            atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (fun _ ↦ fairCoinMeasure) (multivariateGaussian 0 S)) := by
  obtain ⟨hBool_nt, Z, hZ_stat, hZ_weak, hZ_mean, hZ_var, hZ_not_mdep, hZ_not_gauss⟩ :=
    exists_nontrivial_isIntStationary_nonGaussian_without_mDependence
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hntE : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, e0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [e0] at h0⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ z • e0
  have hg_meas : Measurable g := (continuous_id.smul continuous_const).measurable
  let Y : ℤ → Bool → EuclideanSpace ℝ (Fin 2) := fun t b ↦ g (Z t b)
  have hY_stat : IsIntStationaryProcess Y fairCoinMeasure :=
    isIntStationaryProcess_postcomp hZ_stat hg_meas
  have hY_L2 : MemLp (Y 0) 2 fairCoinMeasure :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight e0).comp_memLp' (hZ_weak.memLp 0)
  have hY_mean : ∫ b, Y 0 b ∂fairCoinMeasure = 0 := by
    change ∫ b, Z 0 b • e0 ∂fairCoinMeasure = 0
    rw [integral_smul_const, hZ_mean, zero_smul]
  have hY_coord0 (t : ℤ) (b : Bool) : Y t b 0 = Z t b := by
    simp [Y, g, e0]
  have hY_inner (t : ℤ) (b : Bool) : ⟪Y t b, e0⟫ = Z t b := by
    simp [Y, g, e0, EuclideanSpace.inner_single_right]
  have hY_var : Var[fun b ↦ Y 0 b 0; fairCoinMeasure] = 1 := by
    simpa [hY_coord0] using hZ_var
  have hY_not_mdep : ∀ m : ℕ, ¬ IsMDependentProcess Y fairCoinMeasure m := by
    intro m hm
    have hZ_m : IsMDependentProcess Z fairCoinMeasure m := by
      have heq : (fun t b ↦ ⟪Y t b, e0⟫) = Z := by
        ext t b; exact hY_inner t b
      rw [← heq]
      exact isMDependentProcess_postcomp hm (continuous_id.inner continuous_const).measurable
    exact hZ_not_mdep m hZ_m
  refine ⟨hBool_nt, hntE, Y, hY_stat, hY_L2, hY_mean, hY_var, hY_not_mdep, fun S hS hclt ↦ ?_⟩
  have hmeas_sum (N : ℕ) :
      AEMeasurable (fun b ↦ (Real.sqrt N)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Y t b)
        fairCoinMeasure :=
    (measurable_const_smul (Real.sqrt N)⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun t _ ↦ hY_stat.aemeasurable t)
  have hproj := (tendstoInDistribution_multivariateGaussian_iff hS hmeas_sum HasLaw.id).mp hclt e0
  have hpt (N : ℕ) (b : Bool) :
      ⟪(Real.sqrt N)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Y t b, e0⟫ =
        (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Z t b := by
    rw [real_inner_smul_left, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ hY_inner t b
  simp only [inner_zero_left, hpt] at hproj
  exact hZ_not_gauss
    (NNReal.mk (e0.ofLp ⬝ᵥ S.mulVec e0.ofLp) (hS.dotProduct_mulVec_nonneg e0.ofLp)) hproj

end Witnesses

end ProbabilityTheory
