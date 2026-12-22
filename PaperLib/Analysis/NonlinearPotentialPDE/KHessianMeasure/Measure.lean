/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniformly $(k - 1)$-Convex Domains, Trudinger–Wang Measures, and Radial Torsion Witnesses

Tangential shape operators and uniformly $(k - 1)$-convex $C^2$ domains (with Euclidean ball
witnesses), vague (weak-$*$) convergence and uniqueness of locally finite Borel limits on open sets,
Trudinger–Wang $k$-Hessian measure operators with degree-$0$ and non-tautology witnesses, boundary
collar continuity and weak Dirichlet solutions, monotone envelopes, and an unconditional
middle-dimensional ($N = 2k$) radial torsion Wolff-potential witness via
`TauCeti.truncatedWolffPotential`.

## Main declarations

* `TauCeti.PDE.tangentialShapeOp`, `TauCeti.PDE.IsUniformlyKMinusOneConvexDomain`,
  `TauCeti.PDE.isUniformlyKMinusOneConvexDomain_ball`,
  `TauCeti.PDE.not_isUniformlyKMinusOneConvexDomain_univ`.
* `TauCeti.PDE.TendstoVaguelyOn`, `TauCeti.PDE.eq_restrict_of_tendstoVaguelyOn`,
  `TauCeti.PDE.IsTrudingerWangMeasureOp`, `TauCeti.PDE.isTrudingerWangMeasureOp_zero_degree_volume`,
  `TauCeti.PDE.exists_isTrudingerWangMeasureOp_ball_zero_degree`,
  `TauCeti.PDE.not_isTrudingerWangMeasureOp_zero`,
  `TauCeti.PDE.not_isTrudingerWangMeasureOp_volume_of_one_le`.
* `TauCeti.PDE.ContinuousNearBoundaryZero`,
  `TauCeti.PDE.not_continuousNearBoundaryZero_const_one`, `TauCeti.PDE.IsKHessianDirichletSol`,
  `TauCeti.PDE.isKHessianDirichletSol_zero`, `TauCeti.PDE.not_isKHessianDirichletSol_const_neg_one`,
  `TauCeti.PDE.toReal_le_toReal_of_nonneg`.
* `TauCeti.PDE.monotoneEnvelopeOn`, `TauCeti.PDE.radialTorsionReal`, `TauCeti.PDE.radialTorsion`,
  `TauCeti.PDE.radialTorsion_le_middle_dim_truncatedWolffPotential`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped CompactlySupported ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti.PDE

section DomainsAndMeasures

variable {N : ℕ}

/-- Tangential shape operator $\|\nabla\rho(x)\|^{-1} P_\nu D^2\rho(x) P_\nu$ of a defining
function $\rho : \mathbb{R}^N \to \mathbb{R}$, where $\nu = \|\nabla\rho(x)\|^{-1}\nabla\rho(x)$
and $P_\nu = I - \nu\nu^\top$. -/
def tangentialShapeOp (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  let g : EuclideanSpace ℝ (Fin N) := gradient ρ x
  let ν : Fin N → ℝ := (‖g‖⁻¹ • g).ofLp
  let P : Matrix (Fin N) (Fin N) ℝ := 1 - Matrix.vecMulVec ν ν
  ‖g‖⁻¹ • (P * euclidHessian ρ x * P)

/-- Definitional unfolding of `tangentialShapeOp ρ x`. -/
theorem tangentialShapeOp_def (ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    tangentialShapeOp ρ x =
      let g : EuclideanSpace ℝ (Fin N) := gradient ρ x
      let ν : Fin N → ℝ := (‖g‖⁻¹ • g).ofLp
      let P : Matrix (Fin N) (Fin N) ℝ := 1 - Matrix.vecMulVec ν ν
      ‖g‖⁻¹ • (P * euclidHessian ρ x * P) := (rfl)

/-- Connected bounded nonempty uniformly $(k - 1)$-convex $C^2$ domain
$\Omega \subseteq \mathbb{R}^N$. -/
def IsUniformlyKMinusOneConvexDomain (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ),
      ContDiff ℝ 2 ρ ∧ 0 < c ∧
      Ω = {x | ρ x < 0} ∧ frontier Ω = {x | ρ x = 0} ∧
      (∀ x ∈ frontier Ω, gradient ρ x ≠ 0) ∧
      ∀ x ∈ frontier Ω, ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        c ≤ elemSymmMatrix j (tangentialShapeOp ρ x)

/-- Characterization of `IsUniformlyKMinusOneConvexDomain k Ω` by openness, connectedness,
boundedness, and existence of a $C^2$ defining function with uniformly positive boundary curvature
invariants of order $1 \le j \le k - 1$. -/
@[grind =]
theorem isUniformlyKMinusOneConvexDomain_iff (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsUniformlyKMinusOneConvexDomain k Ω ↔
      IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
        ∃ (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ),
          ContDiff ℝ 2 ρ ∧ 0 < c ∧
          Ω = {x | ρ x < 0} ∧ frontier Ω = {x | ρ x = 0} ∧
          (∀ x ∈ frontier Ω, gradient ρ x ≠ 0) ∧
          ∀ x ∈ frontier Ω, ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
            c ≤ elemSymmMatrix j (tangentialShapeOp ρ x) := Iff.rfl

/-- Every uniformly $(k - 1)$-convex domain is open. -/
theorem IsUniformlyKMinusOneConvexDomain.isOpen {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (h : IsUniformlyKMinusOneConvexDomain k Ω) : IsOpen Ω := h.1

/-- Every uniformly $(k - 1)$-convex domain is connected. -/
theorem IsUniformlyKMinusOneConvexDomain.isConnected {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (h : IsUniformlyKMinusOneConvexDomain k Ω) : IsConnected Ω := h.2.1

/-- Every uniformly $(k - 1)$-convex domain is bounded. -/
theorem IsUniformlyKMinusOneConvexDomain.isBounded {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (h : IsUniformlyKMinusOneConvexDomain k Ω) : Bornology.IsBounded Ω := h.2.2.1

/-- Every uniformly $(k - 1)$-convex domain is nonempty. -/
theorem IsUniformlyKMinusOneConvexDomain.nonempty {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (h : IsUniformlyKMinusOneConvexDomain k Ω) : Ω.Nonempty := h.2.1.nonempty

/-- Every Euclidean ball $B_R(0) \subseteq \mathbb{R}^N$ ($1 \le k \le N$, $R > 0$) is a bounded
uniformly $(k - 1)$-convex $C^2$ domain. -/
theorem isUniformlyKMinusOneConvexDomain_ball {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {R : ℝ}
    (hR : 0 < R) :
    IsUniformlyKMinusOneConvexDomain k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
  have hN : 1 ≤ N := hk1.trans hkN
  have : NeZero N := ⟨by omega⟩
  refine ⟨Metric.isOpen_ball,
    (convex_ball (0 : EuclideanSpace ℝ (Fin N)) R).isConnected ⟨0, Metric.mem_ball_self hR⟩,
    Metric.isBounded_ball, ?_⟩
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * R ^ 2
  set c : ℝ := (min 1 R⁻¹) ^ (k - 1)
  have hρ_grad : ∀ x : EuclideanSpace ℝ (Fin N), gradient ρ x = x := fun x ↦ by
    have hhalf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (innerSL ℝ x) x := by
      have h := ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
      have hL : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _)) =
          innerSL ℝ x := by
        ext v; simp [two_smul]; ring
      exact hL ▸ h
    have hgrad : HasGradientAt ρ x x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hhalf.sub_const ((1 / 2 : ℝ) * R ^ 2) using 1
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    exact hgrad.gradient
  have hρ_hess : ∀ x : EuclideanSpace ℝ (Fin N), euclidHessian ρ x = 1 := fun x ↦ by
    have hsub : ρ = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (-(1 / 2 : ℝ) * R ^ 2) :=
      funext fun y ↦ by simp [ρ, sub_eq_add_neg]
    rw [hsub, euclidHessian_add_const, euclidHessian_half_norm_sq]
  refine ⟨ρ, c, (contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const,
    pow_pos (lt_min one_pos (inv_pos.mpr hR)) (k - 1), ?_, ?_, ?_, ?_⟩
  · ext x; simp only [Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, ρ, sub_lt_zero]
    exact ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) hR.ne']
    ext x; simp only [Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq, ρ, sub_eq_zero]
    exact ⟨fun hx ↦ by rw [hx], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  · intro x hx
    rw [hρ_grad]; rw [frontier_ball _ hR.ne', Metric.mem_sphere, dist_zero_right] at hx
    intro hx0; rw [hx0, norm_zero] at hx; exact hR.ne hx
  · intro x hx j hj1 hjk
    have hx_norm : ‖x‖ = R := by
      simpa [frontier_ball _ hR.ne', Metric.mem_sphere, dist_zero_right] using hx
    set ν : Fin N → ℝ := (R⁻¹ • x).ofLp
    have hν_unit : ν ⬝ᵥ ν = 1 := by
      have hdot : ν ⬝ᵥ ν = ‖R⁻¹ • x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hdot, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        hx_norm, inv_mul_cancel₀ hR.ne', one_pow]
    have hP_idem : (1 - Matrix.vecMulVec ν ν) * (1 - Matrix.vecMulVec ν ν) =
        1 - Matrix.vecMulVec ν ν := by
      have hvv : Matrix.vecMulVec ν ν * Matrix.vecMulVec ν ν = Matrix.vecMulVec ν ν := by
        ext i l
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ m, ν i * ν m * (ν m * ν l)
            = ν i * (ν ⬝ᵥ ν) * ν l := by
                simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ν i * ν l := by rw [hν_unit, mul_one]
      simp only [sub_mul, mul_sub, one_mul, mul_one, hvv]; abel
    have hshape : tangentialShapeOp ρ x = R⁻¹ • (1 - Matrix.vecMulVec ν ν) := by
      simp only [tangentialShapeOp, hρ_grad, hx_norm, hρ_hess, Matrix.mul_one]
      exact congrArg (R⁻¹ • ·) hP_idem
    rw [hshape, elemSymmMatrix_smul_proj_unit hN hν_unit (inv_pos.mpr hR)]
    have hmin_pos : 0 < min (1 : ℝ) R⁻¹ := lt_min one_pos (inv_pos.mpr hR)
    have hpow_le : c ≤ (R⁻¹) ^ j :=
      (pow_le_pow_of_le_one hmin_pos.le (min_le_left _ _) hjk).trans
        (pow_le_pow_left₀ hmin_pos.le (min_le_right _ _) j)
    have hch_ge : (1 : ℝ) ≤ (Nat.choose (N - 1) j : ℝ) :=
      Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
    nlinarith [pow_pos (inv_pos.mpr hR) j]

/-- For $N \ge 1$, the whole space $\mathbb{R}^N$ is unbounded and therefore not a uniformly
$(k - 1)$-convex domain. -/
theorem not_isUniformlyKMinusOneConvexDomain_univ (hN : 1 ≤ N) (k : ℕ) :
    ¬ IsUniformlyKMinusOneConvexDomain k (Set.univ : Set (EuclideanSpace ℝ (Fin N))) := by
  intro h
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    |>.mp h.isBounded
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx : (max R 0 + 1) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
    hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), he₀, mul_one] at hx
  linarith [le_max_left R 0]

/-- Vague (weak-$*$) convergence of a sequence of Borel measures on $\Omega$: for every
$\varphi \in C_c(X, \mathbb{R})$ with $\mathrm{supp}(\varphi) \subseteq \Omega$,
$\int_\Omega \varphi\,d\mu_m \to \int_\Omega \varphi\,d\mu$. -/
def TendstoVaguelyOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Ω : Set X) (μSeq : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ φ : C_c(X, ℝ), tsupport φ ⊆ Ω →
    Tendsto (fun m ↦ ∫ x in Ω, φ x ∂(μSeq m)) atTop (𝓝 (∫ x in Ω, φ x ∂μ))

/-- Characterization of vague convergence `TendstoVaguelyOn Ω μSeq μ` by convergence of integrals
against all compactly supported continuous test functions supported in $\Omega$. -/
@[grind =]
theorem tendstoVaguelyOn_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Ω : Set X) (μSeq : ℕ → Measure X) (μ : Measure X) :
    TendstoVaguelyOn Ω μSeq μ ↔
      ∀ φ : C_c(X, ℝ), tsupport φ ⊆ Ω →
        Tendsto (fun m ↦ ∫ x in Ω, φ x ∂(μSeq m)) atTop (𝓝 (∫ x in Ω, φ x ∂μ)) := Iff.rfl

/-- `TendstoVaguelyOn` depends only on the restrictions of measures to $\Omega$. -/
theorem tendstoVaguelyOn_congr_restrict {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {Ω : Set X} {μSeq νSeq : ℕ → Measure X} {μ ν : Measure X}
    (hseq : ∀ m, (μSeq m).restrict Ω = (νSeq m).restrict Ω) (hlim : μ.restrict Ω = ν.restrict Ω) :
    TendstoVaguelyOn Ω μSeq μ ↔ TendstoVaguelyOn Ω νSeq ν := by
  simp only [tendstoVaguelyOn_iff, hseq, hlim]

/-- A constant sequence of measures converges vaguely on $\Omega$ to itself. -/
theorem tendstoVaguelyOn_const {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Ω : Set X) (μ : Measure X) : TendstoVaguelyOn Ω (fun _ ↦ μ) μ :=
  fun _ _ ↦ tendsto_const_nhds

/-- Uniqueness of locally finite Borel vague limits on an open subset
$\Omega \subseteq \mathbb{R}^N$. -/
theorem eq_restrict_of_tendstoVaguelyOn {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ_fin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → μ K < ⊤)
    (hν_fin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → ν K < ⊤)
    (hμ : TendstoVaguelyOn Ω μSeq μ) (hν : TendstoVaguelyOn Ω μSeq ν) :
    μ.restrict Ω = ν.restrict Ω := by
  let _ : LocallyCompactSpace Ω := hΩ.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hme : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin N)) :=
    MeasurableEmbedding.subtypeVal hΩ.measurableSet
  have hcomap : ∀ (η : Measure (EuclideanSpace ℝ (Fin N))) (s : Set Ω), MeasurableSet s →
      η.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N)) s = η (Subtype.val '' s) := fun η s hs ↦
    Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ hme.measurableSet_image.mpr h) η hs
  have hlf : ∀ {η : Measure (EuclideanSpace ℝ (Fin N))},
      (∀ K, IsCompact K → K ⊆ Ω → η K < ⊤) →
      IsLocallyFiniteMeasure (η.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N))) := fun {η} hfin ↦
    ⟨fun x ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x.val x.property
      refine ⟨Subtype.val ⁻¹' Metric.closedBall x.val (r / 2),
        continuous_subtypeVal.continuousAt.preimage_mem_nhds
          (Metric.closedBall_mem_nhds x.val (half_pos hr)), ?_⟩
      rw [hcomap η _ (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (hfin _ (isCompact_closedBall _ _)
        ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball))⟩
  have hint_eq : ∀ φ : C_c(EuclideanSpace ℝ (Fin N), ℝ), tsupport φ ⊆ Ω →
      ∫ x in Ω, φ x ∂μ = ∫ x in Ω, φ x ∂ν := fun φ hφ ↦ tendsto_nhds_unique (hμ φ hφ) (hν φ hφ)
  have hle_compact : ∀ {η₁ η₂ : Measure (EuclideanSpace ℝ (Fin N))},
      (∀ K, IsCompact K → K ⊆ Ω → η₁ K < ⊤) → (∀ K, IsCompact K → K ⊆ Ω → η₂ K < ⊤) →
      (∀ φ : C_c(EuclideanSpace ℝ (Fin N), ℝ), tsupport φ ⊆ Ω →
        ∫ x in Ω, φ x ∂η₁ = ∫ x in Ω, φ x ∂η₂) →
      ∀ K' : Set Ω, IsCompact K' →
        η₁.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N)) K' ≤
          η₂.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N)) K' := by
    intro η₁ η₂ h₁ h₂ heq K' hK'
    let _ : IsLocallyFiniteMeasure (η₂.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N))) := hlf h₂
    rw [Set.measure_eq_iInf_isOpen K' (η₂.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N)))]
    refine le_iInf fun U' ↦ le_iInf fun hKU' ↦ le_iInf fun hU'o ↦ ?_
    set K : Set (EuclideanSpace ℝ (Fin N)) := Subtype.val '' K'
    set U : Set (EuclideanSpace ℝ (Fin N)) := Subtype.val '' U'
    have hK : IsCompact K := hK'.image continuous_subtypeVal
    have hUo : IsOpen U := hΩ.isOpenEmbedding_subtypeVal.isOpenMap U' hU'o
    have hUΩ : U ⊆ Ω := Subtype.coe_image_subset Ω U'
    obtain ⟨χ, hχ1, hχcomp, hχsub, hχrange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hUo (image_mono hKU')
    let φ : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨χ, hχcomp⟩
    have hφ_int : ∀ {η : Measure (EuclideanSpace ℝ (Fin N))},
        (∀ L, IsCompact L → L ⊆ Ω → η L < ⊤) → Integrable φ (η.restrict Ω) := fun {η} hη ↦ by
      refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
      have hpt : ∀ x, ‖φ x‖ₑ ≤ (tsupport φ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x :=
        fun x ↦ by
          by_cases hx : x ∈ tsupport φ
          · rw [indicator_of_mem hx, Pi.one_apply, show φ x = χ x from rfl,
              Real.eNorm_eq_ofReal (hχrange x).1]
            exact ENNReal.ofReal_le_one.mpr (hχrange x).2
          · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, eNorm_zero]
      exact ((lintegral_mono_set (subset_univ Ω)).trans ((lintegral_mono hpt).trans_eq
        (by simp [lintegral_indicator (isClosed_tsupport _).measurableSet]))).trans_lt
        (hη _ φ.hasCompactSupport (hχsub.trans hUΩ))
    have hK_le : η₁ K ≤ ∫⁻ x in Ω, ENNReal.ofReal (φ x) ∂η₁ :=
      (by simp : η₁ K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂η₁).trans_le ((setLIntegral_mono' hK.measurableSet
        fun x hx ↦ by rw [show φ x = 1 from hχ1 hx, ENNReal.ofReal_one]).trans
        (lintegral_mono_set (Subtype.coe_image_subset Ω K')))
    have hV_ge : ∫⁻ x in Ω, ENNReal.ofReal (φ x) ∂η₂ ≤ η₂ U := by
      have hpt : ∀ x, ENNReal.ofReal (φ x) ≤
          U.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x := fun x ↦ by
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, Pi.one_apply]; exact ENNReal.ofReal_le_one.mpr (hχrange x).2
        · rw [indicator_of_notMem hx,
            show φ x = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχsub h),
            ENNReal.ofReal_zero]
      exact (lintegral_mono_set (subset_univ Ω)).trans ((lintegral_mono hpt).trans_eq
        (by simp [lintegral_indicator hUo.measurableSet]))
    have hlint₁ := (ofReal_integral_eq_lintegral_ofReal (hφ_int h₁)
      (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := η₁.restrict Ω)).symm
    have hlint₂ := (ofReal_integral_eq_lintegral_ofReal (hφ_int h₂)
      (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := η₂.restrict Ω)).symm
    rw [hcomap η₁ K' hK'.measurableSet, hcomap η₂ U' hU'o.measurableSet]
    exact (hlint₁ ▸ hK_le).trans ((congrArg ENNReal.ofReal (heq φ (hχsub.trans hUΩ))).trans_le
      (hlint₂ ▸ hV_ge))
  let _ : IsLocallyFiniteMeasure (μ.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N))) := hlf hμ_fin
  let _ : IsLocallyFiniteMeasure (ν.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N))) := hlf hν_fin
  have hcomap_eq : μ.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N)) =
      ν.comap ((↑) : Ω → EuclideanSpace ℝ (Fin N)) := by
    apply Measure.OuterRegular.ext_isOpen
    intro U' hU'o
    rw [Measure.Regular.innerRegular.measure_eq_iSup hU'o,
      Measure.Regular.innerRegular.measure_eq_iSup hU'o]
    exact le_antisymm
      (iSup₂_le fun K' hK' ↦ iSup_le fun hK'c ↦ (hle_compact hμ_fin hν_fin hint_eq K' hK'c).trans
        (le_iSup₂_of_le K' hK' (le_iSup_of_le hK'c le_rfl)))
      (iSup₂_le fun K' hK' ↦ iSup_le fun hK'c ↦
        (hle_compact hν_fin hμ_fin (fun φ hφ ↦ (hint_eq φ hφ).symm) K' hK'c).trans
          (le_iSup₂_of_le K' hK' (le_iSup_of_le hK'c le_rfl)))
  rw [← map_comap_subtypeVal hΩ.measurableSet μ, ← map_comap_subtypeVal hΩ.measurableSet ν,
    hcomap_eq]

/-- Trudinger–Wang $k$-Hessian Radon measure operator on $\Omega \subseteq \mathbb{R}^N$: locally
finite on $\Omega$ for every $u \in \Phi^k(\Omega)$, classically consistent on
$C^2(\Omega) \cap \Phi^k(\Omega)$ with $F_k[w]\,dx$, and vaguely continuous under locally
uniformly upper bounded a.e. convergence. -/
def IsTrudingerWangMeasureOp (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  (∀ u ∈ PhiKSubharmonic k Ω,
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → μOp u K < ⊤) ∧
    (∀ (u : EuclideanSpace ℝ (Fin N) → EReal) (w : EuclideanSpace ℝ (Fin N) → ℝ),
      u ∈ PhiKSubharmonic k Ω → ContDiffOn ℝ 2 w Ω → (∀ x ∈ Ω, u x = (w x : EReal)) →
      (μOp u).restrict Ω =
        (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k w x)).restrict Ω) ∧
    (∀ (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal) (u : EuclideanSpace ℝ (Fin N) → EReal),
      (∀ m, uSeq m ∈ PhiKSubharmonic k Ω) → u ∈ PhiKSubharmonic k Ω →
      (∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal)) →
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x))) →
      TendstoVaguelyOn Ω (fun m ↦ μOp (uSeq m)) (μOp u))

/-- Characterization of `IsTrudingerWangMeasureOp k Ω μOp` by local finiteness on compact subsets
of $\Omega$, classical consistency with $F_k[w]\,dx$ on $C^2(\Omega) \cap \Phi^k(\Omega)$, and
vague continuity under locally uniformly upper bounded a.e. convergence. -/
@[grind =]
theorem isTrudingerWangMeasureOp_iff (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))) :
    IsTrudingerWangMeasureOp k Ω μOp ↔
      (∀ u ∈ PhiKSubharmonic k Ω,
          ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → μOp u K < ⊤) ∧
        (∀ (u : EuclideanSpace ℝ (Fin N) → EReal) (w : EuclideanSpace ℝ (Fin N) → ℝ),
          u ∈ PhiKSubharmonic k Ω → ContDiffOn ℝ 2 w Ω → (∀ x ∈ Ω, u x = (w x : EReal)) →
          (μOp u).restrict Ω =
            (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k w x)).restrict Ω) ∧
        (∀ (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal) (u : EuclideanSpace ℝ (Fin N) → EReal),
          (∀ m, uSeq m ∈ PhiKSubharmonic k Ω) → u ∈ PhiKSubharmonic k Ω →
          (∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal)) →
          (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x))) →
          TendstoVaguelyOn Ω (fun m ↦ μOp (uSeq m)) (μOp u)) := Iff.rfl

/-- A Trudinger–Wang measure operator assigns finite measure to every compact subset $K \subseteq
\Omega$ for each $u \in \Phi^k(\Omega)$. -/
theorem IsTrudingerWangMeasureOp.measure_compact_lt_top {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (h : IsTrudingerWangMeasureOp k Ω μOp) {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : u ∈ PhiKSubharmonic k Ω) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : μOp u K < ⊤ := h.1 u hu K hK hKΩ

/-- On $C^2(\Omega) \cap \Phi^k(\Omega)$, a Trudinger–Wang measure operator coincides on $\Omega$
with the classical density measure $F_k[w]\,dx$. -/
theorem IsTrudingerWangMeasureOp.classical_consistent {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (h : IsTrudingerWangMeasureOp k Ω μOp) {u : EuclideanSpace ℝ (Fin N) → EReal}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hu : u ∈ PhiKSubharmonic k Ω)
    (hw : ContDiffOn ℝ 2 w Ω) (heq : ∀ x ∈ Ω, u x = (w x : EReal)) :
    (μOp u).restrict Ω =
      (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k w x)).restrict Ω :=
  h.2.1 u w hu hw heq

/-- Vague continuity of a Trudinger–Wang measure operator under locally uniformly upper bounded a.e.
convergence in $\Phi^k(\Omega)$. -/
theorem IsTrudingerWangMeasureOp.tendstoVaguelyOn {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (h : IsTrudingerWangMeasureOp k Ω μOp) {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {u : EuclideanSpace ℝ (Fin N) → EReal} (huSeq : ∀ m, uSeq m ∈ PhiKSubharmonic k Ω)
    (hu : u ∈ PhiKSubharmonic k Ω)
    (hbdd : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x))) :
    TendstoVaguelyOn Ω (fun m ↦ μOp (uSeq m)) (μOp u) :=
  h.2.2 uSeq u huSeq hu hbdd hae

/-- At degree $k = 0$, the constant Lebesgue measure operator satisfies
`IsTrudingerWangMeasureOp`. -/
theorem isTrudingerWangMeasureOp_zero_degree_volume (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsTrudingerWangMeasureOp 0 Ω (fun _ ↦ (volume : Measure (EuclideanSpace ℝ (Fin N)))) := by
  refine ⟨fun _ _ _ hK _ ↦ hK.measure_lt_top, fun _ _ _ _ _ ↦ ?_,
    fun _ _ _ _ _ _ ↦ tendstoVaguelyOn_const Ω volume⟩
  simp_rw [kHessianOp_zero_deg, ENNReal.ofReal_one]
  rw [show (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]

/-- Non-vacuity witness on nontrivial $\mathbb{R}^N$ ($N \ge 1$) at degree $k = 0$. -/
theorem exists_isTrudingerWangMeasureOp_ball_zero_degree [NeZero N]
    (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin N)))
      (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))),
      IsTrudingerWangMeasureOp 0 (Metric.ball x₀ R) μOp ∧ 0 < μOp 0 (Metric.ball x₀ R) :=
  ⟨inferInstance, fun _ ↦ volume,
    isTrudingerWangMeasureOp_zero_degree_volume (Metric.ball x₀ R),
    Metric.measure_ball_pos volume x₀ hR⟩

/-- Non-tautology witness: for $k \le N$ and $R > 0$, the zero operator fails on $B_R(x_0)$. -/
theorem not_isTrudingerWangMeasureOp_zero {k : ℕ} (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    ¬ IsTrudingerWangMeasureOp k (Metric.ball x₀ R) (fun _ ↦ 0) := by
  intro h
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hw_phi := half_norm_sq_mem_phiKSubharmonic hkN ⟨x₀, Metric.mem_ball_self hR⟩
  have hw_c2 : ContDiffOn ℝ 2 w (Metric.ball x₀ R) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  have happ := congr_arg (fun η : Measure (EuclideanSpace ℝ (Fin N)) ↦ η Set.univ)
    (h.classical_consistent hw_phi hw_c2 (fun _ _ ↦ rfl))
  have hconst : (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (kHessianOp k w x)) =
      fun _ ↦ ENNReal.ofReal (Nat.choose N k : ℝ) :=
    funext fun x ↦ by
      rw [show kHessianOp k w x = (Nat.choose N k : ℝ) from kHessianOp_half_norm_sq k x]
  rw [hconst, Measure.restrict_zero] at happ
  simp only [FunLike.coe_zero, Pi.zero_apply, Measure.restrict_apply_univ,
    withDensity_apply _ measurableSet_ball, lintegral_const, Measure.restrict_apply_univ] at happ
  have hpos : 0 < ENNReal.ofReal (Nat.choose N k : ℝ) * volume (Metric.ball x₀ R) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hkN))).ne'
      (Metric.measure_ball_pos volume x₀ hR).ne'
  exact hpos.ne happ

/-- Non-tautology witness: for $1 \le k \le N$ and $R > 0$, the constant Lebesgue operator fails
on $B_R(x_0)$. -/
theorem not_isTrudingerWangMeasureOp_volume_of_one_le {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    ¬ IsTrudingerWangMeasureOp k (Metric.ball x₀ R)
      (fun _ ↦ (volume : Measure (EuclideanSpace ℝ (Fin N)))) := by
  intro h
  have happ := congr_arg (fun η : Measure (EuclideanSpace ℝ (Fin N)) ↦ η Set.univ)
    (h.classical_consistent (w := fun _ ↦ 0)
      (zero_mem_phiKSubharmonic hkN ⟨x₀, Metric.mem_ball_self hR⟩)
      contDiffOn_const (fun _ _ ↦ rfl))
  have hzero_fn : (fun x : EuclideanSpace ℝ (Fin N) ↦
      ENNReal.ofReal (kHessianOp k (fun _ ↦ 0) x)) = 0 :=
    funext fun x ↦ by simp [kHessianOp_const hk1]
  rw [hzero_fn, withDensity_zero, Measure.restrict_zero] at happ
  simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at happ
  exact (Metric.measure_ball_pos volume x₀ hR).ne' happ

private lemma exists_upper_bound_on_compact_of_mem_phiKSubharmonic {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {w : EuclideanSpace ℝ (Fin N) → EReal}
    (hw : w ∈ PhiKSubharmonic k Ω) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ x ∈ K, w x ≤ (C : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, by simp⟩
  · have hw_sub : IsKSubharmonicOn k Ω w := ((mem_phiKSubharmonic_iff w).mp hw).1
    obtain ⟨a, haK, hmax⟩ := (hw_sub.upperSemicontinuousOn.mono hKΩ).exists_isMaxOn hKne hK
    exact ⟨(w a).toReal, fun x hx ↦
      (hmax hx).trans (EReal.le_coe_toReal (hw_sub.lt_top (hKΩ haK)).ne)⟩

/-- On open $\Omega$, a Trudinger–Wang measure operator depends only on values on $\Omega$. -/
theorem IsTrudingerWangMeasureOp.restrict_congr_of_eqOn {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) {u₁ u₂ : EuclideanSpace ℝ (Fin N) → EReal}
    (hu₁ : u₁ ∈ PhiKSubharmonic k Ω) (hu₂ : u₂ ∈ PhiKSubharmonic k Ω) (heq : EqOn u₁ u₂ Ω) :
    (μOp u₁).restrict Ω = (μOp u₂).restrict Ω := by
  have hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun _ : ℕ ↦ u₁ x) atTop (𝓝 (u₂ x)) :=
    (ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      rw [heq hx]; exact tendsto_const_nhds)
  exact eq_restrict_of_tendstoVaguelyOn hΩ (fun _ hK hKΩ ↦ hTW.measure_compact_lt_top hu₁ hK hKΩ)
    (fun _ hK hKΩ ↦ hTW.measure_compact_lt_top hu₂ hK hKΩ) (tendstoVaguelyOn_const Ω (μOp u₁))
    (hTW.tendstoVaguelyOn (fun _ ↦ hu₁) hu₂
      (fun _ hK hKΩ ↦ (exists_upper_bound_on_compact_of_mem_phiKSubharmonic hu₁ hK hKΩ).imp
        fun _ hC _ ↦ hC) hae)

/-- On open $\Omega$, locally uniformly upper bounded a.e. convergence transfers
$(\mu_{\mathrm{op}}[u_m])|_\Omega = \nu_m|_\Omega$ to vague limits. -/
theorem IsTrudingerWangMeasureOp.restrict_eq_of_ae_tendsto {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {u : EuclideanSpace ℝ (Fin N) → EReal} {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hν_fin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → ν K < ⊤)
    (huSeq : ∀ m, uSeq m ∈ PhiKSubharmonic k Ω) (hu : u ∈ PhiKSubharmonic k Ω)
    (hbdd : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x)))
    (heq : ∀ m, (μOp (uSeq m)).restrict Ω = (νSeq m).restrict Ω)
    (hν : TendstoVaguelyOn Ω νSeq ν) :
    (μOp u).restrict Ω = ν.restrict Ω :=
  eq_restrict_of_tendstoVaguelyOn hΩ (fun _ hK hKΩ ↦ hTW.measure_compact_lt_top hu hK hKΩ) hν_fin
    ((tendstoVaguelyOn_congr_restrict heq rfl).mp (hTW.tendstoVaguelyOn huSeq hu hbdd hae)) hν

/-- Monotone PDE limit transfer on open $\Omega$. -/
theorem IsTrudingerWangMeasureOp.restrict_neg_iSup_eq_of_monotoneOn {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))} {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hν_fin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω → ν K < ⊤)
    (huSeq : ∀ m, (-uSeq m) ∈ PhiKSubharmonic k Ω)
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x)
    (hfin : ∃ x₀ ∈ Ω, (⨆ m, uSeq m x₀) < ⊤)
    (heq : ∀ m, (μOp (-uSeq m)).restrict Ω = (νSeq m).restrict Ω)
    (hν : TendstoVaguelyOn Ω νSeq ν) :
    (μOp (-(fun x ↦ ⨆ m, uSeq m x))).restrict Ω = ν.restrict Ω :=
  hTW.restrict_eq_of_ae_tendsto hΩ hν_fin huSeq
    (neg_iSup_mem_phiKSubharmonic_of_monotone huSeq hmono hfin)
    (fun _ hK hKΩ ↦ (exists_upper_bound_on_compact_of_mem_phiKSubharmonic (huSeq 0) hK hKΩ).imp
      fun _ hC m x hx ↦
        (EReal.neg_le_neg_iff.mpr (hmono (Nat.zero_le m) x (hKΩ hx))).trans (hC x hx))
    (ae_tendsto_neg_iSup_of_monotoneOn hΩ.measurableSet hmono) heq hν

/-- Boundary collar continuity with zero Dirichlet trace on $\partial\Omega$. -/
def ContinuousNearBoundaryZero {X : Type*} [TopologicalSpace X] (Ω : Set X) (u : X → EReal) :
    Prop :=
  ∃ V : Set X, IsOpen V ∧ frontier Ω ⊆ V ∧
    (∀ x ∈ V ∩ closure Ω, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
    ContinuousOn u (V ∩ closure Ω) ∧ ∀ x ∈ frontier Ω, u x = 0

/-- Characterization of `ContinuousNearBoundaryZero Ω u` by existence of an open collar
neighborhood of $\partial\Omega$ on which $u$ is finite, continuous on $\overline{\Omega}$, and
vanishes on $\partial\Omega$. -/
@[grind =]
theorem continuousNearBoundaryZero_iff {X : Type*} [TopologicalSpace X] (Ω : Set X)
    (u : X → EReal) :
    ContinuousNearBoundaryZero Ω u ↔
      ∃ V : Set X, IsOpen V ∧ frontier Ω ⊆ V ∧
        (∀ x ∈ V ∩ closure Ω, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
        ContinuousOn u (V ∩ closure Ω) ∧ ∀ x ∈ frontier Ω, u x = 0 := Iff.rfl

/-- `ContinuousNearBoundaryZero` depends only on values on $\overline{\Omega}$. -/
theorem continuousNearBoundaryZero_congr_closure {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {u₁ u₂ : X → EReal} (heq : EqOn u₁ u₂ (closure Ω)) :
    ContinuousNearBoundaryZero Ω u₁ ↔ ContinuousNearBoundaryZero Ω u₂ := by
  have hfwd : ∀ {f₁ f₂ : X → EReal}, EqOn f₁ f₂ (closure Ω) →
      ContinuousNearBoundaryZero Ω f₁ → ContinuousNearBoundaryZero Ω f₂ :=
    fun hfg ⟨V, hVo, hfr, hfin, hcont, hzero⟩ ↦
      ⟨V, hVo, hfr, fun x hx ↦ hfg hx.2 ▸ hfin x hx, hcont.congr (fun x hx ↦ (hfg hx.2).symm),
        fun x hx ↦ (hfg (frontier_subset_closure hx)).symm.trans (hzero x hx)⟩
  exact ⟨hfwd heq, hfwd heq.symm⟩

/-- The identically zero function satisfies `ContinuousNearBoundaryZero` on any set $\Omega$. -/
theorem continuousNearBoundaryZero_zero {X : Type*} [TopologicalSpace X] (Ω : Set X) :
    ContinuousNearBoundaryZero Ω (0 : X → EReal) :=
  ⟨Set.univ, isOpen_univ, subset_univ _, fun _ _ ↦ ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩,
    continuousOn_const, fun _ _ ↦ rfl⟩

/-- On any set $\Omega$ with nonempty boundary $\partial\Omega$, the constant function $1$ does not
satisfy `ContinuousNearBoundaryZero`. -/
theorem not_continuousNearBoundaryZero_const_one {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (hfr : (frontier Ω).Nonempty) :
    ¬ ContinuousNearBoundaryZero Ω (fun _ ↦ (1 : EReal)) := by
  rcases hfr with ⟨x, hx⟩
  rintro ⟨_, _, _, _, _, hzero⟩
  exact one_ne_zero (hzero x hx)

/-- Weak Dirichlet solution $u \ge 0$ of $F_k[-u] = \mu$ in $\Omega$ with $u = 0$ on
$\partial\Omega$ with respect to a $k$-Hessian measure operator $\mu_{\mathrm{op}}$. -/
def IsKHessianDirichletSol (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → EReal) : Prop :=
  (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧ (-u) ∈ PhiKSubharmonic k Ω ∧
    ContinuousNearBoundaryZero Ω u ∧ (μOp (-u)).restrict Ω = μ.restrict Ω

/-- Characterization of `IsKHessianDirichletSol k Ω μOp μ u` by nonnegativity on $\Omega$,
$-u \in \Phi^k(\Omega)$, zero boundary collar continuity, and $(\mu_{\mathrm{op}}[-u])|_\Omega =
\mu|_\Omega$. -/
@[grind =]
theorem isKHessianDirichletSol_iff (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → EReal) :
    IsKHessianDirichletSol k Ω μOp μ u ↔
      (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧ (-u) ∈ PhiKSubharmonic k Ω ∧
        ContinuousNearBoundaryZero Ω u ∧ (μOp (-u)).restrict Ω = μ.restrict Ω := Iff.rfl

/-- `IsKHessianDirichletSol` depends only on the restriction of $\mu$ to $\Omega$. -/
theorem IsKHessianDirichletSol.congr_measure {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hsol : IsKHessianDirichletSol k Ω μOp μ₁ u) (heq : μ₁.restrict Ω = μ₂.restrict Ω) :
    IsKHessianDirichletSol k Ω μOp μ₂ u :=
  ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.trans heq⟩

/-- For $1 \le k \le N$ and nonempty $\Omega$, $u = 0$ solves $F_k[-0] = 0$. -/
theorem isKHessianDirichletSol_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Ω.Nonempty)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) :
    IsKHessianDirichletSol k Ω μOp 0 0 := by
  have h0_phi := zero_mem_phiKSubharmonic hkN hΩ
  refine ⟨fun _ _ ↦ le_rfl, by simpa using h0_phi, continuousNearBoundaryZero_zero Ω, ?_⟩
  rw [neg_zero, hTW.classical_consistent (w := fun _ ↦ 0) h0_phi contDiffOn_const (fun _ _ ↦ rfl),
    show (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (kHessianOp k (fun _ ↦ 0) x)) = 0 from
      funext fun x ↦ by simp [kHessianOp_const hk1], withDensity_zero]

/-- On any nonempty set $\Omega \subseteq \mathbb{R}^N$, the constant function $-1$ is never a
nonnegative $k$-Hessian weak Dirichlet solution. -/
theorem not_isKHessianDirichletSol_const_neg_one {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Ω.Nonempty)
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} :
    ¬ IsKHessianDirichletSol k Ω μOp μ (fun _ ↦ (-1 : EReal)) := by
  rcases hΩ with ⟨x₀, hx₀⟩
  intro h
  exact not_le_of_gt (show (-1 : EReal) < 0 by simp) (h.1 x₀ hx₀)

/-- Monotonicity of `EReal.toReal` on nonnegative extended reals strictly below $+\infty$. -/
theorem toReal_le_toReal_of_nonneg {a₁ a₂ : EReal} (ha₁ : 0 ≤ a₁) (h₁₂ : a₁ ≤ a₂)
    (ha₂ : a₂ < ⊤) : a₁.toReal ≤ a₂.toReal :=
  EReal.toReal_le_toReal h₁₂ (EReal.bot_lt_zero.trans_le ha₁).ne' ha₂.ne

end DomainsAndMeasures

section MonotoneEnvelopeAndTorsion

/-- Zero-extended pointwise supremum envelope $\mathbf{1}_\Omega \cdot \sup_m u_m$. -/
def monotoneEnvelopeOn {X : Type*} (Ω : Set X) (uSeq : ℕ → X → EReal) (x : X) : EReal :=
  Ω.indicator (fun y ↦ ⨆ m, uSeq m y) x

/-- Definitional unfolding of `monotoneEnvelopeOn Ω uSeq x` as an indicator of the pointwise
supremum. -/
theorem monotoneEnvelopeOn_def {X : Type*} (Ω : Set X) (uSeq : ℕ → X → EReal) (x : X) :
    monotoneEnvelopeOn Ω uSeq x = Ω.indicator (fun y ↦ ⨆ m, uSeq m y) x := (rfl)

/-- For $x \in \Omega$, `monotoneEnvelopeOn Ω uSeq x` equals $\sup_m u_m(x)$. -/
@[simp, grind =]
theorem monotoneEnvelopeOn_of_mem {X : Type*} {Ω : Set X} {uSeq : ℕ → X → EReal} {x : X}
    (hx : x ∈ Ω) : monotoneEnvelopeOn Ω uSeq x = ⨆ m, uSeq m x :=
  indicator_of_mem hx _

/-- For $x \notin \Omega$, `monotoneEnvelopeOn Ω uSeq x` vanishes. -/
@[simp, grind =]
theorem monotoneEnvelopeOn_of_notMem {X : Type*} {Ω : Set X} {uSeq : ℕ → X → EReal} {x : X}
    (hx : x ∉ Ω) : monotoneEnvelopeOn Ω uSeq x = 0 :=
  indicator_of_notMem hx _

/-- On $\overline{\Omega}$ for open $\Omega$, if every $u_m$ vanishes on $\partial\Omega$, then
`monotoneEnvelopeOn Ω uSeq` agrees with $x \mapsto \sup_m u_m(x)$ on $\overline{\Omega}$. -/
theorem eqOn_monotoneEnvelopeOn_iSup_closure {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) {uSeq : ℕ → X → EReal} (hfr : ∀ m, ∀ x ∈ frontier Ω, uSeq m x = 0) :
    EqOn (monotoneEnvelopeOn Ω uSeq) (fun x ↦ ⨆ m, uSeq m x) (closure Ω) := fun x hx_cl ↦ by
  by_cases hx : x ∈ Ω
  · exact monotoneEnvelopeOn_of_mem hx
  · rw [monotoneEnvelopeOn_of_notMem hx]
    have hx_fr : x ∈ frontier Ω := by rw [frontier, hΩ.interior_eq]; exact ⟨hx_cl, hx⟩
    dsimp only; simp_rw [hfr _ x hx_fr, ciSup_const]

/-- Measurability of `monotoneEnvelopeOn` on a measurable set $\Omega$. -/
theorem measurable_monotoneEnvelopeOn {X : Type*} [MeasurableSpace X] {Ω : Set X}
    (hΩ : MeasurableSet Ω) {uSeq : ℕ → X → EReal} (hu : ∀ m, Measurable (uSeq m)) :
    Measurable (monotoneEnvelopeOn Ω uSeq) :=
  (Measurable.iSup hu).indicator hΩ

/-- Pointwise convergence of a monotone sequence on $\Omega$ to `monotoneEnvelopeOn`. -/
theorem tendsto_monotoneEnvelopeOn_of_monotone {X : Type*} {Ω : Set X} {uSeq : ℕ → X → EReal}
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x) {x : X} (hx : x ∈ Ω) :
    Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (monotoneEnvelopeOn Ω uSeq x)) := by
  rw [monotoneEnvelopeOn_of_mem hx]
  exact tendsto_atTop_iSup fun _ _ hmn ↦ hmono hmn x hx

variable {N : ℕ}

/-- Real radial torsion profile $x \mapsto \max(0, R^2 - \|x\|^2)$ on $\mathbb{R}^N$. -/
def radialTorsionReal (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  max 0 (R ^ 2 - ‖x‖ ^ 2)

/-- Definitional unfolding of `radialTorsionReal R x`. -/
theorem radialTorsionReal_def (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialTorsionReal R x = max 0 (R ^ 2 - ‖x‖ ^ 2) := (rfl)

/-- Continuity of the real radial torsion profile `radialTorsionReal R`. -/
theorem continuous_radialTorsionReal (R : ℝ) : Continuous (radialTorsionReal (N := N) R) :=
  continuous_const.max (continuous_const.sub (continuous_norm.pow 2))

/-- Nonnegativity of `radialTorsionReal R x`. -/
theorem radialTorsionReal_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ radialTorsionReal R x := le_max_left _ _

/-- Extended-real radial torsion profile
$x \mapsto (\max(0, R^2 - \|x\|^2) : [-\infty, +\infty])$. -/
def radialTorsion (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EReal :=
  (radialTorsionReal R x : EReal)

/-- Definitional unfolding of `radialTorsion R x` as the coercion of `radialTorsionReal R x`. -/
theorem radialTorsion_def (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialTorsion R x = (radialTorsionReal R x : EReal) := (rfl)

/-- Continuity of the extended-real radial torsion profile `radialTorsion R`. -/
theorem continuous_radialTorsion (R : ℝ) : Continuous (radialTorsion (N := N) R) :=
  EReal.continuous_coe_iff.mpr (continuous_radialTorsionReal R)

/-- Nonnegativity of `radialTorsion R x`. -/
theorem radialTorsion_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (0 : EReal) ≤ radialTorsion R x :=
  EReal.coe_nonneg.mpr (radialTorsionReal_nonneg R x)

/-- Unconditional verification under standard Lean axioms of the middle-dimensional ($N = 2k$, $k
\ge 1$) Wolff
potential upper bound for `radialTorsion` on $B_R(0)$ via `TauCeti.truncatedWolffPotential`. -/
theorem radialTorsion_le_middle_dim_truncatedWolffPotential {k : ℕ} (hk1 : 1 ≤ k) (hN : N = 2 * k) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ (R : ℝ), 0 < R → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        radialTorsion R x ≤
          (ENNReal.ofReal K₀ * TauCeti.truncatedWolffPotential
            ((volume.withDensity fun _ ↦
              ENNReal.ofReal ((2 : ℝ) ^ k * (Nat.choose N k : ℝ))).restrict
              (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R))
            (2 * (N : ℝ) / ((N : ℝ) + 2)) (((N : ℝ) + 2) / 2) (N : ℝ)
            (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) x).toEReal := by
  have hN_pos : 0 < N := by omega
  have : NeZero N := ⟨hN_pos.ne'⟩
  set v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  set d₀ : ℝ := (2 : ℝ) ^ k * (Nat.choose N k : ℝ)
  have hd₀ : 0 < d₀ := mul_pos (pow_pos two_pos k) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  set c₀ : ℝ := (d₀ * v₁) ^ (1 / (k : ℝ)) / 3
  have hc₀ : 0 < c₀ := div_pos (Real.rpow_pos_of_pos (mul_pos hd₀ hv₁) _) (by norm_num)
  refine ⟨c₀⁻¹, inv_pos.mpr hc₀, fun R hR x hx ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN_pos⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdiam_ge : 3 * R ≤ 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
    let y₁ : EuclideanSpace ℝ (Fin N) := ((3 / 4 : ℝ) * R) • e₀
    have hy₁ : y₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), he₀, mul_one]; linarith
    have hdist : dist y₁ (-y₁) = (3 / 2 : ℝ) * R := by
      rw [dist_eq_norm, show y₁ - (-y₁) = ((3 / 2 : ℝ) * R) • e₀ by
        dsimp only [y₁]; rw [sub_neg_eq_add, ← add_smul]; congr 1; ring,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one]
    linarith [Metric.dist_le_diam_of_mem Metric.isBounded_ball hy₁
      (show -y₁ ∈ Metric.ball 0 R by simpa [Metric.mem_ball] using hy₁)]
  set μR : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun _ ↦ ENNReal.ofReal d₀).restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
  have hwolff_ge : ENNReal.ofReal (c₀ * R ^ 2) ≤
      TauCeti.truncatedWolffPotential μR (2 * (N : ℝ) / ((N : ℝ) + 2)) (((N : ℝ) + 2) / 2)
        (N : ℝ) (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) x := by
    rw [TauCeti.truncatedWolffPotential_def]
    refine le_trans ?_ (lintegral_mono_set (s := Ioc (2 * R) (3 * R))
      fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans hdiam_ge⟩)
    rw [show ENNReal.ofReal (c₀ * R ^ 2) = ∫⁻ _ in Ioc (2 * R) (3 * R), ENNReal.ofReal (c₀ * R) by
      rw [setLIntegral_const, Real.volume_Ioc, show 3 * R - 2 * R = R by ring,
        ← ENNReal.ofReal_mul (by positivity)]; ring_nf]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ⊆ Metric.ball x t := fun z hz ↦ by
      rw [Metric.mem_ball] at hz hx ⊢
      exact (dist_triangle z 0 x).trans_lt (by linarith [ht.1, dist_comm 0 x])
    have hμR_eq : μR (Metric.ball x t) = ENNReal.ofReal ((d₀ * v₁) * R ^ (2 * k)) := by
      have hvol_R : (volume : Measure (EuclideanSpace ℝ (Fin N))) (Metric.ball 0 R) =
          ENNReal.ofReal (v₁ * R ^ (2 * k)) := by
        rw [Measure.addHaar_ball volume 0 hR.le,
          show finrank ℝ (EuclideanSpace ℝ (Fin N)) = 2 * k by rw [finrank_euclideanSpace_fin, hN],
          mul_comm v₁, ENNReal.ofReal_mul (pow_nonneg hR.le _),
          ofReal_measureReal measure_ball_lt_top.ne]
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hball_sub,
        withDensity_apply _ measurableSet_ball, lintegral_const, Measure.restrict_apply_univ,
        hvol_R, ← ENNReal.ofReal_mul hd₀.le]
      congr 1; ring
    have hexp0 : 2 * (N : ℝ) / ((N : ℝ) + 2) * (((N : ℝ) + 2) / 2) - (N : ℝ) = 0 := by
      have : ((N : ℝ) + 2) ≠ 0 := by positivity
      field_simp [this]; ring
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp1 : 1 / (((N : ℝ) + 2) / 2 - 1) = 1 / (k : ℝ) := by
      rw [hN, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk_ne]; ring
    have hrpow : ((d₀ * v₁) * R ^ (2 * k)) ^ (1 / (k : ℝ)) = (d₀ * v₁) ^ (1 / (k : ℝ)) * R ^ 2 := by
      rw [Real.mul_rpow (mul_pos hd₀ hv₁).le (pow_nonneg hR.le _), ← Real.rpow_natCast R,
        ← Real.rpow_mul hR.le, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (k : ℝ) * (1 / (k : ℝ)) = 2 by field_simp [hk_ne], Real.rpow_two]
    rw [TauCeti.wolffIntegrand_def, hμR_eq, hexp0, Real.rpow_zero, ENNReal.ofReal_one, mul_one,
      hexp1, ENNReal.ofReal_rpow_of_pos (mul_pos (mul_pos hd₀ hv₁) (pow_pos hR _)), hrpow,
      ← ENNReal.ofReal_div_of_pos ht_pos]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq (by dsimp only [c₀]; field_simp [hR.ne'])).trans
      (div_le_div_of_nonneg_left (by positivity) ht_pos ht.2))
  have htor_le : radialTorsionReal R x ≤ R ^ 2 :=
    max_le (by positivity) (by nlinarith [sq_nonneg ‖x‖])
  rw [← show (ENNReal.ofReal (radialTorsionReal R x)).toEReal = radialTorsion R x by
    rw [radialTorsion_def, EReal.coe_ennreal_ofReal, max_eq_left (radialTorsionReal_nonneg R x)]]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (((ENNReal.ofReal_le_ofReal (htor_le.trans (le_of_eq (by field_simp [hc₀.ne'])))).trans_eq
      (ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le))).trans
      (mul_le_mul_of_nonneg_left hwolff_ge zero_le))

end MonotoneEnvelopeAndTorsion

end TauCeti.PDE

end
