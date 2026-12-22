module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryCharts
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.JetLocalization
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SmoothPullback

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# Boundary-Chart Pullback to the Half-Space for Smooth Nonlinear Parabolic Systems

Pulls back a short-time `ParabolicC2HolderSpace (1 / 2)` solution sequence `w_seq k` (solving
`∂_t w₀ = F(x, w₀, ∇w₀, D²w₀)` on `closure Q × [0, τ]` with `w₀|_{frontier Q} = g` and
`w_k|_{frontier Q} = 0` for `k ≥ 1`) through a local boundary-flattening chart
`C : BoundaryChart hn Q U_init x₀` onto `{y | 0 ≤ y (lastIdx hn)} × [0, τ]`:

1. **Compact support of chart extensions**: `hasCompactSupport_chartPsi` and
   `hasCompactSupport_chartG`.
2. **Pullback 2-jet map and operator**: `chartR`, `chartJetMap`, `chartF`, their smoothness
   (`contDiff_chartJetMap`, `contDiffOn_chartF`), and uniform parabolicity transfer
   (`matrixPartialDeriv_chartF_eq`, `exists_parabolicity_chartF`).
3. **Pullback solution sequence and local extension transfer**:
   `chartPullbackSol`, `chartPullbackDeriv`, `exists_chart_pullback_halfSpace_system`, and
   `exists_boundary_local_extension_of_pullback`.

## Main declarations

* `TauCeti.PDE.chartR`
* `TauCeti.PDE.chartJetMap`
* `TauCeti.PDE.chartF`
* `TauCeti.PDE.exists_parabolicity_chartF`
* `TauCeti.PDE.chartPullbackSol`
* `TauCeti.PDE.chartPullbackDeriv`
* `TauCeti.PDE.exists_chart_pullback_halfSpace_system`
* `TauCeti.PDE.exists_boundary_local_extension_of_pullback`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity hiding
  hasCompactSupport_bumpExtend hasCompactSupport_chartPsi hasCompactSupport_chartG
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

/-! ### Section 1: Compact support of `bumpExtend`, `chartPsi`, and `chartG` -/

section BumpSupport

/-- Compact support of `bumpExtend rIn rOut hrIn hr f`. -/
lemma hasCompactSupport_bumpExtend {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) (f : EuclideanSpace ℝ (Fin n) → F) :
    HasCompactSupport (bumpExtend rIn rOut hrIn hr f) :=
  PaperLib.Analysis.NonlinearParabolicRegularity.hasCompactSupport_bumpExtend rIn rOut hrIn hr f

/-- Compact support of `chartPsi C`. -/
lemma hasCompactSupport_chartPsi {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀) :
    HasCompactSupport (chartPsi C) :=
  PaperLib.Analysis.NonlinearParabolicRegularity.hasCompactSupport_chartPsi C

/-- Compact support of `chartG C g`. -/
lemma hasCompactSupport_chartG {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCompactSupport (chartG C g) :=
  PaperLib.Analysis.NonlinearParabolicRegularity.hasCompactSupport_chartG C g

end BumpSupport

/-! ### Section 2: Pullback 2-jet map, operator smoothness, and parabolicity -/

section PullbackOperator

/-- Pullback Hessian map `(y, p, R) ↦ J(y)ᵀ R J(y) + H(y) · p + D²g(ψ y)`. -/
@[expose] def chartR {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (∑ k : Fin n, ∑ l : Fin n, chartJ C y k i * chartJ C y l j * R k l) +
    (∑ k : Fin n, chartH C y k i j * p k) + chartHessG C g i j y

/-- Pullback 2-jet map sending `(y, z, p, R)` to `(ψ y, z + g(ψ y), chartP y p, chartR y p R)`. -/
@[expose] def chartJetMap {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (q : BootJetSpace n) : BootJetSpace n :=
  (chartPsi C q.1, q.2.1 + chartG C g q.1, chartP C g q.1 q.2.2.1,
    chartR C g q.1 q.2.2.1 q.2.2.2)

/-- Pullback fully nonlinear 2-jet operator `F ∘ chartJetMap C g`. -/
@[expose] def chartF {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (q : BootJetSpace n) : ℝ :=
  F (chartJetMap C g q).1 (chartJetMap C g q).2.1 (chartJetMap C g q).2.2.1
    (chartJetMap C g q).2.2.2

/-- Coordinate entry formula for `chartR C g y p R i j`. -/
@[simp] lemma chartR_apply {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (y p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    chartR C g y p R i j =
      (∑ k : Fin n, ∑ l : Fin n, chartJ C y k i * chartJ C y l j * R k l) +
      (∑ k : Fin n, chartH C y k i j * p k) + chartHessG C g i j y :=
  rfl

/-- Tuple unfolding of `chartJetMap C g q`. -/
@[simp] lemma chartJetMap_apply {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (q : BootJetSpace n) :
    chartJetMap C g q = (chartPsi C q.1, q.2.1 + chartG C g q.1, chartP C g q.1 q.2.2.1,
      chartR C g q.1 q.2.2.1 q.2.2.2) :=
  rfl

/-- Pointwise evaluation of `chartF C F g q`. -/
@[simp] lemma chartF_apply {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (q : BootJetSpace n) :
    chartF C F g q = F (chartJetMap C g q).1 (chartJetMap C g q).2.1
      (chartJetMap C g q).2.2.1 (chartJetMap C g q).2.2.2 :=
  rfl

private lemma contDiff_chartR_entry {hn : 0 < n}
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) (i j : Fin n) :
    ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ chartR C g q.1 q.2.2.1 q.2.2.2 i j) := by
  let matEntry : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := fun k l ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M k l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hp_k : ∀ k : Fin n, ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ q.2.2.1 k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hR_kl : ∀ k l : Fin n, ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ q.2.2.2 k l) := fun k l ↦
    (matEntry k l).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hterm : ∀ k l : Fin n, ContDiff ℝ ∞ (fun q : BootJetSpace n ↦
      chartJ C q.1 k i * chartJ C q.1 l j * q.2.2.2 k l) := fun k l ↦
    (((contDiff_chartJ C k i).comp contDiff_fst).mul
      ((contDiff_chartJ C l j).comp contDiff_fst)).mul (hR_kl k l)
  have hquad : ContDiff ℝ ∞ (fun q : BootJetSpace n ↦
      ∑ k : Fin n, ∑ l : Fin n, chartJ C q.1 k i * chartJ C q.1 l j * q.2.2.2 k l) :=
    ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦ hterm k l
  have hlin : ContDiff ℝ ∞ (fun q : BootJetSpace n ↦
      ∑ k : Fin n, chartH C q.1 k i j * q.2.2.1 k) :=
    ContDiff.sum fun k _ ↦ ((contDiff_chartH C k i j).comp contDiff_fst).mul (hp_k k)
  have hhess : ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ chartHessG C g i j q.1) :=
    (contDiff_chartHessG C hg i j).comp contDiff_fst
  have heq : (fun q : BootJetSpace n ↦ chartR C g q.1 q.2.2.1 q.2.2.2 i j) =
      fun q ↦ (∑ k : Fin n, ∑ l : Fin n, chartJ C q.1 k i * chartJ C q.1 l j * q.2.2.2 k l) +
        (∑ k : Fin n, chartH C q.1 k i j * q.2.2.1 k) + chartHessG C g i j q.1 := rfl
  rw [heq]
  exact (hquad.add hlin).add hhess

private lemma matrix_eq_sum_single (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hne : ¬(True ∧ b = j) := fun h ↦ hb h.2
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : ¬(a = i ∧ b = j) := fun h ↦ ha h.1
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma contDiff_chartR_mat {hn : 0 < n}
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ chartR C g q.1 q.2.2.1 q.2.2.2) := by
  let singleCLM : Fin n → Fin n → ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Matrix.single i j (1 : ℝ))
  have hterm : ∀ i j : Fin n, ContDiff ℝ ∞ (fun q : BootJetSpace n ↦
      singleCLM i j (chartR C g q.1 q.2.2.1 q.2.2.2 i j)) := fun i j ↦
    (singleCLM i j).contDiff.comp (contDiff_chartR_entry C hg i j)
  have heq : (fun q : BootJetSpace n ↦ chartR C g q.1 q.2.2.1 q.2.2.2) =
      fun q ↦ ∑ i : Fin n, ∑ j : Fin n,
        singleCLM i j (chartR C g q.1 q.2.2.1 q.2.2.2 i j) := by
    funext q
    change chartR C g q.1 q.2.2.1 q.2.2.2 =
      ∑ i : Fin n, ∑ j : Fin n,
        chartR C g q.1 q.2.2.1 q.2.2.2 i j • Matrix.single i j (1 : ℝ)
    exact matrix_eq_sum_single _
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hterm i j

private lemma contDiff_cj3 {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ chartP C g q.1 q.2.2.1) := by
  have hp_k : ∀ k : Fin n, ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ q.2.2.1 k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hscal : ∀ i : Fin n, ContDiff ℝ ∞ (fun q : BootJetSpace n ↦
      ∑ k : Fin n, chartJ C q.1 k i * q.2.2.1 k) := fun i ↦
    ContDiff.sum fun k _ ↦ ((contDiff_chartJ C k i).comp contDiff_fst).mul (hp_k k)
  have heq : (fun q : BootJetSpace n ↦ chartP C g q.1 q.2.2.1) = fun q ↦
      (∑ i : Fin n, (∑ k : Fin n, chartJ C q.1 k i * q.2.2.1 k) •
        EuclideanSpace.single i (1 : ℝ)) + chartGradG C g q.1 := rfl
  rw [heq]
  refine (ContDiff.sum fun i _ ↦ ?_).add ((contDiff_chartGradG C hg).comp contDiff_fst)
  exact (hscal i).smul contDiff_const

/-- Global `C^∞` smoothness of `chartJetMap C g`. -/
lemma contDiff_chartJetMap {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (chartJetMap C g) := by
  have h1 : ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ chartPsi C q.1) :=
    (contDiff_chartPsi C).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ q.2.1 + chartG C g q.1) :=
    (contDiff_fst.comp contDiff_snd).add ((contDiff_chartG C hg).comp contDiff_fst)
  have h3 := contDiff_cj3 C hg
  have h4 : ContDiff ℝ ∞ (fun q : BootJetSpace n ↦ chartR C g q.1 q.2.2.1 q.2.2.2) :=
    contDiff_chartR_mat C hg
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

/-- Openness of the pullback jet preimage `(chartJetMap C g) ⁻¹' Ω_jet`. -/
lemma isOpen_preimage_chartJetMap {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    {Ω_jet : Set (BootJetSpace n)} (hΩ : IsOpen Ω_jet) :
    IsOpen ((chartJetMap C g) ⁻¹' Ω_jet) :=
  hΩ.preimage (contDiff_chartJetMap C hg).continuous

/-- Smoothness of `chartF C F g` on `(chartJetMap C g) ⁻¹' Ω_jet`. -/
lemma contDiffOn_chartF {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    {Ω_jet : Set (BootJetSpace n)}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet) :
    ContDiffOn ℝ ∞ (chartF C F g) ((chartJetMap C g) ⁻¹' Ω_jet) :=
  hF_sm.comp (contDiff_chartJetMap C hg).contDiffOn fun _ hq ↦ hq

/-- Matrix partial derivative formula `∂_R (chartF C F g) = chartA C (∂_R F)` via congruence
by `chartJ C y`. -/
lemma matrixPartialDeriv_chartF_eq {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {Ω_jet : Set (BootJetSpace n)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (q : BootJetSpace n) (hq : chartJetMap C g q ∈ Ω_jet) :
    let q' := chartJetMap C g q
    let A := matrixPartialDeriv (F q'.1 q'.2.1 q'.2.2.1) q'.2.2.2
    matrixPartialDeriv (fun R ↦ chartF C F g (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 =
      chartA C (fun _ _ _ ↦ A) g q.1 q.2.1 q.2.2.1 := by
  intro q' A
  have hF_at : ContDiffAt ℝ ∞ (fun p : BootJetSpace n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2) q' :=
    hF_sm.contDiffAt (hΩ.mem_nhds hq)
  have hR_at : ContDiffAt ℝ ∞ (F q'.1 q'.2.1 q'.2.2.1) q'.2.2.2 := by
    have hmap : ContDiffAt ℝ ∞ (fun R : Matrix (Fin n) (Fin n) ℝ ↦
        (q'.1, q'.2.1, q'.2.2.1, R)) q'.2.2.2 :=
      (contDiffAt_const (𝕜 := ℝ) (n := ∞)).prodMk
        ((contDiffAt_const (𝕜 := ℝ) (n := ∞)).prodMk
          ((contDiffAt_const (𝕜 := ℝ) (n := ∞)).prodMk (contDiffAt_id (𝕜 := ℝ) (n := ∞))))
    have hF_at' : ContDiffAt ℝ ∞ (fun p : BootJetSpace n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2)
        (q'.1, q'.2.1, q'.2.2.1, q'.2.2.2) := hF_at
    exact (hF_at'.comp q'.2.2.2 hmap : ContDiffAt ℝ ∞
      ((fun p : BootJetSpace n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        fun R : Matrix (Fin n) (Fin n) ℝ ↦ (q'.1, q'.2.1, q'.2.2.1, R)) q'.2.2.2)
  have hR_diff : DifferentiableAt ℝ (F q'.1 q'.2.1 q'.2.2.1) q'.2.2.2 :=
    hR_at.differentiableAt (by simp)
  ext k l
  rw [matrixPartialDeriv_apply, chartA_apply]
  let L_kl : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ chartJ C q.1 k i * chartJ C q.1 l j
  have hL_sum : L_kl = ∑ i : Fin n, ∑ j : Fin n,
      (chartJ C q.1 k i * chartJ C q.1 l j) • Matrix.single i j (1 : ℝ) := by
    simpa [L_kl] using matrix_eq_sum_single L_kl
  have hR_line : ∀ s : ℝ, chartR C g q.1 q.2.2.1 (q.2.2.2 + s • Matrix.single k l (1 : ℝ)) =
      q'.2.2.2 + s • L_kl := fun s ↦ by
    ext i j
    simp only [chartR_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply, q', chartJetMap_apply, L_kl, Matrix.of_apply]
    have hsum : (∑ a : Fin n, ∑ b : Fin n, chartJ C q.1 a i * chartJ C q.1 b j *
          (q.2.2.2 a b + s * (if k = a ∧ l = b then 1 else 0))) =
        (∑ a : Fin n, ∑ b : Fin n, chartJ C q.1 a i * chartJ C q.1 b j * q.2.2.2 a b) +
        s * (chartJ C q.1 k i * chartJ C q.1 l j) := by
      have h1 : ∀ a b : Fin n, chartJ C q.1 a i * chartJ C q.1 b j *
            (q.2.2.2 a b + s * (if k = a ∧ l = b then 1 else 0)) =
          chartJ C q.1 a i * chartJ C q.1 b j * q.2.2.2 a b +
            (if k = a ∧ l = b then s * (chartJ C q.1 a i * chartJ C q.1 b j) else 0) :=
        fun a b ↦ by split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro b _ hbl; simp [hbl.symm]
        · intro hl; exact (hl (Finset.mem_univ l)).elim
      · intro a _ hak
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [hak.symm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hsum]; ring
  have hfun : (fun s : ℝ ↦ chartF C F g (q.1, q.2.1, q.2.2.1,
        q.2.2.2 + s • Matrix.single k l (1 : ℝ))) =
      fun s ↦ F q'.1 q'.2.1 q'.2.2.1 (q'.2.2.2 + s • L_kl) := funext fun s ↦ by
    dsimp only [chartF, chartJetMap]
    exact congrArg (F (chartPsi C q.1) (q.2.1 + chartG C g q.1) (chartP C g q.1 q.2.2.1))
      (hR_line s)
  have hl : HasDerivAt (fun s : ℝ ↦ q'.2.2.2 + s • L_kl) L_kl 0 := by
    let ι : ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun s ↦ s • L_kl
          map_add' := fun a b ↦ add_smul a b L_kl
          map_smul' := fun a b ↦ smul_assoc a b L_kl }
    exact (((ι.hasFDerivAt (x := (0 : ℝ))).const_add q'.2.2.2).hasDerivAt).congr_deriv
      (one_smul ℝ L_kl)
  have hfd_at : HasFDerivAt (F q'.1 q'.2.1 q'.2.2.1)
      (fderiv ℝ (F q'.1 q'.2.1 q'.2.2.1) q'.2.2.2) (q'.2.2.2 + (0 : ℝ) • L_kl) := by
    simpa only [zero_smul, add_zero] using hR_diff.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ F q'.1 q'.2.1 q'.2.2.1 (q'.2.2.2 + s • L_kl))
      (fderiv ℝ (F q'.1 q'.2.1 q'.2.2.1) q'.2.2.2 L_kl) 0 :=
    hfd_at.comp_hasDerivAt 0 hl
  rw [hfun, hd.deriv, hL_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  have hfd_ij : fderiv ℝ (F q'.1 q'.2.1 q'.2.2.1) q'.2.2.2 (Matrix.single i j 1) = A i j := by
    dsimp only [A]
    rw [matrixPartialDeriv_apply]
    have hl_ij : HasDerivAt (fun s : ℝ ↦ q'.2.2.2 + s • Matrix.single i j (1 : ℝ))
        (Matrix.single i j (1 : ℝ)) 0 := by
      let ι : ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun s ↦ s • Matrix.single i j (1 : ℝ)
            map_add' := fun a b ↦ add_smul a b (Matrix.single i j (1 : ℝ))
            map_smul' := fun a b ↦ smul_assoc a b (Matrix.single i j (1 : ℝ)) }
      exact (((ι.hasFDerivAt (x := (0 : ℝ))).const_add q'.2.2.2).hasDerivAt).congr_deriv
        (one_smul ℝ (Matrix.single i j (1 : ℝ)))
    have hfd_ij_at : HasFDerivAt (F q'.1 q'.2.1 q'.2.2.1)
        (fderiv ℝ (F q'.1 q'.2.1 q'.2.2.1) q'.2.2.2)
        (q'.2.2.2 + (0 : ℝ) • Matrix.single i j (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hR_diff.hasFDerivAt
    exact (hfd_ij_at.comp_hasDerivAt 0 hl_ij).deriv.symm
  rw [hfd_ij]; ring

/-- Preserves uniform parabolicity of `∂_R (chartF C F g)` on `closedBall 0 C.R`. -/
theorem exists_parabolicity_chartF {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {Ω_jet : Set (BootJetSpace n)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) {lam₀ Lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hLam₀ : lam₀ ≤ Lam₀) :
    ∃ lam_pb Lam_pb : ℝ, 0 < lam_pb ∧ lam_pb ≤ Lam_pb ∧
      ∀ q : BootJetSpace n, q.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R →
        chartJetMap C g q ∈ Ω_jet →
        IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F (chartJetMap C g q).1 (chartJetMap C g q).2.1
            (chartJetMap C g q).2.2.1) (chartJetMap C g q).2.2.2) →
        IsUniformlyParabolicMatrix lam_pb Lam_pb
          (matrixPartialDeriv (fun R ↦ chartF C F g (q.1, q.2.1, q.2.2.1, R)) q.2.2.2) := by
  obtain ⟨M_J, M_K, hMJ, hMK, hparA⟩ := exists_parabolicity_chartA C
  have hMK_pos : 0 < M_K ^ 2 := by positivity
  have hMK_ge1 : 1 ≤ M_K ^ 2 := by nlinarith
  have hMJ_ge1 : 1 ≤ M_J ^ 2 := by nlinarith
  refine ⟨lam₀ / M_K ^ 2, Lam₀ * M_J ^ 2, div_pos hlam₀ hMK_pos, ?_, fun q hqb hqm hp ↦ ?_⟩
  · have h1 : lam₀ / M_K ^ 2 ≤ lam₀ := div_le_self hlam₀.le hMK_ge1
    have h2 : Lam₀ ≤ Lam₀ * M_J ^ 2 := le_mul_of_one_le_right (hlam₀.le.trans hLam₀) hMJ_ge1
    linarith
  · rw [matrixPartialDeriv_chartF_eq C hΩ hF_sm q hqm]
    exact hparA (fun _ _ _ ↦ _) g lam₀ Lam₀ q.1 q.2.1 q.2.2.1 hqb hp

end PullbackOperator

/-! ### Section 3: Solution pullback and half-space system construction -/

section PullbackSolution

/-- Pulls back a `ParabolicC2HolderSpace (1 / 2)` field `v` through `chartPsi C`. -/
@[expose] def chartPullbackDeriv {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  compSmoothC2 (by norm_num) (by norm_num) (chartPsi C) (contDiff_chartPsi C)
    (hasCompactSupport_chartPsi C) hτ v

/-- Pulls back `u` through `chartPsi C` and subtracts the time-independent boundary extension
`chartG C g`, homogenizing the Dirichlet trace on `y (lastIdx hn) = 0`. -/
@[expose] def chartPullbackSol {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    {τ : ℝ} (hτ : 0 < τ)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  chartPullbackDeriv C hτ u -
    (constTimeSmoothParabolicC2 (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) hτ
      ((contDiff_chartG C hg).of_le (by decide)) (hasCompactSupport_chartG C g)).val

/-- Pointwise evaluation of `chartPullbackDeriv` on `closedBall 0 C.R`. -/
lemma chartPullbackDeriv_apply_of_mem_closedBall {hn : 0 < n}
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (t : Icc (0 : ℝ) τ) :
    chartPullbackDeriv C hτ v (slabMk y t) = v (slabMk (C.e.symm y) t) := by
  dsimp only [chartPullbackDeriv]
  rw [compSmoothC2_apply]
  simp [slabSpaceMap_slabMk, chartPsi_eq_of_mem_closedBall C hy]

/-- Pointwise evaluation of `chartPullbackSol` on `closedBall 0 C.R`. -/
lemma chartPullbackSol_apply_of_mem_closedBall {hn : 0 < n}
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) {τ : ℝ} (hτ : 0 < τ)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (t : Icc (0 : ℝ) τ) :
    chartPullbackSol C hg hτ u (slabMk y t) =
      u (slabMk (C.e.symm y) t) - g (C.e.symm y) := by
  dsimp only [chartPullbackSol]
  rw [ParabolicC2HolderSpace.sub_apply, chartPullbackDeriv_apply_of_mem_closedBall C hτ u hy t]
  have hwg := (constTimeSmoothParabolicC2 (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) hτ
    ((contDiff_chartG C hg).of_le (by decide)) (hasCompactSupport_chartG C g)).property.1
    (slabMk y t)
  simp only [space_slabMk] at hwg
  rw [hwg, chartG_eq_of_mem_closedBall C g hy]

/-- Time derivative of `chartPullbackDeriv` on `closedBall 0 C.R`. -/
lemma timeDerivL_chartPullbackDeriv_of_mem_closedBall {hn : 0 < n}
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {τ : ℝ} (hτ : 0 < τ)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (t : Icc (0 : ℝ) τ) :
    timeDerivL (chartPullbackDeriv C hτ v) (slabMk y t) =
      timeDerivL v (slabMk (C.e.symm y) t) := by
  dsimp only [chartPullbackDeriv]
  rw [timeDerivL_compSmoothC2]
  simp [slabSpaceMap_slabMk, chartPsi_eq_of_mem_closedBall C hy]

/-- Time derivative of `chartPullbackSol` on `closedBall 0 C.R`. -/
lemma timeDerivL_chartPullbackSol_of_mem_closedBall {hn : 0 < n}
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x) {τ : ℝ} (hτ : 0 < τ)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (t : Icc (0 : ℝ) τ) :
    timeDerivL (chartPullbackSol C hg hτ u) (slabMk y t) =
      timeDerivL u (slabMk (C.e.symm y) t) := by
  dsimp only [chartPullbackSol]
  have hdt0 := (constTimeSmoothParabolicC2 (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) hτ
    ((contDiff_chartG C hg).of_le (by decide)) (hasCompactSupport_chartG C g)).property.2.2
  rw [map_sub, HolderSpace.sub_apply, hdt0.2, HolderSpace.zero_apply, sub_zero]
  exact timeDerivL_chartPullbackDeriv_of_mem_closedBall C hτ u hy t

/-- Pullback 2-jet identity `chartJetMap C g (J²w(y, t)) = J²u(C.e.symm y, t)` on `ball 0 C.R`. -/
lemma chartJetMap_pullbackSol_eq {hn : 0 < n} {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_collar x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    {τ : ℝ} (hτ : 0 < τ)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.R)
    (t : Icc (0 : ℝ) τ) :
    let w := chartPullbackSol C hg hτ u
    chartJetMap C g (y, w (slabMk y t), gradient (fun y' ↦ w (slabMk y' t)) y,
        hessianMatrix (fun y' ↦ w (slabMk y' t)) y) =
      (C.e.symm y, u (slabMk (C.e.symm y) t),
        gradient (fun x ↦ u (slabMk x t)) (C.e.symm y),
        hessianMatrix (fun x ↦ u (slabMk x t)) (C.e.symm y)) := by
  intro w
  have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R := ball_subset_closedBall hy
  let u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦ u (slabMk x (projIcc 0 τ hτ.le s))
  let w_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y' s ↦
    u_raw (C.e.symm y') s - g (C.e.symm y')
  have hev_w : (fun y' ↦ w (slabMk y' t)) =ᶠ[𝓝 y] fun y' ↦ w_raw y' t.val := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun y' hy' ↦ ?_
    change w (slabMk y' t) = w_raw y' t.val
    rw [chartPullbackSol_apply_of_mem_closedBall C hg hτ u (ball_subset_closedBall hy') t]
    simp [w_raw, u_raw, projIcc_of_mem hτ.le t.property]
  have hu_cd : ContDiffAt ℝ 2 (fun x ↦ u_raw x t.val) (C.e.symm y) := by
    have heq : (fun x ↦ u_raw x t.val) = fun x ↦ u (slabMk x t) := funext fun x ↦ by
      simp [u_raw, projIcc_of_mem hτ.le t.property]
    rw [heq]
    exact (u.contDiff_spatialSlice t).contDiffAt
  have hgrad_w :
      gradient (fun y' ↦ w (slabMk y' t)) y = gradient (fun y' ↦ w_raw y' t.val) y := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    simp only [toDual_gradient]
    exact hev_w.fderiv_eq
  have hhess_w : hessianMatrix (fun y' ↦ w (slabMk y' t)) y =
      hessianMatrix (fun y' ↦ w_raw y' t.val) y := by
    ext i j
    simp only [hessianMatrix_apply]
    rw [hev_w.fderiv.fderiv_eq]
  have hgrad_u : gradient (fun x ↦ u_raw x t.val) (C.e.symm y) =
      gradient (fun x ↦ u (slabMk x t)) (C.e.symm y) := by
    congr 1; ext x; simp [u_raw, projIcc_of_mem hτ.le t.property]
  have hhess_u : hessianMatrix (fun x ↦ u_raw x t.val) (C.e.symm y) =
      hessianMatrix (fun x ↦ u (slabMk x t)) (C.e.symm y) := by
    congr 1; ext x; simp [u_raw, projIcc_of_mem hτ.le t.property]
  have hgrad_ch := chart_grad_eq C hg hy_cl (hu_cd.of_le (by decide))
  have hhess_ch := chart_hess_eq C hg hy_cl hu_cd
  have hval_eq : w (slabMk y t) + chartG C g y = u (slabMk (C.e.symm y) t) := by
    rw [chartPullbackSol_apply_of_mem_closedBall C hg hτ u hy_cl t,
      chartG_eq_of_mem_closedBall C g hy_cl]
    ring
  rw [chartJetMap_apply, chartPsi_eq_of_mem_closedBall C hy_cl, hval_eq, hgrad_w, hhess_w]
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · rw [← hgrad_u]; exact hgrad_ch.symm
  · ext i j
    simp only [chartR_apply]
    rw [← hhess_u, hhess_ch i j]

/-- **Half-space boundary-chart pullback system**: pulls back a smooth-in-time `C^{2, 1/2}`
solution hierarchy `w_seq` on `closure Q × [0, τ]` across a boundary chart `C` into a smooth,
compactly supported, uniformly parabolic half-space system on
`(ball 0 r_ch ∩ {0 ≤ y_{last}}) × [0, τ]` with homogeneous Dirichlet trace on `{y_{last} = 0}` and
globally `C^∞` initial-slice extensions on `ball 0 r_ch`. -/
theorem exists_chart_pullback_halfSpace_system (hn : 0 < n)
    {Q U_init V_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_tube : Set (BootJetSpace n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hV_open : IsOpen V_init) (hcl_V : closure Q ⊆ V_init)
    (hV_sub : V_init ⊆ U_init)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : BoundaryChart hn Q U_init x₀) (hx₀_fr : x₀ ∈ frontier Q)
    (hK_sub : K_tube ⊆ Ω_jet)
    {lam₀ Lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hLam₀ : lam₀ ≤ Lam₀)
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2))
    {τ : ℝ} (hτ : 0 < τ)
    (w_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0_mem : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      (x, w_seq 0 (slabMk x t), gradient (fun y ↦ w_seq 0 (slabMk y t)) x,
        hessianMatrix (fun y ↦ w_seq 0 (slabMk y t)) x) ∈ K_tube)
    (hw0_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      timeDerivL (w_seq 0) (slabMk x t) =
        F x (w_seq 0 (slabMk x t)) (gradient (fun y ↦ w_seq 0 (slabMk y t)) x)
          (hessianMatrix (fun y ↦ w_seq 0 (slabMk y t)) x))
    (hw_succ : ∀ k : ℕ, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      w_seq (k + 1) (slabMk x t) = timeDerivL (w_seq k) (slabMk x t))
    (hw_init_fn : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hinit_sm : ∀ k : ℕ, ∀ x ∈ V_init, ContDiffAt ℝ ∞ (hw_init_fn k) x)
    (hinit_eq : ∀ k : ℕ, ∀ x ∈ closure Q,
      w_seq k (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = hw_init_fn k x)
    (hw0_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w_seq 0 (slabMk x t) = g x)
    (hwk_bc : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ,
      w_seq k (slabMk x t) = 0) :
    ∃ (r_ch : ℝ) (F_pb : BootJetSpace n → ℝ) (K_pb : Set (BootJetSpace n))
      (lam_pb Lam_pb δ_pb : ℝ)
      (w_pb : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
      (φ_init : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      0 < r_ch ∧ r_ch ≤ C.R / 2 ∧
      ContDiff ℝ ∞ F_pb ∧ HasCompactSupport F_pb ∧
      IsCompact K_pb ∧ 0 < lam_pb ∧ lam_pb ≤ Lam_pb ∧ 0 < δ_pb ∧
      (∀ q ∈ K_pb, IsUniformlyParabolicMatrix lam_pb Lam_pb
        (matrixPartialDeriv (fun R ↦ F_pb (q.1, q.2.1, q.2.2.1, R)) q.2.2.2)) ∧
      (∀ q₀ ∈ K_pb, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_pb → ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam_pb / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_pb (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_pb (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam_pb) * ‖ξ‖ ^ 2) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, ∀ t : Icc (0 : ℝ) τ,
        w_pb 0 (slabMk y t) = w_seq 0 (slabMk (C.e.symm y) t) - g (C.e.symm y)) ∧
      (∀ k : ℕ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, ∀ t : Icc (0 : ℝ) τ,
        w_pb (k + 1) (slabMk y t) = w_seq (k + 1) (slabMk (C.e.symm y) t)) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_ch, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        (y, w_pb 0 (slabMk y t), gradient (fun y' ↦ w_pb 0 (slabMk y' t)) y,
          hessianMatrix (fun y' ↦ w_pb 0 (slabMk y' t)) y) ∈ K_pb) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_ch, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        timeDerivL (w_pb 0) (slabMk y t) =
          F_pb (y, w_pb 0 (slabMk y t), gradient (fun y' ↦ w_pb 0 (slabMk y' t)) y,
            hessianMatrix (fun y' ↦ w_pb 0 (slabMk y' t)) y)) ∧
      (∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_ch, 0 ≤ y (lastIdx hn) →
        ∀ t : Icc (0 : ℝ) τ, w_pb (k + 1) (slabMk y t) = timeDerivL (w_pb k) (slabMk y t)) ∧
      (∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_ch, y (lastIdx hn) = 0 →
        ∀ t : Icc (0 : ℝ) τ, w_pb k (slabMk y t) = 0) ∧
      (∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_ch, ContDiffAt ℝ ∞ (φ_init k) y) ∧
      (∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_ch, 0 ≤ y (lastIdx hn) →
        w_pb k (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = φ_init k y) := by
  have hl_eq : lastIdx hn = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by simp [lastIdx_val])
  have hx₀_V : x₀ ∈ V_init := hcl_V (frontier_subset_closure hx₀_fr)
  have hpre_V : C.e.symm ⁻¹' V_init ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    have hcont : ContinuousAt C.e.symm 0 :=
      (C.symm_cd 0 (mem_ball_self (by linarith [C.hR]))).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [C.symm_zero] using hV_open.mem_nhds hx₀_V)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_V
  let r_ch : ℝ := min (C.R / 2) r₁
  have hr_ch_pos : 0 < r_ch := lt_min (half_pos C.hR) hr₁_pos
  have hr_ch_half : r_ch ≤ C.R / 2 := min_le_left _ _
  have hr_ch_lt : r_ch < C.R := lt_of_le_of_lt hr_ch_half (by linarith [C.hR])
  have hr_ch_V : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_ch, C.e.symm y ∈ V_init := fun y hy ↦
    hr₁_sub (ball_subset_ball (min_le_right _ _) hy)
  let w_pb : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ := fun k ↦
    match k with
    | 0 => chartPullbackSol C hg_sm hτ (w_seq 0)
    | k + 1 => chartPullbackDeriv C hτ (w_seq (k + 1))
  let w0 := w_pb 0
  let j_pb : EuclideanSpace ℝ (Fin n) × ℝ → BootJetSpace n := fun p ↦
    (p.1, w0 (slabMk p.1 (projIcc 0 τ hτ.le p.2)),
      gradient (fun y' ↦ w0 (slabMk y' (projIcc 0 τ hτ.le p.2))) p.1,
      hessianMatrix (fun y' ↦ w0 (slabMk y' (projIcc 0 τ hτ.le p.2))) p.1)
  have hj_cont : Continuous j_pb := by
    have hslab : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        slabMk p.1 (projIcc 0 τ hτ.le p.2)) :=
      continuous_slabMk.comp (continuous_fst.prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := τ) (h := hτ.le)).comp continuous_snd))
    have hval : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        w0 (slabMk p.1 (projIcc 0 τ hτ.le p.2))) :=
      (valueL w0).continuous.comp hslab
    have hgrad : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        gradient (fun y' ↦ w0 (slabMk y' (projIcc 0 τ hτ.le p.2))) p.1) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            gradient (fun y' ↦ w0 (slabMk y' (projIcc 0 τ hτ.le p.2))) p.1) =
          fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
            (spatialFDerivL w0 (slabMk p.1 (projIcc 0 τ hτ.le p.2))) := by
        ext p i
        rw [gradient, ← (w0.hasSpatialFDerivAt (projIcc 0 τ hτ.le p.2) p.1).fderiv]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((spatialFDerivL w0).continuous.comp hslab)
    let hessCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        Matrix (Fin n) (Fin n) ℝ :=
      { toFun := fun B ↦ Matrix.of fun i j ↦
          B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        map_add' := fun _ _ ↦ by ext i j; simp
        map_smul' := fun _ _ ↦ by ext i j; simp
        cont := continuous_pi fun i ↦ continuous_pi fun j ↦
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))).continuous }
    have hhess : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        hessianMatrix (fun y' ↦ w0 (slabMk y' (projIcc 0 τ hτ.le p.2))) p.1) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            hessianMatrix (fun y' ↦ w0 (slabMk y' (projIcc 0 τ hτ.le p.2))) p.1) =
          fun p ↦ hessCLM (spatialSecondFDerivL w0 (slabMk p.1
            (projIcc 0 τ hτ.le p.2))) := by
        ext p i j
        have hfd : fderiv ℝ (fun y' ↦ w0 (slabMk y' (projIcc 0 τ hτ.le p.2))) =
            fun y' ↦ spatialFDerivL w0 (slabMk y' (projIcc 0 τ hτ.le p.2)) := funext fun y' ↦
          (w0.hasSpatialFDerivAt _ y').fderiv
        rw [hessianMatrix_apply, hfd, (w0.hasSpatialSecondFDerivAt _ p.1).fderiv]
        rfl
      rw [heq]
      exact hessCLM.continuous.comp ((spatialSecondFDerivL w0).continuous.comp hslab)
    exact continuous_fst.prodMk (hval.prodMk (hgrad.prodMk hhess))
  let S_pb : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_ch ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ Icc (0 : ℝ) τ
  have hS_comp : IsCompact S_pb :=
    ((isCompact_closedBall 0 r_ch).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)).prod
      isCompact_Icc
  let K_pb : Set (BootJetSpace n) := j_pb '' S_pb
  have hK_pb_comp : IsCompact K_pb := hS_comp.image hj_cont
  let Ω_pb : Set (BootJetSpace n) := (chartJetMap C g) ⁻¹' Ω_jet
  have hΩ_pb_open : IsOpen Ω_pb := isOpen_preimage_chartJetMap C hg_sm hΩ
  have hK_pb_mem_tube : ∀ q ∈ K_pb,
      q.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R ∧ chartJetMap C g q ∈ K_tube := by
    rintro q ⟨⟨y, s⟩, ⟨⟨hy_ball, hy_last⟩, hs⟩, rfl⟩
    have hy_R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      mem_ball.mpr ((mem_closedBall.mp hy_ball).trans_lt hr_ch_lt)
    have hy_2R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
      C.closedBall_sub_ball le_rfl (ball_subset_closedBall hy_R)
    have hy_last' : 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by rwa [← hl_eq]
    have hx_cl : C.e.symm y ∈ closure Q := (C.symm_mem_closure_iff y hy_2R).mpr hy_last'
    have hpr : projIcc 0 τ hτ.le s = ⟨s, hs⟩ := projIcc_of_mem hτ.le hs
    refine ⟨ball_subset_closedBall hy_R, ?_⟩
    dsimp only [j_pb]
    rw [hpr, chartJetMap_pullbackSol_eq C hg_sm hτ (w_seq 0) hy_R ⟨s, hs⟩]
    exact hw0_mem (C.e.symm y) hx_cl ⟨s, hs⟩
  have hK_pb_sub : K_pb ⊆ Ω_pb := fun q hq ↦ hK_sub (hK_pb_mem_tube q hq).2
  let F_pb0 : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ := fun x z p R ↦ chartF C F g (x, z, p, R)
  have hF_pb0_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F_pb0 q.1 q.2.1 q.2.2.1 q.2.2.2)
      Ω_pb :=
    (contDiffOn_chartF C hg_sm hF_sm).congr fun _ _ ↦ rfl
  obtain ⟨F_pb, δ_jet, hδ_jet, hF_pb_cd, hF_pb_cs, hthick_sub, hF_pb_eq⟩ :=
    exists_global_smooth_jet_extension hΩ_pb_open hK_pb_comp hK_pb_sub hF_pb0_sm
  obtain ⟨lam_pb, Lam_pb, hlam_pb, hLam_pb, hpar_chartF⟩ :=
    exists_parabolicity_chartF C hΩ hF_sm g hlam₀ hLam₀
  have hK_pb_par : ∀ q ∈ K_pb, IsUniformlyParabolicMatrix lam_pb Lam_pb
      (matrixPartialDeriv (fun R ↦ F_pb (q.1, q.2.1, q.2.2.1, R)) q.2.2.2) := by
    intro q hq
    have hmp_eq : matrixPartialDeriv (fun R ↦ F_pb (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 =
        matrixPartialDeriv (fun R ↦ chartF C F g (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 := by
      ext i j
      rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
      have hcont_line : Continuous (fun s : ℝ ↦
          (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j (1 : ℝ))) :=
        continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const))))
      have h0 : (q.1, q.2.1, q.2.2.1, q.2.2.2 + (0 : ℝ) • Matrix.single i j (1 : ℝ)) = q := by
        simp
      have hev : (fun s : ℝ ↦ F_pb (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j 1)) =ᶠ[𝓝 0]
          fun s ↦ chartF C F g (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j 1) := by
        have hmem_th : q ∈ Metric.thickening δ_jet K_pb :=
          Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hδ_jet⟩
        have hnh := (hcont_line.continuousAt (x := (0 : ℝ))).eventually
          (by simp only [zero_smul, add_zero]; exact Metric.isOpen_thickening.mem_nhds hmem_th)
        exact hnh.mono fun s hs ↦ hF_pb_eq _ hs
      exact hev.deriv_eq
    rw [hmp_eq]
    have hmt := hK_pb_mem_tube q hq
    exact hpar_chartF q hmt.1 (hK_sub hmt.2) (hK_par _ hmt.2)
  obtain ⟨δ_pb, hδ_pb, hpar_thick⟩ :=
    exists_parabolic_thickening hlam_pb hLam_pb hK_pb_comp hF_pb_cd hK_pb_par
  let φ_init : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
    match k with
    | 0 => hw_init_fn 0 (C.e.symm y) - g (C.e.symm y)
    | k + 1 => hw_init_fn (k + 1) (C.e.symm y)
  refine ⟨r_ch, F_pb, K_pb, lam_pb, Lam_pb, δ_pb, w_pb, φ_init, hr_ch_pos, hr_ch_half,
    hF_pb_cd, hF_pb_cs, hK_pb_comp, hlam_pb, hLam_pb, hδ_pb, hK_pb_par, hpar_thick,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy t
    exact chartPullbackSol_apply_of_mem_closedBall C hg_sm hτ (w_seq 0) hy t
  · intro k y hy t
    exact chartPullbackDeriv_apply_of_mem_closedBall C hτ (w_seq (k + 1)) hy t
  · intro y hy hy_last t
    have hpr : projIcc 0 τ hτ.le t.val = t := projIcc_of_mem hτ.le t.property
    refine ⟨(y, t.val), ⟨⟨ball_subset_closedBall hy, hy_last⟩, t.property⟩, ?_⟩
    dsimp only [j_pb]; rw [hpr]
  · intro y hy hy_last t
    have hy_R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.R := ball_subset_ball hr_ch_lt.le hy
    have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R := ball_subset_closedBall hy_R
    have hy_2R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
      C.closedBall_sub_ball le_rfl hy_cl
    have hy_last' : 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by rwa [← hl_eq]
    have hx_cl : C.e.symm y ∈ closure Q := (C.symm_mem_closure_iff y hy_2R).mpr hy_last'
    have hpr : projIcc 0 τ hτ.le t.val = t := projIcc_of_mem hτ.le t.property
    have hmem_K : (y, w0 (slabMk y t), gradient (fun y' ↦ w0 (slabMk y' t)) y,
        hessianMatrix (fun y' ↦ w0 (slabMk y' t)) y) ∈ K_pb :=
      ⟨(y, t.val), ⟨⟨ball_subset_closedBall hy, hy_last⟩, t.property⟩,
        by dsimp only [j_pb]; rw [hpr]⟩
    have hmem_th : (y, w0 (slabMk y t), gradient (fun y' ↦ w0 (slabMk y' t)) y,
        hessianMatrix (fun y' ↦ w0 (slabMk y' t)) y) ∈ Metric.thickening δ_jet K_pb :=
      Metric.mem_thickening_iff.mpr ⟨_, hmem_K, by simpa using hδ_jet⟩
    rw [hF_pb_eq _ hmem_th]
    dsimp only [F_pb0]
    rw [chartF_apply, chartJetMap_pullbackSol_eq C hg_sm hτ (w_seq 0) hy_R t]
    change timeDerivL (chartPullbackSol C hg_sm hτ (w_seq 0)) (slabMk y t) = _
    rw [timeDerivL_chartPullbackSol_of_mem_closedBall C hg_sm hτ (w_seq 0) hy_cl t]
    exact hw0_pde (C.e.symm y) hx_cl t
  · intro k y hy hy_last t
    have hy_R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.R := ball_subset_ball hr_ch_lt.le hy
    have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R := ball_subset_closedBall hy_R
    have hy_2R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
      C.closedBall_sub_ball le_rfl hy_cl
    have hy_last' : 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by rwa [← hl_eq]
    have hx_cl : C.e.symm y ∈ closure Q := (C.symm_mem_closure_iff y hy_2R).mpr hy_last'
    cases k with
    | zero =>
      change chartPullbackDeriv C hτ (w_seq 1) (slabMk y t) =
        timeDerivL (chartPullbackSol C hg_sm hτ (w_seq 0)) (slabMk y t)
      rw [chartPullbackDeriv_apply_of_mem_closedBall C hτ (w_seq 1) hy_cl t,
        timeDerivL_chartPullbackSol_of_mem_closedBall C hg_sm hτ (w_seq 0) hy_cl t]
      exact hw_succ 0 (C.e.symm y) hx_cl t
    | succ k' =>
      change chartPullbackDeriv C hτ (w_seq (k' + 2)) (slabMk y t) =
        timeDerivL (chartPullbackDeriv C hτ (w_seq (k' + 1))) (slabMk y t)
      rw [chartPullbackDeriv_apply_of_mem_closedBall C hτ (w_seq (k' + 2)) hy_cl t,
        timeDerivL_chartPullbackDeriv_of_mem_closedBall C hτ (w_seq (k' + 1)) hy_cl t]
      exact hw_succ (k' + 1) (C.e.symm y) hx_cl t
  · intro k y hy hy_last t
    have hy_R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.R := ball_subset_ball hr_ch_lt.le hy
    have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R := ball_subset_closedBall hy_R
    have hy_2R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
      C.closedBall_sub_ball le_rfl hy_cl
    have hy_last' : y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by rwa [← hl_eq]
    have hx_fr : C.e.symm y ∈ frontier Q := (C.symm_mem_frontier_iff y hy_2R).mpr hy_last'
    cases k with
    | zero =>
      change chartPullbackSol C hg_sm hτ (w_seq 0) (slabMk y t) = 0
      rw [chartPullbackSol_apply_of_mem_closedBall C hg_sm hτ (w_seq 0) hy_cl t,
        hw0_bc (C.e.symm y) hx_fr t, sub_self]
    | succ k' =>
      change chartPullbackDeriv C hτ (w_seq (k' + 1)) (slabMk y t) = 0
      rw [chartPullbackDeriv_apply_of_mem_closedBall C hτ (w_seq (k' + 1)) hy_cl t]
      exact hwk_bc (k' + 1) (Nat.succ_pos k') (C.e.symm y) hx_fr t
  · intro k y hy
    have hy_2R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
      ball_subset_ball (by linarith [C.hR]) hy
    have hψ_cd := C.symm_cd y hy_2R
    have hx_V : C.e.symm y ∈ V_init := hr_ch_V y hy
    cases k with
    | zero =>
      exact ((hinit_sm 0 _ hx_V).comp y hψ_cd).sub ((hg_sm _ (hV_sub hx_V)).comp y hψ_cd)
    | succ k' =>
      exact (hinit_sm (k' + 1) _ hx_V).comp y hψ_cd
  · intro k y hy hy_last
    have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      ball_subset_closedBall (ball_subset_ball hr_ch_lt.le hy)
    have hy_2R : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
      C.closedBall_sub_ball le_rfl hy_cl
    have hy_last' : 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by rwa [← hl_eq]
    have hx_cl : C.e.symm y ∈ closure Q := (C.symm_mem_closure_iff y hy_2R).mpr hy_last'
    cases k with
    | zero =>
      change chartPullbackSol C hg_sm hτ (w_seq 0) (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) =
        hw_init_fn 0 (C.e.symm y) - g (C.e.symm y)
      rw [chartPullbackSol_apply_of_mem_closedBall C hg_sm hτ (w_seq 0) hy_cl _,
        hinit_eq 0 (C.e.symm y) hx_cl]
    | succ k' =>
      change chartPullbackDeriv C hτ (w_seq (k' + 1)) (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) =
        hw_init_fn (k' + 1) (C.e.symm y)
      rw [chartPullbackDeriv_apply_of_mem_closedBall C hτ (w_seq (k' + 1)) hy_cl _,
        hinit_eq (k' + 1) (C.e.symm y) hx_cl]

/-- Pushes a local `C^∞` space-time corner extension `v` in boundary chart coordinates back to an
open cylinder `ball x₀ ε ×ˢ Ioo (-δ) δ` around `(x₀, 0)` agreeing with `u` on
`(ball x₀ ε ∩ closure Q) ×ˢ Ico 0 δ`. -/
theorem exists_boundary_local_extension_of_pullback (hn : 0 < n)
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_init x₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ g x)
    {r_fin δ : ℝ} (hr_fin : 0 < r_fin) (hr_le : r_fin ≤ C.R)
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ×ˢ Ioo (-δ) δ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin, 0 ≤ y (lastIdx hn) →
      ∀ t ∈ Ico (0 : ℝ) δ, v (y, t) = u (C.e.symm y) t - g (C.e.symm y)) :
    ∃ ε > 0, ∃ u_ext : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      ContDiffOn ℝ ∞ u_ext (ball x₀ ε ×ˢ Ioo (-δ) δ) ∧
      ∀ z ∈ (ball x₀ ε ∩ closure Q) ×ˢ Ico 0 δ, u_ext z = u z.1 z.2 := by
  have hl_eq : lastIdx hn = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by simp [lastIdx_val])
  have hnhds : C.e.source ∩ C.e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∈ 𝓝 x₀ := by
    refine Filter.inter_mem (C.e.open_source.mem_nhds C.x₀_mem) ?_
    refine C.toFun_cd.continuous.continuousAt.preimage_mem_nhds ?_
    rw [C.toFun_x₀]
    exact isOpen_ball.mem_nhds (mem_ball_self hr_fin)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let u_ext : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ v (C.e z.1, z.2) + g z.1
  refine ⟨ε, hε_pos, u_ext, ?_, ?_⟩
  · intro ⟨x, t⟩ ⟨hx, ht⟩
    have hx_sub := hε_sub hx
    have hmap : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (C.e z.1, z.2)) (x, t) :=
      (C.toFun_cd.contDiffAt.comp (x, t) contDiffAt_fst).prodMk contDiffAt_snd
    have hv_at : ContDiffAt ℝ ∞ v (C.e x, t) :=
      hv_cd.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hx_sub.2, ht⟩)
    have hx_U : x ∈ U_init := by
      have hy_2R : C.e x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
        ball_subset_ball (by linarith) hx_sub.2
      simpa only [C.e.left_inv hx_sub.1] using C.symm_maps_U hy_2R
    have hg_at : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ g z.1) (x, t) :=
      (hg_sm x hx_U).comp (x, t) contDiffAt_fst
    exact ((hv_at.comp (x, t) hmap).add hg_at).contDiffWithinAt
  · rintro ⟨x, t⟩ ⟨⟨hx_ball, hx_cl⟩, ht⟩
    have hx_sub := hε_sub hx_ball
    have hy_2R : C.e x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
      ball_subset_ball (by linarith) hx_sub.2
    have hinv : C.e.symm (C.e x) = x := C.e.left_inv hx_sub.1
    have hy_last : 0 ≤ (C.e x) (lastIdx hn) := by
      rw [hl_eq]
      exact (C.symm_mem_closure_iff (C.e x) hy_2R).mp (by rwa [hinv])
    have heq := hv_eq (C.e x) hx_sub.2 hy_last t ht
    dsimp only [u_ext]
    rw [heq, hinv, sub_add_cancel]

end PullbackSolution

end TauCeti.PDE

end
