/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.WeakPoissonHolder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Higher Interior Regularity (`C²`, `C^{2,α}`, `C³`) for Distributional Poisson Equations

This module develops interior Schauder-type bootstrap regularity for distributional and energy
solutions of `-Δu = F` on open sets `Ω ⊆ ℝⁿ` (`n ≥ 1`):

## Main declarations

* `EllipticPDE.exists_contDiff_two_of_distributional_laplacian_holder` and
  `EllipticPDE.exists_contDiff_two_of_energy_laplacian_holder`: interior `C²` regularity when `F`
  is locally `α`-Hölder (`0 < α < 1`).
* `EllipticPDE.exists_contDiff_two_and_holder_hessian_of_distributional_laplacian_c1`: interior
  `C²` regularity and local `α`-Hölder Hessian estimates on concentric balls when `F ∈ C¹(Ω)`.
* `EllipticPDE.exists_contDiff_three_of_distributional_laplacian_c1_holder`: interior `C³`
  regularity when `fderiv ℝ F` is locally `α`-Hölder (`0 < α < 1`).
* `EllipticPDE.contDiff_three_poisson_witness`: non-vacuity witness on `u(x) = ‖x‖²`.

## References

* Wenguo Liang, Zhengce Zhang, *Gradient estimates and Liouville-type theorems for the
  semilinear elliptic equation involving the nonlinear gradient source*, arXiv:2609.13738 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace EllipticPDE

section Helpers

private def extendTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens E} (hUV : U ≤ V) (φ : 𝓓(U, ℝ)) : 𝓓(V, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUV⟩

private lemma distributional_of_energy {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u F : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hu_weak : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x, F x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x := by
  intro φ
  have hweak := (hasWeakFDerivOn_gradient_of_contDiffOn hu_c1 (μ := volume)
    (Ω := Ω)).integral_laplacian_smul_eq_neg_integral_inner φ
  simp only [smul_eq_mul] at hweak
  rw [hweak]
  have hcomm : (∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, ∇ u x⟫_ℝ) =
      ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [hcomm, hu_weak φ, neg_inj]
  congr 1 with x
  ring

private lemma holderOnWith_of_lipschitzOnWith_bounded {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {s : Set E} {f : E → F} {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    {α : ℝ≥0} (hα1 : α ≤ 1) (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hlip : LipschitzOnWith L.toNNReal f s) :
    HolderOnWith ((L * D ^ (1 - (α : ℝ))).toNNReal) α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have h0 : dist (f x) (f y) ≤ L * dist x y := by
    have h1 := hlip.dist_le_mul x hx y hy
    rwa [Real.coe_toNNReal _ hL] at h1
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self]; positivity
  · have hd_pos : 0 < dist x y := dist_pos.2 hxy
    have hpow : dist x y ^ (1 - (α : ℝ)) ≤ D ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg (hs x hx y hy) (sub_nonneg.2 hα1)
    have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    calc dist (f x) (f y) ≤ L * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          simpa [← hsplit] using h0
      _ ≤ L * (D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = L * D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring

private lemma holderOnWith_lipschitz_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ 1 f Ω) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T := by
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hrcΩ : closedBall x (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  have hDf_cont : ContinuousOn (fderiv ℝ f) (closedBall x (r / 2)) :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hrcΩ
  obtain ⟨L, hL⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn hDf_cont
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL x (mem_closedBall_self (by positivity)))
  have hlip : LipschitzOnWith L.toNNReal f (closedBall x (r / 2)) :=
    LipschitzOnWith.of_dist_le' fun a ha b hb ↦ by
      rw [dist_comm, dist_eq_norm, dist_comm a b, dist_eq_norm]
      exact (convex_closedBall x (r / 2)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hrcΩ hz)))
        hL ha hb
  refine ⟨closedBall x (r / 2), closedBall_mem_nhds x (half_pos hr),
    (L * r ^ (1 - (α : ℝ))).toNNReal, ?_⟩
  refine holderOnWith_of_lipschitzOnWith_bounded hL_nn hr.le hα1 (fun a ha b hb ↦ ?_) hlip
  have hbx : dist x b ≤ r / 2 := by simpa [dist_comm] using mem_closedBall.1 hb
  calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
    _ ≤ r / 2 + r / 2 := add_le_add (mem_closedBall.1 ha) hbx
    _ = r := by ring

private lemma deriv_distributional_laplacian {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hu_eq : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x)
    (v : EuclideanSpace ℝ (Fin n)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (fderiv ℝ u x v) =
      -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (fderiv ℝ F x v) := by
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hDu_cont : ContinuousOn (fun x ↦ fderiv ℝ u x v) Ω :=
    (hu.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply continuousOn_const
  have hDu_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ u x v) Ω volume :=
    hDu_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hw_u : HasWeakLineDerivOn volume Ω u (fun x ↦ fderiv ℝ u x v) v :=
    hasWeakLineDerivOn_of_hasLineDerivAt hu_loc hDu_loc fun x hx ↦
      ((hu.differentiableOn (by norm_num)).differentiableAt
        (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasLineDerivAt v
  have hF_loc : LocallyIntegrableOn F Ω volume :=
    hF.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hDF_cont : ContinuousOn (fun x ↦ fderiv ℝ F x v) Ω :=
    (hF.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  have hDF_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ F x v) Ω volume :=
    hDF_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hw_F : HasWeakLineDerivOn volume Ω F (fun x ↦ fderiv ℝ F x v) v :=
    hasWeakLineDerivOn_of_hasLineDerivAt hF_loc hDF_loc fun x hx ↦
      ((hF.differentiableOn one_ne_zero).differentiableAt
        (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasLineDerivAt v
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v φ
  have hψ_eq : LineDeriv.lineDerivOp v φ = ψ := TestFunction.lineDerivOp_eq_lineDerivCLM ℝ
  have h1 := hw_u.integral_lineDeriv_smul_eq_neg_integral_smul
    (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(Ω, ℝ) φ)
  have hcomm : ∀ x,
      lineDeriv ℝ ((LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(Ω, ℝ) φ :
          𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x v =
        Δ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x := fun x ↦ by
    have heq := congrArg (fun (f : 𝓓(Ω, ℝ)) ↦ f x) (TestFunction.lineDerivOp_laplacianCLM φ v)
    rw [hψ_eq] at heq
    simpa [TestFunction.laplacianCLM_apply] using heq
  simp only [smul_eq_mul, TestFunction.laplacianCLM_apply] at h1
  have h1' : ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
      -∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * fderiv ℝ u x v := by
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hcomm x])
  have h2 := hw_F.integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [smul_eq_mul] at h2
  have h2' : ∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x =
      -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * fderiv ℝ F x v := by
    simpa [ψ, TestFunction.coe_lineDerivCLM] using h2
  linarith [hu_eq ψ, h1', h2']

private lemma fderiv_eq_sum_innerSL {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    L = ∑ i : Fin n, L (EuclideanSpace.basisFun (Fin n) ℝ i) •
      innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hrep : ∑ i : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫_ℝ •
      EuclideanSpace.basisFun (Fin n) ℝ i = v :=
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v
  calc L v = L (∑ i : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫_ℝ •
        EuclideanSpace.basisFun (Fin n) ℝ i) := by rw [hrep]
    _ = ∑ i : Fin n, L (EuclideanSpace.basisFun (Fin n) ℝ i) *
        ⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫_ℝ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]

private lemma contDiffOn_fderiv_of_coord {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hcoord : ∀ i : Fin n,
      ContDiffOn ℝ m (fun x ↦ fderiv ℝ u x (EuclideanSpace.basisFun (Fin n) ℝ i)) Ω) :
    ContDiffOn ℝ m (fderiv ℝ u) Ω := by
  have hsum :
      ContDiffOn ℝ m (fun x ↦ ∑ i ∈ Finset.univ,
        (fderiv ℝ u x (EuclideanSpace.basisFun (Fin n) ℝ i)) •
          innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)) Ω := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact ((hcoord i).smul contDiffOn_const).add ih
  exact hsum.congr fun x _ ↦ fderiv_eq_sum_innerSL (fderiv ℝ u x)

end Helpers

section Regularity

/-- **Interior `C²` regularity for distributional solutions of Poisson's equation with locally
`α`-Hölder right-hand side.** Let `n ≥ 1`, `Ω ⊆ ℝⁿ` open, `0 < α < 1`, `u ∈ C⁰(Ω)`, and `F`
locally `α`-Hölder on `Ω`. If `∫ Δφ · u = -∫ φ · F` for every test function `φ ∈ 𝓓(Ω, ℝ)`, then
`u ∈ C²(Ω)` and `-Δu = F` everywhere on `Ω`. -/
theorem exists_contDiff_two_of_distributional_laplacian_holder {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {u F : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hF_hol : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α F T)
    (hu_eq : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x) :
    ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ u x = F x := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    have hloc : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ∃ R > 0, ball x₀ R ⊆ Ω ∧ ContDiffOn ℝ 2 u (ball x₀ R) ∧
          ∀ x ∈ ball x₀ R, -Δ u x = F x := by
      intro x₀ hx₀
      obtain ⟨T, hT, K, hFT⟩ := hF_hol x₀ hx₀
      obtain ⟨r₀, hr₀, hr₀sub⟩ :=
        Metric.mem_nhds_iff.1 (Filter.inter_mem (Ω.isOpen.mem_nhds hx₀) hT)
      let R : ℝ := r₀ / 3
      have hR : 0 < R := by positivity
      have h2R_sub : closedBall x₀ (2 * R) ⊆ (Ω : Set _) ∩ T :=
        (closedBall_subset_ball (by dsimp [R]; linarith)).trans hr₀sub
      have h2R_Ω : closedBall x₀ (2 * R) ⊆ Ω := h2R_sub.trans inter_subset_left
      have h2R_T : closedBall x₀ (2 * R) ⊆ T := h2R_sub.trans inter_subset_right
      let B₂ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ (2 * R), isOpen_ball⟩
      let B₁ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ R, isOpen_ball⟩
      have hB₂_Ω : B₂ ≤ Ω := ball_subset_closedBall.trans h2R_Ω
      have hB₁_B₂ : B₁ ≤ B₂ := ball_subset_ball (by linarith)
      have hB₁_cB₂ : closedBall x₀ R ⊆ B₂ := closedBall_subset_ball (by linarith)
      have hF_cont : ContinuousOn F (closedBall x₀ (2 * R)) :=
        (hFT.mono h2R_T).continuousOn hα
      obtain ⟨MF, hMF⟩ := (isCompact_closedBall x₀ (2 * R)).exists_bound_of_continuousOn hF_cont
      obtain ⟨Mu, hMu⟩ :=
        (isCompact_closedBall x₀ (2 * R)).exists_bound_of_continuousOn (hu_cont.mono h2R_Ω)
      have hFloc : LocallyIntegrableOn F B₂ volume :=
        (hF_cont.mono ball_subset_closedBall).locallyIntegrableOn isOpen_ball.measurableSet
      have hu_c1_B2 : ContDiffOn ℝ 1 u B₂ := by
        obtain ⟨_, _, _, _, _, hmain⟩ :=
          exists_c1r_of_distributional_laplacian_ball hn x₀ hR (by linarith : R < 2 * R)
        exact (hmain (hu_cont.mono hB₂_Ω) hFloc
          (fun x hx ↦ by simpa [Real.norm_eq_abs] using hMu x (ball_subset_closedBall hx))
          (fun x hx ↦ by simpa [Real.norm_eq_abs] using hMF x (ball_subset_closedBall hx))
          fun φ ↦ hu_eq (extendTestFunction hB₂_Ω φ)).1
      obtain ⟨u_w1p, hu_val, hu_grad⟩ :=
        W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := B₁)
          (p := 2) isOpen_ball hu_c1_B2 (isCompact_closedBall x₀ R) ball_subset_closedBall hB₁_cB₂
      have hB₁_fin :
          IsFiniteMeasure (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
        rw [isFiniteMeasure_restrict]
        dsimp [B₁]
        exact measure_ball_lt_top.ne
      have hF_memLp :
          MemLp F 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
        (hF_cont.mono (closedBall_subset_closedBall
          (by linarith))).memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ R)
          isOpen_ball.measurableSet ball_subset_closedBall 2
      have hcoeff : MemLp (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0) ⊤
          (volume.restrict (B₁ : Set _)) := memLp_const _
      let fLp := hF_memLp.toLp F
      have hu_energy : ∀ v : W1p0 volume B₁ 2,
          energyFormH1 (fun _ ↦ 1) 0 0 u_w1p (v : W1p volume B₁ 2) =
            ∫ x in B₁, F x * W1p.value (v : W1p volume B₁ 2) x := by
        have hu_lp : ∀ v : W1p0 volume B₁ 2,
            energyFormH1 (fun _ ↦ 1) 0 0 u_w1p (v : W1p volume B₁ 2) =
              ∫ x in B₁, fLp x * W1p.value (v : W1p volume B₁ 2) x := by
          refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff fLp u_w1p).2 ?_
          intro φ
          change energyFormH1 (fun _ ↦ 1) 0 0 u_w1p (W1p.ofTestFunctionₗ volume B₁ 2 φ) = _
          rw [energyFormH1_one_zero_zero_apply]
          have hLHS : (∫ x in B₁, W1p.gradient (W1p.ofTestFunctionₗ volume B₁ 2 φ) x ⬝ᵥ
                W1p.gradient u_w1p x) =
              ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, ∇ u x⟫_ℝ := by
            have hgrad_φ : (W1p.gradient (W1p.ofTestFunctionₗ volume B₁ 2 φ) :
                EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
                =ᵐ[volume.restrict (B₁ : Set _)] ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
              rw [W1p.gradient_ofTestFunctionₗ]
              exact gradientTestFunctionLp_apply_ae 2 φ
            have hset : (∫ x in B₁, W1p.gradient (W1p.ofTestFunctionₗ volume B₁ 2 φ) x ⬝ᵥ
                W1p.gradient u_w1p x) =
                ∫ x in B₁, ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, ∇ u x⟫_ℝ := by
              refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
              filter_upwards [ae_imp_of_ae_restrict hgrad_φ,
                ae_imp_of_ae_restrict hu_grad] with x hx1 hx2 hBx
              rw [hx1 hBx, hx2 hBx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
                dotProduct_comm]
            rw [hset, setIntegral_eq_integral_of_forall_compl_eq_zero]
            intro x hx
            have hx_supp : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
              fun h ↦ hx (φ.tsupport_subset h)
            have h0 : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x] 0 :=
              notMem_tsupport_iff_eventuallyEq.1 hx_supp
            have hgrad0 : ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 :=
              ((hasGradientAt_const (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq h0).gradient
            rw [hgrad0, inner_zero_left]
          have hweak := (hasWeakFDerivOn_gradient_of_contDiffOn (hu_c1_B2.mono hB₁_B₂)
            (μ := volume) (Ω := B₁)).integral_laplacian_smul_eq_neg_integral_inner φ
          simp only [smul_eq_mul] at hweak
          have hRHS : ∫ x in B₁, fLp x * φ x =
              ∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * F x := by
            have h1 : ∫ x in B₁, fLp x * φ x = ∫ x in B₁, F x * φ x := by
              refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
              filter_upwards [ae_imp_of_ae_restrict hF_memLp.coeFn_toLp] with x hx hBx
              rw [hx hBx]
            rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
            · congr 1 with x; ring
            · intro x hx
              have hx_supp : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
                fun h ↦ hx (φ.tsupport_subset h)
              simp [image_eq_zero_of_notMem_tsupport hx_supp]
          have hu_phi := hu_eq (extendTestFunction (hB₁_B₂.trans hB₂_Ω) φ)
          change ∫ x, Δ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * u x =
            -∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * F x at hu_phi
          linarith
        intro v
        rw [hu_lp v]
        refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
        filter_upwards [ae_imp_of_ae_restrict hF_memLp.coeFn_toLp] with x hx hBx
        rw [hx hBx]
      obtain ⟨hpr_c2, hpr_pde⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq hα hα1
        hF_memLp hu_energy (le_refl B₁) fun x hx ↦
          ⟨T, Filter.mem_of_superset (isOpen_ball.mem_nhds hx)
            ((ball_subset_ball (by linarith) : ball x₀ R ⊆ ball x₀ (2 * R)).trans
              (ball_subset_closedBall.trans h2R_T)), K, hFT⟩
      have heq_pr : EqOn (preciseRepresentative volume (W1p.value u_w1p)) u B₁ :=
        eqOn_preciseRepresentative_of_continuousOn isOpen_ball
          (((hu_c1_B2.continuousOn.mono hB₁_B₂).locallyIntegrableOn
            isOpen_ball.measurableSet).congr hu_val.symm)
          hu_val (hu_c1_B2.continuousOn.mono hB₁_B₂)
      refine ⟨R, hR, hB₁_B₂.trans hB₂_Ω, hpr_c2.congr fun x hx ↦ (heq_pr hx).symm, fun x hx ↦ ?_⟩
      have hev : preciseRepresentative volume (W1p.value u_w1p) =ᶠ[𝓝 x] u :=
        eventually_of_mem (isOpen_ball.mem_nhds hx) heq_pr
      rw [← hpr_pde x hx, (laplacian_congr_nhds hev).self_of_nhds]
    choose R hR hRΩ hRc2 hRpde using hloc
    refine ⟨contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · refine ⟨ball x (R x hx), isOpen_ball, mem_ball_self (hR x hx), ?_⟩
      exact (hRc2 x hx).mono inter_subset_right
    · exact hRpde x hx x (mem_ball_self (hR x hx))

/-- **Interior `C²` regularity for `C¹` energy solutions of Poisson's equation with locally
`α`-Hölder right-hand side.** -/
theorem exists_contDiff_two_of_energy_laplacian_holder {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {u F : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hF_hol : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α F T)
    (hu_weak : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x, F x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ u x = F x :=
  exists_contDiff_two_of_distributional_laplacian_holder hn hα hα1 hu_c1.continuousOn hF_hol
    (distributional_of_energy hu_c1 hu_weak)

/-- **Interior `C^{2,α}` regularity for distributional solutions of Poisson's equation with `C¹`
right-hand side.** If `u ∈ C⁰(Ω)` solves `-Δu = F` distributionally with `F ∈ C¹(Ω)`, then
`u ∈ C²(Ω)`, `-Δu = F` everywhere on `Ω`, and on every concentric inner closed ball inside `Ω`
the second Fréchet derivative `fderiv ℝ (fderiv ℝ u)` is `α`-Hölder for some `α ∈ (0, 1)`. -/
theorem exists_contDiff_two_and_holder_hessian_of_distributional_laplacian_c1 {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u Ω) (hF_c1 : ContDiffOn ℝ 1 F Ω)
    (hu_eq : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x) :
    ContDiffOn ℝ 2 u Ω ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ u x = F x) ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ}, 0 < r → r < R →
        closedBall x₀ R ⊆ Ω →
        ∃ (K α : ℝ≥0), 0 < α ∧ α < 1 ∧
          HolderOnWith K α (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ r) := by
  have hF_hol : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) F T :=
    holderOnWith_lipschitz_of_contDiffOn Ω.isOpen hF_c1 (by norm_num)
  obtain ⟨hu_c2, hu_pde⟩ := exists_contDiff_two_of_distributional_laplacian_holder hn
    (α := 1 / 2) (by norm_num) (by norm_num) hu_cont hF_hol hu_eq
  refine ⟨hu_c2, hu_pde, fun x₀ {r R} hr hrR hRΩ ↦ ?_⟩
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hRΩ
  obtain ⟨C, α, hC, hα0, hα1, hmain⟩ := exists_c1r_of_distributional_laplacian_ball hn x₀ hr hrR
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hcoord_hol : ∀ i : Fin n, ∃ Ki : ℝ≥0,
      HolderOnWith Ki α (fderiv ℝ (fun x ↦ fderiv ℝ u x (b i))) (closedBall x₀ r) := by
    intro i
    let ui : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ u x (b i)
    let Fi : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ F x (b i)
    have hui_cont : ContinuousOn ui (closedBall x₀ R) :=
      ((hu_c2.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply
        continuousOn_const).mono hRΩ
    have hFi_cont : ContinuousOn Fi (closedBall x₀ R) :=
      ((hF_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
        continuousOn_const).mono hRΩ
    obtain ⟨Mu, hMu⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hui_cont
    obtain ⟨MF, hMF⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hFi_cont
    have hFi_loc : LocallyIntegrableOn Fi (ball x₀ R) volume :=
      (hFi_cont.mono ball_subset_closedBall).locallyIntegrableOn isOpen_ball.measurableSet
    have hui_eq : ∀ φ : 𝓓(B, ℝ),
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ui x =
          -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * Fi x :=
      fun φ ↦ deriv_distributional_laplacian (hu_c2.mono hBΩ) (hF_c1.mono hBΩ)
        (fun ψ ↦ hu_eq (extendTestFunction hBΩ ψ)) (b i) φ
    have hres := hmain (hui_cont.mono ball_subset_closedBall) hFi_loc
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hMu x (ball_subset_closedBall hx))
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hMF x (ball_subset_closedBall hx)) hui_eq
    exact ⟨(C * (Mu + MF)).toNNReal, hres.2.1⟩
  choose Ki hKi using hcoord_hol
  have hD2_eq : EqOn (fderiv ℝ (fderiv ℝ u)) (fun x ↦ ∑ i : Fin n,
      (fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x).smulRight (innerSL ℝ (b i)))
      (closedBall x₀ r) := by
    intro x hx
    have hxΩ : x ∈ Ω := hRΩ (closedBall_subset_closedBall hrR.le hx)
    have hfn : (fderiv ℝ u) = fun y ↦ ∑ i : Fin n, (fderiv ℝ u y (b i)) • innerSL ℝ (b i) :=
      funext fun y ↦ fderiv_eq_sum_innerSL (fderiv ℝ u y)
    have hsum_fd : HasFDerivAt (fun y ↦ ∑ i : Fin n, (fderiv ℝ u y (b i)) • innerSL ℝ (b i))
        (∑ i : Fin n, (fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x).smulRight (innerSL ℝ (b i))) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        (((hu_c2.fderiv_of_isOpen Ω.isOpen (m := 1) le_rfl).clm_apply
          contDiffOn_const).differentiableOn one_ne_zero |>.differentiableAt
          (Ω.isOpen.mem_nhds hxΩ)).hasFDerivAt.smul_const (innerSL ℝ (b i))
    conv_lhs => rw [hfn]
    exact hsum_fd.fderiv
  have hD2_hol_sum : HolderOnWith (∑ i : Fin n, Ki i) α
      (fun x ↦ ∑ i : Fin n,
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x).smulRight (innerSL ℝ (b i)))
      (closedBall x₀ r) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n, ((fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x).smulRight (innerSL ℝ (b i)) -
          (fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y).smulRight (innerSL ℝ (b i)))‖
        ≤ ∑ i : Fin n, ‖(fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x -
            fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y).smulRight (innerSL ℝ (b i))‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
            congr 1; ext w; simp [sub_smul])
      _ ≤ ∑ i : Fin n, ‖fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x -
            fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y‖ * ‖innerSL ℝ (b i)‖ :=
          Finset.sum_le_sum fun i _ ↦
            ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
              rw [ContinuousLinearMap.smulRight_apply, norm_smul]
              calc ‖(fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x -
                      fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y) w‖ * ‖innerSL ℝ (b i)‖
                  ≤ (‖fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x -
                        fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y‖ * ‖w‖) *
                      ‖innerSL ℝ (b i)‖ :=
                    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg _)
                _ = (‖fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x -
                        fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y‖ * ‖innerSL ℝ (b i)‖) * ‖w‖ := by
                    ring
      _ ≤ ∑ i : Fin n, (Ki i : ℝ) * dist x y ^ (α : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [innerSL_apply_norm, b.orthonormal.norm_eq_one i, mul_one]
          simpa [dist_eq_norm] using (hKi i).dist_le hx hy
      _ = ((∑ i : Fin n, Ki i : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast; rw [Finset.sum_mul]
  refine ⟨∑ i : Fin n, Ki i, α, hα0, hα1, fun x hx y hy ↦ ?_⟩
  rw [hD2_eq hx, hD2_eq hy]
  exact hD2_hol_sum x hx y hy

/-- **Interior `C³` regularity for distributional solutions of Poisson's equation with
`C^{1,α}` right-hand side.** If `u ∈ C⁰(Ω)` solves `-Δu = F` distributionally with `F ∈ C¹(Ω)` and
`fderiv ℝ F` locally `α`-Hölder (`0 < α < 1`), then `u ∈ C³(Ω)` and `-Δu = F` pointwise on `Ω`. -/
theorem exists_contDiff_three_of_distributional_laplacian_c1_holder {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {u F : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω) (hF_c1 : ContDiffOn ℝ 1 F Ω)
    (hDF_hol : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ F) T)
    (hu_eq : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x) :
    ContDiffOn ℝ 3 u Ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ u x = F x := by
  have hF_hol : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α F T :=
    holderOnWith_lipschitz_of_contDiffOn Ω.isOpen hF_c1 hα1.le
  obtain ⟨hu_c2, hu_pde⟩ :=
    exists_contDiff_two_of_distributional_laplacian_holder hn hα hα1 hu_cont hF_hol hu_eq
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hcoord_c2 : ∀ i : Fin n,
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ u x (b i)) Ω := by
    intro i
    let ui : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ u x (b i)
    let Fi : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ F x (b i)
    have hui_cont : ContinuousOn ui Ω :=
      (hu_c2.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply continuousOn_const
    have hFi_hol : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α Fi T := by
      intro x hx
      obtain ⟨T, hT, K, hKT⟩ := hDF_hol x hx
      refine ⟨T, hT, K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖Fi y - Fi z‖ = ‖(fderiv ℝ F y - fderiv ℝ F z) (b i)‖ := by simp [Fi]
        _ ≤ ‖fderiv ℝ F y - fderiv ℝ F z‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K : ℝ) * dist y z ^ (α : ℝ) := by
            rw [b.orthonormal.norm_eq_one i, mul_one]
            simpa [dist_eq_norm] using hKT.dist_le hy hz
    exact (exists_contDiff_two_of_distributional_laplacian_holder hn hα hα1 hui_cont hFi_hol
      fun φ ↦ deriv_distributional_laplacian hu_c2 hF_c1 hu_eq (b i) φ).1
  have hfd_c2 : ContDiffOn ℝ 2 (fderiv ℝ u) Ω := contDiffOn_fderiv_of_coord hcoord_c2
  have hu_c3 : ContDiffOn ℝ 3 u Ω :=
    (contDiffOn_succ_iff_fderiv_of_isOpen (n := (2 : ℕ∞)) Ω.isOpen).2
      ⟨hu_c2.differentiableOn (by norm_num), fun h ↦ absurd h (by simp), hfd_c2⟩
  exact ⟨hu_c3, hu_pde⟩

/-- Non-vacuity witness: `u(x) = ‖x‖²` is `C³` on `ℝ²` and solves `-Δu = -4` via
`EllipticPDE.exists_contDiff_three_of_distributional_laplacian_c1_holder`. -/
theorem contDiff_three_poisson_witness :
    ContDiffOn ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) univ ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), -Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = -4 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -4
  have hu_cd2 : ContDiffOn ℝ 2 u ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _) :=
    (contDiff_norm_sq ℝ).contDiffOn
  have hΔ : ∀ x : EuclideanSpace ℝ (Fin 2), Δ u x = 4 := fun x ↦ by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hu_eq : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * F x := fun φ ↦ by
    have hgreen := hu_cd2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    simp only [smul_eq_mul, hΔ, F] at hgreen ⊢
    rw [hgreen, ← integral_neg]
    congr 1 with x
    ring
  have hres := exists_contDiff_three_of_distributional_laplacian_c1_holder
    (n := 2) Nat.zero_lt_two (α := 1 / 2) (by norm_num) (by norm_num) hu_cd2.continuousOn
    contDiffOn_const
    (fun x _ ↦ ⟨univ, univ_mem, 0, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp⟩) hu_eq
  rw [Opens.coe_top] at hres
  exact ⟨hres.1, fun x ↦ hres.2 x (mem_univ x)⟩

end Regularity

end EllipticPDE
