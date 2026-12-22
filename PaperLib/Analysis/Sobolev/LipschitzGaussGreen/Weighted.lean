module

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Lipschitz-Weight Gauss--Green Integration by Parts and Smooth-Domain Bundles

This module extends the $C^1$ Gauss--Green divergence formula (`IsGaussGreenBoundaryDomain`)
from smooth vector fields to products $\psi W$ of a Lipschitz scalar weight $\psi$ with a $C^1$
vector field $W$ on bounded open domains in $\mathbb{R}^n$, constructs the canonical Gauss--Green
boundary bundle for arbitrary smooth bounded domains `TauCeti.PDE.IsSmoothBoundedDomain`, and
specializes the Lipschitz-weight formula to open Euclidean balls `ball c R`.

## Main declarations

* `MeasureTheory.integrableOn_fderiv_apply_add_mul_fderivDivergence_of_lipschitzOn`,
  `MeasureTheory.integrableOn_inner_gradient_add_mul_fderivDivergence_of_lipschitzOn`,
  `MeasureTheory.IsGaussGreenBoundaryDomain.integrableOn_mul_inner_outwardNormal`:
  integrability of the interior product-rule integrand and boundary normal-flux integrand.
* `MeasureTheory.IsGaussGreenBoundaryDomain.integral_fderiv_apply_add_mul_fderivDivergence` and
  `MeasureTheory.IsGaussGreenBoundaryDomain.integral_inner_gradient_add_mul_fderivDivergence`
  (plus their open-set `_of_open` variants):
  Gauss--Green integration by parts for Lipschitz scalar weights $\psi$ paired with $C^1$ vector
  fields $W$ on bounded open Gauss--Green boundary domains.
* `MeasureTheory.smoothBoundedDomainGaussGreenBundle`,
  `MeasureTheory.smoothBoundedDomainGaussGreenBundle_def`,
  `MeasureTheory.isGaussGreenBoundaryDomain_of_isSmoothBoundedDomain`: canonical Gauss--Green
  boundary bundle and $C^1$ Gauss--Green theorem for `TauCeti.PDE.IsSmoothBoundedDomain` in
  dimension $n \ge 2$.
* `MeasureTheory.ballGaussGreenBundle_outwardNormal_eq_inv_radius_smul`,
  `MeasureTheory.integral_fderiv_apply_add_mul_fderivDivergence_ball`,
  `MeasureTheory.integral_inner_gradient_add_mul_fderivDivergence_ball`: specialization of
  Lipschitz-weight Gauss--Green integration by parts to open Euclidean balls `ball c R`
  ($n \ge 1$, $R > 0$) with outward normal $R^{-1}(x - c)$.
* `MeasureTheory.not_differentiableAt_norm_zero_fin_two`,
  `MeasureTheory.integral_inner_gradient_norm_add_mul_fderivDivergence_ball_two`,
  `MeasureTheory.not_isGaussGreenBoundaryDomain_inward_normal_ball_two`: positive witness for the
  non-$C^1$ Lipschitz weight $x \mapsto \|x\|$ on $B(0, 1) \subset \mathbb{R}^2$ and negative
  inward-normal witness satisfying all structural bundle conditions yet failing the divergence
  identity.

## References

* Michel Rouleux, *Tunneling for a semi-classical magnetic Schrödinger operator with
  symmetries*, arXiv:2310.08190 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### Helper Lemmas -/

section Helpers

private lemma lipschitzOnWith_closure_of_continuousOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : LipschitzOnWith K ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω)) :
    LipschitzOnWith K ψ (closure Ω) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closure_iff_seq_limit] at hx hy
  obtain ⟨u, hu_mem, hu_lim⟩ := hx
  obtain ⟨v, hv_mem, hv_lim⟩ := hy
  have hu_within : Tendsto u atTop (𝓝[closure Ω] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall fun k ↦ subset_closure (hu_mem k))
  have hv_within : Tendsto v atTop (𝓝[closure Ω] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_lim
      (Eventually.of_forall fun k ↦ subset_closure (hv_mem k))
  have hψu : Tendsto (fun k ↦ ψ (u k)) atTop (𝓝 (ψ x)) :=
    (hψ_cont x (mem_closure_iff_seq_limit.mpr ⟨u, hu_mem, hu_lim⟩)).tendsto.comp hu_within
  have hψv : Tendsto (fun k ↦ ψ (v k)) atTop (𝓝 (ψ y)) :=
    (hψ_cont y (mem_closure_iff_seq_limit.mpr ⟨v, hv_mem, hv_lim⟩)).tendsto.comp hv_within
  have h_lhs : Tendsto (fun k ↦ dist (ψ (u k)) (ψ (v k))) atTop (𝓝 (dist (ψ x) (ψ y))) :=
    hψu.dist hψv
  have h_rhs : Tendsto (fun k ↦ (K : ℝ) * dist (u k) (v k)) atTop (𝓝 ((K : ℝ) * dist x y)) :=
    tendsto_const_nhds.mul (hu_lim.dist hv_lim)
  refine le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun k ↦ ?_)
  exact hψ_lip.dist_le_mul (u k) (hu_mem k) (v k) (hv_mem k)

private lemma vec_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j 1 := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderivDivergence_smul {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContDiff ℝ 1 W) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ φ y • W y) x =
      fderiv ℝ φ x (W x) + φ x * fderivDivergence W x := by
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  have hWd : DifferentiableAt ℝ W x := hW.differentiable one_ne_zero x
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ φ y * W y j) x (EuclideanSpace.single j 1) =
        W x j * fderiv ℝ φ x (EuclideanSpace.single j 1) +
          φ x * fderiv ℝ (fun y ↦ W y j) x (EuclideanSpace.single j 1) := by
    intro j
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hWj : DifferentiableAt ℝ (fun y ↦ W y j) x := pj.differentiableAt.comp x hWd
    rw [fderiv_fun_mul hφd hWj]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  calc ∑ j : Fin n, W x j * fderiv ℝ φ x (EuclideanSpace.single j 1)
      = fderiv ℝ φ x (∑ j : Fin n, W x j • EuclideanSpace.single j 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
    _ = fderiv ℝ φ x (W x) := by rw [← vec_eq_sum_single (W x)]

private lemma fderiv_apply_eq_inner_gradient {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ ψ x (W x) = ⟪gradient ψ x, W x⟫_ℝ := by
  change fderiv ℝ ψ x (W x) = ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ψ x), W x⟫_ℝ
  exact (InnerProductSpace.toDual_symm_apply).symm

private lemma fderivDivergence_eq_of_eventuallyEq {n : ℕ}
    {W₁ W₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : W₁ =ᶠ[𝓝 x] W₂) :
    fderivDivergence W₁ x = fderivDivergence W₂ x := by
  simp only [fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ W₁ y j) =ᶠ[𝓝 x] fun y ↦ W₂ y j := h.mono fun y hy ↦ congrArg (· j) hy
  rw [hj.fderiv_eq]

private lemma exists_contDiff_extension_on_compact {n : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    ∃ Wtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 Wtilde ∧ (∀ x ∈ K, Wtilde x = W x) ∧
        (∀ x ∈ K, Wtilde =ᶠ[𝓝 x] W) := by
  obtain ⟨Wtilde, hWtilde_cd, _, _, V, hV, hKV, _, hEq⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact hK hU hKU hW
  refine ⟨Wtilde, hWtilde_cd, fun x hx ↦ hEq (hKV hx), fun x hx ↦ ?_⟩
  exact eventually_of_mem (hV.mem_nhds (hKV hx)) fun _ hy ↦ hEq hy

private lemma continuous_fderivDivergence_of_contDiff {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiff ℝ 1 W) :
    Continuous (fderivDivergence W) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hW).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrableOn_fderiv_single_mul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0}
    {ψ ψtilde : EuclideanSpace ℝ (Fin n) → ℝ} (hψtilde_lip : LipschitzWith K ψtilde)
    (hψtilde_eq : EqOn ψ ψtilde (closure Ω))
    {W Wtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hWtilde_cd : ContDiff ℝ 1 Wtilde) (hWtilde_eq : ∀ x ∈ closure Ω, Wtilde x = W x)
    (j : Fin n) :
    IntegrableOn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j) Ω volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let ej : E := EuclideanSpace.single j 1
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hmeas_line : AEStronglyMeasurable (fun x ↦ lineDeriv ℝ ψtilde x ej)
      (volume.restrict Ω) :=
    (measurable_lineDeriv hψtilde_lip.continuous).aestronglyMeasurable.restrict
  have hae_diff : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ ψtilde x :=
    ae_restrict_of_ae hψtilde_lip.ae_differentiableAt
  have hmeas_fd : AEStronglyMeasurable (fun x ↦ fderiv ℝ ψ x ej) (volume.restrict Ω) := by
    refine hmeas_line.congr ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hae_diff] with x hxΩ hxd
    have hev : ψtilde =ᶠ[𝓝 x] ψ :=
      eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun y hy ↦ (hψtilde_eq (subset_closure hy)).symm
    rw [hxd.lineDeriv_eq_fderiv, hev.fderiv_eq]
  have hW_j_int : IntegrableOn (fun x ↦ W x j) Ω volume := by
    have hc : Continuous (fun x ↦ Wtilde x j) :=
      (EuclideanSpace.proj j).continuous.comp hWtilde_cd.continuous
    have h_cl := hc.continuousOn.integrableOn_compact (μ := volume) hΩ_bdd.isCompact_closure
    exact (h_cl.mono_set subset_closure).congr_fun
      (fun x hx ↦ congrArg (· j) (hWtilde_eq x (subset_closure hx))) hΩ_open.measurableSet
  obtain ⟨CW, hCW⟩ :=
    hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hWtilde_cd.continuous.norm.continuousOn
  refine Integrable.mono' (integrable_const ((K : ℝ) * max CW 0))
    (hmeas_fd.mul hW_j_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
  have hev : ψtilde =ᶠ[𝓝 x] ψ :=
    eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun y hy ↦ (hψtilde_eq (subset_closure hy)).symm
  have hfd_le : ‖fderiv ℝ ψ x ej‖ ≤ K := by
    rw [← hev.fderiv_eq]
    have hej : ‖ej‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j
    calc ‖fderiv ℝ ψtilde x ej‖
        ≤ ‖fderiv ℝ ψtilde x‖ * ‖ej‖ := (fderiv ℝ ψtilde x).le_opNorm ej
      _ ≤ K * 1 := by
          rw [hej]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hψtilde_lip)
            zero_le_one
      _ = K := mul_one _
  have hWj_le : ‖W x j‖ ≤ max CW 0 := by
    have hWx : ‖W x‖ ≤ CW := by
      simpa [hWtilde_eq x (subset_closure hxΩ)] using hCW x (subset_closure hxΩ)
    exact (PiLp.norm_apply_le (W x) j).trans (hWx.trans (le_max_left CW 0))
  rw [norm_mul]
  exact mul_le_mul hfd_le hWj_le (norm_nonneg _) K.val_nonneg

private lemma integrableOn_fderiv_apply_of_lipschitzOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0}
    {ψ ψtilde : EuclideanSpace ℝ (Fin n) → ℝ} (hψtilde_lip : LipschitzWith K ψtilde)
    (hψtilde_eq : EqOn ψ ψtilde (closure Ω))
    {W Wtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hWtilde_cd : ContDiff ℝ 1 Wtilde) (hWtilde_eq : ∀ x ∈ closure Ω, Wtilde x = W x) :
    IntegrableOn (fun x ↦ fderiv ℝ ψ x (W x)) Ω volume := by
  have hterm : ∀ j : Fin n,
      IntegrableOn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j) Ω volume :=
    fun j ↦ integrableOn_fderiv_single_mul hΩ_open hΩ_bdd hψtilde_lip hψtilde_eq hWtilde_cd
      hWtilde_eq j
  have hsum_eq : EqOn (fun x ↦ ∑ j : Fin n, fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j)
      (fun x ↦ fderiv ℝ ψ x (W x)) Ω := by
    intro x _
    calc ∑ j : Fin n, fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j
        = ∑ j : Fin n, W x j * fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = fderiv ℝ ψ x (∑ j : Fin n, W x j • EuclideanSpace.single j 1) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
      _ = fderiv ℝ ψ x (W x) := by rw [← vec_eq_sum_single (W x)]
  exact IntegrableOn.congr_fun
    (integrable_finsetSum Finset.univ fun j _ ↦ hterm j) hsum_eq hΩ_open.measurableSet

private lemma integrableOn_mul_fderivDivergence_of_lipschitzOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0}
    {ψ ψtilde : EuclideanSpace ℝ (Fin n) → ℝ} (hψtilde_lip : LipschitzWith K ψtilde)
    (hψtilde_eq : EqOn ψ ψtilde (closure Ω))
    {W Wtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hWtilde_cd : ContDiff ℝ 1 Wtilde) (hWtilde_ev : ∀ x ∈ closure Ω, Wtilde =ᶠ[𝓝 x] W) :
    IntegrableOn (fun x ↦ ψ x * fderivDivergence W x) Ω volume := by
  have hc : Continuous (fun x ↦ ψtilde x * fderivDivergence Wtilde x) :=
    hψtilde_lip.continuous.mul (continuous_fderivDivergence_of_contDiff hWtilde_cd)
  have h_cl := hc.continuousOn.integrableOn_compact (μ := volume) hΩ_bdd.isCompact_closure
  refine (h_cl.mono_set subset_closure).congr_fun (fun x hx ↦ ?_) hΩ_open.measurableSet
  dsimp only
  rw [← hψtilde_eq (subset_closure hx),
    fderivDivergence_eq_of_eventuallyEq (hWtilde_ev x (subset_closure hx))]

end Helpers

/-! ### Integrability and Lipschitz-Weight Gauss--Green Integration by Parts -/

section LipschitzWeightGaussGreen

/-- On a bounded open set $\Omega \subseteq \mathbb{R}^n$, if $\psi$ is $K$-Lipschitz on
$\overline{\Omega}$ and $W$ is $C^1$ on an open neighborhood $U \supseteq \overline{\Omega}$,
then $x \mapsto D\psi(x)(W(x)) + \psi(x)\,\mathrm{div}\,W(x)$ is integrable on $\Omega$. -/
theorem integrableOn_fderiv_apply_add_mul_fderivDivergence_of_lipschitzOn {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : LipschitzOnWith K ψ (closure Ω)) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    IntegrableOn (fun x ↦ fderiv ℝ ψ x (W x) + ψ x * fderivDivergence W x) Ω volume := by
  obtain ⟨ψtilde, hψtilde_lip, hψtilde_eq⟩ := hψ_lip.extend_real
  obtain ⟨Wtilde, hWtilde_cd, hWtilde_eq, hWtilde_ev⟩ :=
    exists_contDiff_extension_on_compact hΩ_bdd.isCompact_closure hU hΩU hW
  have h1 := integrableOn_fderiv_apply_of_lipschitzOn hΩ_open hΩ_bdd hψtilde_lip hψtilde_eq
    hWtilde_cd hWtilde_eq
  have h2 := integrableOn_mul_fderivDivergence_of_lipschitzOn hΩ_open hΩ_bdd hψtilde_lip
    hψtilde_eq hWtilde_cd hWtilde_ev
  exact h1.add h2

/-- On a bounded open set $\Omega \subseteq \mathbb{R}^n$, if $\psi$ is $K$-Lipschitz on
$\overline{\Omega}$ and $W$ is $C^1$ on an open neighborhood $U \supseteq \overline{\Omega}$,
then $x \mapsto \langle \nabla\psi(x), W(x)\rangle + \psi(x)\,\mathrm{div}\,W(x)$ is integrable on
$\Omega$. -/
theorem integrableOn_inner_gradient_add_mul_fderivDivergence_of_lipschitzOn {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : LipschitzOnWith K ψ (closure Ω)) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    IntegrableOn (fun x ↦ ⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x) Ω volume := by
  refine (integrableOn_fderiv_apply_add_mul_fderivDivergence_of_lipschitzOn hΩ_open hΩ_bdd
    hψ_lip hU hΩU hW).congr_fun (fun x _ ↦ ?_) hΩ_open.measurableSet
  dsimp only
  rw [fderiv_apply_eq_inner_gradient]

/-- On a bounded Gauss--Green boundary domain, any continuous scalar weight $\psi$ and continuous
vector field $W$ along $\partial\Omega$ give an integrable boundary flux
$x \mapsto \psi(x)\,\langle W(x), \nu(x)\rangle$ with respect to `D.boundaryMeasure`. -/
theorem IsGaussGreenBoundaryDomain.integrableOn_mul_inner_outwardNormal {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_bdd : Bornology.IsBounded Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContinuousOn ψ (frontier Ω))
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContinuousOn W (frontier Ω)) :
    IntegrableOn (fun x ↦ ψ x * ⟪W x, D.outwardNormal x⟫_ℝ) (frontier Ω) D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hD with
    ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨Cψ, hCψ⟩ := hfr_cpt.exists_bound_of_continuousOn hψ
  obtain ⟨CW, hCW⟩ := hfr_cpt.exists_bound_of_continuousOn hW
  have hae_meas : AEStronglyMeasurable (fun x ↦ ψ x * ⟪W x, D.outwardNormal x⟫_ℝ)
      (D.boundaryMeasure.restrict (frontier Ω)) := by
    have h1 : AEStronglyMeasurable ψ (D.boundaryMeasure.restrict (frontier Ω)) :=
      hψ.aestronglyMeasurable isClosed_frontier.measurableSet
    have h2 : AEStronglyMeasurable W (D.boundaryMeasure.restrict (frontier Ω)) :=
      hW.aestronglyMeasurable isClosed_frontier.measurableSet
    have h3 : AEStronglyMeasurable D.outwardNormal (D.boundaryMeasure.restrict (frontier Ω)) :=
      hmeas_ν.aestronglyMeasurable.restrict
    exact h1.mul ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (h2.prodMk h3))
  refine Integrable.mono' (integrable_const (max Cψ 0 * max CW 0)) hae_meas ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have hψx : ‖ψ x‖ ≤ max Cψ 0 := (hCψ x hx).trans (le_max_left Cψ 0)
  have hWx : ‖W x‖ ≤ max CW 0 := (hCW x hx).trans (le_max_left CW 0)
  calc ‖ψ x * ⟪W x, D.outwardNormal x⟫_ℝ‖
      = ‖ψ x‖ * ‖⟪W x, D.outwardNormal x⟫_ℝ‖ := norm_mul _ _
    _ ≤ ‖ψ x‖ * (‖W x‖ * ‖D.outwardNormal x‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖ψ x‖ * ‖W x‖ := by rw [hunit_ν x hx, mul_one]
    _ ≤ max Cψ 0 * max CW 0 := mul_le_mul hψx hWx (norm_nonneg _) (le_max_right Cψ 0)

private lemma mollify_fderiv_apply_tendsto {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0}
    {ψ ψtilde : EuclideanSpace ℝ (Fin n) → ℝ} (hψtilde_lip : LipschitzWith K ψtilde)
    (hψtilde_eq : EqOn ψ ψtilde (closure Ω))
    {W Wtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hWtilde_cd : ContDiff ℝ 1 Wtilde) (hWtilde_eq : ∀ x ∈ closure Ω, Wtilde x = W x)
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hφ_rOut : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0))
    (hφ_ratio : ∀ᶠ m in atTop, (φ m).rOut ≤ (2 : ℝ) * (φ m).rIn)
    {ψm : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψm_def : ∀ m, ψm m =
      (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde)
    (hψm_cd : ∀ m, ContDiff ℝ 1 (ψm m)) :
    Tendsto (fun m ↦ ∫ x in Ω, fderiv ℝ (ψm m) x (W x)) atTop
      (𝓝 (∫ x in Ω, fderiv ℝ ψ x (W x))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hW_j_int : ∀ j : Fin n, Integrable (Ω.indicator fun x ↦ W x j) volume := by
    intro j
    have hc : Continuous (fun x ↦ Wtilde x j) :=
      (EuclideanSpace.proj j).continuous.comp hWtilde_cd.continuous
    have h_cl := hc.continuousOn.integrableOn_compact (μ := volume) hΩ_bdd.isCompact_closure
    have h_om : IntegrableOn (fun x ↦ W x j) Ω volume :=
      (h_cl.mono_set subset_closure).congr_fun
        (fun x hx ↦ congrArg (· j) (hWtilde_eq x (subset_closure hx))) hΩ_open.measurableSet
    exact (integrable_indicator_iff hΩ_open.measurableSet).mpr h_om
  have hlim_coord : ∀ j : Fin n,
      Tendsto (fun m ↦ ∫ x in Ω, fderiv ℝ (ψm m) x (EuclideanSpace.single j 1) * W x j)
        atTop (𝓝 (∫ x in Ω, fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j)) := by
    intro j
    let ej : E := EuclideanSpace.single j 1
    have h_conv := hψtilde_lip.tendsto_integral_fderiv_normed_convolution_apply_smul (C := 2)
      hφ_rOut hφ_ratio ej (hW_j_int j)
    have hlhs_eq : ∀ m : ℕ,
        (∫ x, fderiv ℝ ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde)
          x ej • (Ω.indicator fun y ↦ W y j) x) =
          ∫ x in Ω, fderiv ℝ (ψm m) x ej * W x j := by
      intro m
      rw [← hψm_def m, ← integral_indicator hΩ_open.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ω <;> simp [hx, smul_eq_mul]
    have hrhs_eq :
        (∫ x, lineDeriv ℝ ψtilde x ej • (Ω.indicator fun y ↦ W y j) x) =
          ∫ x in Ω, fderiv ℝ ψ x ej * W x j := by
      rw [← integral_indicator hΩ_open.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [hψtilde_lip.ae_differentiableAt] with x hx_diff
      by_cases hxΩ : x ∈ Ω
      · have hev : ψtilde =ᶠ[𝓝 x] ψ :=
          eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun y hy ↦
            (hψtilde_eq (subset_closure hy)).symm
        simp only [indicator_of_mem hxΩ, smul_eq_mul, hx_diff.lineDeriv_eq_fderiv, hev.fderiv_eq]
      · simp [indicator_of_notMem hxΩ]
    rw [show (fun m ↦ ∫ x in Ω, fderiv ℝ (ψm m) x (EuclideanSpace.single j 1) * W x j) =
        fun m ↦ ∫ x, fderiv ℝ ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          ψtilde) x ej • (Ω.indicator fun y ↦ W y j) x from
      funext fun m ↦ (hlhs_eq m).symm, ← hrhs_eq]
    exact h_conv
  have hsum_m : ∀ m : ℕ, (∫ x in Ω, fderiv ℝ (ψm m) x (W x)) =
      ∑ j : Fin n, ∫ x in Ω, fderiv ℝ (ψm m) x (EuclideanSpace.single j 1) * W x j := by
    intro m
    have h_int_j : ∀ j : Fin n,
        IntegrableOn (fun x ↦ fderiv ℝ (ψm m) x (EuclideanSpace.single j 1) * W x j) Ω
          volume := by
      intro j
      have hc1 : Continuous (fun x ↦ fderiv ℝ (ψm m) x (EuclideanSpace.single j 1)) :=
        ((hψm_cd m).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hc2 : Continuous (fun x ↦ Wtilde x j) :=
        (EuclideanSpace.proj j).continuous.comp hWtilde_cd.continuous
      have hc :
          Continuous (fun x ↦ fderiv ℝ (ψm m) x (EuclideanSpace.single j 1) * Wtilde x j) :=
        hc1.mul hc2
      have h_cl := hc.continuousOn.integrableOn_compact
        (μ := volume) hΩ_bdd.isCompact_closure
      refine (h_cl.mono_set subset_closure).congr_fun (fun x hx ↦ ?_) hΩ_open.measurableSet
      dsimp only
      rw [congrArg (· j) (hWtilde_eq x (subset_closure hx))]
    have hpt : EqOn (fun x ↦ fderiv ℝ (ψm m) x (W x))
        (fun x ↦ ∑ j : Fin n, fderiv ℝ (ψm m) x (EuclideanSpace.single j 1) * W x j) Ω := by
      intro x _
      calc fderiv ℝ (ψm m) x (W x)
          = fderiv ℝ (ψm m) x (∑ j : Fin n, W x j • EuclideanSpace.single j 1) := by
            rw [← vec_eq_sum_single (W x)]
        _ = ∑ j : Fin n, fderiv ℝ (ψm m) x (EuclideanSpace.single j 1) * W x j := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [setIntegral_congr_fun hΩ_open.measurableSet hpt,
      integral_finsetSum Finset.univ fun j _ ↦ h_int_j j]
  have hsum_lim : (∫ x in Ω, fderiv ℝ ψ x (W x)) =
      ∑ j : Fin n, ∫ x in Ω, fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j := by
    have h_int_j : ∀ j : Fin n,
        IntegrableOn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j) Ω volume :=
      fun j ↦ integrableOn_fderiv_single_mul hΩ_open hΩ_bdd hψtilde_lip hψtilde_eq hWtilde_cd
        hWtilde_eq j
    have hpt : EqOn (fun x ↦ fderiv ℝ ψ x (W x))
        (fun x ↦ ∑ j : Fin n, fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j) Ω := by
      intro x _
      calc fderiv ℝ ψ x (W x)
          = fderiv ℝ ψ x (∑ j : Fin n, W x j • EuclideanSpace.single j 1) := by
            rw [← vec_eq_sum_single (W x)]
        _ = ∑ j : Fin n, fderiv ℝ ψ x (EuclideanSpace.single j 1) * W x j := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [setIntegral_congr_fun hΩ_open.measurableSet hpt,
      integral_finsetSum Finset.univ fun j _ ↦ h_int_j j]
  simp_rw [hsum_m, hsum_lim]
  exact tendsto_finsetSum Finset.univ fun j _ ↦ hlim_coord j

private lemma mollify_mul_fderivDivergence_tendsto {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0}
    {ψ ψtilde : EuclideanSpace ℝ (Fin n) → ℝ} (hψtilde_lip : LipschitzWith K ψtilde)
    (hψtilde_eq : EqOn ψ ψtilde (closure Ω))
    {W Wtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hWtilde_cd : ContDiff ℝ 1 Wtilde) (hWtilde_ev : ∀ x ∈ closure Ω, Wtilde =ᶠ[𝓝 x] W)
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hφ_rOut : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0))
    {ψm : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψm_def : ∀ m, ψm m =
      (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde) :
    Tendsto (fun m ↦ ∫ x in Ω, ψm m x * fderivDivergence W x) atTop
      (𝓝 (∫ x in Ω, ψ x * fderivDivergence W x)) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := Ω.indicator (fderivDivergence W)
  have hw_int : Integrable w volume := by
    have hc : Continuous (fderivDivergence Wtilde) :=
      continuous_fderivDivergence_of_contDiff hWtilde_cd
    have h_cl := hc.continuousOn.integrableOn_compact (μ := volume) hΩ_bdd.isCompact_closure
    have h_om : IntegrableOn (fderivDivergence W) Ω volume :=
      (h_cl.mono_set subset_closure).congr_fun
        (fun x hx ↦ fderivDivergence_eq_of_eventuallyEq (hWtilde_ev x (subset_closure hx)))
        hΩ_open.measurableSet
    exact (integrable_indicator_iff hΩ_open.measurableSet).mpr h_om
  have h_conv := ContDiffBump.tendsto_integral_normed_convolution_smul
    hψtilde_lip.uniformContinuous hφ_rOut hw_int
  have hlhs_eq : ∀ m : ℕ,
      (∫ x, ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde) x • w x) =
        ∫ x in Ω, ψm m x * fderivDivergence W x := by
    intro m
    rw [← hψm_def m, ← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω <;> simp [w, hx, smul_eq_mul]
  have hrhs_eq : (∫ x, ψtilde x • w x) = ∫ x in Ω, ψ x * fderivDivergence W x := by
    rw [← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp [w, hx, smul_eq_mul, hψtilde_eq (subset_closure hx)]
    · simp [w, hx]
  rw [show (fun m ↦ ∫ x in Ω, ψm m x * fderivDivergence W x) =
      fun m ↦ ∫ x, ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde) x • w x
      from funext fun m ↦ (hlhs_eq m).symm, ← hrhs_eq]
  exact h_conv

private lemma mollify_boundary_tendsto {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0}
    {ψ ψtilde : EuclideanSpace ℝ (Fin n) → ℝ} (hψtilde_lip : LipschitzWith K ψtilde)
    (hψtilde_eq : EqOn ψ ψtilde (closure Ω)) (hΩU : closure Ω ⊆ U)
    {W Wtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContDiffOn ℝ 1 W U) (hWtilde_cd : ContDiff ℝ 1 Wtilde)
    (hWtilde_eq : ∀ x ∈ closure Ω, Wtilde x = W x)
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hφ_rOut : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0))
    {ψm : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψm_def : ∀ m, ψm m =
      (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde)
    (hψm_cd : ∀ m, ContDiff ℝ 1 (ψm m)) :
    Tendsto (fun m ↦ ∫ x in frontier Ω, ψm m x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure)
      atTop (𝓝 (∫ x in frontier Ω, ψ x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure)) := by
  have hunif := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hφ_rOut
    hψtilde_lip.uniformContinuous
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨Cψ, hCψ⟩ := hfr_cpt.exists_bound_of_continuousOn hψtilde_lip.continuous.continuousOn
  obtain ⟨CW, hCW⟩ := hfr_cpt.exists_bound_of_continuousOn hWtilde_cd.continuous.continuousOn
  let B : ℝ := (max Cψ 0 + 1) * max CW 0
  have hW_meas : AEStronglyMeasurable W (D.boundaryMeasure.restrict (frontier Ω)) :=
    (hW.continuousOn.mono (frontier_subset_closure.trans hΩU)).aestronglyMeasurable
      isClosed_frontier.measurableSet
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
    (integrable_const B) ?_
  · refine Eventually.of_forall fun m ↦ ?_
    have hψm_meas : AEStronglyMeasurable (ψm m) (D.boundaryMeasure.restrict (frontier Ω)) :=
      (hψm_cd m).continuous.aestronglyMeasurable
    exact hψm_meas.mul ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hW_meas.prodMk hmeas_ν.aestronglyMeasurable.restrict))
  · filter_upwards [tendstoUniformly_iff.mp hunif 1 one_pos] with m hm
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
    have hψm_le : ‖ψm m x‖ ≤ max Cψ 0 + 1 := by
      have hdist := hm x
      rw [hψm_def m]
      rw [dist_comm, dist_eq_norm] at hdist
      have htri : ‖((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde) x‖ ≤
          ‖ψtilde x‖ + 1 := by
        linarith [norm_le_norm_add_norm_sub'
          (((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde) x) (ψtilde x)]
      exact htri.trans (by linarith [hCψ x hxfr, le_max_left Cψ 0])
    have hW_le : ‖W x‖ ≤ max CW 0 := by
      have hWx : ‖W x‖ ≤ CW := by
        simpa [hWtilde_eq x (frontier_subset_closure hxfr)] using hCW x hxfr
      exact hWx.trans (le_max_left CW 0)
    calc ‖ψm m x * ⟪W x, D.outwardNormal x⟫_ℝ‖
        = ‖ψm m x‖ * ‖⟪W x, D.outwardNormal x⟫_ℝ‖ := norm_mul _ _
      _ ≤ ‖ψm m x‖ * (‖W x‖ * ‖D.outwardNormal x‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖ψm m x‖ * ‖W x‖ := by rw [hunit_ν x hxfr, mul_one]
      _ ≤ (max Cψ 0 + 1) * max CW 0 :=
          mul_le_mul hψm_le hW_le (norm_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
    have hpt : Tendsto (fun m ↦ ψm m x) atTop (𝓝 (ψ x)) := by
      have hu := hunif.tendsto_at x
      simp only [← hψm_def] at hu
      simpa only [hψtilde_eq (frontier_subset_closure hxfr)] using hu
    exact hpt.mul_const _

/-- **Gauss--Green integration by parts with a Lipschitz weight.** Let $(\Omega, D)$ satisfy
`IsGaussGreenBoundaryDomain` with $\Omega \subseteq \mathbb{R}^n$ open and bounded, let $\psi$ be
$K$-Lipschitz on $\overline{\Omega}$, and let $W$ be $C^1$ on an open neighborhood $U \supseteq
\overline{\Omega}$. Then
$\int_\Omega \bigl(D\psi(x)(W(x)) + \psi(x)\,\mathrm{div}\,W(x)\bigr)\,dx
= \int_{\partial\Omega} \psi(x)\,\langle W(x), \nu(x)\rangle\,d\sigma(x)$. -/
theorem IsGaussGreenBoundaryDomain.integral_fderiv_apply_add_mul_fderivDivergence {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : LipschitzOnWith K ψ (closure Ω)) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    ∫ x in Ω, (fderiv ℝ ψ x (W x) + ψ x * fderivDivergence W x) =
      ∫ x in frontier Ω, ψ x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hW0 : ∀ x, W x = 0 := fun x ↦ Subsingleton.elim (W x) 0
    have hdiv0 : ∀ x, fderivDivergence W x = 0 := fun x ↦ by simp [fderivDivergence_apply]
    have hlhs : ∫ x in Ω, (fderiv ℝ ψ x (W x) + ψ x * fderivDivergence W x) = 0 := by
      simp [hW0, hdiv0]
    have hrhs : ∫ x in frontier Ω, ψ x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
      simp [hW0]
    exact hlhs.trans hrhs.symm
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  obtain ⟨ψtilde, hψtilde_lip, hψtilde_eq⟩ := hψ_lip.extend_real
  obtain ⟨Wtilde, hWtilde_cd, hWtilde_eq, hWtilde_ev⟩ :=
    exists_contDiff_extension_on_compact hΩ_bdd.isCompact_closure hU hΩU hW
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let ψm : ℕ → E → ℝ :=
    fun m ↦ (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde
  have hψm_def : ∀ m, ψm m =
      (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψtilde := fun _ ↦ rfl
  have hψm_cd : ∀ m, ContDiff ℝ 1 (ψm m) := fun m ↦
    have hsm : ContDiff ℝ ∞ (ψm m) :=
      (φ m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ m).contDiff_normed hψtilde_lip.continuous.locallyIntegrable
    hsm.of_le (by simp)
  have hφ_rOut : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hφ_ratio : ∀ᶠ m in atTop, (φ m).rOut ≤ (2 : ℝ) * (φ m).rIn :=
    Eventually.of_forall fun m ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn zero_lt_one m).le
  have hgg_m : ∀ m : ℕ,
      (∫ x in Ω, fderiv ℝ (ψm m) x (W x)) + (∫ x in Ω, ψm m x * fderivDivergence W x) =
        ∫ x in frontier Ω, ψm m x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    intro m
    have hFm_cd : ContDiff ℝ 1 (fun y ↦ ψm m y • Wtilde y) := (hψm_cd m).smul hWtilde_cd
    have hFm_gg := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 _ hFm_cd).2.2
    have hlhs_congr : EqOn (fderivDivergence fun y ↦ ψm m y • Wtilde y)
        (fun x ↦ fderiv ℝ (ψm m) x (W x) + ψm m x * fderivDivergence W x) Ω := by
      intro x hxΩ
      rw [fderivDivergence_smul (hψm_cd m) hWtilde_cd x, hWtilde_eq x (subset_closure hxΩ),
        fderivDivergence_eq_of_eventuallyEq (hWtilde_ev x (subset_closure hxΩ))]
    have hrhs_congr : EqOn (fun x ↦ ⟪ψm m x • Wtilde x, D.outwardNormal x⟫_ℝ)
        (fun x ↦ ψm m x * ⟪W x, D.outwardNormal x⟫_ℝ) (frontier Ω) := by
      intro x hxfr
      dsimp only
      rw [hWtilde_eq x (frontier_subset_closure hxfr), real_inner_smul_left]
    have h1_int : IntegrableOn (fun x ↦ fderiv ℝ (ψm m) x (W x)) Ω volume := by
      have hc : Continuous (fun x ↦ fderiv ℝ (ψm m) x (Wtilde x)) :=
        ((hψm_cd m).continuous_fderiv one_ne_zero).clm_apply hWtilde_cd.continuous
      have h_cl := hc.continuousOn.integrableOn_compact (μ := volume) hΩ_bdd.isCompact_closure
      refine (h_cl.mono_set subset_closure).congr_fun (fun x hx ↦ ?_) hΩ_open.measurableSet
      dsimp only
      rw [hWtilde_eq x (subset_closure hx)]
    have h2_int : IntegrableOn (fun x ↦ ψm m x * fderivDivergence W x) Ω volume := by
      have hc : Continuous (fun x ↦ ψm m x * fderivDivergence Wtilde x) :=
        (hψm_cd m).continuous.mul (continuous_fderivDivergence_of_contDiff hWtilde_cd)
      have h_cl := hc.continuousOn.integrableOn_compact (μ := volume) hΩ_bdd.isCompact_closure
      refine (h_cl.mono_set subset_closure).congr_fun (fun x hx ↦ ?_) hΩ_open.measurableSet
      dsimp only
      rw [fderivDivergence_eq_of_eventuallyEq (hWtilde_ev x (subset_closure hx))]
    rw [setIntegral_congr_fun hΩ_open.measurableSet hlhs_congr,
      integral_add h1_int h2_int] at hFm_gg
    rw [setIntegral_congr_fun isClosed_frontier.measurableSet hrhs_congr] at hFm_gg
    exact hFm_gg
  have hlim_term1 := mollify_fderiv_apply_tendsto hΩ_open hΩ_bdd hψtilde_lip hψtilde_eq hWtilde_cd
    hWtilde_eq hφ_rOut hφ_ratio hψm_def hψm_cd
  have hlim_term2 := mollify_mul_fderivDivergence_tendsto hΩ_open hΩ_bdd hψtilde_lip hψtilde_eq
    hWtilde_cd hWtilde_ev hφ_rOut hψm_def
  have hlim_rhs := mollify_boundary_tendsto hD hΩ_bdd hψtilde_lip hψtilde_eq hΩU hW hWtilde_cd
    hWtilde_eq hφ_rOut hψm_def hψm_cd
  have h1_int := integrableOn_fderiv_apply_of_lipschitzOn hΩ_open hΩ_bdd hψtilde_lip hψtilde_eq
    hWtilde_cd hWtilde_eq
  have h2_int := integrableOn_mul_fderivDivergence_of_lipschitzOn hΩ_open hΩ_bdd hψtilde_lip
    hψtilde_eq hWtilde_cd hWtilde_ev
  rw [integral_add h1_int h2_int]
  exact tendsto_nhds_unique ((hlim_term1.add hlim_term2).congr fun m ↦ hgg_m m) hlim_rhs

/-- Variant of
`IsGaussGreenBoundaryDomain.integral_fderiv_apply_add_mul_fderivDivergence` assuming `ψ` is
`K`-Lipschitz on the open domain `Ω` and continuous on `closure Ω`. -/
theorem IsGaussGreenBoundaryDomain.integral_fderiv_apply_add_mul_fderivDivergence_of_open
    {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : LipschitzOnWith K ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    ∫ x in Ω, (fderiv ℝ ψ x (W x) + ψ x * fderivDivergence W x) =
      ∫ x in frontier Ω, ψ x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
  hD.integral_fderiv_apply_add_mul_fderivDivergence hΩ_open hΩ_bdd
    (lipschitzOnWith_closure_of_continuousOn hψ_lip hψ_cont) hU hΩU hW

/-- **Gradient form of Gauss--Green integration by parts with a Lipschitz weight:**
$\int_\Omega \bigl(\langle \nabla\psi(x), W(x)\rangle + \psi(x)\,\mathrm{div}\,W(x)\bigr)\,dx
= \int_{\partial\Omega} \psi(x)\,\langle W(x), \nu(x)\rangle\,d\sigma(x)$. -/
theorem IsGaussGreenBoundaryDomain.integral_inner_gradient_add_mul_fderivDivergence {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : LipschitzOnWith K ψ (closure Ω)) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    ∫ x in Ω, (⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x) =
      ∫ x in frontier Ω, ψ x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  have hcongr : EqOn (fun x ↦ ⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x)
      (fun x ↦ fderiv ℝ ψ x (W x) + ψ x * fderivDivergence W x) Ω := fun x _ ↦ by
    dsimp only
    rw [fderiv_apply_eq_inner_gradient]
  rw [setIntegral_congr_fun hΩ_open.measurableSet hcongr]
  exact hD.integral_fderiv_apply_add_mul_fderivDivergence hΩ_open hΩ_bdd hψ_lip hU hΩU hW

/-- Gradient variant assuming `ψ` is `K`-Lipschitz on the open domain `Ω` and continuous on
`closure Ω`. -/
theorem IsGaussGreenBoundaryDomain.integral_inner_gradient_add_mul_fderivDivergence_of_open
    {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : LipschitzOnWith K ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    ∫ x in Ω, (⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x) =
      ∫ x in frontier Ω, ψ x * ⟪W x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
  hD.integral_inner_gradient_add_mul_fderivDivergence hΩ_open hΩ_bdd
    (lipschitzOnWith_closure_of_continuousOn hψ_lip hψ_cont) hU hΩU hW

end LipschitzWeightGaussGreen

/-! ### Canonical Gauss--Green Bundle for Smooth Bounded Domains -/

section SmoothBoundedDomains

/-- Canonical Gauss--Green boundary bundle for a smooth bounded domain
$\Omega \subseteq \mathbb{R}^n$, carrying $\Omega$, $\partial\Omega$, Lebesgue volume, boundary
surface measure `TauCeti.PDE.surfaceMeasure Ω`, and the outward unit normal
`TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω)`. -/
def smoothBoundedDomainGaussGreenBundle {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    GaussGreenBundle n where
  interiorSet := Ω
  boundarySet := frontier Ω
  interiorMeasure := volume
  boundaryMeasure := TauCeti.PDE.surfaceMeasure Ω
  outwardNormal := TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω)

/-- Explicit constructor formula for `smoothBoundedDomainGaussGreenBundle`. -/
theorem smoothBoundedDomainGaussGreenBundle_def {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    smoothBoundedDomainGaussGreenBundle Ω =
      ⟨Ω, frontier Ω, volume, TauCeti.PDE.surfaceMeasure Ω,
        TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω)⟩ := by rfl

/-- Interior set of `smoothBoundedDomainGaussGreenBundle`. -/
@[simp, grind =] theorem smoothBoundedDomainGaussGreenBundle_interiorSet {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (smoothBoundedDomainGaussGreenBundle Ω).interiorSet = Ω := by rfl

/-- Boundary set of `smoothBoundedDomainGaussGreenBundle`. -/
@[simp, grind =] theorem smoothBoundedDomainGaussGreenBundle_boundarySet {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (smoothBoundedDomainGaussGreenBundle Ω).boundarySet = frontier Ω := by rfl

/-- Interior measure of `smoothBoundedDomainGaussGreenBundle`. -/
@[simp, grind =] theorem smoothBoundedDomainGaussGreenBundle_interiorMeasure {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (smoothBoundedDomainGaussGreenBundle Ω).interiorMeasure = volume := by rfl

/-- Boundary surface measure of `smoothBoundedDomainGaussGreenBundle`. -/
@[simp, grind =] theorem smoothBoundedDomainGaussGreenBundle_boundaryMeasure {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (smoothBoundedDomainGaussGreenBundle Ω).boundaryMeasure = TauCeti.PDE.surfaceMeasure Ω := by
  rfl

/-- Outward normal field of `smoothBoundedDomainGaussGreenBundle`. -/
@[simp, grind =] theorem smoothBoundedDomainGaussGreenBundle_outwardNormal {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (smoothBoundedDomainGaussGreenBundle Ω).outwardNormal =
      TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) := by rfl

private lemma interior_closure_of_isSmoothBoundedDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    interior (closure Ω) = Ω := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, _, hρ_grad⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ
  refine Subset.antisymm (fun x hx ↦ ?_) hΩ.isOpen.subset_interior_closure
  by_contra hxΩ
  have hxfr : x ∈ frontier Ω := ⟨interior_subset hx, by rwa [hΩ.isOpen.interior_eq]⟩
  let ν : EuclideanSpace ℝ (Fin n) := -gradient ρ x
  have hderiv : HasDerivAt (fun t : ℝ ↦ ρ (x + t • ν)) (-1) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
    have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ (gradient ρ x))
        (x + (0 : ℝ) • ν) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp
        (hρ_cd.differentiable (by simp) x).hasGradientAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ ρ (x + t • ν))
        (InnerProductSpace.toDual ℝ _ (gradient ρ x) ν) 0 := hρ_at.comp_hasDerivAt 0 hline
    have hval : InnerProductSpace.toDual ℝ _ (gradient ρ x) ν = -1 := by
      simp only [InnerProductSpace.toDual_apply_apply, ν, inner_neg_right,
        real_inner_self_eq_norm_sq, (hρ_grad x hxfr).1, one_pow]
    exact hval ▸ hcomp
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ρ (x + t • ν) < 0 := by
    have hslope := hderiv.tendsto_slope_zero_right.eventually
      (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [hslope, self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, zero_smul, add_zero, hρ_zero x hxfr, sub_zero, smul_eq_mul] at ht
    have hmul := mul_neg_of_pos_of_neg ht_pos ht
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
  have hev_cl : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • ν ∈ interior (closure Ω) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • ν) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using hx))
  obtain ⟨t, ht_neg, ht_int⟩ :=
    (hev_neg.and (hev_cl.filter_mono nhdsWithin_le_nhds)).exists
  have ht_cl : x + t • ν ∈ closure Ω := interior_subset ht_int
  have ht_nonneg : 0 ≤ ρ (x + t • ν) := by
    by_cases hyΩ : x + t • ν ∈ Ω
    · exact (hρ_pos _ hyΩ).le
    · have hyfr : x + t • ν ∈ frontier Ω := ⟨ht_cl, by rwa [hΩ.isOpen.interior_eq]⟩
      exact (hρ_zero _ hyfr).ge
  linarith

/-- Every smooth bounded domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$) satisfies
`IsGaussGreenBoundaryDomain` with respect to `smoothBoundedDomainGaussGreenBundle Ω`. -/
theorem isGaussGreenBoundaryDomain_of_isSmoothBoundedDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    IsGaussGreenBoundaryDomain Ω (smoothBoundedDomainGaussGreenBundle Ω) := by
  have hint_cl : interior (closure Ω) = Ω := interior_closure_of_isSmoothBoundedDomain hn hΩ
  have hfr_cl : frontier (interior (closure Ω)) = frontier Ω := by rw [hint_cl]
  have hfin_bd : IsFiniteMeasure (smoothBoundedDomainGaussGreenBundle Ω).boundaryMeasure :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hn hΩ
  have hcompl :
      (smoothBoundedDomainGaussGreenBundle Ω).boundaryMeasure (frontier Ω)ᶜ = 0 := by
    rw [smoothBoundedDomainGaussGreenBundle_boundaryMeasure, TauCeti.PDE.surfaceMeasure_def,
      Measure.restrict_apply isClosed_frontier.measurableSet.compl,
      compl_inter_self, measure_empty]
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    TauCeti.PDE.exists_smoothOutwardNormalExtension hn (hint_cl.symm ▸ hΩ)
  have hnorm_eq_ind : TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) =
      (frontier Ω).indicator N := by
    ext x i
    by_cases hx : x ∈ frontier Ω
    · rw [indicator_of_mem hx, hN_eq x (hfr_cl.symm ▸ hx)]
    · rw [indicator_of_notMem hx,
        TauCeti.PDE.boundaryOutwardUnitNormal_of_notMem_frontier (hfr_cl.symm ▸ hx)]
  have hmeas_ν : Measurable (smoothBoundedDomainGaussGreenBundle Ω).outwardNormal := by
    rw [smoothBoundedDomainGaussGreenBundle_outwardNormal, hnorm_eq_ind]
    exact hN_cd.continuous.measurable.indicator isClosed_frontier.measurableSet
  have hunit_ν : ∀ x ∈ frontier Ω,
      ‖(smoothBoundedDomainGaussGreenBundle Ω).outwardNormal x‖ = 1 := by
    intro x hx
    rw [smoothBoundedDomainGaussGreenBundle_outwardNormal]
    exact TauCeti.PDE.norm_boundaryOutwardUnitNormal hn (hint_cl.symm ▸ hΩ) (hfr_cl.symm ▸ hx)
  refine isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin_bd, hcompl, hmeas_ν, hunit_ν, fun F hF ↦ ?_⟩
  have hint_div : IntegrableOn (fderivDivergence F) Ω volume :=
    ((continuous_fderivDivergence_of_contDiff hF).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint_flux : IntegrableOn
      (fun x ↦ ⟪F x, (smoothBoundedDomainGaussGreenBundle Ω).outwardNormal x⟫_ℝ)
      (frontier Ω) (smoothBoundedDomainGaussGreenBundle Ω).boundaryMeasure := by
    have hfr_cpt : IsCompact (frontier Ω) :=
      hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hF.continuous.continuousOn
    have hmeas_f : Measurable
        (fun x ↦ ⟪F x, (smoothBoundedDomainGaussGreenBundle Ω).outwardNormal x⟫_ℝ) :=
      (continuous_inner (𝕜 := ℝ)).measurable.comp (hF.continuous.measurable.prodMk hmeas_ν)
    refine Integrable.mono' (integrable_const C) hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    calc ‖⟪F x, (smoothBoundedDomainGaussGreenBundle Ω).outwardNormal x⟫_ℝ‖
        ≤ ‖F x‖ * ‖(smoothBoundedDomainGaussGreenBundle Ω).outwardNormal x‖ :=
          norm_inner_le_norm _ _
      _ = ‖F x‖ := by rw [hunit_ν x hx, mul_one]
      _ ≤ C := hC x hx
  refine ⟨hint_div, hint_flux, ?_⟩
  have hΩc := TauCeti.PDE.IsCompactSmoothDomain.of_isSmoothBoundedDomain hΩ
  have hgg := TauCeti.PDE.gaussGreen_outward hn hΩc isOpen_univ (subset_univ _) hF.contDiffOn
  have hvol_fr : volume (frontier Ω) = 0 := by
    have hlt : μHE[n - 1] (frontier Ω) < ⊤ := by
      simpa [TauCeti.PDE.surfaceMeasure_def] using TauCeti.PDE.surfaceMeasure_lt_top hn hΩ
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n)
      (frontier Ω)).resolve_right hlt.ne
  have hae : (closure Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] Ω := by
    have hdiff : closure Ω \ Ω = frontier Ω := by
      change closure Ω \ Ω = closure Ω \ interior Ω
      rw [hΩ.isOpen.interior_eq]
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr (hdiff ▸ hvol_fr)] with x hx
    exact ⟨fun h ↦ by_contra fun hnot ↦ hx ⟨h, hnot⟩, fun h ↦ subset_closure h⟩
  have hdiv_eq : ∀ x, TauCeti.PDE.divVec F x = fderivDivergence F x := fun x ↦
    (TauCeti.PDE.divVec_eq_sum_single (hF.differentiable one_ne_zero x)).trans
      (fderivDivergence_apply F x).symm
  have hsurf_eq : TauCeti.PDE.surfaceMeasure (closure Ω) = TauCeti.PDE.surfaceMeasure Ω := by
    rw [← hΩc.surfaceMeasure_interior, hint_cl]
  rw [Measure.restrict_congr_set hae, hsurf_eq] at hgg
  simp_rw [hdiv_eq] at hgg
  rw [hgg, smoothBoundedDomainGaussGreenBundle_boundaryMeasure,
    smoothBoundedDomainGaussGreenBundle_outwardNormal, TauCeti.PDE.surfaceMeasure_def,
    Measure.restrict_restrict_of_subset subset_rfl]

end SmoothBoundedDomains

/-! ### Specialization to Open Euclidean Balls -/

section BallSpecialization

/-- On the boundary sphere of `ball c R` ($n \ge 1$, $R > 0$), the canonical outward normal of
`PaperLib.MeasureTheory.ballGaussGreenBundle n c R` simplifies to $R^{-1}(x - c)$. -/
theorem ballGaussGreenBundle_outwardNormal_eq_inv_radius_smul {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (ball c R)) :
    (PaperLib.MeasureTheory.ballGaussGreenBundle n c R).outwardNormal x = R⁻¹ • (x - c) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  rw [frontier_ball c hR.ne', mem_sphere_iff_norm] at hx
  rw [PaperLib.MeasureTheory.ballGaussGreenBundle_outwardNormal]
  dsimp only
  rw [hx]

/-- Specialization of Lipschitz-weight Gauss--Green integration by parts to an open Euclidean ball
`ball c R` ($n \ge 1$, $R > 0$):
$\int_{B(c, R)} \bigl(D\psi(x)(W(x)) + \psi(x)\,\mathrm{div}\,W(x)\bigr)\,dx
= \int_{\partial B(c, R)} \psi(x)\,\langle W(x), R^{-1}(x - c)\rangle\,d\mathcal{H}^{n-1}(x)$. -/
theorem integral_fderiv_apply_add_mul_fderivDivergence_ball {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) {K : ℝ≥0}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_lip : LipschitzOnWith K ψ (closedBall c R))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hRU : closedBall c R ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    ∫ x in ball c R, (fderiv ℝ ψ x (W x) + ψ x * fderivDivergence W x) =
      ∫ x in sphere c R, ψ x * ⟪W x, R⁻¹ • (x - c)⟫_ℝ ∂μHE[n - 1] := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hcl : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
  have hfr : frontier (ball c R) = sphere c R := frontier_ball c hR.ne'
  have hgg :=
    (PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball hn c
      hR).integral_fderiv_apply_add_mul_fderivDivergence
      isOpen_ball isBounded_ball (hcl ▸ hψ_lip) hU (hcl ▸ hRU) hW
  rw [hgg, PaperLib.MeasureTheory.ballGaussGreenBundle_boundaryMeasure,
    Measure.restrict_restrict_of_subset subset_rfl, hfr]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
  rw [ballGaussGreenBundle_outwardNormal_eq_inv_radius_smul hn c hR (hfr ▸ hx)]

/-- Gradient form of Lipschitz-weight Gauss--Green integration by parts on an open Euclidean ball
`ball c R` ($n \ge 1$, $R > 0$). -/
theorem integral_inner_gradient_add_mul_fderivDivergence_ball {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) {K : ℝ≥0}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_lip : LipschitzOnWith K ψ (closedBall c R))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hRU : closedBall c R ⊆ U)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiffOn ℝ 1 W U) :
    ∫ x in ball c R, (⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x) =
      ∫ x in sphere c R, ψ x * ⟪W x, R⁻¹ • (x - c)⟫_ℝ ∂μHE[n - 1] := by
  have hcongr : EqOn (fun x ↦ ⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x)
      (fun x ↦ fderiv ℝ ψ x (W x) + ψ x * fderivDivergence W x) (ball c R) := fun x _ ↦ by
    dsimp only
    rw [fderiv_apply_eq_inner_gradient]
  rw [setIntegral_congr_fun measurableSet_ball hcongr]
  exact integral_fderiv_apply_add_mul_fderivDivergence_ball hn c hR hψ_lip hU hRU hW

end BallSpecialization

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- The Euclidean norm $x \mapsto \|x\|$ on $\mathbb{R}^2$ is not differentiable at $0$. -/
theorem not_differentiableAt_norm_zero_fin_two :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 := by
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hderiv : HasDerivAt (fun t : ℝ ↦ ‖t • e₀‖)
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 e₀) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0) ((0 : ℝ) • e₀) := by
      simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hlin
  have hnorm_t : ∀ t : ℝ, ‖t • e₀‖ = |t| := fun t ↦ by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
  simp_rw [hnorm_t] at hderiv
  have hr_eq : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 e₀ = 1 := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (1 : ℝ) = t⁻¹ • (|0 + t| - |0|) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Ioi] at ht
      simp [abs_of_pos ht, inv_mul_cancel₀ ht.ne']
    exact tendsto_nhds_unique hderiv.tendsto_slope_zero_right (tendsto_const_nhds.congr' hev)
  have hl_eq : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 e₀ = -1 := by
    have hev : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), (-1 : ℝ) = t⁻¹ • (|0 + t| - |0|) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Iio] at ht
      simp [abs_of_neg ht, inv_mul_cancel₀ ht.ne]
    exact tendsto_nhds_unique hderiv.tendsto_slope_zero_left (tendsto_const_nhds.congr' hev)
  linarith

/-- Positive witness for the non-$C^1$ Lipschitz weight $\psi(x) = \|x\|$ on
$B(0, 1) \subset \mathbb{R}^2$ paired with $W(x) = x$: Lipschitz-weight Gauss--Green yields
$3 \int_{B(0, 1)} \|x\|\,dx = 2\pi$. -/
theorem integral_inner_gradient_norm_add_mul_fderivDivergence_ball_two :
    3 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖x‖ = 2 * Real.pi := by
  let c : EuclideanSpace ℝ (Fin 2) := 0
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
  let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
  have hψ_lip_all : LipschitzWith 1 ψ :=
    lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by simpa using abs_norm_sub_norm_le x y
  have hψ_lip : LipschitzOnWith 1 ψ (closedBall c 1) :=
    hψ_lip_all.lipschitzOnWith
  have hgg := integral_inner_gradient_add_mul_fderivDivergence_ball (by norm_num : 1 ≤ 2) c
    zero_lt_one hψ_lip isOpen_univ (subset_univ _) (contDiff_id.contDiffOn)
  have hlhs : ∫ x in ball c 1, (⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x) =
      3 * ∫ x in ball c 1, ‖x‖ := by
    have hae : (fun x ↦ ⟪gradient ψ x, W x⟫_ℝ + ψ x * fderivDivergence W x) =ᵐ[
        volume.restrict (ball c 1)] fun x ↦ (3 : ℝ) * ‖x‖ := by
      have hsing : ({x : EuclideanSpace ℝ (Fin 2) | ¬ x ≠ 0}) = {0} := by ext; simp
      have hne : ∀ᵐ x ∂(volume.restrict (ball c 1)), x ≠ 0 := by
        rw [ae_iff, hsing]
        simp [measure_singleton]
      filter_upwards [hne] with x hx
      have hgrad_x : gradient ψ x = ‖x‖⁻¹ • x := by
        have hsq_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
        have hsqrt := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hsq_ne
        have hψ_eq : ψ = fun y ↦ Real.sqrt (‖y‖ ^ 2) :=
          funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm
        rw [← hψ_eq] at hsqrt
        have hdual : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ (‖x‖⁻¹ • x)) x := by
          refine hsqrt.congr_fderiv ?_
          ext y
          have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          simp [Real.sqrt_sq hnorm_pos.le, InnerProductSpace.toDual_apply_apply,
            coe_innerSL_apply]
          ring
        exact (hasGradientAt_iff_hasFDerivAt.mpr hdual).gradient
      have hinner : ⟪gradient ψ x, W x⟫_ℝ = ‖x‖ := by
        rw [hgrad_x]
        dsimp only [W]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne', one_mul]
      have hdiv : fderivDivergence W x = 2 := by simp [W]
      rw [hinner, hdiv]
      dsimp only [ψ]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
  have hrhs : ∫ x in sphere c 1, ψ x * ⟪W x, (1 : ℝ)⁻¹ • (x - c)⟫_ℝ ∂μHE[1] = 2 * Real.pi := by
    have hcongr : EqOn (fun x ↦ ψ x * ⟪W x, (1 : ℝ)⁻¹ • (x - c)⟫_ℝ) (fun _ ↦ (1 : ℝ))
        (sphere c 1) := by
      intro x hx
      have hx1 : ‖x‖ = 1 := by simpa [c, mem_sphere_zero_iff_norm] using hx
      simp [ψ, W, c, hx1]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def]
    have hmeas : μHE[1] (sphere c 1) = ENNReal.ofReal (TauCeti.roundSphereVolume 1) := by
      simpa [c] using TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
        (n := 1) (E := EuclideanSpace ℝ (Fin 2)) (by simp)
    have harea : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
      rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
      norm_num [Real.Gamma_one]
    rw [hmeas, harea, ENNReal.toReal_ofReal (by positivity)]
  exact hlhs.symm.trans (hgg.trans hrhs)

/-- Negative witness: replacing the outward normal on $B(0, 1) \subset \mathbb{R}^2$ by the inward
unit normal $x \mapsto -x$ preserves all structural bundle axioms (including measurability and
unit norm everywhere on $\partial B(0, 1)$) yet violates `IsGaussGreenBoundaryDomain`. -/
theorem not_isGaussGreenBoundaryDomain_inward_normal_ball_two :
    ¬ IsGaussGreenBoundaryDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ⟨ball 0 1, frontier (ball 0 1), volume,
        (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (frontier (ball 0 1)),
        fun x ↦ -x⟩ := by
  intro h
  have hgg := ((isGaussGreenBoundaryDomain_iff.mp h).2.2.2.2.2.2.2 (fun x ↦ x) contDiff_id).2.2
  have hlhs_pos : 0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fderivDivergence (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x := by
    have hdiv : ∀ x : EuclideanSpace ℝ (Fin 2),
        fderivDivergence (fun y ↦ y) x = (2 : ℝ) := fun x ↦ fderivDivergence_id x
    simp_rw [hdiv, setIntegral_const, smul_eq_mul]
    have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    linarith
  have hrhs_nonpos : ∫ x in frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ⟪x, -x⟫_ℝ ∂((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (frontier (ball 0 1))) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards with x
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  linarith

end Witnesses

end MeasureTheory

end
