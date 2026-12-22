module

public import PaperLib.Analysis.ODE.TravelingWaveWedge.Basic

import PaperLib.Analysis.ODE.UnstableManifold
import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local 3D Unstable Manifold Slice at the Semi-Trivial Equilibrium

Linearization, explicit spectral splitting, quadratic Lyapunov confinement, and continuous local
3D unstable manifold parametrization at the semi-trivial equilibrium $E_1 = (u_1, u_1, 0, 0)$ of
Huang's four-dimensional traveling-wave system `ODE.travWave4DField` for supercritical wave speeds
$4 d g(u_1, 0) < c^2$ with $g(u_1, 0) > 0$.

Everything in this module is proved under standard Lean axioms without `sorry`.

## Main results

* `PaperLib.ODE.exists_huangWedge_unstableManifold_slice`: globally continuous local 3D unstable
  manifold parametrization at `(u₁, u₁, 0, 0)` with exact `(W, Z)` coordinates, uniform `X`-slope
  `≥ 1 / 2`, continuous root curve `x_max` on `[0, r₀] × [0, huangWedgeSlope c d * r₀]`, and
  backward orbits confined to `‖y t - E₁‖ < δ` converging to `E₁` as `t → -∞`.

## References

* W. Huang, *A geometric approach in the study of traveling wave solutions for some classes of
  non-monotone reaction–diffusion systems*, J. Differential Equations **260**(3) (2016),
  2190–2224, doi:10.1016/j.jde.2015.09.060.
* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology

noncomputable section

namespace PaperLib.ODE

open _root_.ODE

/-! ### 1. Coordinate Projections and Linearized Jacobian at `E₁` -/

section Linearization

private abbrev E4 := ℝ × ℝ × ℝ × ℝ

private abbrev E3 := ℝ × ℝ × ℝ

private def projX : E4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private def projY : E4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private def projW : E4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def projZ : E4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def pi3CLM : E4 →L[ℝ] E3 := projX.prod (projW.prod projZ)

private def proj3X : E3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def proj3W : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def proj3Z : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def linJacobian (c d α β γ : ℝ) : E4 →L[ℝ] E4 :=
  ((c ^ 2) • (projX - projY)).prod
    (((-α) • projX + β • projW).prod (((c ^ 2 / d) • (projW - projZ)).prod (γ • projW)))

private lemma linJacobian_apply (c d α β γ : ℝ) (ξ : E4) :
    linJacobian c d α β γ ξ =
      (c ^ 2 * (ξ.1 - ξ.2.1), -α * ξ.1 + β * ξ.2.2.1,
        (c ^ 2 / d) * (ξ.2.2.1 - ξ.2.2.2), γ * ξ.2.2.1) := rfl

private lemma shifted_field_reg {F₁ g : ℝ × ℝ → ℝ} {V : E4 → E4} {U : Set E4} {d c u₁ : ℝ}
    (hU : IsOpen U) (hE₁ : (u₁, u₁, 0, 0) ∈ U)
    (hV : ∀ q ∈ U, V q = travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d q)
    (hF₁_cd : ContDiffAt ℝ 1 F₁ (u₁, 0)) (hg_cd : ContDiffAt ℝ 1 g (u₁, 0))
    (hF₁0 : F₁ (u₁, 0) = 0) :
    let f : E4 → E4 := fun ξ ↦ V ((u₁, u₁, 0, 0) + ξ)
    f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧
      HasFDerivAt f (linJacobian c d (-deriv (fun u ↦ F₁ (u, 0)) u₁)
        (fderiv ℝ F₁ (u₁, 0) (0, 1)) (g (u₁, 0))) 0 := by
  intro f
  let α := -deriv (fun u ↦ F₁ (u, 0)) u₁
  let β := fderiv ℝ F₁ (u₁, 0) (0, 1)
  let γ := g (u₁, 0)
  let φ : E4 → ℝ × ℝ := fun ξ ↦ (u₁ + ξ.1, ξ.2.2.1)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [add_zero, hV _ hE₁, travWave4DField_apply]; simp [hF₁0]
  have hev : f =ᶠ[𝓝 0] fun ξ : E4 ↦
      (c ^ 2 * (ξ.1 - ξ.2.1), F₁ (φ ξ), (c ^ 2 / d) * (ξ.2.2.1 - ξ.2.2.2), ξ.2.2.1 * g (φ ξ)) := by
    have hmem : {ξ : E4 | (u₁, u₁, 0, 0) + ξ ∈ U} ∈ 𝓝 (0 : E4) :=
      (hU.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hE₁)
    filter_upwards [hmem] with ξ hξ
    dsimp only [f]
    rw [hV _ hξ, travWave4DField_apply]; simp only [Prod.fst_add, Prod.snd_add, zero_add]
    exact Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) rfl))
  have hφ0 : φ 0 = (u₁, 0) := by simp [φ]
  have hφ_cd : ContDiffAt ℝ 1 φ 0 :=
    (contDiffAt_const.add projX.contDiff.contDiffAt).prodMk projW.contDiff.contDiffAt
  have hφ_fd : HasFDerivAt φ (projX.prod projW) 0 := by
    have h1 := (hasFDerivAt_const (u₁, (0 : ℝ)) (0 : E4)).add (projX.prod projW).hasFDerivAt
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ by simp [φ, projX, projW])
  have hF₁_diff : DifferentiableAt ℝ F₁ (u₁, 0) := hF₁_cd.differentiableAt one_ne_zero
  have hg_diff : DifferentiableAt ℝ g (u₁, 0) := hg_cd.differentiableAt one_ne_zero
  have hcd : ContDiffAt ℝ 1 (fun ξ : E4 ↦ (c ^ 2 * (ξ.1 - ξ.2.1), F₁ (φ ξ),
      (c ^ 2 / d) * (ξ.2.2.1 - ξ.2.2.2), ξ.2.2.1 * g (φ ξ))) 0 :=
    (((c ^ 2) • (projX - projY)).contDiff.contDiffAt).prodMk
      (((hφ0 ▸ hF₁_cd).comp 0 hφ_cd).prodMk
        ((((c ^ 2 / d) • (projW - projZ)).contDiff.contDiffAt).prodMk
          (projW.contDiff.contDiffAt.mul ((hφ0 ▸ hg_cd).comp 0 hφ_cd))))
  have hfd2 : HasFDerivAt (fun ξ ↦ F₁ (φ ξ)) ((-α) • projX + β • projW) 0 := by
    have hcomp := (hφ0 ▸ hF₁_diff.hasFDerivAt).comp 0 hφ_fd
    have hdu : fderiv ℝ F₁ (u₁, 0) (1, 0) = -α := by
      have hd := (hF₁_diff.hasFDerivAt.comp_hasDerivAt u₁
        ((hasDerivAt_id u₁).prodMk (hasDerivAt_const u₁ (0 : ℝ)))).deriv
      change deriv (fun u ↦ F₁ (u, 0)) u₁ = fderiv ℝ F₁ (u₁, 0) (1, 0) at hd
      dsimp only [α]; linarith
    have heq : (fderiv ℝ F₁ (u₁, 0)).comp (projX.prod projW) = (-α) • projX + β • projW :=
      ContinuousLinearMap.ext fun ξ ↦ by
        have hs : (ξ.1, ξ.2.2.1) = ξ.1 • ((1 : ℝ), (0 : ℝ)) + ξ.2.2.1 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        change fderiv ℝ F₁ (u₁, 0) (ξ.1, ξ.2.2.1) = -α * ξ.1 + β * ξ.2.2.1
        rw [hs, map_add, map_smul, map_smul, hdu]; simp [β, smul_eq_mul, mul_comm]
    rw [hφ0, heq] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfd4 : HasFDerivAt (fun ξ ↦ ξ.2.2.1 * g (φ ξ)) (γ • projW) 0 := by
    have h4 := (projW.hasFDerivAt (x := (0 : E4))).fun_mul
      ((hφ0 ▸ hg_diff.hasFDerivAt).comp 0 hφ_fd)
    simp only [Function.comp_def, map_zero, zero_smul, zero_add, hφ0] at h4
    exact h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfd := ((c ^ 2) • (projX - projY)).hasFDerivAt.prodMk
    (hfd2.prodMk (((c ^ 2 / d) • (projW - projZ)).hasFDerivAt.prodMk hfd4))
  exact ⟨hf0, hcd.congr_of_eventuallyEq hev, hfd.congr_of_eventuallyEq hev⟩

end Linearization

/-! ### 2. Explicit Spectral Splitting of `linJacobian` -/

section SpectralSplitting

private def mu1 (c α : ℝ) : ℝ := (c ^ 2 - Real.sqrt (c ^ 4 + 4 * c ^ 2 * α)) / 2

private def mu2 (c α : ℝ) : ℝ := (c ^ 2 + Real.sqrt (c ^ 4 + 4 * c ^ 2 * α)) / 2

private def lamMinus (c d γ : ℝ) : ℝ := (c ^ 2 - Real.sqrt (c ^ 4 - 4 * d * c ^ 2 * γ)) / (2 * d)

private def lamPlus (c d γ : ℝ) : ℝ := (c ^ 2 + Real.sqrt (c ^ 4 - 4 * d * c ^ 2 * γ)) / (2 * d)

private def denomD (c d α γ : ℝ) : ℝ := mu1 c α ^ 2 - (c ^ 2 / d) * mu1 c α + (c ^ 2 / d) * γ

private def coeffA3 (c d α β γ : ℝ) : ℝ := β * c ^ 2 * mu1 c α / denomD c d α γ

private def coeffA4 (c d α β γ : ℝ) : ℝ := -(β * c ^ 4) / (d * denomD c d α γ)

private def stableCovector (c d α β γ : ℝ) (ξ : E4) : ℝ :=
  (-mu1 c α) * ξ.1 + c ^ 2 * ξ.2.1 + coeffA3 c d α β γ * ξ.2.2.1 + coeffA4 c d α β γ * ξ.2.2.2

private def stableEigenvector (c α : ℝ) : E4 := (c ^ 2, c ^ 2 - mu1 c α, 0, 0)

private def unstableEigenvector1 (c α : ℝ) : E4 := (c ^ 2, c ^ 2 - mu2 c α, 0, 0)

private def vMapCLM (c d α β γ : ℝ) : E3 →L[ℝ] E4 :=
  proj3X.prod ((((c ^ 2)⁻¹ • (mu1 c α • proj3X - coeffA3 c d α β γ • proj3W -
    coeffA4 c d α β γ • proj3Z))).prod (proj3W.prod proj3Z))

private lemma vMapCLM_apply (c d α β γ : ℝ) (q : E3) :
    vMapCLM c d α β γ q =
      (q.1, (mu1 c α * q.1 - coeffA3 c d α β γ * q.2.1 - coeffA4 c d α β γ * q.2.2) / c ^ 2,
        q.2.1, q.2.2) := by
  simp only [vMapCLM, ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
    proj3X, proj3W, proj3Z, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul, div_eq_inv_mul]

private lemma mu_identities {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    mu1 c α < 0 ∧ c ^ 2 < mu2 c α ∧ mu1 c α + mu2 c α = c ^ 2 ∧
      mu1 c α ^ 2 - c ^ 2 * mu1 c α - c ^ 2 * α = 0 ∧
      mu2 c α ^ 2 - c ^ 2 * mu2 c α - c ^ 2 * α = 0 := by
  set S : ℝ := Real.sqrt (c ^ 4 + 4 * c ^ 2 * α)
  have hS_sq : S ^ 2 = c ^ 4 + 4 * c ^ 2 * α := Real.sq_sqrt (by positivity)
  have hc2_lt : c ^ 2 < S := Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hc])
  exact ⟨by dsimp [mu1]; linarith, by dsimp [mu2]; linarith, by dsimp [mu1, mu2]; ring,
    by dsimp [mu1]; linear_combination hS_sq / 4, by dsimp [mu2]; linear_combination hS_sq / 4⟩

private lemma lam_identities {c d γ : ℝ} (hc : 0 < c) (hd : 0 < d) (hγ : 0 < γ)
    (hstrict : 4 * d * γ < c ^ 2) :
    0 < lamMinus c d γ ∧ lamMinus c d γ < lamPlus c d γ ∧
      lamMinus c d γ + lamPlus c d γ = c ^ 2 / d ∧
      lamMinus c d γ * lamPlus c d γ = (c ^ 2 / d) * γ ∧
      lamMinus c d γ ^ 2 - (c ^ 2 / d) * lamMinus c d γ + (c ^ 2 / d) * γ = 0 ∧
      lamPlus c d γ ^ 2 - (c ^ 2 / d) * lamPlus c d γ + (c ^ 2 / d) * γ = 0 := by
  have hd0 : d ≠ 0 := hd.ne'
  have hdisc : 0 < c ^ 4 - 4 * d * c ^ 2 * γ := by nlinarith [sq_pos_of_pos hc]
  set S : ℝ := Real.sqrt (c ^ 4 - 4 * d * c ^ 2 * γ)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hdisc
  have hS_sq : S ^ 2 = c ^ 4 - 4 * d * c ^ 2 * γ := Real.sq_sqrt hdisc.le
  have hS_lt : S < c ^ 2 := by
    rw [Real.sqrt_lt' (sq_pos_of_pos hc)]
    nlinarith [sq_pos_of_pos hc, mul_pos (mul_pos hd (sq_pos_of_pos hc)) hγ]
  have hS_def : Real.sqrt (c ^ 4 - 4 * d * c ^ 2 * γ) = S := rfl
  exact ⟨div_pos (sub_pos.mpr hS_lt) (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity),
    by dsimp [lamMinus, lamPlus]; field_simp [hd0]; ring,
    by dsimp [lamMinus, lamPlus]; rw [hS_def]; field_simp [hd0]; linear_combination -hS_sq,
    by dsimp [lamMinus]; rw [hS_def]; field_simp [hd0]; linear_combination hS_sq,
    by dsimp [lamPlus]; rw [hS_def]; field_simp [hd0]; linear_combination hS_sq⟩

private lemma stableCovector_linJacobian {c d α β γ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (ξ : E4) :
    stableCovector c d α β γ (linJacobian c d α β γ ξ) =
      mu1 c α * stableCovector c d α β γ ξ := by
  have ⟨hμ1, _, _, hμ1_eq, _⟩ := mu_identities hc hα
  have hD_pos : 0 < denomD c d α γ := by
    dsimp only [denomD]; nlinarith [sq_pos_of_neg hμ1, show 0 < c ^ 2 / d by positivity]
  have hD0 : denomD c d α γ ≠ 0 := hD_pos.ne'
  have hd0 : d ≠ 0 := hd.ne'
  rcases ξ with ⟨x, y, w, z⟩
  dsimp only [stableCovector, linJacobian_apply, coeffA3, coeffA4]
  have hx : (-mu1 c α) * c ^ 2 + c ^ 2 * (-α) = mu1 c α * (-mu1 c α) := by
    linear_combination hμ1_eq
  have hw : c ^ 2 * β + (β * c ^ 2 * mu1 c α / denomD c d α γ) * (c ^ 2 / d) +
      (-(β * c ^ 4) / (d * denomD c d α γ)) * γ =
      mu1 c α * (β * c ^ 2 * mu1 c α / denomD c d α γ) := by
    field_simp [hD0, hd0]; dsimp only [denomD]; field_simp [hd0]; ring
  have hz : (β * c ^ 2 * mu1 c α / denomD c d α γ) * -(c ^ 2 / d) =
      mu1 c α * (-(β * c ^ 4) / (d * denomD c d α γ)) := by field_simp [hD0, hd0]
  linear_combination x * hx + w * hw + z * hz

private lemma linJacobian_eigenvectors {c d α β γ : ℝ} (hc : 0 < c) (hα : 0 < α) :
    linJacobian c d α β γ (stableEigenvector c α) = mu1 c α • stableEigenvector c α ∧
      0 < stableCovector c d α β γ (stableEigenvector c α) ∧
      linJacobian c d α β γ (unstableEigenvector1 c α) = mu2 c α • unstableEigenvector1 c α ∧
      stableCovector c d α β γ (unstableEigenvector1 c α) = 0 := by
  have ⟨hμ1, _, hsum, hμ1_eq, hμ2_eq⟩ := mu_identities hc hα
  refine ⟨?_, by dsimp [stableCovector, stableEigenvector]; nlinarith [sq_pos_of_pos hc], ?_,
    by dsimp [stableCovector, unstableEigenvector1]; linear_combination -c ^ 2 * hsum⟩
  · ext <;> simp only [linJacobian_apply, stableEigenvector, Prod.smul_mk, smul_eq_mul]
    · ring
    · linear_combination hμ1_eq
    · ring
    · ring
  · ext <;> simp only [linJacobian_apply, unstableEigenvector1, Prod.smul_mk, smul_eq_mul]
    · ring
    · linear_combination hμ2_eq
    · ring
    · ring

private lemma exists_unstable_vec_of_quad_root {c d α β γ lam : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hlam_pos : 0 < lam)
    (hlam_eq : lam ^ 2 - (c ^ 2 / d) * lam + (c ^ 2 / d) * γ = 0)
    {Pc Ps Pu : E4 →L[ℝ] E4} {Kh α_t : ℝ} (hα_t : 0 < α_t)
    (htrich : ∀ r : ℝ, 0 < r → r < α_t → ∃ Kc : ℝ, 0 < Kc ∧
      Dynamics.HasExponentialTrichotomy (linJacobian c d α β γ) Pc Ps Pu Kc Kh r α_t) :
    ∃ v : E4, v.2.2.1 = 1 ∧ v.2.2.2 = γ / lam ∧ stableCovector c d α β γ v = 0 ∧ Pu v = v := by
  have ⟨hμ1, _, hsum, hμ1_eq, _⟩ := mu_identities hc hα
  have hc0 : c ≠ 0 := hc.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hlam0 : lam ≠ 0 := hlam_pos.ne'
  have hzw : (c ^ 2 / d) * (1 - γ / lam) = lam := by
    apply sub_eq_zero.mp
    rw [show (c ^ 2 / d) * (1 - γ / lam) - lam =
      -(lam ^ 2 - (c ^ 2 / d) * lam + (c ^ 2 / d) * γ) / lam by field_simp [hd0, hlam0]; ring,
      hlam_eq, neg_zero, zero_div]
  by_cases hne : lam = mu2 c α
  · subst hne
    let v : E4 := (0, -(coeffA3 c d α β γ + coeffA4 c d α β γ * (γ / mu2 c α)) / c ^ 2,
      1, γ / mu2 c α)
    have hws_v : stableCovector c d α β γ v = 0 := by
      dsimp only [stableCovector, v]; field_simp [hc0]; ring
    let J := linJacobian c d α β γ
    let u : E4 := (J - mu2 c α • (1 : E4 →L[ℝ] E4)) v
    have hu_w : u.2.2.1 = 0 := by change (c ^ 2 / d) * (1 - γ / mu2 c α) - mu2 c α * 1 = 0; linarith
    have hu_z : u.2.2.2 = 0 := by
      change γ * 1 - mu2 c α * (γ / mu2 c α) = 0; field_simp [hlam0]; ring
    have hws_u : stableCovector c d α β γ u = 0 := by
      have hsub : stableCovector c d α β γ u =
          stableCovector c d α β γ (J v) - mu2 c α * stableCovector c d α β γ v := by
        dsimp only [stableCovector, u]
        simp only [sub_apply, smul_apply, one_apply_eq_self, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsub, stableCovector_linJacobian hc hd hα hγ v, hws_v]; ring
    have hu_eq : u = (u.1 / c ^ 2) • unstableEigenvector1 c α := by
      have hy : u.2.1 = (mu1 c α / c ^ 2) * u.1 := by
        dsimp only [stableCovector] at hws_u; rw [hu_w, hu_z] at hws_u; field_simp [hc0]; linarith
      ext
      · simp only [unstableEigenvector1, Prod.smul_mk, smul_eq_mul]; field_simp [hc0]
      · simp only [unstableEigenvector1, Prod.smul_mk, smul_eq_mul]
        rw [hy]; field_simp [hc0]; linear_combination u.1 * hsum
      · simp [unstableEigenvector1, hu_w]
      · simp [unstableEigenvector1, hu_z]
    have hpow : ((J - mu2 c α • (1 : E4 →L[ℝ] E4)) ^ 2) v = 0 := by
      rw [sq, mul_apply_eq_comp]; change (J - mu2 c α • (1 : E4 →L[ℝ] E4)) u = 0
      rw [hu_eq, map_smul, show (J - mu2 c α • (1 : E4 →L[ℝ] E4)) (unstableEigenvector1 c α) = 0 by
        dsimp only [J]
        simp only [sub_apply, smul_apply, one_apply_eq_self, (linJacobian_eigenvectors hc hα).2.2.1,
          sub_self],
        smul_zero]
    exact ⟨v, rfl, rfl, hws_v,
      (Dynamics.HasExponentialTrichotomy.eq_zero_center_stable_of_pow_sub_apply_eq_zero_pos
        hα_t htrich hlam_pos hpow).2.2.1⟩
  · let P1 : ℝ := lam ^ 2 - c ^ 2 * lam - c ^ 2 * α
    have hP1_ne : P1 ≠ 0 := by
      have hfac : P1 = (lam - mu1 c α) * (lam - mu2 c α) := by
        dsimp only [P1]; linear_combination (lam - mu1 c α) * hsum + hμ1_eq
      rw [hfac]; exact mul_ne_zero (sub_ne_zero.mpr (by linarith)) (sub_ne_zero.mpr hne)
    let v : E4 := (-(β * c ^ 2) / P1, β * (lam - c ^ 2) / P1, 1, γ / lam)
    have hJv : linJacobian c d α β γ v = lam • v := by
      ext <;> simp only [linJacobian_apply, v, Prod.smul_mk, smul_eq_mul]
      · field_simp [hP1_ne]; ring
      · field_simp [hP1_ne]; dsimp only [P1]; ring
      · exact hzw.trans (by ring)
      · field_simp [hlam0]
    have hws_v : stableCovector c d α β γ v = 0 := by
      have h1 := stableCovector_linJacobian (β := β) hc hd hα hγ v
      rw [hJv, show stableCovector c d α β γ (lam • v) = lam * stableCovector c d α β γ v by
        dsimp only [stableCovector]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring]
        at h1
      exact (mul_eq_zero.mp (by linarith : (lam - mu1 c α) * stableCovector c d α β γ v = 0)
        ).resolve_left (sub_ne_zero.mpr (by linarith))
    exact ⟨v, rfl, rfl, hws_v,
      (Dynamics.HasExponentialTrichotomy.eq_zero_center_stable_of_apply_eq_smul_pos
        hα_t htrich hlam_pos hJv).2.2⟩

private lemma spectral_corollaries {c d α β γ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hstrict : 4 * d * γ < c ^ 2)
    {Pc Ps Pu : E4 →L[ℝ] E4} {Kh α_t : ℝ} (hα_t : 0 < α_t)
    (htrich : ∀ r : ℝ, 0 < r → r < α_t → ∃ Kc : ℝ, 0 < Kc ∧
      Dynamics.HasExponentialTrichotomy (linJacobian c d α β γ) Pc Ps Pu Kc Kh r α_t) :
    (∀ q : E3, Pu (vMapCLM c d α β γ q) = vMapCLM c d α β γ q ∧
      vMapCLM c d α β γ q ∈ Set.range (Pu : E4 →ₗ[ℝ] E4)) ∧
    (∀ ξ : E4, Pu ξ = 0 → ξ.2.2.1 = 0 ∧ ξ.2.2.2 = 0) ∧
    (∀ v : E4, Pu v = v → v = vMapCLM c d α β γ (pi3CLM v)) ∧
    (∀ q : E3, Pu (linJacobian c d α β γ (vMapCLM c d α β γ q)) =
      linJacobian c d α β γ (vMapCLM c d α β γ q)) := by
  have ⟨hμ1, hμ2_gt, hsum, _, _⟩ := mu_identities hc hα
  have ⟨hlamM_pos, hlam_lt, _, _, hlamM_eq, hlamP_eq⟩ := lam_identities hc hd hγ hstrict
  have hlamP_pos : 0 < lamPlus c d γ := hlamM_pos.trans hlam_lt
  obtain ⟨Kc, _, htr⟩ := htrich (α_t / 2) (half_pos hα_t) (half_lt_self hα_t)
  have ⟨hJ_vs, hws_vs_pos, hJ_eu, _⟩ := linJacobian_eigenvectors (d := d) (β := β) (γ := γ) hc hα
  have hPu_vs : Pu (stableEigenvector c α) = 0 :=
    htr.projUnstable_apply_eq_zero_of_pow_sub_apply_eq_zero_nonpos (m := 1) hμ1.le (by
      rw [pow_one, sub_apply, smul_apply, one_apply_eq_self, hJ_vs, sub_self])
  have hPu_eu : Pu (unstableEigenvector1 c α) = unstableEigenvector1 c α :=
    (Dynamics.HasExponentialTrichotomy.eq_zero_center_stable_of_apply_eq_smul_pos
      hα_t htrich ((sq_pos_of_pos hc).trans hμ2_gt) hJ_eu).2.2
  obtain ⟨vM, hvM_w, hvM_z, hvM_ws, hPu_vM⟩ :=
    exists_unstable_vec_of_quad_root hc hd hα hγ hlamM_pos hlamM_eq hα_t htrich
  obtain ⟨vP, hvP_w, hvP_z, hvP_ws, hPu_vP⟩ :=
    exists_unstable_vec_of_quad_root hc hd hα hγ hlamP_pos hlamP_eq hα_t htrich
  have hws_vs_ne : stableCovector c d α β γ (stableEigenvector c α) ≠ 0 := hws_vs_pos.ne'
  have hdiff_ne : lamPlus c d γ - lamMinus c d γ ≠ 0 := (sub_pos.mpr hlam_lt).ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hPu : ∀ ξ : E4, Pu ξ = ξ - (stableCovector c d α β γ ξ /
      stableCovector c d α β γ (stableEigenvector c α)) • stableEigenvector c α := by
    intro ξ
    set kM := lamMinus c d γ * (lamPlus c d γ * ξ.2.2.2 - γ * ξ.2.2.1) /
      (γ * (lamPlus c d γ - lamMinus c d γ))
    set kP := lamPlus c d γ * (γ * ξ.2.2.1 - lamMinus c d γ * ξ.2.2.2) /
      (γ * (lamPlus c d γ - lamMinus c d γ))
    set ks := stableCovector c d α β γ ξ / stableCovector c d α β γ (stableEigenvector c α)
    set r : E4 := ξ - ks • stableEigenvector c α - (kM • vM + kP • vP)
    have hr_w : r.2.2.1 = 0 := by
      simp only [r, stableEigenvector, Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hvM_w, hvP_w, mul_zero, sub_zero, mul_one]
      dsimp only [kM, kP]; field_simp [hγ_ne, hdiff_ne]; ring
    have hr_z : r.2.2.2 = 0 := by
      simp only [r, stableEigenvector, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        hvM_z, hvP_z, mul_zero, sub_zero]
      dsimp only [kM, kP]; field_simp [hγ_ne, hdiff_ne, hlamM_pos.ne', hlamP_pos.ne']; ring
    have hws_r : stableCovector c d α β γ r = 0 := by
      have hlin : stableCovector c d α β γ r =
          stableCovector c d α β γ ξ - ks * stableCovector c d α β γ (stableEigenvector c α) -
            (kM * stableCovector c d α β γ vM + kP * stableCovector c d α β γ vP) := by
        dsimp only [stableCovector, r]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin, hvM_ws, hvP_ws]; dsimp only [ks]; field_simp [hws_vs_ne]; ring
    have hr_eq : r = (r.1 / c ^ 2) • unstableEigenvector1 c α := by
      have hy : r.2.1 = (mu1 c α / c ^ 2) * r.1 := by
        dsimp only [stableCovector] at hws_r; rw [hr_w, hr_z] at hws_r; field_simp [hc0]; linarith
      ext
      · simp only [unstableEigenvector1, Prod.smul_mk, smul_eq_mul]; field_simp [hc0]
      · simp only [unstableEigenvector1, Prod.smul_mk, smul_eq_mul]
        rw [hy]; field_simp [hc0]; linear_combination r.1 * hsum
      · simp [unstableEigenvector1, hr_w]
      · simp [unstableEigenvector1, hr_z]
    have hξ_eq : ξ = ks • stableEigenvector c α +
        ((r.1 / c ^ 2) • unstableEigenvector1 c α + (kM • vM + kP • vP)) := by
      rw [← hr_eq]; dsimp only [r]; abel
    calc Pu ξ
        = ks • Pu (stableEigenvector c α) +
            ((r.1 / c ^ 2) • Pu (unstableEigenvector1 c α) + (kM • Pu vM + kP • Pu vP)) := by
          conv_lhs => rw [hξ_eq]
          simp only [map_add, map_smul]
      _ = ξ - ks • stableEigenvector c α := by
          rw [hPu_vs, hPu_eu, hPu_vM, hPu_vP, smul_zero, zero_add, ← hr_eq]; dsimp only [r]; abel
  have hws_vM : ∀ q : E3, stableCovector c d α β γ (vMapCLM c d α β γ q) = 0 := fun q ↦ by
    rw [vMapCLM_apply]; dsimp only [stableCovector]; field_simp [hc0]; ring
  refine ⟨fun q ↦ ?_, fun ξ hξ ↦ ?_, fun v hv ↦ ?_, fun q ↦ ?_⟩
  · have h1 : Pu (vMapCLM c d α β γ q) = vMapCLM c d α β γ q := by
      rw [hPu, hws_vM q, zero_div, zero_smul, sub_zero]
    exact ⟨h1, ⟨vMapCLM c d α β γ q, h1⟩⟩
  · have hξ' : ξ = (stableCovector c d α β γ ξ /
        stableCovector c d α β γ (stableEigenvector c α)) • stableEigenvector c α :=
      sub_eq_zero.mp (by rw [← hPu ξ, hξ])
    rw [hξ']; simp [stableEigenvector]
  · have h1 := congrArg Prod.fst (sub_eq_self.mp (by rw [← hPu v, hv]))
    simp only [stableEigenvector, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
    have hws_v : stableCovector c d α β γ v = 0 :=
      (div_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hc0))).resolve_right
        hws_vs_ne
    rw [vMapCLM_apply]; ext
    · rfl
    · dsimp only [stableCovector] at hws_v
      change v.2.1 = (mu1 c α * v.1 - coeffA3 c d α β γ * v.2.2.1 -
        coeffA4 c d α β γ * v.2.2.2) / c ^ 2
      field_simp [hc0]; linarith
    · rfl
    · rfl
  · rw [hPu, stableCovector_linJacobian hc hd hα hγ, hws_vM q, mul_zero, zero_div,
      zero_smul, sub_zero]

end SpectralSplitting

/-! ### 3. Quadratic Lyapunov Confinement on the Local Unstable Manifold -/

section LyapunovConfinement

private def eigCoordPlus (c d γ : ℝ) (wz : ℝ × ℝ) : ℝ := lamPlus c d γ * wz.2 - γ * wz.1

private def eigCoordMinus (c d γ : ℝ) (wz : ℝ × ℝ) : ℝ := lamMinus c d γ * wz.2 - γ * wz.1

private def couplingBPlus (c d α β γ : ℝ) : ℝ :=
  (coeffA3 c d α β γ * lamMinus c d γ / γ + coeffA4 c d α β γ) /
    (lamPlus c d γ - lamMinus c d γ)

private def couplingBMinus (c d α β γ : ℝ) : ℝ :=
  -(coeffA3 c d α β γ * lamPlus c d γ / γ + coeffA4 c d α β γ) /
    (lamPlus c d γ - lamMinus c d γ)

private def lyapWeight (c d α β γ : ℝ) : ℝ :=
  1 + 2 * (couplingBPlus c d α β γ ^ 2 + couplingBMinus c d α β γ ^ 2) /
    (mu2 c α * lamMinus c d γ)

private def lyapFun (c d α β γ : ℝ) (q : E3) : ℝ :=
  q.1 ^ 2 + lyapWeight c d α β γ * (eigCoordPlus c d γ q.2 ^ 2 + eigCoordMinus c d γ q.2 ^ 2)

private def lyapGrad (c d α β γ : ℝ) (q dq : E3) : ℝ :=
  2 * q.1 * dq.1 + 2 * lyapWeight c d α β γ *
    (eigCoordPlus c d γ q.2 * eigCoordPlus c d γ dq.2 +
      eigCoordMinus c d γ q.2 * eigCoordMinus c d γ dq.2)

private lemma lyapWeight_ge_one {c d α β γ : ℝ} (hc : 0 < c) (hd : 0 < d) (hα : 0 < α)
    (hγ : 0 < γ) (hstrict : 4 * d * γ < c ^ 2) : 1 ≤ lyapWeight c d α β γ := by
  have hμ2 : 0 < mu2 c α := (sq_pos_of_pos hc).trans (mu_identities hc hα).2.1
  have hlamM : 0 < lamMinus c d γ := (lam_identities hc hd hγ hstrict).1
  dsimp only [lyapWeight]; linarith [show 0 ≤ 2 * (couplingBPlus c d α β γ ^ 2 +
    couplingBMinus c d α β γ ^ 2) / (mu2 c α * lamMinus c d γ) by positivity]

private lemma hasDerivAt_lyapFun (c d α β γ : ℝ) {q : ℝ → E3} {dq : E3} {t : ℝ}
    (hq : HasDerivAt q dq t) :
    HasDerivAt (fun s ↦ lyapFun c d α β γ (q s)) (lyapGrad c d α β γ (q t) dq) t := by
  have hx := proj3X.hasFDerivAt.comp_hasDerivAt t hq
  have hw := proj3W.hasFDerivAt.comp_hasDerivAt t hq
  have hz := proj3Z.hasFDerivAt.comp_hasDerivAt t hq
  refine ((hx.pow 2).add (((((hz.const_mul (lamPlus c d γ)).sub (hw.const_mul γ)).pow 2).add
    (((hz.const_mul (lamMinus c d γ)).sub (hw.const_mul γ)).pow 2)).const_mul
    (lyapWeight c d α β γ))).congr_deriv ?_
  simp only [Function.comp_def, Pi.sub_apply, lyapGrad, eigCoordPlus, eigCoordMinus, proj3X, proj3W,
    proj3Z, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.comp_apply]
  ring

private lemma lyapGrad_linear_lower {c d α β γ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hstrict : 4 * d * γ < c ^ 2) (q : E3) :
    min (mu2 c α) (lamMinus c d γ) * lyapFun c d α β γ q ≤
      lyapGrad c d α β γ q (pi3CLM (linJacobian c d α β γ (vMapCLM c d α β γ q))) := by
  have ⟨_, hμ2_gt, hsum, _, _⟩ := mu_identities hc hα
  have ⟨hlamM_pos, hlam_lt, hlam_sum, hlam_prod, _, _⟩ := lam_identities hc hd hγ hstrict
  have hμ2_pos : 0 < mu2 c α := (sq_pos_of_pos hc).trans hμ2_gt
  have hdiff0 : lamPlus c d γ - lamMinus c d γ ≠ 0 := (sub_pos.mpr hlam_lt).ne'
  rcases q with ⟨x, w, z⟩
  set pP := eigCoordPlus c d γ (w, z)
  set pM := eigCoordMinus c d γ (w, z)
  set bP := couplingBPlus c d α β γ
  set bM := couplingBMinus c d α β γ
  set M := lyapWeight c d α β γ
  have hlin_x : (pi3CLM (linJacobian c d α β γ (vMapCLM c d α β γ (x, w, z)))).1 =
      mu2 c α * x + bP * pP + bM * pM := by
    rw [vMapCLM_apply]
    change c ^ 2 * (x - (mu1 c α * x - coeffA3 c d α β γ * w - coeffA4 c d α β γ * z) / c ^ 2) = _
    have hab : coeffA3 c d α β γ * w + coeffA4 c d α β γ * z = bP * pP + bM * pM := by
      dsimp only [bP, bM, pP, pM, couplingBPlus, couplingBMinus, eigCoordPlus, eigCoordMinus]
      field_simp [hγ.ne', hdiff0]; ring
    rw [show c ^ 2 * (x - (mu1 c α * x - coeffA3 c d α β γ * w - coeffA4 c d α β γ * z) / c ^ 2) =
      (c ^ 2 - mu1 c α) * x + (coeffA3 c d α β γ * w + coeffA4 c d α β γ * z) by
      field_simp [hc.ne']; ring]
    linear_combination -x * hsum + hab
  have hlin_pP : eigCoordPlus c d γ
      (pi3CLM (linJacobian c d α β γ (vMapCLM c d α β γ (x, w, z)))).2 = lamMinus c d γ * pP := by
    rw [vMapCLM_apply]; change lamPlus c d γ * (γ * w) - γ * ((c ^ 2 / d) * (w - z)) = _
    dsimp only [pP, eigCoordPlus]; linear_combination γ * w * hlam_sum - z * hlam_prod
  have hlin_pM : eigCoordMinus c d γ
      (pi3CLM (linJacobian c d α β γ (vMapCLM c d α β γ (x, w, z)))).2 = lamPlus c d γ * pM := by
    rw [vMapCLM_apply]; change lamMinus c d γ * (γ * w) - γ * ((c ^ 2 / d) * (w - z)) = _
    dsimp only [pM, eigCoordMinus]; linear_combination γ * w * hlam_sum - z * hlam_prod
  have hgrad : lyapGrad c d α β γ (x, w, z)
      (pi3CLM (linJacobian c d α β γ (vMapCLM c d α β γ (x, w, z)))) =
      2 * mu2 c α * x ^ 2 + 2 * x * (bP * pP + bM * pM) +
        2 * M * (lamMinus c d γ * pP ^ 2 + lamPlus c d γ * pM ^ 2) := by
    dsimp only [lyapGrad]; rw [hlin_x, hlin_pP, hlin_pM]; dsimp only [pP, pM, M]; ring
  rw [hgrad]
  have hyoung : 0 ≤ mu2 c α * x ^ 2 + 2 * x * (bP * pP + bM * pM) +
      (2 * bP ^ 2 / mu2 c α) * pP ^ 2 + (2 * bM ^ 2 / mu2 c α) * pM ^ 2 := by
    rw [show mu2 c α * x ^ 2 + 2 * x * (bP * pP + bM * pM) +
      (2 * bP ^ 2 / mu2 c α) * pP ^ 2 + (2 * bM ^ 2 / mu2 c α) * pM ^ 2 =
      ((mu2 c α * x + 2 * bP * pP) ^ 2 + (mu2 c α * x + 2 * bM * pM) ^ 2) / (2 * mu2 c α) by
      field_simp [hμ2_pos.ne']; ring]
    positivity
  have hM_mul : M * lamMinus c d γ =
      lamMinus c d γ + 2 * bP ^ 2 / mu2 c α + 2 * bM ^ 2 / mu2 c α := by
    dsimp only [M, lyapWeight, bP, bM]; field_simp [hμ2_pos.ne', hlamM_pos.ne']; ring
  have hM1 : 1 ≤ M := lyapWeight_ge_one hc hd hα hγ hstrict
  have h1 : M * lamMinus c d γ * pP ^ 2 + (2 * bP ^ 2 / mu2 c α) * pP ^ 2 ≤
      2 * M * lamMinus c d γ * pP ^ 2 := by
    nlinarith [sq_nonneg pP, hM_mul, show 0 ≤ 2 * bM ^ 2 / mu2 c α by positivity]
  have h2a : M * lamMinus c d γ * pM ^ 2 + (2 * bM ^ 2 / mu2 c α) * pM ^ 2 ≤
      2 * M * lamMinus c d γ * pM ^ 2 := by
    nlinarith [sq_nonneg pM, hM_mul, show 0 ≤ 2 * bP ^ 2 / mu2 c α by positivity]
  have h2b : 2 * M * lamMinus c d γ * pM ^ 2 ≤ 2 * M * lamPlus c d γ * pM ^ 2 := by
    have hMpos : 0 ≤ 2 * M := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_lt.le hMpos) (sq_nonneg pM)
  have h2 : M * lamMinus c d γ * pM ^ 2 + (2 * bM ^ 2 / mu2 c α) * pM ^ 2 ≤
      2 * M * lamPlus c d γ * pM ^ 2 := h2a.trans h2b
  have h_c1 : min (mu2 c α) (lamMinus c d γ) * x ^ 2 ≤ mu2 c α * x ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg x)
  have h_c2 : min (mu2 c α) (lamMinus c d γ) * (M * (pP ^ 2 + pM ^ 2)) ≤
      lamMinus c d γ * (M * (pP ^ 2 + pM ^ 2)) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _)
      (mul_nonneg (zero_le_one.trans hM1) (add_nonneg (sq_nonneg pP) (sq_nonneg pM)))
  change min (mu2 c α) (lamMinus c d γ) * (x ^ 2 + M * (pP ^ 2 + pM ^ 2)) ≤ _
  linarith [hyoung, h1, h2, h_c1, h_c2]

private lemma abs_lin_wz_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : E3) :
    |a * q.2.2 - b * q.2.1| ≤ (a + b) * ‖q‖ := by
  have hw : |q.2.1| ≤ ‖q‖ :=
    (show |q.2.1| = ‖q.2.1‖ from (Real.norm_eq_abs _).symm).trans_le
      ((norm_fst_le q.2).trans (norm_snd_le q))
  have hz : |q.2.2| ≤ ‖q‖ :=
    (show |q.2.2| = ‖q.2.2‖ from (Real.norm_eq_abs _).symm).trans_le
      ((norm_snd_le q.2).trans (norm_snd_le q))
  calc |a * q.2.2 - b * q.2.1| ≤ |a * q.2.2| + |b * q.2.1| := abs_sub _ _
    _ = a * |q.2.2| + b * |q.2.1| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ ≤ (a + b) * ‖q‖ := by nlinarith

private lemma exists_lyapFun_norm_bounds {c d α β γ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hstrict : 4 * d * γ < c ^ 2) :
    ∃ (k₁ C_grad : ℝ), 0 < k₁ ∧ 0 < C_grad ∧
      (∀ q : E3, k₁ * ‖q‖ ^ 2 ≤ lyapFun c d α β γ q) ∧
      (∀ q dq : E3, |lyapGrad c d α β γ q dq| ≤ C_grad * ‖q‖ * ‖dq‖) := by
  have ⟨hlamM_pos, hlam_lt, _, _, _, _⟩ := lam_identities hc hd hγ hstrict
  have hlamP_pos : 0 < lamPlus c d γ := hlamM_pos.trans hlam_lt
  have hM_pos : 0 < lyapWeight c d α β γ :=
    lt_of_lt_of_le zero_lt_one (lyapWeight_ge_one hc hd hα hγ hstrict)
  have hdiff_pos : 0 < lamPlus c d γ - lamMinus c d γ := sub_pos.mpr hlam_lt
  set M := lyapWeight c d α β γ
  set K2 : ℝ := 2 / (M * (lamPlus c d γ - lamMinus c d γ) ^ 2)
  set K3 : ℝ := 2 * (lamMinus c d γ ^ 2 + lamPlus c d γ ^ 2) /
    (M * (γ * (lamPlus c d γ - lamMinus c d γ)) ^ 2)
  set K_inv : ℝ := max 1 (max K2 K3)
  have hK_pos : 0 < K_inv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_grad : ℝ := 2 + 2 * M * ((lamPlus c d γ + γ) ^ 2 + (lamMinus c d γ + γ) ^ 2)
  refine ⟨1 / K_inv, C_grad, by positivity, by positivity, ?_, ?_⟩
  · intro ⟨x, w, z⟩
    set pP := eigCoordPlus c d γ (w, z)
    set pM := eigCoordMinus c d γ (w, z)
    have hL_nn : 0 ≤ lyapFun c d α β γ (x, w, z) := by dsimp only [lyapFun]; positivity
    have hM_le : M * (pP ^ 2 + pM ^ 2) ≤ lyapFun c d α β γ (x, w, z) := by
      dsimp only [lyapFun]; nlinarith [sq_nonneg x]
    have hx_sq : x ^ 2 ≤ K_inv * lyapFun c d α β γ (x, w, z) := by
      have h1 : x ^ 2 ≤ lyapFun c d α β γ (x, w, z) := by
        dsimp only [lyapFun]; nlinarith [sq_nonneg pP, sq_nonneg pM]
      nlinarith [le_max_left 1 (max K2 K3)]
    have hz_sq : z ^ 2 ≤ K_inv * lyapFun c d α β γ (x, w, z) := by
      have hdiv : z ^ 2 ≤ K2 * (M * (pP ^ 2 + pM ^ 2)) := by
        dsimp only [K2]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hsq : ((lamPlus c d γ - lamMinus c d γ) * z) ^ 2 = (pP - pM) ^ 2 := by
          congr 1; dsimp only [pP, pM, eigCoordPlus, eigCoordMinus]; ring
        nlinarith [sq_nonneg (pP + pM), hsq]
      nlinarith [le_trans (le_max_left K2 K3) (le_max_right 1 (max K2 K3)),
        show 0 ≤ K2 by positivity]
    have hw_sq : w ^ 2 ≤ K_inv * lyapFun c d α β γ (x, w, z) := by
      have hdiv : w ^ 2 ≤ K3 * (M * (pP ^ 2 + pM ^ 2)) := by
        dsimp only [K3]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hsq : (γ * (lamPlus c d γ - lamMinus c d γ)) ^ 2 * w ^ 2 =
            (lamMinus c d γ * pP - lamPlus c d γ * pM) ^ 2 := by
          have hw_eq : γ * (lamPlus c d γ - lamMinus c d γ) * w =
              lamMinus c d γ * pP - lamPlus c d γ * pM := by
            dsimp only [pP, pM, eigCoordPlus, eigCoordMinus]; ring
          rw [← hw_eq]; ring
        nlinarith [sq_nonneg (lamMinus c d γ * pP + lamPlus c d γ * pM),
          sq_nonneg (lamMinus c d γ * pM), sq_nonneg (lamPlus c d γ * pP), hsq]
      nlinarith [le_trans (le_max_right K2 K3) (le_max_right 1 (max K2 K3)),
        show 0 ≤ K3 by positivity]
    have hnorm_sq : ‖(x, w, z)‖ ^ 2 ≤ K_inv * lyapFun c d α β γ (x, w, z) := by
      rw [show ‖(x, w, z)‖ = max |x| (max |w| |z|) by simp [Prod.norm_def, Real.norm_eq_abs]]
      rcases max_cases |x| (max |w| |z|) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1, sq_abs]; exact hx_sq
      · rw [h1]; rcases max_cases |w| |z| with ⟨h2, _⟩ | ⟨h2, _⟩
        · rw [h2, sq_abs]; exact hw_sq
        · rw [h2, sq_abs]; exact hz_sq
    rw [one_div_mul_eq_div, div_le_iff₀ hK_pos]; linarith
  · intro q dq
    have hq1 : |q.1| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using norm_fst_le q
    have hdq1 : |dq.1| ≤ ‖dq‖ := by simpa [Real.norm_eq_abs] using norm_fst_le dq
    have hpP_q := abs_lin_wz_le hlamP_pos hγ q
    have hpP_dq := abs_lin_wz_le hlamP_pos hγ dq
    have hpM_q := abs_lin_wz_le hlamM_pos hγ q
    have hpM_dq := abs_lin_wz_le hlamM_pos hγ dq
    dsimp only [lyapGrad, eigCoordPlus, eigCoordMinus]
    calc |2 * q.1 * dq.1 + 2 * M *
          ((lamPlus c d γ * q.2.2 - γ * q.2.1) * (lamPlus c d γ * dq.2.2 - γ * dq.2.1) +
            (lamMinus c d γ * q.2.2 - γ * q.2.1) * (lamMinus c d γ * dq.2.2 - γ * dq.2.1))|
        ≤ 2 * (|q.1| * |dq.1|) + 2 * M *
          (|lamPlus c d γ * q.2.2 - γ * q.2.1| * |lamPlus c d γ * dq.2.2 - γ * dq.2.1| +
            |lamMinus c d γ * q.2.2 - γ * q.2.1| * |lamMinus c d γ * dq.2.2 - γ * dq.2.1|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
          · rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])) (by positivity)
      _ ≤ 2 * (‖q‖ * ‖dq‖) + 2 * M *
          (((lamPlus c d γ + γ) * ‖q‖) * ((lamPlus c d γ + γ) * ‖dq‖) +
            ((lamMinus c d γ + γ) * ‖q‖) * ((lamMinus c d γ + γ) * ‖dq‖)) := by gcongr
      _ = C_grad * ‖q‖ * ‖dq‖ := by dsimp only [C_grad]; ring

private lemma exists_lyap_confinement
    {c d α β γ δ : ℝ} {f : E4 → E4} {Pc Ps Pu : E4 →L[ℝ] E4} {Kh α_t r : ℝ}
    {V₀ : Set E4} {Ψ : E4 → E4}
    (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hstrict : 4 * d * γ < c ^ 2)
    (hδ : 0 < δ) (hf0 : f 0 = 0) (hf_fd : HasFDerivAt f (linJacobian c d α β γ) 0)
    (hα_t : 0 < α_t)
    (htrich : ∀ s : ℝ, 0 < s → s < α_t → ∃ Kc : ℝ, 0 < Kc ∧
      Dynamics.HasExponentialTrichotomy (linJacobian c d α β γ) Pc Ps Pu Kc Kh s α_t)
    (hV₀_open : IsOpen V₀) (h0V₀ : (0 : E4) ∈ V₀)
    (hΨ0 : Ψ 0 = 0) (hΨ_fd : HasFDerivAt Ψ (0 : E4 →L[ℝ] E4) 0) (hPuΨ : ∀ ξ, Pu (Ψ ξ) = 0)
    (hback : ∀ v ∈ V₀ ∩ Set.range (Pu : E4 →ₗ[ℝ] E4),
      ∃ y : ℝ → E4, y 0 = v + Ψ v ∧
        (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
        (∀ t < (0 : ℝ), HasDerivAt y (f (y t)) t) ∧
        (∀ t ≤ (0 : ℝ), y t ∈ (fun x ↦ x + Ψ x) '' (V₀ ∩ Set.range (Pu : E4 →ₗ[ℝ] E4))) ∧
        (∀ t ≤ (0 : ℝ), y t ∈ Metric.ball (0 : E4) r) ∧ Tendsto y atBot (𝓝 0)) :
    ∃ η_L : ℝ, 0 < η_L ∧
      ∀ q₀ : E3, lyapFun c d α β γ q₀ < η_L ^ 2 →
        vMapCLM c d α β γ q₀ ∈ V₀ ∧
        ∃ y : ℝ → E4, y 0 = vMapCLM c d α β γ q₀ + Ψ (vMapCLM c d α β γ q₀) ∧
          (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
          (∀ t < (0 : ℝ), HasDerivAt y (f (y t)) t) ∧
          (∀ t ≤ (0 : ℝ), ‖y t‖ < δ) ∧ Tendsto y atBot (𝓝 0) := by
  have ⟨hspec_vM, _, hspec_inv, hspec_J⟩ :=
    spectral_corollaries hc hd hα hγ hstrict hα_t htrich
  obtain ⟨k₁, C_grad, hk₁_pos, hCg_pos, hk₁_le, hCg_le⟩ :=
    exists_lyapFun_norm_bounds (β := β) hc hd hα hγ hstrict
  set c₀ : ℝ := min (mu2 c α) (lamMinus c d γ)
  have hc₀_pos : 0 < c₀ := lt_min ((sq_pos_of_pos hc).trans (mu_identities hc hα).2.1)
    (lam_identities hc hd hγ hstrict).1
  let vM := vMapCLM c d α β γ
  let g_err : E3 → E3 :=
    fun q ↦ pi3CLM (Pu (f (vM q + Ψ (vM q)))) - pi3CLM (linJacobian c d α β γ (vM q))
  have hg_err_0 : g_err 0 = 0 := by simp [g_err, vM, hΨ0, hf0]
  have hgraph_fd : HasFDerivAt (fun q ↦ vM q + Ψ (vM q)) vM 0 := by
    have hΨ_vM : HasFDerivAt (fun q ↦ Ψ (vM q)) (0 : E3 →L[ℝ] E4) 0 := by
      have hc0 := (show HasFDerivAt Ψ (0 : E4 →L[ℝ] E4) (vM 0) by simpa [vM] using hΨ_fd).comp 0
        vM.hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at hc0
      exact hc0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hadd := vM.hasFDerivAt.add hΨ_vM
    rw [add_zero] at hadd
    exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hgraph_0 : vM 0 + Ψ (vM 0) = 0 := by simp [vM, hΨ0]
  have hg_err_fd : HasFDerivAt g_err (0 : E3 →L[ℝ] E3) 0 := by
    have h1 := (pi3CLM.comp Pu).hasFDerivAt.comp 0 ((hgraph_0 ▸ hf_fd).comp 0 hgraph_fd)
    have h2 := (pi3CLM.comp ((linJacobian c d α β γ).comp vM)).hasFDerivAt (x := 0)
    have heq : (pi3CLM.comp Pu).comp ((linJacobian c d α β γ).comp vM) =
        pi3CLM.comp ((linJacobian c d α β γ).comp vM) :=
      ContinuousLinearMap.ext fun q ↦ by simp [hspec_J q, vM]
    have hsub := h1.sub h2
    rw [heq, sub_self] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  set ε_err : ℝ := c₀ * k₁ / (2 * C_grad)
  obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ :=
    Metric.mem_nhds_iff.mp (hg_err_fd.isLittleO.bound (c := ε_err) (by positivity))
  obtain ⟨η₂, hη₂_pos, hη₂_ball⟩ := Metric.mem_nhds_iff.mp
    ((hV₀_open.preimage vM.continuous).mem_nhds (x := (0 : E3)) (by simpa [vM] using h0V₀))
  obtain ⟨η₃, hη₃_pos, hη₃_ball⟩ := Metric.mem_nhds_iff.mp
    (hgraph_fd.continuousAt.preimage_mem_nhds (by rw [hgraph_0]; exact Metric.ball_mem_nhds 0 hδ))
  set η_min : ℝ := min η₁ (min η₂ η₃)
  have hη_min_pos : 0 < η_min := lt_min hη₁_pos (lt_min hη₂_pos hη₃_pos)
  set η_L : ℝ := Real.sqrt (k₁ / 2) * η_min
  have hη_L_pos : 0 < η_L := mul_pos (Real.sqrt_pos.mpr (half_pos hk₁_pos)) hη_min_pos
  have hnorm_of_lyap : ∀ q : E3, lyapFun c d α β γ q ≤ η_L ^ 2 → ‖q‖ < η_min := fun q hLq ↦ by
    have hη_sq : η_L ^ 2 = (k₁ / 2) * η_min ^ 2 := by
      dsimp only [η_L]; rw [mul_pow, Real.sq_sqrt (half_pos hk₁_pos).le]
    by_contra hge; push Not at hge
    have hsq : η_min ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith [hη_min_pos, norm_nonneg q]
    nlinarith [hk₁_le q, sq_pos_of_pos hη_min_pos]
  refine ⟨η_L, hη_L_pos, fun q₀ hLq₀ ↦ ?_⟩
  have hv₀_V₀ : vM q₀ ∈ V₀ := hη₂_ball (by
    simpa [Metric.mem_ball, dist_zero_right] using
      (hnorm_of_lyap q₀ hLq₀.le).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨y, hy0, hy_within, hy_at, hy_graph, _, hy_lim⟩ := hback (vM q₀) ⟨hv₀_V₀, (hspec_vM q₀).2⟩
  refine ⟨hv₀_V₀, y, hy0, hy_within, hy_at, ?_, hy_lim⟩
  let q : ℝ → E3 := fun t ↦ pi3CLM (Pu (y t))
  have hy_eq : ∀ t ≤ (0 : ℝ), y t = vM (q t) + Ψ (vM (q t)) := fun t ht ↦ by
    obtain ⟨v, ⟨_, hv_rng⟩, hyt⟩ := hy_graph t ht
    obtain ⟨Kc, _, htr⟩ := htrich (α_t / 2) (half_pos hα_t) (half_lt_self hα_t)
    have hPuv : Pu v = v := htr.mem_range_projUnstable_iff.mp hv_rng
    have hPuyt : Pu (y t) = v := by rw [← hyt, map_add, hPuv, hPuΨ v, add_zero]
    rw [show vM (q t) = v by dsimp only [q, vM]; rw [hPuyt]; exact (hspec_inv v hPuv).symm, ← hyt]
  have hq0 : q 0 = q₀ := by
    dsimp only [q]; rw [hy0, map_add, (hspec_vM q₀).1, hPuΨ, add_zero, vMapCLM_apply]; rfl
  have hLq_cont : ContinuousOn (fun t ↦ lyapFun c d α β γ (q t)) (Iic 0) :=
    (show Continuous (lyapFun c d α β γ) by unfold lyapFun eigCoordPlus eigCoordMinus; fun_prop
      ).comp_continuousOn ((pi3CLM.comp Pu).continuous.comp_continuousOn fun t ht ↦
        (hy_within t ht).continuousWithinAt)
  have hstay : ∀ t ≤ (0 : ℝ), lyapFun c d α β γ (q t) < η_L ^ 2 := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t : ℝ | t ≤ 0 ∧ η_L ^ 2 ≤ lyapFun c d α β γ (q t)}
    have hS_bdd : BddAbove S := ⟨0, fun t ht ↦ ht.1⟩
    have hS_closed : IsClosed S := by
      rw [show S = Iic 0 ∩ (fun t ↦ lyapFun c d α β γ (q t)) ⁻¹' Ici (η_L ^ 2) by ext t; simp [S]]
      exact hLq_cont.preimage_isClosed_of_isClosed isClosed_Iic isClosed_Ici
    set t₁ : ℝ := sSup S
    have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hnot hS_bdd
    have ht₁_lt : t₁ < 0 := lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ by
      have hge := ht₁_mem.2; rw [h0, hq0] at hge; linarith
    have hlt_right : ∀ t ∈ Ioc t₁ 0, lyapFun c d α β γ (q t) < η_L ^ 2 := fun t ⟨ht1, ht0⟩ ↦ by
      by_contra hge; push Not at hge; linarith [le_csSup hS_bdd (show t ∈ S from ⟨ht0, hge⟩)]
    have hLq_t₁_eq : lyapFun c d α β γ (q t₁) = η_L ^ 2 := le_antisymm
      (le_of_tendsto ((hLq_cont.continuousAt (Iic_mem_nhds ht₁_lt)).tendsto.mono_left
        nhdsWithin_le_nhds) (by
          filter_upwards [Ioo_mem_nhdsGT ht₁_lt] with t ⟨ht1, ht0⟩
          exact (hlt_right t ⟨ht1, ht0.le⟩).le)) ht₁_mem.2
    have hL_deriv := hasDerivAt_lyapFun c d α β γ
      ((pi3CLM.comp Pu).hasFDerivAt.comp_hasDerivAt t₁ (hy_at t₁ ht₁_lt))
    have hD_pos : 0 < lyapGrad c d α β γ (q t₁) (pi3CLM (Pu (f (y t₁)))) := by
      have hg_bound : ‖g_err (q t₁)‖ ≤ ε_err * ‖q t₁‖ := by
        simpa [hg_err_0] using hη₁_ball (by
          simpa [Metric.mem_ball, dist_zero_right] using
            (hnorm_of_lyap (q t₁) hLq_t₁_eq.le).trans_le (min_le_left _ _))
      have hadd : lyapGrad c d α β γ (q t₁) (pi3CLM (Pu (f (y t₁)))) =
          lyapGrad c d α β γ (q t₁) (pi3CLM (linJacobian c d α β γ (vM (q t₁)))) +
            lyapGrad c d α β γ (q t₁) (g_err (q t₁)) := by
        rw [show pi3CLM (Pu (f (y t₁))) = pi3CLM (linJacobian c d α β γ (vM (q t₁))) + g_err (q t₁)
          by rw [hy_eq t₁ ht₁_lt.le]; dsimp only [g_err]; abel]
        dsimp only [lyapGrad, eigCoordPlus, eigCoordMinus]; simp only [Prod.fst_add, Prod.snd_add]
        ring
      rw [hadd]
      have hlin := lyapGrad_linear_lower (β := β) hc hd hα hγ hstrict (q t₁)
      have herr_abs := (abs_le.mp (hCg_le (q t₁) (g_err (q t₁)))).1
      have h1 : C_grad * ‖q t₁‖ * ‖g_err (q t₁)‖ ≤ (c₀ / 2) * lyapFun c d α β γ (q t₁) := by
        calc C_grad * ‖q t₁‖ * ‖g_err (q t₁)‖
            ≤ C_grad * ‖q t₁‖ * (ε_err * ‖q t₁‖) :=
              mul_le_mul_of_nonneg_left hg_bound (by positivity)
          _ = (c₀ / 2) * (k₁ * ‖q t₁‖ ^ 2) := by dsimp only [ε_err]; field_simp [hCg_pos.ne']
          _ ≤ (c₀ / 2) * lyapFun c d α β γ (q t₁) :=
              mul_le_mul_of_nonneg_left (hk₁_le (q t₁)) (by positivity)
      nlinarith [sq_pos_of_pos hη_L_pos, hLq_t₁_eq]
    have hD_le : lyapGrad c d α β γ (q t₁) (pi3CLM (Pu (f (y t₁)))) ≤ 0 :=
      le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hL_deriv).mono_left
        (nhdsWithin_mono t₁ fun t (ht : t ∈ Ioi t₁) ↦ ht.ne')) (by
        filter_upwards [Ioo_mem_nhdsGT ht₁_lt] with t ⟨ht1, ht0⟩
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg
          (by change lyapFun c d α β γ (q t) - lyapFun c d α β γ (q t₁) ≤ 0
              linarith [hlt_right t ⟨ht1, ht0.le⟩, hLq_t₁_eq])
          (sub_pos.mpr ht1).le)
    linarith
  intro t ht
  rw [hy_eq t ht]
  simpa [Metric.mem_ball, dist_zero_right] using hη₃_ball (by
    simpa [Metric.mem_ball, dist_zero_right] using
      (hnorm_of_lyap (q t) (hstay t ht).le).trans_le ((min_le_right _ _).trans (min_le_right _ _)))

end LyapunovConfinement

/-! ### 4. Main Local 3D Unstable Manifold Slice Theorem and Witness -/

section MainTheorem

private def clampReal (R t : ℝ) : ℝ := max (-R) (min R t)

private lemma clampReal_props {R : ℝ} (hR : 0 ≤ R) :
    Continuous (clampReal R) ∧ (∀ t, |clampReal R t| ≤ R) ∧ (∀ t, |t| ≤ R → clampReal R t = t) :=
  ⟨continuous_const.max (continuous_const.min continuous_id),
    fun t ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    fun t ht ↦ by
      have h := abs_le.mp ht; dsimp only [clampReal]; rw [min_eq_right h.2, max_eq_right h.1]⟩

private lemma exists_x_max_of_slope {p : E3 → E4} {x_star r₀ m u₁ : ℝ}
    (hx_neg : x_star < 0) (hp_cont : Continuous p)
    (hleft : ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (m * r₀), (p (x_star, w, z)).1 < u₁)
    (hright : ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (m * r₀), u₁ < (p (-x_star, w, z)).1)
    (hslope : ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (m * r₀),
      ∀ x₁ ∈ Icc x_star (-x_star), ∀ x₂ ∈ Icc x_star (-x_star),
        x₁ ≤ x₂ → (x₂ - x₁) / 2 ≤ (p (x₂, w, z)).1 - (p (x₁, w, z)).1) :
    ∃ x_max : ℝ × ℝ → ℝ,
      ContinuousOn x_max (Icc 0 r₀ ×ˢ Icc 0 (m * r₀)) ∧
      ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (m * r₀),
        x_star < x_max (w, z) ∧ x_max (w, z) < -x_star ∧ (p (x_max (w, z), w, z)).1 = u₁ := by
  let B : Set (ℝ × ℝ) := Icc 0 r₀ ×ˢ Icc 0 (m * r₀)
  have hroot_ex : ∀ wz ∈ B, ∃ x : ℝ, x_star < x ∧ x < -x_star ∧ (p (x, wz.1, wz.2)).1 = u₁ := by
    intro ⟨w, z⟩ ⟨hw, hz⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc (by linarith : x_star ≤ -x_star)
      (continuous_fst.comp (hp_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
      ⟨(hleft w hw z hz).le, (hright w hw z hz).le⟩
    change (p (x, w, z)).1 = u₁ at hx_eq
    exact ⟨x, lt_of_le_of_ne hx_mem.1 fun h ↦ by linarith [h ▸ hx_eq, hleft w hw z hz],
      lt_of_le_of_ne hx_mem.2 fun h ↦ by linarith [h ▸ hx_eq, hright w hw z hz], hx_eq⟩
  classical
  let x_max : ℝ × ℝ → ℝ := fun wz ↦ if h : wz ∈ B then Classical.choose (hroot_ex wz h) else 0
  have hx_max_spec : ∀ wz ∈ B,
      x_star < x_max wz ∧ x_max wz < -x_star ∧ (p (x_max wz, wz.1, wz.2)).1 = u₁ := fun wz hwz ↦ by
    simp only [x_max, hwz, ↓reduceDIte]; exact Classical.choose_spec (hroot_ex wz hwz)
  refine ⟨x_max, ?_, fun w hw z hz ↦ hx_max_spec (w, z) ⟨hw, hz⟩⟩
  rw [Metric.continuousOn_iff]; intro wz₂ hwz₂ ε hε
  have hx₂ := hx_max_spec wz₂ hwz₂
  have hcont_p1 : Continuous (fun wz : ℝ × ℝ ↦ (p (x_max wz₂, wz.1, wz.2)).1) :=
    continuous_fst.comp (hp_cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hcont_p1.continuousAt (x := wz₂)) (ε / 2) (half_pos hε)
  refine ⟨δ₁, hδ₁_pos, fun wz₁ hwz₁ hdist ↦ ?_⟩
  have hx₁ := hx_max_spec wz₁ hwz₁
  have hlip : |x_max wz₁ - x_max wz₂| ≤
      2 * |(p (x_max wz₂, wz₁.1, wz₁.2)).1 - (p (x_max wz₂, wz₂.1, wz₂.2)).1| := by
    rcases le_total (x_max wz₂) (x_max wz₁) with hle | hle
    · have hs := hslope wz₁.1 hwz₁.1 wz₁.2 hwz₁.2 (x_max wz₂) ⟨hx₂.1.le, hx₂.2.1.le⟩
        (x_max wz₁) ⟨hx₁.1.le, hx₁.2.1.le⟩ hle
      rw [hx₁.2.2, ← hx₂.2.2] at hs
      have ha := le_abs_self ((p (x_max wz₂, wz₂.1, wz₂.2)).1 - (p (x_max wz₂, wz₁.1, wz₁.2)).1)
      rw [abs_sub_comm] at ha; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · have hs := hslope wz₁.1 hwz₁.1 wz₁.2 hwz₁.2 (x_max wz₁) ⟨hx₁.1.le, hx₁.2.1.le⟩
        (x_max wz₂) ⟨hx₂.1.le, hx₂.2.1.le⟩ hle
      rw [hx₁.2.2, ← hx₂.2.2] at hs
      have ha := le_abs_self ((p (x_max wz₂, wz₁.1, wz₁.2)).1 - (p (x_max wz₂, wz₂.1, wz₂.2)).1)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
  have hsmall := hδ₁ hdist; rw [Real.dist_eq] at hsmall ⊢; linarith

private lemma exists_graph_box_slope {c d α β γ a u₁ η_L : ℝ} {V₀ : Set E4} {Ψ : E4 → E4}
    (hc : 0 < c) (hα : 0 < α) (hau : a < u₁) (hη_L_pos : 0 < η_L)
    (hV₀_open : IsOpen V₀) (h0V₀ : (0 : E4) ∈ V₀)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ V₀) (hΨ0 : Ψ 0 = 0)
    (hΨ_fd : HasFDerivAt Ψ (0 : E4 →L[ℝ] E4) 0) :
    let vM := vMapCLM c d α β γ
    let G₁ : E3 → ℝ := fun q ↦ (vM q + Ψ (vM q)).1
    let G₂ : E3 → ℝ := fun q ↦ (vM q + Ψ (vM q)).2.1
    ∃ ρ_box > (0 : ℝ),
      (∀ q : E3, ‖q‖ ≤ ρ_box → vM q ∈ V₀ ∧ lyapFun c d α β γ q < η_L ^ 2 ∧ a - u₁ < G₁ q) ∧
      (∀ w z : ℝ, |w| ≤ ρ_box → |z| ≤ ρ_box →
        ∀ x₁ ∈ Icc (-ρ_box) ρ_box, ∀ x₂ ∈ Icc (-ρ_box) ρ_box,
          x₁ ≤ x₂ → (x₂ - x₁) / 2 ≤ G₁ (x₂, w, z) - G₁ (x₁, w, z)) ∧
      G₁ (-ρ_box, 0, 0) < 0 ∧ 0 < G₁ (ρ_box, 0, 0) ∧ 0 < G₂ (-ρ_box, 0, 0) := by
  intro vM G₁ G₂
  have hgraph_cd : ContDiffAt ℝ 1 (fun q ↦ vM q + Ψ (vM q)) 0 :=
    vM.contDiff.contDiffAt.add
      (((show vM 0 = 0 from map_zero vM) ▸ hΨ_cd.contDiffAt (hV₀_open.mem_nhds h0V₀)).comp 0
        vM.contDiff.contDiffAt)
  have hG₁_cd : ContDiffAt ℝ 1 G₁ 0 := projX.contDiff.contDiffAt.comp 0 hgraph_cd
  have hG₁_0 : G₁ 0 = 0 := by simp [G₁, vM, hΨ0]
  have hG₂_0 : G₂ 0 = 0 := by simp [G₂, vM, hΨ0]
  have hgraph_fd : HasFDerivAt (fun q ↦ vM q + Ψ (vM q)) vM 0 := by
    have hΨ_vM : HasFDerivAt (fun q ↦ Ψ (vM q)) (0 : E3 →L[ℝ] E4) 0 := by
      have hc0 := (show HasFDerivAt Ψ (0 : E4 →L[ℝ] E4) (vM 0) by simpa [vM] using hΨ_fd).comp 0
        vM.hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at hc0
      exact hc0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hadd := vM.hasFDerivAt.add hΨ_vM
    rw [add_zero] at hadd
    exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hG₁_df_0 : fderiv ℝ G₁ 0 (1, 0, 0) = 1 := by
    have h : HasFDerivAt G₁ (projX.comp vM) 0 := projX.hasFDerivAt.comp 0 hgraph_fd
    rw [show projX.comp vM = proj3X from
      ContinuousLinearMap.ext fun q ↦ by simp [vM, vMapCLM_apply, projX, proj3X]] at h
    rw [h.fderiv]; rfl
  have hslope_nhds : {q : E3 | 1 / 2 ≤ fderiv ℝ G₁ q (1, 0, 0)} ∈ 𝓝 (0 : E3) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).continuous.continuousAt.comp
      (hG₁_cd.continuousAt_fderiv one_ne_zero)).preimage_mem_nhds
        (Ici_mem_nhds (by change (1 : ℝ) / 2 < fderiv ℝ G₁ 0 (1, 0, 0); rw [hG₁_df_0]; norm_num))
  have hG₁_diff_nhds : {q : E3 | DifferentiableAt ℝ G₁ q} ∈ 𝓝 (0 : E3) :=
    (hG₁_cd.eventually (by simp : (1 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono
      fun _ hq ↦ hq.differentiableAt one_ne_zero
  have hL_nhds : {q : E3 | lyapFun c d α β γ q < η_L ^ 2} ∈ 𝓝 (0 : E3) :=
    (show Continuous (lyapFun c d α β γ) by unfold lyapFun eigCoordPlus eigCoordMinus; fun_prop
      ).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp [lyapFun, eigCoordPlus, eigCoordMinus, sq_pos_of_pos hη_L_pos]))
  have hG₂_deriv : HasDerivAt (fun x : ℝ ↦ G₂ (x, 0, 0)) (mu1 c α / c ^ 2) 0 := by
    refine ((projY.hasFDerivAt.comp 0 hgraph_fd).comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))).congr_deriv
      ?_
    change (vM (1, 0, 0)).2.1 = mu1 c α / c ^ 2; rw [vMapCLM_apply]; ring
  obtain ⟨η₇, hη₇_pos, hη₇_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hG₂_deriv).eventually
      (Iio_mem_nhds (div_neg_of_neg_of_pos (mu_identities hc hα).1 (sq_pos_of_pos hc))))
  obtain ⟨η_all, hη_all_pos, hη_all_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hslope_nhds (Filter.inter_mem hG₁_diff_nhds
      (Filter.inter_mem ((hV₀_open.preimage vM.continuous).mem_nhds (x := (0 : E3))
        (by simpa [vM] using h0V₀))
        (Filter.inter_mem hL_nhds (hG₁_cd.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (a := a - u₁) (by rw [hG₁_0]; linarith)))))))
  set ρ_box : ℝ := min (η_all / 2) (η₇ / 2)
  have hρ_pos : 0 < ρ_box := lt_min (half_pos hη_all_pos) (half_pos hη₇_pos)
  have hbox_all : ∀ q : E3, ‖q‖ ≤ ρ_box →
      1 / 2 ≤ fderiv ℝ G₁ q (1, 0, 0) ∧ DifferentiableAt ℝ G₁ q ∧
      vM q ∈ V₀ ∧ lyapFun c d α β γ q < η_L ^ 2 ∧ a - u₁ < G₁ q := fun q hq ↦ by
    have h := hη_all_ball (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hq.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_all_pos)))
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hG₁_slope_box : ∀ w z : ℝ, |w| ≤ ρ_box → |z| ≤ ρ_box →
      ∀ x₁ ∈ Icc (-ρ_box) ρ_box, ∀ x₂ ∈ Icc (-ρ_box) ρ_box,
        x₁ ≤ x₂ → (x₂ - x₁) / 2 ≤ G₁ (x₂, w, z) - G₁ (x₁, w, z) := by
    intro w z hw hz x₁ hx₁ x₂ hx₂ hx12
    rcases eq_or_lt_of_le hx12 with rfl | hlt
    · simp
    · have hnorm_in : ∀ s ∈ Icc x₁ x₂, ‖(s, w, z)‖ ≤ ρ_box := fun s hs ↦ by
        simp only [Prod.norm_def, Real.norm_eq_abs]
        exact max_le (abs_le.mpr ⟨by linarith [hx₁.1, hs.1], by linarith [hx₂.2, hs.2]⟩)
          (max_le hw hz)
      have hderiv : ∀ s ∈ Icc x₁ x₂,
          HasDerivAt (fun t ↦ G₁ (t, w, z)) (fderiv ℝ G₁ (s, w, z) (1, 0, 0)) s := fun s hs ↦ by
        have h1 := (hbox_all (s, w, z) (hnorm_in s hs)).2.1.hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id' s).prodMk ((hasDerivAt_const s w).prodMk (hasDerivAt_const s z)))
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ G₁ (t, w, z))
        (fun s ↦ fderiv ℝ G₁ (s, w, z) (1, 0, 0)) hlt
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
      have hge := (hbox_all (ξ, w, z) (hnorm_in ξ (Ioo_subset_Icc_self hξ_mem))).1
      rw [hξ_eq, le_div_iff₀ (sub_pos.mpr hlt)] at hge; linarith
  have hG₁_left_neg : G₁ (-ρ_box, 0, 0) < 0 := by
    have h := hG₁_slope_box 0 0 (by simp [hρ_pos.le]) (by simp [hρ_pos.le])
      (-ρ_box) ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, by linarith⟩ (by linarith)
    rw [show G₁ (0, 0, 0) = 0 from hG₁_0] at h; linarith
  have hG₁_right_pos : 0 < G₁ (ρ_box, 0, 0) := by
    have h := hG₁_slope_box 0 0 (by simp [hρ_pos.le]) (by simp [hρ_pos.le])
      0 ⟨by linarith, by linarith⟩ ρ_box ⟨by linarith, le_rfl⟩ hρ_pos.le
    rw [show G₁ (0, 0, 0) = 0 from hG₁_0] at h; linarith
  have hG₂_left_pos : 0 < G₂ (-ρ_box, 0, 0) := by
    have hslope := hη₇_ball ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hρ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hη₇_pos), (neg_lt_zero.mpr hρ_pos).ne⟩
    change slope (fun x ↦ G₂ (x, 0, 0)) 0 (-ρ_box) < 0 at hslope
    rw [slope_def_field, show G₂ (0, 0, 0) = 0 from hG₂_0, sub_zero, sub_zero,
      div_neg_iff] at hslope
    rcases hslope with ⟨hpos, _⟩ | ⟨_, hpos⟩
    · exact hpos
    · linarith
  exact ⟨ρ_box, hρ_pos, fun q hq ↦ let ⟨_, _, h1, h2, h3⟩ := hbox_all q hq; ⟨h1, h2, h3⟩,
    hG₁_slope_box, hG₁_left_neg, hG₁_right_pos, hG₂_left_pos⟩

private lemma exists_slice_of_lyap_confinement
    {V : E4 → E4} {V₀ : Set E4} {Ψ : E4 → E4} {d c a u₁ δ α β γ η_L : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hau : a < u₁) (hα : 0 < α) (hη_L_pos : 0 < η_L)
    (hV₀_open : IsOpen V₀) (h0V₀ : (0 : E4) ∈ V₀) (hΨ_cd : ContDiffOn ℝ 1 Ψ V₀)
    (hΨ0 : Ψ 0 = 0) (hΨ_fd : HasFDerivAt Ψ (0 : E4 →L[ℝ] E4) 0)
    (hΨ_wz : ∀ ξ, (Ψ ξ).2.2.1 = 0 ∧ (Ψ ξ).2.2.2 = 0)
    (hconf : ∀ q₀ : E3, lyapFun c d α β γ q₀ < η_L ^ 2 →
      vMapCLM c d α β γ q₀ ∈ V₀ ∧
      ∃ y : ℝ → E4, y 0 = vMapCLM c d α β γ q₀ + Ψ (vMapCLM c d α β γ q₀) ∧
        (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (V ((u₁, u₁, 0, 0) + y t)) (Iic 0) t) ∧
        (∀ t < (0 : ℝ), HasDerivAt y (V ((u₁, u₁, 0, 0) + y t)) t) ∧
        (∀ t ≤ (0 : ℝ), ‖y t‖ < δ) ∧ Tendsto y atBot (𝓝 0)) :
    ∃ (p : E3 → E4) (x_max : ℝ × ℝ → ℝ) (x_star r₀ : ℝ),
      x_star < 0 ∧ 0 < r₀ ∧
      Continuous p ∧ ContinuousOn x_max (Icc 0 r₀ ×ˢ Icc 0 (huangWedgeSlope c d * r₀)) ∧
      (∀ x w z : ℝ, (p (x, w, z)).2.2.1 = w ∧ (p (x, w, z)).2.2.2 = z) ∧
      (a < (p (x_star, 0, 0)).1 ∧ (p (x_star, 0, 0)).1 < u₁ ∧ u₁ < (p (x_star, 0, 0)).2.1) ∧
      (∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (huangWedgeSlope c d * r₀),
        x_star < x_max (w, z) ∧ x_max (w, z) < -x_star ∧
        (p (x_max (w, z), w, z)).1 = u₁ ∧
        ∀ x₁ ∈ Icc x_star (-x_star), ∀ x₂ ∈ Icc x_star (-x_star),
          x₁ ≤ x₂ → (x₂ - x₁) / 2 ≤ (p (x₂, w, z)).1 - (p (x₁, w, z)).1) ∧
      (∀ x ∈ Icc x_star (-x_star), ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (huangWedgeSlope c d * r₀),
        a < (p (x, w, z)).1 ∧
        ∃ y : ℝ → E4,
          y 0 = p (x, w, z) ∧
          (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (V (y t)) (Iic 0) t) ∧
          (∀ t < (0 : ℝ), HasDerivAt y (V (y t)) t) ∧
          (∀ t ≤ (0 : ℝ), ‖y t - (u₁, u₁, 0, 0)‖ < δ) ∧
          Tendsto y atBot (𝓝 (u₁, u₁, 0, 0))) := by
  let E₁ : E4 := (u₁, u₁, 0, 0)
  let vM := vMapCLM c d α β γ
  let G₁ : E3 → ℝ := fun q ↦ (vM q + Ψ (vM q)).1
  let G₂ : E3 → ℝ := fun q ↦ (vM q + Ψ (vM q)).2.1
  obtain ⟨ρ_box, hρ_pos, hbox_all, hG₁_slope_box, hG₁_left_neg, hG₁_right_pos, hG₂_left_pos⟩ :=
    exists_graph_box_slope (d := d) (β := β) (γ := γ) hc hα hau hη_L_pos hV₀_open h0V₀ hΨ_cd hΨ0
      hΨ_fd
  obtain ⟨x_star, hx_star_def⟩ : ∃ x_star : ℝ, x_star = -ρ_box := ⟨-ρ_box, rfl⟩
  have hx_star_neg : x_star < 0 := hx_star_def ▸ neg_lt_zero.mpr hρ_pos
  have hneg_x_star : -x_star = ρ_box := by rw [hx_star_def]; ring
  have ⟨hcl_c, hcl_le, hcl_id⟩ := clampReal_props hρ_pos.le
  let cl : E3 → E3 := fun q ↦ (clampReal ρ_box q.1, clampReal ρ_box q.2.1, clampReal ρ_box q.2.2)
  have hcl_cont : Continuous cl :=
    (hcl_c.comp continuous_fst).prodMk ((hcl_c.comp (continuous_fst.comp continuous_snd)).prodMk
      (hcl_c.comp (continuous_snd.comp continuous_snd)))
  have hcl_norm : ∀ q : E3, ‖cl q‖ ≤ ρ_box := fun q ↦ by
    simp only [cl, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hcl_le _) (max_le (hcl_le _) (hcl_le _))
  have hcl_eq : ∀ q : E3, ‖q‖ ≤ ρ_box → cl q = q := fun q hq ↦ by
    have h1 : |q.1| ≤ ρ_box := by rw [← Real.norm_eq_abs]; exact (norm_fst_le q).trans hq
    have h2 : |q.2.1| ≤ ρ_box := by
      rw [← Real.norm_eq_abs]; exact ((norm_fst_le q.2).trans (norm_snd_le q)).trans hq
    have h3 : |q.2.2| ≤ ρ_box := by
      rw [← Real.norm_eq_abs]; exact ((norm_snd_le q.2).trans (norm_snd_le q)).trans hq
    exact Prod.ext (hcl_id _ h1) (Prod.ext (hcl_id _ h2) (hcl_id _ h3))
  obtain ⟨p, hp_def⟩ : ∃ p : E3 → E4, p = fun q ↦ E₁ + vM q + Ψ (vM (cl q)) := ⟨_, rfl⟩
  have hp_cont : Continuous p := by
    rw [hp_def]
    exact (continuous_const.add vM.continuous).add
      (hΨ_cd.continuousOn.comp_continuous (vM.continuous.comp hcl_cont)
        fun q ↦ (hbox_all (cl q) (hcl_norm q)).1)
  have hp_eq_box : ∀ q : E3, ‖q‖ ≤ ρ_box → p q = E₁ + (vM q + Ψ (vM q)) := fun q hq ↦ by
    rw [hp_def]; dsimp only; rw [hcl_eq q hq, add_assoc]
  have hp_wz : ∀ x w z : ℝ, (p (x, w, z)).2.2.1 = w ∧ (p (x, w, z)).2.2.2 = z := fun x w z ↦ by
    have ⟨hw, hz⟩ := hΨ_wz (vM (cl (x, w, z)))
    have hvm : (vM (x, w, z)).2.2.1 = w ∧ (vM (x, w, z)).2.2.2 = z := by
      simp [vM, vMapCLM_apply]
    rw [hp_def]
    simp only [E₁, Prod.snd_add, Prod.fst_add, hvm.1, hvm.2, hw, hz, zero_add, add_zero, and_self]
  have hnorm_xstar : ‖(x_star, (0 : ℝ), (0 : ℝ))‖ ≤ ρ_box := by
    rw [hx_star_def]; simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hρ_pos, hρ_pos.le]
  have hnorm_neg_xstar : ‖(-x_star, (0 : ℝ), (0 : ℝ))‖ ≤ ρ_box := by
    rw [hneg_x_star]; simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hρ_pos, hρ_pos.le]
  have hp_left0 : (p (x_star, 0, 0)).1 < u₁ := by
    rw [hp_eq_box _ hnorm_xstar, hx_star_def]
    change u₁ + G₁ (-ρ_box, 0, 0) < u₁; linarith
  have hp_right0 : u₁ < (p (-x_star, 0, 0)).1 := by
    rw [hp_eq_box _ hnorm_neg_xstar, hneg_x_star]
    change u₁ < u₁ + G₁ (ρ_box, 0, 0); linarith
  have hcl_left : Continuous (fun wz : ℝ × ℝ ↦ (p (x_star, wz.1, wz.2)).1) :=
    continuous_fst.comp (hp_cont.comp (continuous_const.prodMk continuous_id))
  have hcl_right : Continuous (fun wz : ℝ × ℝ ↦ (p (-x_star, wz.1, wz.2)).1) :=
    continuous_fst.comp (hp_cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨η₈, hη₈_pos, hη₈_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem
      ((hcl_left.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).preimage_mem_nhds (Iio_mem_nhds hp_left0))
      ((hcl_right.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).preimage_mem_nhds
        (Ioi_mem_nhds hp_right0)))
  set m : ℝ := huangWedgeSlope c d
  have hm_gt : 1 < m := one_lt_huangWedgeSlope hc hd
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = min (ρ_box / m) (η₈ / m) / 2 := ⟨_, rfl⟩
  have hr₀_pos : 0 < r₀ :=
    hr₀_def ▸ half_pos (lt_min (div_pos hρ_pos hm_pos) (div_pos hη₈_pos hm_pos))
  have hmr₀_le_ρ : m * r₀ ≤ ρ_box := by
    rw [hr₀_def]
    have h1 : m * (min (ρ_box / m) (η₈ / m) / 2) ≤ m * ((ρ_box / m) / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two) hm_pos.le
    rw [show m * ((ρ_box / m) / 2) = ρ_box / 2 by field_simp [hm_pos.ne']] at h1; linarith
  have hmr₀_lt_η₈ : m * r₀ < η₈ := by
    rw [hr₀_def]
    have h1 : m * (min (ρ_box / m) (η₈ / m) / 2) ≤ m * ((η₈ / m) / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
        hm_pos.le
    rw [show m * ((η₈ / m) / 2) = η₈ / 2 by field_simp [hm_pos.ne']] at h1; linarith
  have hr₀_lt_mr₀ : r₀ < m * r₀ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hm_gt hr₀_pos
  have hr₀_le_ρ : r₀ ≤ ρ_box := hr₀_lt_mr₀.le.trans hmr₀_le_ρ
  have hr₀_lt_η₈ : r₀ < η₈ := hr₀_lt_mr₀.trans hmr₀_lt_η₈
  have hbox_norm : ∀ x ∈ Icc x_star (-x_star), ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (m * r₀),
      ‖(x, w, z)‖ ≤ ρ_box := fun x hx w hw z hz ↦ by
    simp only [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨by linarith [hx.1, hx_star_def], by linarith [hx.2, hneg_x_star]⟩)
      (max_le (by rw [abs_of_nonneg hw.1]; exact hw.2.trans hr₀_le_ρ)
        (by rw [abs_of_nonneg hz.1]; exact hz.2.trans hmr₀_le_ρ))
  have hp_slope : ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (m * r₀),
      ∀ x₁ ∈ Icc x_star (-x_star), ∀ x₂ ∈ Icc x_star (-x_star),
        x₁ ≤ x₂ → (x₂ - x₁) / 2 ≤ (p (x₂, w, z)).1 - (p (x₁, w, z)).1 := by
    intro w hw z hz x₁ hx₁ x₂ hx₂ hx12
    rw [hp_eq_box (x₁, w, z) (hbox_norm x₁ hx₁ w hw z hz),
      hp_eq_box (x₂, w, z) (hbox_norm x₂ hx₂ w hw z hz)]
    change (x₂ - x₁) / 2 ≤ (u₁ + G₁ (x₂, w, z)) - (u₁ + G₁ (x₁, w, z))
    linarith [hG₁_slope_box w z (by rw [abs_of_nonneg hw.1]; exact hw.2.trans hr₀_le_ρ)
      (by rw [abs_of_nonneg hz.1]; exact hz.2.trans hmr₀_le_ρ) x₁
      ⟨by linarith [hx₁.1, hx_star_def], by linarith [hx₁.2, hneg_x_star]⟩
      x₂ ⟨by linarith [hx₂.1, hx_star_def], by linarith [hx₂.2, hneg_x_star]⟩ hx12]
  have hη₈_mem : ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (m * r₀),
      (p (x_star, w, z)).1 < u₁ ∧ u₁ < (p (-x_star, w, z)).1 := fun w hw z hz ↦
    hη₈_ball (show (w, z) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η₈ by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hw.1, abs_of_nonneg hz.1]
      exact max_lt (hw.2.trans_lt hr₀_lt_η₈) (hz.2.trans_lt hmr₀_lt_η₈))
  obtain ⟨x_max, hx_max_cont, hx_max_spec⟩ := exists_x_max_of_slope hx_star_neg hp_cont
    (fun w hw z hz ↦ (hη₈_mem w hw z hz).1) (fun w hw z hz ↦ (hη₈_mem w hw z hz).2) hp_slope
  refine ⟨p, x_max, x_star, r₀, hx_star_neg, hr₀_pos, hp_cont, hx_max_cont, hp_wz, ?_, ?_, ?_⟩
  · rw [hp_eq_box _ hnorm_xstar, hx_star_def]
    exact ⟨by
        change a < u₁ + G₁ (-ρ_box, 0, 0)
        linarith [(hbox_all (-ρ_box, 0, 0) (hx_star_def ▸ hnorm_xstar)).2.2],
      by change u₁ + G₁ (-ρ_box, 0, 0) < u₁; linarith,
      by change u₁ < u₁ + G₂ (-ρ_box, 0, 0); linarith⟩
  · intro w hw z hz
    have hs := hx_max_spec w hw z hz
    exact ⟨hs.1, hs.2.1, hs.2.2, hp_slope w hw z hz⟩
  · intro x hx w hw z hz
    have hnorm := hbox_norm x hx w hw z hz
    have hall := hbox_all (x, w, z) hnorm
    refine ⟨by rw [hp_eq_box _ hnorm]; change a < u₁ + G₁ (x, w, z); linarith [hall.2.2], ?_⟩
    obtain ⟨_, y₀, hy₀0, hy₀_within, hy₀_at, hy₀_norm, hy₀_lim⟩ := hconf (x, w, z) hall.2.1
    exact ⟨fun t ↦ E₁ + y₀ t, by dsimp only; rw [hp_eq_box _ hnorm, hy₀0],
      fun t ht ↦ (hy₀_within t ht).const_add E₁,
      fun t ht ↦ (hy₀_at t ht).const_add E₁,
      fun t ht ↦ by dsimp only [E₁]; simpa only [add_sub_cancel_left] using hy₀_norm t ht,
      by simpa only [add_zero] using tendsto_const_nhds.add hy₀_lim⟩

/-- **Local 3D unstable manifold parametrization at `(u₁, u₁, 0, 0)` for supercritical speed**:
given a vector field `V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ` agreeing with
`ODE.travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d` on an open neighborhood
`U` of `E₁ = (u₁, u₁, 0, 0)` with `0 < d`, `0 < c`, `a < u₁`, `F₁ (u₁, 0) = 0`,
`deriv (fun u ↦ F₁ (u, 0)) u₁ < 0`, `0 < g (u₁, 0)`, and `4 * d * g (u₁, 0) < c ^ 2`, for every
target radius `0 < δ` there exist a continuous parametrization `p : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ`,
a negative coordinate `x_* < 0`, and a cutoff `0 < r₀` such that:
1. `(p (x, w, z)).2.2.1 = w` and `(p (x, w, z)).2.2.2 = z` everywhere;
2. `a < (p (x_*, 0, 0)).1`, `(p (x_*, 0, 0)).1 < u₁`, and `u₁ < (p (x_*, 0, 0)).2.1`;
3. on `[x_*, -x_*] × [0, r₀] × [0, huangWedgeSlope c d * r₀]`, `x ↦ (p (x, w, z)).1` has
   slope `≥ 1 / 2` (so `(p (x₂, w, z)).1 - (p (x₁, w, z)).1 ≥ (x₂ - x₁) / 2` for `x₁ ≤ x₂`),
   and for every `(w, z) ∈ [0, r₀] × [0, huangWedgeSlope c d * r₀]` there is a continuous root
   `x_max : ℝ × ℝ → ℝ` with `x_* < x_max (w, z) < -x_*` and `(p (x_max (w, z), w, z)).1 = u₁`;
4. for every `(x, w, z) ∈ [x_*, -x_*] × [0, r₀] × [0, huangWedgeSlope c d * r₀]`,
   `a < (p (x, w, z)).1` and there exists a backward trajectory `y : ℝ → ℝ × ℝ × ℝ × ℝ` of `V`
   with `y 0 = p (x, w, z)`, `∀ t ≤ 0, HasDerivWithinAt y (V (y t)) (Iic 0) t`,
   `∀ t < 0, HasDerivAt y (V (y t)) t`, `∀ t ≤ 0, ‖y t - (u₁, u₁, 0, 0)‖ < δ`,
   and `Tendsto y atBot (𝓝 (u₁, u₁, 0, 0))`. -/
theorem exists_huangWedge_unstableManifold_slice
    {F₁ g : ℝ × ℝ → ℝ} {V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ × ℝ)}
    {d c a u₁ δ : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hau : a < u₁) (hδ : 0 < δ)
    (hU_open : IsOpen U) (hE₁_mem : (u₁, u₁, 0, 0) ∈ U)
    (hV_eq : ∀ q ∈ U,
      V q = travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d q)
    (hF₁_cd : ContDiffAt ℝ 1 F₁ (u₁, 0)) (hg_cd : ContDiffAt ℝ 1 g (u₁, 0))
    (hF₁_zero : F₁ (u₁, 0) = 0) (hF₁_deriv : deriv (fun u ↦ F₁ (u, 0)) u₁ < 0)
    (hg_pos : 0 < g (u₁, 0)) (hg_speed_strict : 4 * d * g (u₁, 0) < c ^ 2) :
    ∃ (p : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ) (x_max : ℝ × ℝ → ℝ) (x_star r₀ : ℝ),
      x_star < 0 ∧ 0 < r₀ ∧
      Continuous p ∧ ContinuousOn x_max (Icc 0 r₀ ×ˢ Icc 0 (huangWedgeSlope c d * r₀)) ∧
      (∀ x w z : ℝ, (p (x, w, z)).2.2.1 = w ∧ (p (x, w, z)).2.2.2 = z) ∧
      (a < (p (x_star, 0, 0)).1 ∧ (p (x_star, 0, 0)).1 < u₁ ∧ u₁ < (p (x_star, 0, 0)).2.1) ∧
      (∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (huangWedgeSlope c d * r₀),
        x_star < x_max (w, z) ∧ x_max (w, z) < -x_star ∧
        (p (x_max (w, z), w, z)).1 = u₁ ∧
        ∀ x₁ ∈ Icc x_star (-x_star), ∀ x₂ ∈ Icc x_star (-x_star),
          x₁ ≤ x₂ → (x₂ - x₁) / 2 ≤ (p (x₂, w, z)).1 - (p (x₁, w, z)).1) ∧
      (∀ x ∈ Icc x_star (-x_star), ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (huangWedgeSlope c d * r₀),
        a < (p (x, w, z)).1 ∧
        ∃ y : ℝ → ℝ × ℝ × ℝ × ℝ,
          y 0 = p (x, w, z) ∧
          (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (V (y t)) (Iic 0) t) ∧
          (∀ t < (0 : ℝ), HasDerivAt y (V (y t)) t) ∧
          (∀ t ≤ (0 : ℝ), ‖y t - (u₁, u₁, 0, 0)‖ < δ) ∧
          Tendsto y atBot (𝓝 (u₁, u₁, 0, 0))) := by
  set α := -deriv (fun u ↦ F₁ (u, 0)) u₁
  set β := fderiv ℝ F₁ (u₁, 0) (0, 1)
  set γ := g (u₁, 0)
  have hα : 0 < α := neg_pos.mpr hF₁_deriv
  obtain ⟨hf0, hf_cd, hf_fd⟩ := shifted_field_reg hU_open hE₁_mem hV_eq hF₁_cd hg_cd hF₁_zero
  obtain ⟨Pc, Ps, Pu, Kh, α_t, _, hα_t, htrich_f, _, V₀, r, Ψ,
    hV₀_open, h0V₀, _, hΨ_cd, hΨ0, hΨ_fd, hPuΨ, _, hback⟩ :=
    exists_localUnstableManifold_of_contDiffAt (k := 1) le_rfl hf_cd hf0
  have htrich : ∀ s : ℝ, 0 < s → s < α_t → ∃ Kc : ℝ, 0 < Kc ∧
      Dynamics.HasExponentialTrichotomy (linJacobian c d α β γ) Pc Ps Pu Kc Kh s α_t := by
    simpa only [hf_fd.fderiv] using htrich_f
  have hΨ_wz : ∀ ξ, (Ψ ξ).2.2.1 = 0 ∧ (Ψ ξ).2.2.2 = 0 :=
    fun ξ ↦ (spectral_corollaries hc hd hα hg_pos hg_speed_strict hα_t htrich).2.1 (Ψ ξ) (hPuΨ ξ)
  obtain ⟨η_L, hη_L_pos, hconf⟩ :=
    exists_lyap_confinement hc hd hα hg_pos hg_speed_strict hδ hf0 hf_fd hα_t htrich
      hV₀_open h0V₀ hΨ0 hΨ_fd hPuΨ fun v hv ↦ by
        obtain ⟨y, hy0, h1, h2, h3, h4, h5, _⟩ := hback v hv; exact ⟨y, hy0, h1, h2, h3, h4, h5⟩
  exact exists_slice_of_lyap_confinement hd hc hau hα hη_L_pos hV₀_open h0V₀ hΨ_cd hΨ0 hΨ_fd
    hΨ_wz hconf

private theorem exists_huangWedge_unstableManifold_slice_witness :
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * (1 - p.1) - p.1 * p.2
    let g : ℝ × ℝ → ℝ := fun p ↦ p.1 - 1 / 2
    let V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ :=
      travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) 3 1
    ∃ (p : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ) (x_max : ℝ × ℝ → ℝ) (x_star r₀ : ℝ),
      x_star < 0 ∧ 0 < r₀ ∧ Continuous p ∧
      (∀ x w z : ℝ, (p (x, w, z)).2.2.1 = w ∧ (p (x, w, z)).2.2.2 = z) ∧
      (0 < (p (x_star, 0, 0)).1 ∧ (p (x_star, 0, 0)).1 < 1 ∧ 1 < (p (x_star, 0, 0)).2.1) ∧
      (∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (huangWedgeSlope 3 1 * r₀),
        x_star < x_max (w, z) ∧ x_max (w, z) < -x_star ∧
        (p (x_max (w, z), w, z)).1 = 1) ∧
      (∀ x ∈ Icc x_star (-x_star), ∀ w ∈ Icc 0 r₀, ∀ z ∈ Icc 0 (huangWedgeSlope 3 1 * r₀),
        ∃ y : ℝ → ℝ × ℝ × ℝ × ℝ,
          y 0 = p (x, w, z) ∧
          (∀ t < (0 : ℝ), HasDerivAt y (V (y t)) t) ∧
          (∀ t ≤ (0 : ℝ), ‖y t - (1, 1, 0, 0)‖ < 1 / 2) ∧
          Tendsto y atBot (𝓝 (1, 1, 0, 0))) := by
  intro F₁ g V
  have hF₁_cd : ContDiffAt ℝ 1 F₁ (1, 0) :=
    ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).sub
      (contDiff_fst.mul contDiff_snd)).contDiffAt
  have hg_cd : ContDiffAt ℝ 1 g (1, 0) := (contDiff_fst.sub contDiff_const).contDiffAt
  have hderiv : deriv (fun u : ℝ ↦ F₁ (u, 0)) 1 < 0 := by
    have hd : HasDerivAt (fun u : ℝ ↦ u * (1 - u) - u * 0) (-1) 1 := by
      refine (((hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
        (hasDerivAt_id (1 : ℝ)))).sub ((hasDerivAt_id (1 : ℝ)).mul
          (hasDerivAt_const (1 : ℝ) (0 : ℝ)))).congr_deriv ?_; simp
    change deriv (fun u : ℝ ↦ u * (1 - u) - u * 0) 1 < 0; rw [hd.deriv]; norm_num
  obtain ⟨p, x_max, x_star, r₀, hx, hr₀, hp_cont, _, hp_wz, hp_left, hslice, htrajs⟩ :=
    exists_huangWedge_unstableManifold_slice (U := Set.univ) (d := 1) (c := 3) (a := 0)
      (u₁ := 1) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isOpen_univ trivial (fun _ _ ↦ rfl) hF₁_cd hg_cd (by norm_num [F₁]) hderiv
      (by norm_num [g]) (by norm_num [g])
  exact ⟨p, x_max, x_star, r₀, hx, hr₀, hp_cont, hp_wz, hp_left,
    fun w hw z hz ↦ let ⟨h1, h2, h3, _⟩ := hslice w hw z hz; ⟨h1, h2, h3⟩,
    fun x hx' w hw z hz ↦ let ⟨_, y, hy0, _, hy_at, hnorm, hlim⟩ := htrajs x hx' w hw z hz
      ⟨y, hy0, hy_at, hnorm, hlim⟩⟩

end MainTheorem

end PaperLib.ODE
