module

public import PaperLib.Dynamics.PlanarCenter.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Connected.Basic

/-!
# Linearization Invariants and Skew-Symmetric Linear Normal Form at a Planar Center

At a non-degenerate planar center `p ∈ Ω` of a `C¹` vector field `X : ℝ × ℝ → ℝ × ℝ` on an open
set `Ω ⊆ ℝ × ℝ`, the Jacobian `DX(p)` necessarily has strictly positive determinant
`det DX(p) > 0` and vanishing trace `tr DX(p) = 0`, and is linearly conjugate to the canonical
skew-symmetric rotation generator `(u, v) ↦ (ω v, -ω u)` with `ω = √(det DX(p)) > 0`.

- **Hyperbolic saddle obstruction (`det DX(p) < 0`)**: diagonalizing `DX(p)` into real stable and
  unstable coordinates `(u, v)` with eigenvalues `μ₁ < 0 < μ₂`, any trajectory starting on the
  transverse segment `{u = ε / 2, |v| ≤ ε}` exits the box `[-ε, ε]²` strictly through `|v| = ε`;
  connectedness of `[-ε, ε]` prevents every nearby orbit from closing up.
- **Lyapunov trace obstruction (`tr DX(p) ≠ 0`, `det DX(p) > 0`)**: the symmetric positive-definite
  quadratic form `Q_P(x, y) = (c x - a y)² + (d x - b y)² + Δ(x² + y²)` satisfies
  `Aᵀ P + P A = 2 τ Δ I₂`, making `t ↦ Q_P(γ(t))` strictly monotone along non-equilibrium orbits
  near `p` and excluding closed trajectories.
- **Skew-symmetric linear normal form**: when `tr DX(p) = 0` and `Δ = det DX(p) > 0`, the linear
  automorphism `L(u, v) = (u, (a u + b v) / ω)` (`ω = √Δ`) conjugates `DX(p)` to
  `(u, v) ↦ (ω v, -ω u)`.

## Main declarations

- `Dynamics.planarJacobianDet_pos_of_isNonDegeneratePlanarCenter`: `0 < planarJacobianDet X p`
  at any non-degenerate planar center of a `C¹` vector field `X` on an open set `Ω`.
- `Dynamics.planarTrace_eq_zero_of_isNonDegeneratePlanarCenter`: `planarTrace X p = 0` at any
  non-degenerate planar center of a `C¹` vector field `X` on an open set `Ω`.
- `Dynamics.exists_linearEquiv_rotational_of_isNonDegeneratePlanarCenter`: linear conjugacy of a
  non-degenerate planar center `(X, p)` to a translated and linearly normalized vector field `X_lin`
  with `X_lin (0, 0) = 0` and `fderiv ℝ X_lin (0, 0) q = (ω * q.2, -ω * q.1)` (`ω > 0`).
- `Dynamics.not_isNonDegeneratePlanarCenter_trace_one`: sharpness witness showing
  `(x, y) ↦ (x + y, -x + y)` (`det = 2 > 0`, `tr = 2 ≠ 0`) is not a planar center.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace Dynamics

/-! ### 1. Translation to the Origin and Linear Conjugacy Helpers -/

section TranslationAndLinearPushforward

private noncomputable def translateOriginHomeo (p : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := q - p
  invFun w := p + w
  left_inv q := add_sub_cancel p q
  right_inv w := add_sub_cancel_left p w
  continuous_toFun := continuous_id.sub continuous_const
  continuous_invFun := continuous_const.add continuous_id

private lemma isNonDegeneratePlanarCenter_comp_add {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hc : IsNonDegeneratePlanarCenter X Ω p) :
    IsNonDegeneratePlanarCenter (fun w ↦ X (p + w)) {w | p + w ∈ Ω} (0, 0) ∧
      planarJacobianDet (fun w ↦ X (p + w)) (0, 0) = planarJacobianDet X p ∧
      planarTrace (fun w ↦ X (p + w)) (0, 0) = planarTrace X p := by
  let h := (translateOriginHomeo p).toOpenPartialHomeomorph
  have hh_an : IsAnalyticDiffeomorph h :=
    ⟨fun _ _ ↦ analyticAt_id.sub analyticAt_const, fun _ _ ↦ analyticAt_const.add analyticAt_id⟩
  have hpush : ∀ q : ℝ × ℝ, fderiv ℝ h q (X q) = X (p + h q) := fun q ↦ by
    have hd : HasFDerivAt h (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
      (hasFDerivAt_id (𝕜 := ℝ) (x := q)).sub_const p
    rw [hd.fderiv]; simp [h, translateOriginHomeo]
  have hp0 : h p = (0, 0) := sub_self p
  have hX_diffp : DifferentiableAt ℝ X p := by
    by_contra hnd
    have h0 := fderiv_zero_of_not_differentiableAt hnd
    have hdet := hc.2.2
    rw [planarJacobianDet_def, h0] at hdet
    simp at hdet
  have hY_fderiv : fderiv ℝ (fun w ↦ X (p + w)) (0, 0) = fderiv ℝ X p := by
    have hadd : HasFDerivAt (fun w : ℝ × ℝ ↦ p + w) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) :=
      (hasFDerivAt_id (𝕜 := ℝ) (x := ((0 : ℝ), (0 : ℝ)))).const_add p
    have hp0_add : p + ((0 : ℝ), (0 : ℝ)) = p := add_zero p
    have hdX : HasFDerivAt X (fderiv ℝ X p) (p + ((0 : ℝ), (0 : ℝ))) := by
      rw [hp0_add]; exact hX_diffp.hasFDerivAt
    have hcomp := hdX.comp ((0 : ℝ), (0 : ℝ)) hadd
    rw [ContinuousLinearMap.comp_id] at hcomp
    change fderiv ℝ (X ∘ HAdd.hAdd p) (0, 0) = fderiv ℝ X p
    exact hcomp.fderiv
  have hdet : planarJacobianDet (fun w ↦ X (p + w)) (0, 0) = planarJacobianDet X p := by
    rw [planarJacobianDet_def, planarJacobianDet_def, hY_fderiv]
  have htr : planarTrace (fun w ↦ X (p + w)) (0, 0) = planarTrace X p := by
    rw [planarTrace_def, planarTrace_def, hY_fderiv]
  obtain ⟨hpΩ, hsing, V, hVΩ, hVopen, hpV, hper⟩ := hc.1
  have hp_add0 : p + ((0 : ℝ), (0 : ℝ)) = p := add_zero p
  refine ⟨⟨⟨by change p + (0, 0) ∈ Ω; rw [hp_add0]; exact hpΩ,
    by change X (p + (0, 0)) = 0; rw [hp_add0]; exact hsing,
    (translateOriginHomeo p).symm ⁻¹' V, fun w hw ↦ hVΩ hw,
    (translateOriginHomeo p).symm.continuous.isOpen_preimage V hVopen,
    by change p + (0, 0) ∈ V; rw [hp_add0]; exact hpV, fun r hr ↦ ?_⟩,
    ⟨by change X (p + (0, 0)) = 0; rw [hp_add0]; exact hsing, by rw [hdet]; exact hc.2.2⟩⟩,
    hdet, htr⟩
  obtain ⟨δ, hδ_curve, hδ_surr⟩ := hper (p + r) ⟨hr.1, fun h0 ↦ hr.2 (by
    have h1 := congrArg (fun z ↦ z - p) h0
    simp only [add_sub_cancel_left, sub_self] at h1
    exact h1)⟩
  refine ⟨fun t ↦ h (δ t),
    ⟨by change h (δ 0) = r; rw [hδ_curve.1]; simp [h, translateOriginHomeo],
     fun t ↦ by simpa [h, translateOriginHomeo] using hδ_curve.2.1 t,
     fun t ↦ ?_⟩, ?_⟩
  · have hd := (hh_an.1 (δ t) (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hδ_curve.2.2 t)
    rwa [hpush (δ t)] at hd
  · have hsurr' := h.isPeriodicOrbitSurrounding_comp hδ_curve.continuous hδ_surr (subset_univ _)
    rwa [hp0] at hsurr'

private noncomputable def linearEquivOfRows (r₁₁ r₁₂ r₂₁ r₂₂ : ℝ)
    (hdet : r₁₁ * r₂₂ - r₁₂ * r₂₁ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  have hdet' : r₂₂ * r₁₁ - r₁₂ * r₂₁ ≠ 0 := fun h ↦ hdet (by linear_combination h)
  have hdet'' : r₁₁ * r₂₂ - r₂₁ * r₁₂ ≠ 0 := fun h ↦ hdet (by linear_combination h)
  have hdet''' : r₂₂ * r₁₁ - r₂₁ * r₁₂ ≠ 0 := fun h ↦ hdet (by linear_combination h)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ (r₁₁ * q.1 + r₁₂ * q.2, r₂₁ * q.1 + r₂₂ * q.2)
      invFun := fun w ↦
        ((r₂₂ * w.1 - r₁₂ * w.2) / (r₁₁ * r₂₂ - r₁₂ * r₂₁),
         (-r₂₁ * w.1 + r₁₁ * w.2) / (r₁₁ * r₂₂ - r₁₂ * r₂₁))
      map_add' := fun q₁ q₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun c q ↦ by ext <;> simp <;> ring
      left_inv := fun q ↦ by
        ext <;> dsimp
        · field_simp [hdet]; ring
        · field_simp [hdet'']; ring
      right_inv := fun w ↦ by
        ext <;> dsimp
        · field_simp [hdet']; ring
        · field_simp [hdet''']; ring }

private lemma isNonDegeneratePlanarCenter_linearConj {Y : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (hc : IsNonDegeneratePlanarCenter Y Ω (0, 0)) :
    let Z : ℝ × ℝ → ℝ × ℝ := fun w ↦ L (Y (L.symm w))
    IsNonDegeneratePlanarCenter Z (L.symm ⁻¹' Ω) (0, 0) ∧
      fderiv ℝ Z (0, 0) = L.toContinuousLinearMap.comp
        ((fderiv ℝ Y (0, 0)).comp L.symm.toContinuousLinearMap) := by
  intro Z
  let h := L.toHomeomorph.toOpenPartialHomeomorph
  have hh_an : IsAnalyticDiffeomorph h := isAnalyticDiffeomorph_continuousLinearEquiv L
  have hpush : ∀ q : ℝ × ℝ, fderiv ℝ h q (Y q) = Z (h q) := fun q ↦ by
    have hd : HasFDerivAt h L.toContinuousLinearMap q := L.hasFDerivAt
    rw [hd.fderiv]; simp [h, Z]
  obtain ⟨h0Ω, hsing, V, hVΩ, hVopen, h0V, hper⟩ := hc.1
  have hL0 : L (0, 0) = (0, 0) := map_zero L
  have hLsymm0 : L.symm (0, 0) = (0, 0) := map_zero L.symm
  have hY0 : Y (0, 0) = (0, 0) := hsing
  have hZ0 : Z (0, 0) = (0, 0) := by dsimp [Z]; rw [hLsymm0, hY0, hL0]
  have hY_diff : DifferentiableAt ℝ Y (0, 0) := by
    by_contra hnd
    have h0 := fderiv_zero_of_not_differentiableAt hnd
    have hd := hc.2.2
    rw [planarJacobianDet_def, h0] at hd
    simp at hd
  have hZ_fderiv : fderiv ℝ Z (0, 0) =
      L.toContinuousLinearMap.comp ((fderiv ℝ Y (0, 0)).comp L.symm.toContinuousLinearMap) := by
    have hdY : HasFDerivAt Y (fderiv ℝ Y (0, 0)) (L.symm (0, 0)) := by
      rw [hLsymm0]; exact hY_diff.hasFDerivAt
    have h1 := hdY.comp (0, 0) L.symm.hasFDerivAt
    change HasFDerivAt (fun w ↦ Y (L.symm w))
      ((fderiv ℝ Y (0, 0)).comp L.symm.toContinuousLinearMap) (0, 0) at h1
    exact (L.hasFDerivAt.comp (0, 0) h1).fderiv
  have hdet_eq : planarJacobianDet Z (0, 0) = planarJacobianDet Y (0, 0) := by
    have hconj := hh_an.planarJacobianDet_eq_of_conj (Y := Z) (p₁ := (0, 0))
      (fun r _ ↦ hpush r) (mem_univ _) hsing
    simpa [h, hL0] using hconj
  refine ⟨⟨⟨by change L.symm (0, 0) ∈ Ω; rw [hLsymm0]; exact h0Ω, hZ0,
    L.symm ⁻¹' V, fun w hw ↦ hVΩ hw,
    L.symm.continuous.isOpen_preimage V hVopen,
    by change L.symm (0, 0) ∈ V; rw [hLsymm0]; exact h0V, fun r hr ↦ ?_⟩,
    ⟨hZ0, by rw [hdet_eq]; exact hc.2.2⟩⟩, hZ_fderiv⟩
  obtain ⟨δ, hδ_curve, hδ_surr⟩ := hper (L.symm r) ⟨hr.1, fun h0 ↦ hr.2 (by
    have h1 := congrArg L h0; rw [L.apply_symm_apply, hL0] at h1; exact h1)⟩
  refine ⟨fun t ↦ h (δ t),
    ⟨by change h (δ 0) = r; rw [hδ_curve.1]; simp [h],
     fun t ↦ by simpa [h] using hδ_curve.2.1 t,
     fun t ↦ ?_⟩, ?_⟩
  · have hd := (hh_an.1 (δ t) (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hδ_curve.2.2 t)
    rwa [hpush (δ t)] at hd
  · have hsurr' := h.isPeriodicOrbitSurrounding_comp hδ_curve.continuous hδ_surr (subset_univ _)
    have hh0 : h (0, 0) = (0, 0) := hL0
    rwa [hh0] at hsurr'

end TranslationAndLinearPushforward

/-! ### 2. Hyperbolic Saddle Obstruction (`det DX(p) < 0`) -/

section SaddleObstruction

private lemma exists_saddle_diagonalizer {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hdet : (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0) :
    ∃ (μ₁ μ₂ : ℝ) (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      μ₁ < 0 ∧ 0 < μ₂ ∧
      ∀ w : ℝ × ℝ, L (A (L.symm w)) = (μ₁ * w.1, μ₂ * w.2) := by
  set a : ℝ := (A (1, 0)).1
  set b : ℝ := (A (0, 1)).1
  set c : ℝ := (A (1, 0)).2
  set d : ℝ := (A (0, 1)).2
  have hA_apply : ∀ q : ℝ × ℝ, A q = (a * q.1 + b * q.2, c * q.1 + d * q.2) := fun q ↦ by
    have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hq, map_add, map_smul, map_smul]
    ext <;> simp [a, b, c, d] <;> ring
  set D : ℝ := (a + d) ^ 2 - 4 * (a * d - b * c)
  have hD_pos : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (a + d)]
  set sD : ℝ := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD_pos
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hD_pos.le
  set lam₁ : ℝ := ((a + d) - sD) / 2
  set lam₂ : ℝ := ((a + d) + sD) / 2
  have hlam_mul : lam₁ * lam₂ = a * d - b * c := by
    dsimp [lam₁, lam₂]; nlinarith [hsD_sq, show D = (a + d) ^ 2 - 4 * (a * d - b * c) from rfl]
  have hlam₁_neg : lam₁ < 0 := by
    by_contra hge; push Not at hge
    have hlam₂_pos : 0 < lam₂ := by dsimp [lam₁, lam₂] at hge ⊢; linarith
    nlinarith
  have hlam₂_pos : 0 < lam₂ := by
    by_contra hle; push Not at hle
    nlinarith
  have hchar₁ : lam₁ ^ 2 - (a + d) * lam₁ + (a * d - b * c) = 0 := by
    dsimp [lam₁]; nlinarith [hsD_sq, show D = (a + d) ^ 2 - 4 * (a * d - b * c) from rfl]
  have hchar₂ : lam₂ ^ 2 - (a + d) * lam₂ + (a * d - b * c) = 0 := by
    dsimp [lam₂]; nlinarith [hsD_sq, show D = (a + d) ^ 2 - 4 * (a * d - b * c) from rfl]
  by_cases hb : b = 0
  · have had_neg : a * d < 0 := by rw [hb] at hdet; linarith
    have had_ne : a - d ≠ 0 := by
      intro h; rw [sub_eq_zero.mp h] at had_neg; nlinarith [sq_nonneg d]
    have hda_ne : d - a ≠ 0 := fun h ↦ had_ne (by linear_combination -h)
    by_cases ha : a < 0
    · have hd : 0 < d := by nlinarith
      have hdet_ad : (a - d) * (d - a) - 0 * c ≠ 0 := by
        rw [zero_mul, sub_zero]; exact mul_ne_zero had_ne hda_ne
      let L := linearEquivOfRows (a - d) 0 c (d - a) hdet_ad
      refine ⟨a, d, L, ha, hd, fun w ↦ ?_⟩
      ext
      · dsimp [L, linearEquivOfRows]; rw [hA_apply]; dsimp
        simp only [hb, zero_mul, sub_zero, add_zero]
        field_simp [had_ne, hda_ne]
      · dsimp [L, linearEquivOfRows]; rw [hA_apply]; dsimp
        simp only [hb, zero_mul, sub_zero, add_zero]
        field_simp [had_ne, hda_ne]; ring
    · push Not at ha
      have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ by rw [← h] at had_neg; simp at had_neg
      have hd_neg : d < 0 := by nlinarith
      have hdet_da : c * 0 - (d - a) * (a - d) ≠ 0 := by
        rw [mul_zero, zero_sub, neg_ne_zero]; exact mul_ne_zero hda_ne had_ne
      let L := linearEquivOfRows c (d - a) (a - d) 0 hdet_da
      refine ⟨d, a, L, hd_neg, ha_pos, fun w ↦ ?_⟩
      ext
      · dsimp [L, linearEquivOfRows]; rw [hA_apply]; dsimp
        simp only [hb, zero_mul, mul_zero, add_zero]
        field_simp [had_ne, hda_ne]; ring
      · dsimp [L, linearEquivOfRows]; rw [hA_apply]; dsimp
        simp only [hb, zero_mul, mul_zero, add_zero]
        field_simp [had_ne, hda_ne]; ring
  · have hdet_L : (lam₁ - d) * b - b * (lam₂ - d) ≠ 0 := by
      have : (lam₁ - d) * b - b * (lam₂ - d) = -b * sD := by dsimp [lam₁, lam₂]; ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hb) hsD_pos.ne'
    let L := linearEquivOfRows (lam₁ - d) b (lam₂ - d) b hdet_L
    refine ⟨lam₁, lam₂, L, hlam₁_neg, hlam₂_pos, fun w ↦ ?_⟩
    ext
    · dsimp [L, linearEquivOfRows]; rw [hA_apply]; dsimp
      dsimp [lam₁, lam₂]
      field_simp [hsD_pos.ne', hb]
      ring_nf
      field_simp [hsD_pos.ne']
      linear_combination (w.1 - w.2) * hsD_sq
    · dsimp [L, linearEquivOfRows]; rw [hA_apply]; dsimp
      dsimp [lam₁, lam₂]
      field_simp [hsD_pos.ne', hb]
      ring_nf
      field_simp [hsD_pos.ne']
      linear_combination (w.1 - w.2) * hsD_sq

private lemma exists_uniform_lipschitz_along_curve {Z : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hZ_c1 : ContDiffOn ℝ 1 Z Ω) {γ : ℝ → ℝ × ℝ} (hγ_cont : Continuous γ)
    (hγ_mem : ∀ t, γ t ∈ Ω) {T_end : ℝ} (hT : 0 ≤ T_end) :
    ∃ r_tube > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T_end,
      LipschitzOnWith K Z (ball (γ t) r_tube) := by
  have hloc : ∀ t : Icc 0 T_end,
      ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K Z (ball (γ t.val) r) := by
    intro t
    obtain ⟨K, s, hs_nhds, hLip⟩ :=
      (hZ_c1.contDiffAt (hΩ.mem_nhds (hγ_mem t.val))).exists_lipschitzOnWith
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hs_nhds
    exact ⟨K, r, hr, hLip.mono hball⟩
  choose K_loc r_loc hr_pos hLip_loc using hloc
  let U_cov : Icc 0 T_end → Set (Icc 0 T_end) :=
    fun t ↦ {s : Icc 0 T_end | γ s.val ∈ ball (γ t.val) (r_loc t / 2)}
  have hU_open : ∀ t : Icc 0 T_end, IsOpen (U_cov t) := fun t ↦
    isOpen_ball.preimage (hγ_cont.comp continuous_subtypeVal)
  have hU_mem : ∀ t : Icc 0 T_end, t ∈ U_cov t := fun t ↦ mem_ball_self (half_pos (hr_pos t))
  obtain ⟨t_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover U_cov hU_open
    fun t _ ↦ mem_iUnion.mpr ⟨t, hU_mem t⟩
  let r_tube : ℝ := t_fin.inf' (by
    rcases t_fin.eq_empty_or_nonempty with hemp | hne
    · have h0 : (⟨0, ⟨le_rfl, hT⟩⟩ : Icc 0 T_end) ∈ (univ : Set (Icc 0 T_end)) := mem_univ _
      have := ht_cov h0; simp [hemp] at this
    · exact hne) fun t ↦ r_loc t / 2
  have hr_tube : 0 < r_tube := by
    rw [Finset.lt_inf'_iff]; intro t _; exact half_pos (hr_pos t)
  let K_max : ℝ≥0 := t_fin.sup K_loc
  refine ⟨r_tube, hr_tube, K_max, fun t ht ↦ ?_⟩
  have hmem_cov := ht_cov (mem_univ (⟨t, ht⟩ : Icc 0 T_end))
  simp only [mem_iUnion, exists_prop] at hmem_cov
  obtain ⟨tᵢ, htᵢ_fin, htᵢ_ball⟩ := hmem_cov
  have hsub : ball (γ t) r_tube ⊆ ball (γ tᵢ.val) (r_loc tᵢ) := fun q hq ↦ by
    have h1 := mem_ball.mp hq
    have h2 : dist (γ t) (γ tᵢ.val) < r_loc tᵢ / 2 := htᵢ_ball
    have h3 : r_tube ≤ r_loc tᵢ / 2 := Finset.inf'_le _ htᵢ_fin
    rw [mem_ball]; linarith [dist_triangle q (γ t) (γ tᵢ.val)]
  exact (hLip_loc tᵢ).mono hsub |>.weaken (Finset.le_sup htᵢ_fin)

private lemma saddle_y_no_sign_flip {Z : ℝ × ℝ → ℝ × ℝ} {μ₁ μ₂ m ε σ t₀ : ℝ}
    (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) (hm : 0 < m) (hm_le₂ : m ≤ μ₂)
    (hrem_box : ∀ w : ℝ × ℝ, |w.1| ≤ ε → |w.2| ≤ ε →
      |(Z w).1 - μ₁ * w.1| ≤ (m / 4) * max |w.1| |w.2| ∧
      |(Z w).2 - μ₂ * w.2| ≤ (m / 4) * max |w.1| |w.2|)
    {γ : ℝ → ℝ × ℝ} (hγ_cont : Continuous γ)
    (hγ_deriv : ∀ s, HasDerivAt γ (Z (γ s)) s)
    (hstay_le : ∀ t ∈ Icc 0 t₀, max |(γ t).1| |(γ t).2| ≤ ε)
    (hvt₀ : σ * (γ t₀).2 = ε) :
    ∀ t ∈ Icc 0 t₀, -ε < σ * (γ t).2 := by
  intro t ht
  by_contra hle; push Not at hle
  have hy_opp_eq : σ * (γ t).2 = -ε := by
    have hmax_t := (le_max_right _ _).trans (hstay_le t ht)
    have hneg : -ε ≤ σ * (γ t).2 := by
      have := abs_le.mp hmax_t
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> linarith
    linarith
  have ht_lt_t₀ : t < t₀ := lt_of_le_of_ne ht.2 fun h ↦ by rw [h, hvt₀] at hy_opp_eq; linarith
  set φ : ℝ → ℝ := fun s ↦ σ * (γ s).2
  let S_y := {s ∈ Icc t t₀ | -ε / 2 ≤ φ s}
  have hSy_ne : S_y.Nonempty := ⟨t₀, ⟨ht_lt_t₀.le, le_rfl⟩, by dsimp [φ]; linarith⟩
  have hSy_bdd : BddBelow S_y := ⟨t, fun _ h ↦ h.1.1⟩
  set s₁ := sInf S_y
  have hs₁_mem : s₁ ∈ Icc t t₀ :=
    ⟨le_csInf hSy_ne fun _ h ↦ h.1.1,
     csInf_le hSy_bdd ⟨⟨ht_lt_t₀.le, le_rfl⟩, by dsimp [φ]; linarith⟩⟩
  have hφ_cont : Continuous φ := continuous_const.mul hγ_cont.snd
  have hφs₁_ge : -ε / 2 ≤ φ s₁ :=
    (isClosed_le continuous_const hφ_cont).closure_subset_iff.mpr (fun _ (h : _ ∈ S_y) ↦ h.2)
      (csInf_mem_closure hSy_ne hSy_bdd)
  have ht_lt_s₁ : t < s₁ :=
    lt_of_le_of_ne hs₁_mem.1 fun h ↦ by
      dsimp [φ] at hφs₁_ge; rw [← h, hy_opp_eq] at hφs₁_ge; linarith
  have hφ_deriv : ∀ s ∈ Icc t s₁, HasDerivAt φ (σ * (Z (γ s)).2) s := fun s _ ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).const_mul σ
  have hφ_neg : ∀ s ∈ Ioo t s₁, σ * (Z (γ s)).2 < 0 := by
    intro s hs
    have hφs_le : φ s ≤ -ε / 2 := by
      by_contra hgt; push Not at hgt
      have : s₁ ≤ s := csInf_le hSy_bdd ⟨⟨hs.1.le, hs.2.le.trans hs₁_mem.2⟩, hgt.le⟩
      linarith [hs.2]
    have hmax_s := hstay_le s ⟨ht.1.trans hs.1.le, hs.2.le.trans hs₁_mem.2⟩
    obtain ⟨_, hr2⟩ := hrem_box (γ s) ((le_max_left _ _).trans hmax_s)
      ((le_max_right _ _).trans hmax_s)
    have h2 := abs_le.mp hr2
    dsimp [φ] at hφs_le
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hφs_le ⊢ <;> nlinarith
  have hφ_anti : AntitoneOn φ (Icc t s₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t s₁) hφ_cont.continuousOn
      (fun s hs ↦
        (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [interior_Icc] at hs
        rw [(hφ_deriv s hs').deriv]; exact (hφ_neg s hs).le
  have hφ_le_t : φ s₁ ≤ φ t := hφ_anti ⟨le_rfl, ht_lt_s₁.le⟩ ⟨ht_lt_s₁.le, le_rfl⟩ ht_lt_s₁.le
  have hφt : φ t = -ε := hy_opp_eq
  linarith

private lemma exit_sign_isOpen {Z : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {μ₁ μ₂ m ε u₀ : ℝ} {γ_fam : ∀ v₀ ∈ Icc (-ε) ε, ℝ → ℝ × ℝ}
    {tExit : ∀ v₀ ∈ Icc (-ε) ε, ℝ}
    (hΩ : IsOpen Ω) (hZ_c1 : ContDiffOn ℝ 1 Z Ω)
    (hε : 0 < ε) (hm : 0 < m) (hm_le₂ : m ≤ μ₂)
    (hrem_box : ∀ p : ℝ × ℝ, |p.1| ≤ ε → |p.2| ≤ ε →
      |(Z p).1 - μ₁ * p.1| ≤ m / 4 * max |p.1| |p.2| ∧
      |(Z p).2 - μ₂ * p.2| ≤ m / 4 * max |p.1| |p.2|)
    (hγ_curve : ∀ v₀ (hv₀ : v₀ ∈ Icc (-ε) ε),
      IsPlanarIntegralCurveIn Z Ω (u₀, v₀) (γ_fam v₀ hv₀))
    (htExit_props : ∀ v₀ (hv₀ : v₀ ∈ Icc (-ε) ε),
      0 ≤ tExit v₀ hv₀ ∧
      (∀ t ∈ Icc 0 (tExit v₀ hv₀), max |(γ_fam v₀ hv₀ t).1| |(γ_fam v₀ hv₀ t).2| ≤ ε) ∧
      (∀ t ∈ Icc 0 (tExit v₀ hv₀), |(γ_fam v₀ hv₀ t).1| < ε) ∧
      |(γ_fam v₀ hv₀ (tExit v₀ hv₀)).2| = ε)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsOpen {v : Icc (-ε) ε | (γ_fam v.val v.property (tExit v.val v.property)).2 = σ * ε} := by
  rw [isOpen_iff_eventually]
  intro v hv
  change (γ_fam v.val v.property (tExit v.val v.property)).2 = σ * ε at hv
  set t₀ := tExit v.val v.property
  obtain ⟨ht₀_nn, hstay_le, hx_lt_Icc, _⟩ := htExit_props v.val v.property
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> ring
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hy_deriv_pos : 0 < σ * (Z (γ_fam v.val v.property t₀)).2 := by
    have hmax := hstay_le t₀ ⟨ht₀_nn, le_rfl⟩
    obtain ⟨_, hr2⟩ := hrem_box (γ_fam v.val v.property t₀) ((le_max_left _ _).trans hmax)
      ((le_max_right _ _).trans hmax)
    rw [hv] at hr2
    have hmax_val : max |(γ_fam v.val v.property t₀).1| |σ * ε| = ε := by
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos hε]
      exact max_eq_right (hx_lt_Icc t₀ ⟨ht₀_nn, le_rfl⟩).le
    rw [hmax_val] at hr2
    have h2 := abs_le.mp hr2
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at h2 ⊢ <;> nlinarith
  have hd_y : HasDerivAt (fun t ↦ σ * (γ_fam v.val v.property t).2)
      (σ * (Z (γ_fam v.val v.property t₀)).2) t₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀
      ((hγ_curve v.val v.property).2.2 t₀)).const_mul σ
  have hslope_ev := (hasDerivAt_iff_tendsto_slope.mp hd_y).eventually
    (Ioi_mem_nhds (half_lt_self hy_deriv_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hslope_ev
  obtain ⟨δ_t, hδ_t, hgt_t_raw⟩ := hslope_ev
  have hgt_t : ∀ t ∈ ball t₀ δ_t \ {t₀},
      σ * (Z (γ_fam v.val v.property t₀)).2 / 2 <
        slope (fun s ↦ σ * (γ_fam v.val v.property s).2) t₀ t :=
    fun t ht ↦ hgt_t_raw t ht.1 ht.2
  obtain ⟨t_mx, ht_mx, hmax_mx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_isMaxOn
    ⟨0, ⟨le_rfl, ht₀_nn⟩⟩ ((hγ_curve v.val v.property).continuous.fst.abs.continuousOn)
  set M_x : ℝ := |(γ_fam v.val v.property t_mx).1|
  have hMx_lt : M_x < ε := hx_lt_Icc t_mx ht_mx
  have hy_opp_Icc : ∀ t ∈ Icc 0 t₀, -ε < σ * (γ_fam v.val v.property t).2 :=
    saddle_y_no_sign_flip hε hσ hm hm_le₂ hrem_box (hγ_curve v.val v.property).continuous
      (hγ_curve v.val v.property).2.2 hstay_le (by rw [hv]; ring_nf; rw [hσ_sq, one_mul])
  obtain ⟨t_my, ht_my, hmin_my⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_isMinOn
    ⟨0, ⟨le_rfl, ht₀_nn⟩⟩
    (((continuous_const (y := σ)).mul (hγ_curve v.val v.property).continuous.snd).continuousOn)
  set M_y : ℝ := -(σ * (γ_fam v.val v.property t_my).2)
  have hMy_lt : M_y < ε := by dsimp [M_y]; linarith [hy_opp_Icc t_my ht_my]
  have hcont_x : ContinuousAt (fun t ↦ |(γ_fam v.val v.property t).1|) t₀ :=
    (hγ_curve v.val v.property).continuous.fst.abs.continuousAt
  have hcont_y : ContinuousAt (fun t ↦ σ * (γ_fam v.val v.property t).2) t₀ :=
    ((continuous_const (y := σ)).mul (hγ_curve v.val v.property).continuous.snd).continuousAt
  obtain ⟨δ_x, hδ_x, hx_nhds⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont_x.eventually (Iio_mem_nhds (show |(γ_fam v.val v.property t₀).1| < (M_x + ε) / 2 by
      have hle : |(γ_fam v.val v.property t₀).1| ≤ M_x := hmax_mx ⟨ht₀_nn, le_rfl⟩
      linarith [hMx_lt])))
  obtain ⟨δ_y, hδ_y, hy_nhds⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont_y.eventually (Ioi_mem_nhds (show -(M_y + ε) / 2 < σ * (γ_fam v.val v.property t₀).2 by
      have hvt₀ : σ * (γ_fam v.val v.property t₀).2 = ε := by
        rw [hv]; ring_nf; rw [hσ_sq, one_mul]
      have hMy_ge : -ε ≤ M_y := by
        have h1 := abs_le.mp ((le_max_right _ _).trans (hstay_le t_my ht_my))
        dsimp [M_y]
        rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> linarith
      rw [hvt₀]; linarith [hε, hMy_ge])))
  set δ_s : ℝ := min (δ_t / 2) (min (δ_x / 2) (δ_y / 2))
  have hδ_s : 0 < δ_s := lt_min (half_pos hδ_t) (lt_min (half_pos hδ_x) (half_pos hδ_y))
  have hδs_le_t : δ_s ≤ δ_t / 2 := min_le_left _ _
  have hδs_le_x : δ_s ≤ δ_x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_le_y : δ_s ≤ δ_y / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set t₁ : ℝ := t₀ + δ_s
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₁_ball : t₁ ∈ ball t₀ δ_t \ {t₀} := ⟨mem_ball.mpr (by
    dsimp [t₁]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_s]
    exact hδs_le_t.trans_lt (half_lt_self hδ_t)),
    by simp [t₁, hδ_s.ne']⟩
  have hslope := hgt_t t₁ ht₁_ball
  rw [slope_def_field] at hslope
  have hslope_mul := (lt_div_iff₀ (show 0 < t₁ - t₀ by dsimp [t₁]; linarith)).mp hslope
  have hvt₀ : σ * (γ_fam v.val v.property t₀).2 = ε := by rw [hv]; ring_nf; rw [hσ_sq, one_mul]
  set η₁ : ℝ := (σ * (Z (γ_fam v.val v.property t₀)).2 / 2) * δ_s
  have hη₁ : 0 < η₁ := by positivity
  have hy_t₁_gt : ε + η₁ < σ * (γ_fam v.val v.property t₁).2 := by
    have hsub : t₁ - t₀ = δ_s := by ring
    rw [hsub] at hslope_mul
    dsimp [η₁]; linarith
  have hx_Icc_t₁ : ∀ t ∈ Icc 0 t₁, |(γ_fam v.val v.property t).1| ≤ (M_x + ε) / 2 := by
    intro t ht
    rcases le_or_gt t t₀ with hle | hgt
    · exact (hmax_mx ⟨ht.1, hle⟩).trans (by linarith)
    · exact (hx_nhds t (mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.2]))).le
  have hy_Icc_t₁ : ∀ t ∈ Icc 0 t₁, -(M_y + ε) / 2 ≤ σ * (γ_fam v.val v.property t).2 := by
    intro t ht
    rcases le_or_gt t t₀ with hle | hgt
    · have := hmin_my ⟨ht.1, hle⟩; dsimp [M_y] at *; linarith
    · exact (hy_nhds t (mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.2]))).le
  obtain ⟨r_tube, hr_tube, K_lip, hLip_tube⟩ := exists_uniform_lipschitz_along_curve
    hΩ hZ_c1 (hγ_curve v.val v.property).continuous (hγ_curve v.val v.property).2.1 ht₁_pos.le
  set η : ℝ := min (r_tube / 2) (min ((ε - M_x) / 4) (min ((ε - M_y) / 4) (η₁ / 2)))
  have hη : 0 < η := lt_min (half_pos hr_tube)
    (lt_min (by linarith) (lt_min (by linarith) (half_pos hη₁)))
  set r_v : ℝ := η * Real.exp (-((K_lip : ℝ) * t₁))
  have hr_v : 0 < r_v := by positivity
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨r_v, hr_v, fun w hw_ball ↦ ?_⟩
  change (γ_fam w.val w.property (tExit w.val w.property)).2 = σ * ε
  have hw_dist : dist (γ_fam w.val w.property 0) (γ_fam v.val v.property 0) ≤ r_v := by
    rw [dist_eq_norm, (hγ_curve w.val w.property).1, (hγ_curve v.val v.property).1,
      Prod.mk_sub_mk, sub_self, Prod.norm_def, Real.norm_eq_abs, abs_zero, Real.norm_eq_abs,
      max_eq_right (abs_nonneg _)]
    exact
      (by simpa [Subtype.dist_eq, Real.dist_eq] using mem_ball.mp hw_ball :
        |w.val - v.val| < r_v).le
  have hgronwall_tube :
      ∀ t ∈ Icc 0 t₁, dist (γ_fam w.val w.property t) (γ_fam v.val v.property t) < r_tube := by
    intro t ht
    by_contra hge; push Not at hge
    let S_g := {s ∈ Icc 0 t | r_tube ≤ dist (γ_fam w.val w.property s) (γ_fam v.val v.property s)}
    have hdiff_cont :
        Continuous (fun s ↦ dist (γ_fam w.val w.property s) (γ_fam v.val v.property s)) :=
      (hγ_curve w.val w.property).continuous.dist (hγ_curve v.val v.property).continuous
    have hSg_closed : IsClosed S_g :=
      isClosed_Icc.inter (isClosed_le continuous_const hdiff_cont)
    have hSg_ne : S_g.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hge⟩
    have hSg_bdd : BddBelow S_g := ⟨0, fun _ h ↦ h.1.1⟩
    have hs_g_in : sInf S_g ∈ S_g := hSg_closed.csInf_mem hSg_ne hSg_bdd
    set s_g := sInf S_g
    have hgr := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ ↦ Z) (s := fun s ↦ ball (γ_fam v.val v.property s) r_tube)
      (fun s hs ↦ hLip_tube s ⟨hs.1, hs.2.le.trans (hs_g_in.1.2.trans ht.2)⟩)
      (hγ_curve w.val w.property).continuous.continuousOn
      (fun s _ ↦ ((hγ_curve w.val w.property).2.2 s).hasDerivWithinAt)
      (fun s hs ↦ mem_ball.mpr (by
        by_contra hlt; push Not at hlt
        exact (not_lt.mpr (csInf_le hSg_bdd ⟨⟨hs.1, hs.2.le.trans hs_g_in.1.2⟩, hlt⟩)) hs.2))
      (hγ_curve v.val v.property).continuous.continuousOn
      (fun s _ ↦ ((hγ_curve v.val v.property).2.2 s).hasDerivWithinAt)
      (fun s _ ↦ mem_ball_self hr_tube) hw_dist s_g ⟨hs_g_in.1.1, le_rfl⟩
    rw [sub_zero] at hgr
    have hbound_η : r_v * Real.exp ((K_lip : ℝ) * s_g) ≤ η := by
      dsimp [r_v]
      have hexp : Real.exp (-((K_lip : ℝ) * t₁)) * Real.exp ((K_lip : ℝ) * s_g) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have : s_g ≤ t₁ := hs_g_in.1.2.trans ht.2
        nlinarith [K_lip.coe_nonneg]
      calc η * Real.exp (-((K_lip : ℝ) * t₁)) * Real.exp ((K_lip : ℝ) * s_g)
          = η * (Real.exp (-((K_lip : ℝ) * t₁)) * Real.exp ((K_lip : ℝ) * s_g)) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hexp hη.le
        _ = η := mul_one η
    have : dist (γ_fam w.val w.property s_g) (γ_fam v.val v.property s_g) < r_tube :=
      (hgr.trans hbound_η).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_tube))
    linarith [hs_g_in.2]
  have hgronwall :
      ∀ t ∈ Icc 0 t₁, dist (γ_fam w.val w.property t) (γ_fam v.val v.property t) ≤ η := by
    intro t ht
    have hgr := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ ↦ Z) (s := fun s ↦ ball (γ_fam v.val v.property s) r_tube)
      (fun s hs ↦ hLip_tube s ⟨hs.1, hs.2.le.trans ht.2⟩)
      (hγ_curve w.val w.property).continuous.continuousOn
      (fun s _ ↦ ((hγ_curve w.val w.property).2.2 s).hasDerivWithinAt)
      (fun s hs ↦ mem_ball.mpr (hgronwall_tube s ⟨hs.1, hs.2.le.trans ht.2⟩))
      (hγ_curve v.val v.property).continuous.continuousOn
      (fun s _ ↦ ((hγ_curve v.val v.property).2.2 s).hasDerivWithinAt)
      (fun s _ ↦ mem_ball_self hr_tube) hw_dist t ⟨ht.1, le_rfl⟩
    rw [sub_zero] at hgr
    have hexp : Real.exp (-((K_lip : ℝ) * t₁)) * Real.exp ((K_lip : ℝ) * t) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [K_lip.coe_nonneg, ht.2]
    refine hgr.trans ?_
    calc r_v * Real.exp ((K_lip : ℝ) * t)
        = η * (Real.exp (-((K_lip : ℝ) * t₁)) * Real.exp ((K_lip : ℝ) * t)) := by
          dsimp [r_v]; ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hexp hη.le
      _ = η := mul_one η
  have hη_le_x : η ≤ (ε - M_x) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_y : η ≤ (ε - M_y) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_le_η₁ : η ≤ η₁ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htExit_w_lt : tExit w.val w.property < t₁ := by
    have hy_w_t₁ : ε < σ * (γ_fam w.val w.property t₁).2 := by
      have hdist_y : |(γ_fam w.val w.property t₁).2 - (γ_fam v.val v.property t₁).2| ≤ η := by
        have h := hgronwall t₁ ⟨ht₁_pos.le, le_rfl⟩
        rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
        exact (le_max_right _ _).trans h
      obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hdist_y
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hy_t₁_gt ⊢ <;> linarith
    have hmax_w_t₁ : ε < max |(γ_fam w.val w.property t₁).1| |(γ_fam w.val w.property t₁).2| :=
      lt_of_lt_of_le hy_w_t₁ <| by
        rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
        · exact (le_abs_self _).trans (le_max_right _ _)
        · exact (neg_le_abs _).trans (le_max_right _ _)
    by_contra hle; push Not at hle
    have hstay_w := (htExit_props w.val w.property).2.1 t₁ ⟨ht₁_pos.le, hle⟩
    linarith
  have hw_y_gt_neg : -ε < σ * (γ_fam w.val w.property (tExit w.val w.property)).2 := by
    have hw_mem : tExit w.val w.property ∈ Icc 0 t₁ :=
      ⟨(htExit_props w.val w.property).1, htExit_w_lt.le⟩
    have hdist_y :
        |(γ_fam w.val w.property (tExit w.val w.property)).2 -
          (γ_fam v.val v.property (tExit w.val w.property)).2| ≤ η := by
      have h := hgronwall (tExit w.val w.property) hw_mem
      rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
      exact (le_max_right _ _).trans h
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hdist_y
    have hy_v := hy_Icc_t₁ (tExit w.val w.property) hw_mem
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hy_v ⊢ <;> linarith
  rcases eq_or_eq_neg_of_abs_eq (htExit_props w.val w.property).2.2.2 with hpos_eq | hneg_eq
  · rcases hσ with rfl | rfl
    · simpa using hpos_eq
    · exfalso; rw [hpos_eq] at hw_y_gt_neg; linarith
  · rcases hσ with rfl | rfl
    · exfalso; rw [hneg_eq] at hw_y_gt_neg; linarith
    · simpa using hneg_eq

private lemma not_isPlanarCenter_diagonal_saddle {Z : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {μ₁ μ₂ : ℝ} (hΩ : IsOpen Ω) (hZ_c1 : ContDiffOn ℝ 1 Z Ω)
    (hZ0 : Z (0, 0) = (0, 0)) (hμ₁ : μ₁ < 0) (hμ₂ : 0 < μ₂)
    (hDZ : ∀ w : ℝ × ℝ, fderiv ℝ Z (0, 0) w = (μ₁ * w.1, μ₂ * w.2)) :
    ¬ IsPlanarCenter Z Ω (0, 0) := by
  rintro ⟨_, _, V, hVΩ, hVopen, h0V, hper⟩
  set m : ℝ := min (-μ₁) μ₂
  have hm : 0 < m := lt_min (neg_pos.mpr hμ₁) hμ₂
  have hm_le₁ : m ≤ -μ₁ := min_le_left _ _
  have hm_le₂ : m ≤ μ₂ := min_le_right _ _
  have hZ_diff0 : DifferentiableAt ℝ Z (0, 0) :=
    (hZ_c1.contDiffAt (hΩ.mem_nhds (hVΩ h0V))).differentiableAt one_ne_zero
  have hrem := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hZ_diff0.hasFDerivAt).def
    (by positivity : 0 < m / 4)
  rw [Metric.eventually_nhds_iff_ball] at hrem
  obtain ⟨δ₁, hδ₁, hrem_ball⟩ := hrem
  obtain ⟨δ₂, hδ₂, hV_ball⟩ := Metric.isOpen_iff.mp hVopen (0, 0) h0V
  set ε : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hε : 0 < ε := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hbox_ball₁ : ∀ w : ℝ × ℝ, |w.1| ≤ ε → |w.2| ≤ ε → w ∈ ball ((0, 0) : ℝ × ℝ) δ₁ :=
    fun w hw1 hw2 ↦ mem_ball_zero_iff.mpr <| by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le hw1 hw2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
  have hbox_V : ∀ w : ℝ × ℝ, |w.1| ≤ ε → |w.2| ≤ ε → w ∈ V :=
    fun w hw1 hw2 ↦ hV_ball <| mem_ball_zero_iff.mpr <| by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le hw1 hw2).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂))
  have hrem_box : ∀ w : ℝ × ℝ, |w.1| ≤ ε → |w.2| ≤ ε →
      |(Z w).1 - μ₁ * w.1| ≤ (m / 4) * max |w.1| |w.2| ∧
      |(Z w).2 - μ₂ * w.2| ≤ (m / 4) * max |w.1| |w.2| := fun w hw1 hw2 ↦ by
    have hb := hrem_ball w (hbox_ball₁ w hw1 hw2)
    rw [show ((0, 0) : ℝ × ℝ) + w = w from zero_add w, hZ0, hDZ w,
      Prod.norm_def, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub] at hb
    dsimp at hb
    simp only [sub_zero] at hb
    exact ⟨(le_max_left _ _).trans hb, (le_max_right _ _).trans hb⟩
  set u₀ : ℝ := ε / 2
  have hu₀_pos : 0 < u₀ := half_pos hε
  have hcurve : ∀ v₀ ∈ Icc (-ε) ε, ∃ γ : ℝ → ℝ × ℝ,
      IsPlanarIntegralCurveIn Z Ω (u₀, v₀) γ ∧ ∃ T > 0, Function.Periodic γ T := fun v₀ hv₀ ↦ by
    obtain ⟨γ, hγ_curve, hγ_surr⟩ := hper (u₀, v₀)
      ⟨hbox_V (u₀, v₀)
          (by change |ε / 2| ≤ ε; rw [abs_of_pos (half_pos hε)]; linarith) (abs_le.mpr hv₀),
       fun h0 ↦ hu₀_pos.ne' (congrArg Prod.fst h0)⟩
    exact ⟨γ, hγ_curve, hγ_surr.1⟩
  choose γ_fam hγ_curve hγ_per using hcurve
  have hexit_exists : ∀ v₀ (hv₀ : v₀ ∈ Icc (-ε) ε),
      ∃ t : ℝ, 0 ≤ t ∧ ε < max |(γ_fam v₀ hv₀ t).1| |(γ_fam v₀ hv₀ t).2| := by
    intro v₀ hv₀
    by_contra hstay; push Not at hstay
    set γ := γ_fam v₀ hv₀
    obtain ⟨T, hT_pos, hT_per⟩ := hγ_per v₀ hv₀
    let W : ℝ → ℝ := fun t ↦ (γ t).2 ^ 2 - (γ t).1 ^ 2
    have hW_deriv : ∀ t ≥ 0, HasDerivAt W
        (2 * (γ t).2 * (Z (γ t)).2 - 2 * (γ t).1 * (Z (γ t)).1) t := fun t _ ↦ by
      have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hγ_curve v₀ hv₀).2.2 t)
      have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hγ_curve v₀ hv₀).2.2 t)
      have hd1sq : HasDerivAt (fun s ↦ (γ s).1 ^ 2) (2 * (γ t).1 * (Z (γ t)).1) t :=
        (hd1.pow 2).congr_deriv (by dsimp; ring)
      have hd2sq : HasDerivAt (fun s ↦ (γ s).2 ^ 2) (2 * (γ t).2 * (Z (γ t)).2) t :=
        (hd2.pow 2).congr_deriv (by dsimp; ring)
      exact (hd2sq.sub hd1sq).congr_deriv (by ring)
    have hW_pos : ∀ t ≥ 0, 0 < 2 * (γ t).2 * (Z (γ t)).2 - 2 * (γ t).1 * (Z (γ t)).1 := by
      intro t ht
      have hmax := hstay t ht
      obtain ⟨hr1, hr2⟩ := hrem_box (γ t) ((le_max_left _ _).trans hmax)
        ((le_max_right _ _).trans hmax)
      set x := (γ t).1; set y := (γ t).2
      change |(Z (x, y)).1 - μ₁ * x| ≤ m / 4 * max |x| |y| at hr1
      change |(Z (x, y)).2 - μ₂ * y| ≤ m / 4 * max |x| |y| at hr2
      have hne : (x, y) ≠ (0, 0) := fun h0 ↦ by
        have hγ0 : γ t = γ 0 := by
          have hγt0 : γ t = (0, 0) := h0
          rw [hγt0]
          have h0_eq : (0, 0) = γ 0 := by
            have hc0 := IsPlanarIntegralCurveIn.const_of_isPlanarSingularPt (hVΩ h0V) hZ0
            have hshift := (hγ_curve v₀ hv₀).shift t
            change IsPlanarIntegralCurveIn Z Ω (γ_fam v₀ hv₀ t)
              (fun s ↦ γ_fam v₀ hv₀ (s + t)) at hshift
            rw [show γ_fam v₀ hv₀ t = (0, 0) from hγt0] at hshift
            have heq := hshift.eq_of_contDiffOn hΩ hZ_c1 hc0
            have hval := congrFun heq (-t)
            change γ_fam v₀ hv₀ (-t + t) = (0, 0) at hval
            rw [neg_add_cancel] at hval
            exact hval.symm
          exact h0_eq
        have hx0 := congrArg Prod.fst hγ0
        change (γ_fam v₀ hv₀ t).1 = (γ_fam v₀ hv₀ 0).1 at hx0
        rw [(hγ_curve v₀ hv₀).1] at hx0
        have hx_val : x = 0 := congrArg Prod.fst h0
        change x = u₀ at hx0
        rw [hx_val] at hx0
        linarith
      have hmax_pos : 0 < max |x| |y| := by
        by_contra hle; push Not at hle
        exact hne (Prod.ext (abs_nonpos_iff.mp ((le_max_left _ _).trans hle))
          (abs_nonpos_iff.mp ((le_max_right _ _).trans hle)))
      have h1 : -2 * x * (Z (x, y)).1 ≥ 2 * (-μ₁) * x ^ 2 - (m / 2) * |x| * max |x| |y| := by
        have := abs_le.mp hr1
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx] at this ⊢; nlinarith
        · rw [abs_of_nonpos hx] at this ⊢; nlinarith
      have h2 : 2 * y * (Z (x, y)).2 ≥ 2 * μ₂ * y ^ 2 - (m / 2) * |y| * max |x| |y| := by
        have := abs_le.mp hr2
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy] at this ⊢; nlinarith
        · rw [abs_of_nonpos hy] at this ⊢; nlinarith
      have hsq_ge : (max |x| |y|) ^ 2 ≤ x ^ 2 + y ^ 2 := by
        rcases le_total |x| |y| with h | h
        · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg x]
        · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg y]
      have hxy_le : |x| + |y| ≤ 2 * max |x| |y| := by
        linarith [le_max_left |x| |y|, le_max_right |x| |y|]
      have hx2 : m * x ^ 2 ≤ (-μ₁) * x ^ 2 := mul_le_mul_of_nonneg_right hm_le₁ (sq_nonneg x)
      have hy2 : m * y ^ 2 ≤ μ₂ * y ^ 2 := mul_le_mul_of_nonneg_right hm_le₂ (sq_nonneg y)
      have hrem_sum : (m / 2) * |x| * max |x| |y| + (m / 2) * |y| * max |x| |y| ≤
          m * (x ^ 2 + y ^ 2) := by
        calc (m / 2) * |x| * max |x| |y| + (m / 2) * |y| * max |x| |y|
            = (m / 2) * (|x| + |y|) * max |x| |y| := by ring
          _ ≤ (m / 2) * (2 * max |x| |y|) * max |x| |y| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxy_le (by positivity))
                (le_trans (abs_nonneg x) (le_max_left _ _))
          _ = m * (max |x| |y|) ^ 2 := by ring
          _ ≤ m * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left hsq_ge hm.le
      have hm_pos_sq : 0 < m * (x ^ 2 + y ^ 2) :=
        mul_pos hm (lt_of_lt_of_le (sq_pos_of_pos hmax_pos) hsq_ge)
      change 0 < 2 * y * (Z (x, y)).2 - 2 * x * (Z (x, y)).1
      linarith
    have hW_mono : StrictMonoOn W (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt)
        fun t ht ↦ by rw [interior_Ici] at ht; rw [(hW_deriv t ht.le).deriv]; exact hW_pos t ht.le
    have hWT : W T = W 0 := by
      dsimp [W]; rw [show γ T = γ 0 by simpa using hT_per 0]
    exact (hW_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_pos.le) hT_pos).ne hWT.symm
  let tExit : ∀ v₀ ∈ Icc (-ε) ε, ℝ := fun v₀ hv₀ ↦
    sInf {t : ℝ | 0 ≤ t ∧ ε < max |(γ_fam v₀ hv₀ t).1| |(γ_fam v₀ hv₀ t).2|}
  have htExit_props : ∀ v₀ (hv₀ : v₀ ∈ Icc (-ε) ε),
      0 ≤ tExit v₀ hv₀ ∧
      (∀ t ∈ Icc 0 (tExit v₀ hv₀), max |(γ_fam v₀ hv₀ t).1| |(γ_fam v₀ hv₀ t).2| ≤ ε) ∧
      (∀ t ∈ Icc 0 (tExit v₀ hv₀), |(γ_fam v₀ hv₀ t).1| < ε) ∧
      |(γ_fam v₀ hv₀ (tExit v₀ hv₀)).2| = ε := by
    intro v₀ hv₀
    set S := {t : ℝ | 0 ≤ t ∧ ε < max |(γ_fam v₀ hv₀ t).1| |(γ_fam v₀ hv₀ t).2|}
    have hS_ne : S.Nonempty := hexit_exists v₀ hv₀
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    set t₀ := tExit v₀ hv₀
    have ht₀_nn : 0 ≤ t₀ := le_csInf hS_ne fun _ h ↦ h.1
    have hstay_le : ∀ t ∈ Icc 0 t₀, max |(γ_fam v₀ hv₀ t).1| |(γ_fam v₀ hv₀ t).2| ≤ ε := by
      intro t ht
      by_cases hteq : t = t₀
      · subst hteq
        by_contra hgt; push Not at hgt
        have hcont : Continuous (fun s ↦ max |(γ_fam v₀ hv₀ s).1| |(γ_fam v₀ hv₀ s).2|) :=
          ((hγ_curve v₀ hv₀).continuous.fst.abs).max ((hγ_curve v₀ hv₀).continuous.snd.abs)
        obtain ⟨δ_t, hδ_t, hball_t⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont)
          t₀ hgt
        rcases eq_or_lt_of_le ht₀_nn with h0 | hpos
        · rw [← h0, (hγ_curve v₀ hv₀).1] at hgt
          have hv_abs : |v₀| ≤ ε := abs_le.mpr hv₀
          have hu_abs : |u₀| ≤ ε := by
            change |ε / 2| ≤ ε; rw [abs_of_pos (half_pos hε)]; linarith
          linarith [max_le hu_abs hv_abs]
        · set s' := max 0 (t₀ - δ_t / 2)
          have hs'_lt : s' < t₀ := max_lt hpos (by linarith)
          have hs'_ball : s' ∈ ball t₀ δ_t := mem_ball.mpr <| by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left 0 (t₀ - δ_t / 2),
              le_max_right 0 (t₀ - δ_t / 2)]
          exact (not_lt.mpr (csInf_le hS_bdd ⟨le_max_left _ _, hball_t hs'_ball⟩)) hs'_lt
      · have ht_lt : t < t₀ := lt_of_le_of_ne ht.2 hteq
        by_contra hgt; push Not at hgt
        exact (not_lt.mpr (csInf_le hS_bdd ⟨ht.1, hgt⟩)) ht_lt
    have hmax_eq : max |(γ_fam v₀ hv₀ t₀).1| |(γ_fam v₀ hv₀ t₀).2| = ε := by
      refine le_antisymm (hstay_le t₀ ⟨ht₀_nn, le_rfl⟩) ?_
      by_contra hlt; push Not at hlt
      have hcont : Continuous (fun s ↦ max |(γ_fam v₀ hv₀ s).1| |(γ_fam v₀ hv₀ s).2|) :=
        ((hγ_curve v₀ hv₀).continuous.fst.abs).max ((hγ_curve v₀ hv₀).continuous.snd.abs)
      obtain ⟨δ_t, hδ_t, hball_t⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) t₀ hlt
      obtain ⟨s, hs_mem, _⟩ := exists_lt_of_csInf_lt hS_ne (show t₀ < t₀ + δ_t by linarith)
      have hs_ge : t₀ ≤ s := csInf_le hS_bdd hs_mem
      have hs_ball : s ∈ ball t₀ δ_t := mem_ball.mpr <| by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact not_lt.mpr hs_mem.2.le (hball_t hs_ball)
    have hx_lt_Icc : ∀ t ∈ Icc 0 t₀, |(γ_fam v₀ hv₀ t).1| < ε := by
      intro t ht
      by_contra hge; push Not at hge
      have hxeq : |(γ_fam v₀ hv₀ t).1| = ε :=
        le_antisymm ((le_max_left _ _).trans (hstay_le t ht)) hge
      rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
      · rw [← h0, (hγ_curve v₀ hv₀).1] at hxeq
        change |u₀| = ε at hxeq
        have hu_abs : |u₀| = ε / 2 := abs_of_pos hu₀_pos
        linarith
      · set g : ℝ → ℝ := fun s ↦ (γ_fam v₀ hv₀ s).1 ^ 2
        have hg0 : g 0 = (ε / 2) ^ 2 := by dsimp [g]; rw [(hγ_curve v₀ hv₀).1]
        have hgt_eq : g t = ε ^ 2 := by dsimp [g]; rw [← sq_abs, hxeq]
        let S_x := {s ∈ Icc 0 t | g s ≤ (ε / 2) ^ 2}
        have hSx_ne : S_x.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hg0.le⟩
        have hSx_bdd : BddAbove S_x := ⟨t, fun _ h ↦ h.1.2⟩
        set t₁ := sSup S_x
        have ht₁_mem : t₁ ∈ Icc 0 t :=
          ⟨le_csSup hSx_bdd ⟨⟨le_rfl, ht.1⟩, hg0.le⟩, csSup_le hSx_ne fun _ h ↦ h.1.2⟩
        have hg_cont : Continuous g := ((hγ_curve v₀ hv₀).continuous.fst).pow 2
        have hgt₁_le : g t₁ ≤ (ε / 2) ^ 2 :=
          (isClosed_le hg_cont continuous_const).closure_subset_iff.mpr
            (fun (_ : ℝ) (h : _ ∈ S_x) ↦ h.2) (csSup_mem_closure hSx_ne hSx_bdd)
        have ht₁_lt_t : t₁ < t :=
          lt_of_le_of_ne ht₁_mem.2 fun h ↦ by rw [h, hgt_eq] at hgt₁_le; nlinarith
        have hg_deriv : ∀ s ∈ Icc t₁ t,
            HasDerivAt g (2 * (γ_fam v₀ hv₀ s).1 * (Z (γ_fam v₀ hv₀ s)).1) s := fun s _ ↦ by
          have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            ((hγ_curve v₀ hv₀).2.2 s)
          exact (hd1.pow 2).congr_deriv (by dsimp; ring)
        have hg_neg : ∀ s ∈ Icc t₁ t, 2 * (γ_fam v₀ hv₀ s).1 * (Z (γ_fam v₀ hv₀ s)).1 < 0 := by
          intro s hs
          have hgs_ge : (ε / 2) ^ 2 ≤ g s := by
            by_contra hlt; push Not at hlt
            have : s ≤ t₁ := le_csSup hSx_bdd ⟨⟨ht₁_mem.1.trans hs.1, hs.2⟩, hlt.le⟩
            have hseq : s = t₁ := le_antisymm this hs.1
            have hlt' : g t₁ < (ε / 2) ^ 2 := hseq ▸ hlt
            obtain ⟨δ_g, hδ_g, hball_g⟩ := Metric.isOpen_iff.mp
              (isOpen_lt hg_cont continuous_const) t₁ hlt'
            set s' := min t (t₁ + δ_g / 2)
            have hs'_gt : t₁ < s' := lt_min ht₁_lt_t (by linarith)
            have hs'_ball : s' ∈ ball t₁ δ_g := mem_ball.mpr <| by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
              linarith [min_le_right t (t₁ + δ_g / 2)]
            have hs'_mem : s' ∈ S_x :=
              ⟨⟨ht₁_mem.1.trans hs'_gt.le, min_le_left _ _⟩, (hball_g hs'_ball).le⟩
            exact (not_lt.mpr (le_csSup hSx_bdd hs'_mem)) hs'_gt
          have hmax_s := hstay_le s ⟨ht₁_mem.1.trans hs.1, hs.2.trans ht.2⟩
          obtain ⟨hr1, _⟩ := hrem_box (γ_fam v₀ hv₀ s) ((le_max_left _ _).trans hmax_s)
            ((le_max_right _ _).trans hmax_s)
          set x := (γ_fam v₀ hv₀ s).1
          change |(Z (γ_fam v₀ hv₀ s)).1 - μ₁ * x| ≤ m / 4 * max |x| |(γ_fam v₀ hv₀ s).2| at hr1
          have hx_abs_ge : ε / 2 ≤ |x| := by
            have : (ε / 2) ^ 2 ≤ |x| ^ 2 := by rw [sq_abs]; exact hgs_ge
            nlinarith [abs_nonneg x]
          have h1 : 2 * x * (Z (γ_fam v₀ hv₀ s)).1 ≤
              -2 * (-μ₁) * x ^ 2 + (m / 2) * |x| * max |x| |(γ_fam v₀ hv₀ s).2| := by
            have := abs_le.mp hr1
            rcases le_total 0 x with hx | hx
            · rw [abs_of_nonneg hx] at this ⊢; nlinarith
            · rw [abs_of_nonpos hx] at this ⊢; nlinarith
          have hx2 : m * x ^ 2 ≤ (-μ₁) * x ^ 2 := mul_le_mul_of_nonneg_right hm_le₁ (sq_nonneg x)
          have hx_sq_pos : 0 < x ^ 2 := by
            have hpos_abs : 0 < |x| ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (half_pos hε) hx_abs_ge)
            rwa [sq_abs] at hpos_abs
          have hmx2 : 0 < m * x ^ 2 := mul_pos hm hx_sq_pos
          have hrem_x : (m / 2) * |x| * max |x| |(γ_fam v₀ hv₀ s).2| ≤ m * x ^ 2 := by
            calc (m / 2) * |x| * max |x| |(γ_fam v₀ hv₀ s).2|
                ≤ (m / 2) * |x| * ε :=
                  mul_le_mul_of_nonneg_left hmax_s (by positivity)
              _ ≤ (m / 2) * |x| * (2 * |x|) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = m * |x| ^ 2 := by ring
              _ = m * x ^ 2 := by rw [sq_abs]
          change 2 * x * (Z (γ_fam v₀ hv₀ s)).1 < 0
          linarith
        have hg_anti : AntitoneOn g (Icc t₁ t) :=
          antitoneOn_of_deriv_nonpos (convex_Icc t₁ t) hg_cont.continuousOn
            (fun s hs ↦
              (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            fun s hs ↦ by
              have hs' := interior_subset hs
              rw [(hg_deriv s hs').deriv]; exact (hg_neg s hs').le
        have hgt_le : g t ≤ g t₁ := hg_anti ⟨le_rfl, ht₁_lt_t.le⟩ ⟨ht₁_lt_t.le, le_rfl⟩ ht₁_lt_t.le
        have hsq_ineq : ε ^ 2 ≤ (ε / 2) ^ 2 := by linarith [hgt_eq, hgt₁_le, hgt_le]
        nlinarith
    have hy_eq : |(γ_fam v₀ hv₀ t₀).2| = ε := by
      have hx0 := hx_lt_Icc t₀ ⟨ht₀_nn, le_rfl⟩
      rcases max_cases |(γ_fam v₀ hv₀ t₀).1| |(γ_fam v₀ hv₀ t₀).2| with ⟨h1, _⟩ | ⟨h2, _⟩
      · linarith
      · linarith
    exact ⟨ht₀_nn, hstay_le, hx_lt_Icc, hy_eq⟩
  let E_pos : Set (Icc (-ε) ε) := {v | (γ_fam v.val v.property (tExit v.val v.property)).2 = ε}
  let E_neg : Set (Icc (-ε) ε) := {v | (γ_fam v.val v.property (tExit v.val v.property)).2 = -ε}
  have hE_union : E_pos ∪ E_neg = univ := by
    ext v; simp only [mem_union, mem_univ, iff_true, E_pos, E_neg, mem_ofPred_eq]
    exact eq_or_eq_neg_of_abs_eq (htExit_props v.val v.property).2.2.2
  have hE_disj : Disjoint E_pos E_neg := Set.disjoint_left.mpr fun v hp hn ↦ by
    change (γ_fam v.val v.property (tExit v.val v.property)).2 = ε at hp
    change (γ_fam v.val v.property (tExit v.val v.property)).2 = -ε at hn
    linarith
  have hE_pos_ne : E_pos.Nonempty := by
    refine ⟨⟨ε, ⟨by linarith [hε], le_rfl⟩⟩, ?_⟩
    have hv_mem : ε ∈ Icc (-ε) ε := ⟨by linarith [hε], le_rfl⟩
    have hy0 : (γ_fam ε hv_mem 0).2 = ε := by rw [(hγ_curve ε hv_mem).1]
    have hderiv0 : 0 < (Z (γ_fam ε hv_mem 0)).2 := by
      rw [(hγ_curve ε hv_mem).1]
      have hu_le : |(u₀, ε).1| ≤ ε := by
        change |ε / 2| ≤ ε; rw [abs_of_pos (half_pos hε)]; linarith
      have hv_le : |(u₀, ε).2| ≤ ε := by exact (abs_of_pos hε).le
      obtain ⟨_, hr2⟩ := hrem_box (u₀, ε) hu_le hv_le
      have hmax_r : max |(u₀, ε).1| |(u₀, ε).2| = ε := by
        change max |ε / 2| |ε| = ε
        rw [abs_of_pos (half_pos hε), abs_of_pos hε]; exact max_eq_right (by linarith)
      rw [hmax_r] at hr2
      have h2 := abs_le.mp hr2
      change -(m / 4 * ε) ≤ (Z (u₀, ε)).2 - μ₂ * ε ∧ (Z (u₀, ε)).2 - μ₂ * ε ≤ m / 4 * ε at h2
      nlinarith
    have hd_y : HasDerivAt (fun t ↦ (γ_fam ε hv_mem t).2) (Z (γ_fam ε hv_mem 0)).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hγ_curve ε hv_mem).2.2 0)
    have hslope :=
      (hasDerivAt_iff_tendsto_slope.mp hd_y).eventually (Ioi_mem_nhds (half_lt_self hderiv0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hslope
    obtain ⟨δ_0, hδ_0, hgt_0⟩ := hslope
    have ht0 : tExit ε hv_mem = 0 := by
      refine le_antisymm ?_ (htExit_props ε hv_mem).1
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      set s := min (δ_0 / 2) η
      have hs_pos : 0 < s := lt_min (half_pos hδ_0) hη
      have hsl := hgt_0 s (mem_ball.mpr (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_0))) hs_pos.ne'
      simp only [slope_def_field, sub_zero] at hsl
      rw [hy0] at hsl
      have hsl_mul := (lt_div_iff₀ hs_pos).mp hsl
      have hy_gt : ε < (γ_fam ε hv_mem s).2 := by nlinarith
      have hbdd_s : BddBelow
          {t : ℝ | 0 ≤ t ∧ ε < max |(γ_fam ε hv_mem t).1| |(γ_fam ε hv_mem t).2|} :=
        ⟨0, fun _ h ↦ h.1⟩
      have hmem_s : s ∈ {t : ℝ | 0 ≤ t ∧ ε < max |(γ_fam ε hv_mem t).1| |(γ_fam ε hv_mem t).2|} :=
        ⟨hs_pos.le, hy_gt.trans_le ((le_abs_self _).trans (le_max_right _ _))⟩
      exact (csInf_le hbdd_s hmem_s).trans (by linarith [min_le_right (δ_0 / 2) η])
    change (γ_fam ε hv_mem (tExit ε hv_mem)).2 = ε
    rw [ht0, hy0]
  have hE_neg_ne : E_neg.Nonempty := by
    refine ⟨⟨-ε, ⟨le_rfl, by linarith [hε]⟩⟩, ?_⟩
    have hv_mem : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith [hε]⟩
    have hy0 : (γ_fam (-ε) hv_mem 0).2 = -ε := by rw [(hγ_curve (-ε) hv_mem).1]
    have hderiv0 : 0 < -(Z (γ_fam (-ε) hv_mem 0)).2 := by
      rw [(hγ_curve (-ε) hv_mem).1]
      have hu_le : |(u₀, -ε).1| ≤ ε := by
        change |ε / 2| ≤ ε; rw [abs_of_pos (half_pos hε)]; linarith
      have hv_le : |(u₀, -ε).2| ≤ ε := by change |-ε| ≤ ε; rw [abs_neg]; exact (abs_of_pos hε).le
      obtain ⟨_, hr2⟩ := hrem_box (u₀, -ε) hu_le hv_le
      have hmax_r : max |(u₀, -ε).1| |(u₀, -ε).2| = ε := by
        change max |ε / 2| |-ε| = ε
        rw [abs_of_pos (half_pos hε), abs_neg, abs_of_pos hε]; exact max_eq_right (by linarith)
      rw [hmax_r] at hr2
      have h2 := abs_le.mp hr2
      change -(m / 4 * ε) ≤ (Z (u₀, -ε)).2 - μ₂ * -ε ∧
        (Z (u₀, -ε)).2 - μ₂ * -ε ≤ m / 4 * ε at h2
      nlinarith
    have hd_y : HasDerivAt (fun t ↦ -(γ_fam (-ε) hv_mem t).2)
        (-(Z (γ_fam (-ε) hv_mem 0)).2) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        ((hγ_curve (-ε) hv_mem).2.2 0)).neg
    have hslope :=
      (hasDerivAt_iff_tendsto_slope.mp hd_y).eventually (Ioi_mem_nhds (half_lt_self hderiv0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hslope
    obtain ⟨δ_0, hδ_0, hgt_0⟩ := hslope
    have ht0 : tExit (-ε) hv_mem = 0 := by
      refine le_antisymm ?_ (htExit_props (-ε) hv_mem).1
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      set s := min (δ_0 / 2) η
      have hs_pos : 0 < s := lt_min (half_pos hδ_0) hη
      have hsl := hgt_0 s (mem_ball.mpr (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_0))) hs_pos.ne'
      simp only [slope_def_field, sub_zero] at hsl
      rw [hy0] at hsl
      have hsl_mul := (lt_div_iff₀ hs_pos).mp hsl
      have hy_gt : ε < -(γ_fam (-ε) hv_mem s).2 := by nlinarith
      have hbdd_s : BddBelow
          {t : ℝ | 0 ≤ t ∧ ε < max |(γ_fam (-ε) hv_mem t).1| |(γ_fam (-ε) hv_mem t).2|} :=
        ⟨0, fun _ h ↦ h.1⟩
      have hmem_s : s ∈
          {t : ℝ | 0 ≤ t ∧ ε < max |(γ_fam (-ε) hv_mem t).1| |(γ_fam (-ε) hv_mem t).2|} :=
        ⟨hs_pos.le, hy_gt.trans_le ((neg_le_abs _).trans (le_max_right _ _))⟩
      exact (csInf_le hbdd_s hmem_s).trans (by linarith [min_le_right (δ_0 / 2) η])
    change (γ_fam (-ε) hv_mem (tExit (-ε) hv_mem)).2 = -ε
    rw [ht0, hy0]
  have hopen_sign : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 →
      IsOpen {v : Icc (-ε) ε | (γ_fam v.val v.property (tExit v.val v.property)).2 = σ * ε} :=
    exit_sign_isOpen hΩ hZ_c1 hε hm hm_le₂ hrem_box hγ_curve htExit_props
  have hopen_pos : IsOpen E_pos := by simpa [E_pos] using hopen_sign 1 (Or.inl rfl)
  have hopen_neg : IsOpen E_neg := by simpa [E_neg] using hopen_sign (-1) (Or.inr rfl)
  have : ConnectedSpace (Icc (-ε) ε) :=
    Subtype.connectedSpace ⟨⟨0, ⟨by linarith [hε], by linarith [hε]⟩⟩, isPreconnected_Icc⟩
  obtain ⟨v_pos, hv_pos_mem⟩ := hE_pos_ne
  obtain ⟨v_neg, hv_neg_mem⟩ := hE_neg_ne
  rcases isPreconnected_univ.subset_or_subset hopen_pos hopen_neg hE_disj (by rw [hE_union]) with
    hsub_pos | hsub_neg
  · have hv_in_pos :
        (γ_fam v_neg.val v_neg.property (tExit v_neg.val v_neg.property)).2 = ε :=
      hsub_pos (mem_univ _)
    have hv_in_neg :
        (γ_fam v_neg.val v_neg.property (tExit v_neg.val v_neg.property)).2 = -ε := hv_neg_mem
    linarith
  · have hv_in_neg :
        (γ_fam v_pos.val v_pos.property (tExit v_pos.val v_pos.property)).2 = -ε :=
      hsub_neg (mem_univ _)
    have hv_in_pos :
        (γ_fam v_pos.val v_pos.property (tExit v_pos.val v_pos.property)).2 = ε := hv_pos_mem
    linarith

end SaddleObstruction

/-! ### 3. Main Linear Invariant Theorems and Skew-Symmetric Linear Normal Form -/

section MainLinearInvariants

/-- At any non-degenerate planar center `p ∈ Ω` of a `C¹` planar vector field `X` on an open set
`Ω ⊆ ℝ × ℝ`, the Jacobian determinant `planarJacobianDet X p` is strictly positive. -/
theorem planarJacobianDet_pos_of_isNonDegeneratePlanarCenter {X : ℝ × ℝ → ℝ × ℝ}
    {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hc : IsNonDegeneratePlanarCenter X Ω p) :
    0 < planarJacobianDet X p := by
  by_contra hle; push Not at hle
  have hlt : planarJacobianDet X p < 0 := lt_of_le_of_ne hle hc.2.2
  obtain ⟨hc_orig, hdet_eq, _⟩ := isNonDegeneratePlanarCenter_comp_add hc
  set Y : ℝ × ℝ → ℝ × ℝ := fun w ↦ X (p + w)
  set Ω' : Set (ℝ × ℝ) := {w | p + w ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_const.add continuous_id)
  have hY_c1 : ContDiffOn ℝ 1 Y Ω' :=
    hX.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hw ↦ hw
  have hdet_Y : (fderiv ℝ Y (0, 0) (1, 0)).1 * (fderiv ℝ Y (0, 0) (0, 1)).2 -
      (fderiv ℝ Y (0, 0) (0, 1)).1 * (fderiv ℝ Y (0, 0) (1, 0)).2 < 0 := by
    rw [← planarJacobianDet_eq_fderiv, hdet_eq]; exact hlt
  obtain ⟨μ₁, μ₂, L, hμ₁, hμ₂, hLA⟩ := exists_saddle_diagonalizer hdet_Y
  obtain ⟨hc_Z, hZ_fd⟩ := isNonDegeneratePlanarCenter_linearConj L hc_orig
  set Z : ℝ × ℝ → ℝ × ℝ := fun w ↦ L (Y (L.symm w))
  have hZ_c1 : ContDiffOn ℝ 1 Z (L.symm ⁻¹' Ω') :=
    L.contDiff.contDiffOn.comp
      (hY_c1.comp L.symm.contDiff.contDiffOn fun _ hw ↦ hw) fun _ _ ↦ mem_univ _
  exact not_isPlanarCenter_diagonal_saddle (L.symm.continuous.isOpen_preimage Ω' hΩ')
    hZ_c1 hc_Z.1.2.1 hμ₁ hμ₂ (fun w ↦ by rw [hZ_fd]; exact hLA w) hc_Z.1

private lemma lyapunov_quad_neg_of_remainder {a b c d Δ τ : ℝ} (hdet : 0 < Δ) (htr : τ < 0)
    (hΔ : Δ = a * d - b * c) (hτ : τ = a + d) (w y : ℝ × ℝ) (hwne : w ≠ (0, 0))
    (hrem : ‖y - (a * w.1 + b * w.2, c * w.1 + d * w.2)‖ ≤
      (-τ * Δ / (2 * (2 * (c ^ 2 + d ^ 2 + Δ + |a * c + b * d| + a ^ 2 + b ^ 2 + Δ)))) * ‖w‖) :
    2 * ((c ^ 2 + d ^ 2 + Δ) * w.1 - (a * c + b * d) * w.2) * y.1 +
      2 * (-(a * c + b * d) * w.1 + (a ^ 2 + b ^ 2 + Δ) * w.2) * y.2 < 0 := by
  let C : ℝ := 2 * (c ^ 2 + d ^ 2 + Δ + |a * c + b * d| + a ^ 2 + b ^ 2 + Δ)
  have hC : 0 < C := by
    dsimp [C]
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, abs_nonneg (a * c + b * d)]
  let η : ℝ := -τ * Δ / (2 * C)
  have hη : 0 < η := div_pos (mul_pos (neg_pos.mpr htr) hdet) (by positivity)
  let rx := y.1 - (a * w.1 + b * w.2)
  let ry := y.2 - (c * w.1 + d * w.2)
  have hrx : |rx| ≤ η * max |w.1| |w.2| := by
    simpa [rx, C, η, Prod.norm_def, Real.norm_eq_abs] using (le_max_left _ _).trans hrem
  have hry : |ry| ≤ η * max |w.1| |w.2| := by
    simpa [ry, C, η, Prod.norm_def, Real.norm_eq_abs] using (le_max_right _ _).trans hrem
  have hmax_sq : (max |w.1| |w.2|) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
    rcases le_total |w.1| |w.2| with h | h
    · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg w.1]
    · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg w.2]
  have hsq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : w.1 ^ 2 + w.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hwne (Prod.ext (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
      (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]))
  let g₁ := 2 * ((c ^ 2 + d ^ 2 + Δ) * w.1 - (a * c + b * d) * w.2)
  let g₂ := 2 * (-(a * c + b * d) * w.1 + (a ^ 2 + b ^ 2 + Δ) * w.2)
  have hg₁ : |g₁| ≤ C * max |w.1| |w.2| := by
    have hcd : 0 < c ^ 2 + d ^ 2 + Δ := by positivity
    have h1 : |(c ^ 2 + d ^ 2 + Δ) * w.1 - (a * c + b * d) * w.2| ≤
        (c ^ 2 + d ^ 2 + Δ) * |w.1| + |a * c + b * d| * |w.2| := by
      calc |(c ^ 2 + d ^ 2 + Δ) * w.1 - (a * c + b * d) * w.2|
          ≤ |(c ^ 2 + d ^ 2 + Δ) * w.1| + |(a * c + b * d) * w.2| := abs_sub _ _
        _ = (c ^ 2 + d ^ 2 + Δ) * |w.1| + |a * c + b * d| * |w.2| := by
            rw [abs_mul, abs_mul, abs_of_pos hcd]
    have h2 : (c ^ 2 + d ^ 2 + Δ) * |w.1| + |a * c + b * d| * |w.2| ≤
        (c ^ 2 + d ^ 2 + Δ + |a * c + b * d| + a ^ 2 + b ^ 2 + Δ) * max |w.1| |w.2| := by
      have hm1 := le_max_left |w.1| |w.2|
      have hm2 := le_max_right |w.1| |w.2|
      have hm_nn : 0 ≤ max |w.1| |w.2| := le_trans (abs_nonneg _) hm1
      nlinarith [abs_nonneg (a * c + b * d), sq_nonneg a, sq_nonneg b]
    dsimp [g₁, C]; rw [abs_mul, abs_of_pos two_pos]; linarith
  have hg₂ : |g₂| ≤ C * max |w.1| |w.2| := by
    have hab : 0 < a ^ 2 + b ^ 2 + Δ := by positivity
    have h1 : |-(a * c + b * d) * w.1 + (a ^ 2 + b ^ 2 + Δ) * w.2| ≤
        |a * c + b * d| * |w.1| + (a ^ 2 + b ^ 2 + Δ) * |w.2| := by
      calc |-(a * c + b * d) * w.1 + (a ^ 2 + b ^ 2 + Δ) * w.2|
          ≤ |-(a * c + b * d) * w.1| + |(a ^ 2 + b ^ 2 + Δ) * w.2| := abs_add_le _ _
        _ = |a * c + b * d| * |w.1| + (a ^ 2 + b ^ 2 + Δ) * |w.2| := by
            rw [abs_mul, abs_neg, abs_mul, abs_of_pos hab]
    have h2 : |a * c + b * d| * |w.1| + (a ^ 2 + b ^ 2 + Δ) * |w.2| ≤
        (c ^ 2 + d ^ 2 + Δ + |a * c + b * d| + a ^ 2 + b ^ 2 + Δ) * max |w.1| |w.2| := by
      have hm1 := le_max_left |w.1| |w.2|
      have hm2 := le_max_right |w.1| |w.2|
      have hm_nn : 0 ≤ max |w.1| |w.2| := le_trans (abs_nonneg _) hm1
      nlinarith [abs_nonneg (a * c + b * d), sq_nonneg c, sq_nonneg d]
    dsimp [g₂, C]; rw [abs_mul, abs_of_pos two_pos]; linarith
  have hp1 : g₁ * rx ≤ C * η * (w.1 ^ 2 + w.2 ^ 2) := by
    have h1 : g₁ * rx ≤ |g₁| * |rx| := le_trans (le_abs_self _) (by rw [abs_mul])
    have h2 : |g₁| * |rx| ≤ (C * max |w.1| |w.2|) * (η * max |w.1| |w.2|) :=
      mul_le_mul hg₁ hrx (abs_nonneg rx) (by positivity)
    have h3 : C * η * (max |w.1| |w.2|) ^ 2 ≤ C * η * (w.1 ^ 2 + w.2 ^ 2) :=
      mul_le_mul_of_nonneg_left hmax_sq (by positivity)
    linarith [show (C * max |w.1| |w.2|) * (η * max |w.1| |w.2|) =
      C * η * (max |w.1| |w.2|) ^ 2 by ring]
  have hp2 : g₂ * ry ≤ C * η * (w.1 ^ 2 + w.2 ^ 2) := by
    have h1 : g₂ * ry ≤ |g₂| * |ry| := le_trans (le_abs_self _) (by rw [abs_mul])
    have h2 : |g₂| * |ry| ≤ (C * max |w.1| |w.2|) * (η * max |w.1| |w.2|) :=
      mul_le_mul hg₂ hry (abs_nonneg ry) (by positivity)
    have h3 : C * η * (max |w.1| |w.2|) ^ 2 ≤ C * η * (w.1 ^ 2 + w.2 ^ 2) :=
      mul_le_mul_of_nonneg_left hmax_sq (by positivity)
    linarith [show (C * max |w.1| |w.2|) * (η * max |w.1| |w.2|) =
      C * η * (max |w.1| |w.2|) ^ 2 by ring]
  have hlin : g₁ * (a * w.1 + b * w.2) + g₂ * (c * w.1 + d * w.2) =
      2 * τ * Δ * (w.1 ^ 2 + w.2 ^ 2) := by
    dsimp [g₁, g₂]; rw [hΔ, hτ]; ring
  have hC_eta : 2 * C * η = -τ * Δ := by dsimp [η]; field_simp [hC.ne']
  have hy1 : y.1 = (a * w.1 + b * w.2) + rx := by dsimp [rx]; ring
  have hy2 : y.2 = (c * w.1 + d * w.2) + ry := by dsimp [ry]; ring
  change g₁ * y.1 + g₂ * y.2 < 0
  rw [hy1, hy2]
  have hsplit : g₁ * ((a * w.1 + b * w.2) + rx) + g₂ * ((c * w.1 + d * w.2) + ry) =
      (g₁ * (a * w.1 + b * w.2) + g₂ * (c * w.1 + d * w.2)) + (g₁ * rx + g₂ * ry) := by ring
  rw [hsplit, hlin]
  nlinarith [mul_pos hdet hsq_pos]

private lemma not_isPlanarCenter_of_det_pos_trace_neg {Y : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hY : ContDiffOn ℝ 1 Y Ω) (hY0 : Y (0, 0) = (0, 0))
    (hdet : 0 < planarJacobianDet Y (0, 0)) (htr : planarTrace Y (0, 0) < 0) :
    ¬ IsPlanarCenter Y Ω (0, 0) := by
  rintro ⟨_, _, V, hVΩ, hVopen, h0V, hper⟩
  set A := fderiv ℝ Y (0, 0)
  set a : ℝ := (A (1, 0)).1
  set b : ℝ := (A (0, 1)).1
  set c : ℝ := (A (1, 0)).2
  set d : ℝ := (A (0, 1)).2
  set Δ : ℝ := planarJacobianDet Y (0, 0)
  set τ : ℝ := planarTrace Y (0, 0)
  have hΔ_eq : Δ = a * d - b * c := planarJacobianDet_eq_fderiv Y (0, 0)
  have hτ_eq : τ = a + d := planarTrace_eq_fderiv Y (0, 0)
  have hA_apply : ∀ q : ℝ × ℝ, A q = (a * q.1 + b * q.2, c * q.1 + d * q.2) := fun q ↦ by
    have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hq, map_add, map_smul, map_smul]
    ext <;> simp [a, b, c, d] <;> ring
  let Q : ℝ × ℝ → ℝ := fun q ↦
    (c * q.1 - a * q.2) ^ 2 + (d * q.1 - b * q.2) ^ 2 + Δ * (q.1 ^ 2 + q.2 ^ 2)
  set M_Q : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * Δ
  have hM_Q_pos : 0 < M_Q := by
    dsimp [M_Q]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hQ_lb : ∀ q : ℝ × ℝ, Δ * (q.1 ^ 2 + q.2 ^ 2) ≤ Q q := fun q ↦ by
    dsimp [Q]; nlinarith [sq_nonneg (c * q.1 - a * q.2), sq_nonneg (d * q.1 - b * q.2)]
  have hQ_ub : ∀ q : ℝ × ℝ, Q q ≤ M_Q * (q.1 ^ 2 + q.2 ^ 2) := fun q ↦ by
    dsimp [Q, M_Q]
    nlinarith [sq_nonneg (a * q.1 + c * q.2), sq_nonneg (b * q.1 + d * q.2)]
  set C_grad : ℝ := 2 * (c ^ 2 + d ^ 2 + Δ + |a * c + b * d| + a ^ 2 + b ^ 2 + Δ)
  have hC_grad_pos : 0 < C_grad := by
    dsimp [C_grad]
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, abs_nonneg (a * c + b * d)]
  have hY_diff0 : DifferentiableAt ℝ Y (0, 0) :=
    ((hY (0, 0) (hVΩ h0V)).differentiableWithinAt one_ne_zero).differentiableAt
      (hΩ.mem_nhds (hVΩ h0V))
  set η_rem : ℝ := (-τ * Δ) / (2 * C_grad)
  have hη_rem : 0 < η_rem := div_pos (mul_pos (neg_pos.mpr htr) hdet) (by positivity)
  have hrem := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hY_diff0.hasFDerivAt).def hη_rem
  rw [Metric.eventually_nhds_iff_ball] at hrem
  obtain ⟨δ₁, hδ₁, hrem_ball⟩ := hrem
  obtain ⟨δ₂, hδ₂, hV_ball⟩ := Metric.isOpen_iff.mp hVopen (0, 0) h0V
  set r : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hr : 0 < r := lt_min (half_pos hδ₁) (half_pos hδ₂)
  set r₀ : ℝ := r * Real.sqrt (Δ / (2 * M_Q))
  have hr₀ : 0 < r₀ := mul_pos hr (Real.sqrt_pos.mpr (div_pos hdet (by positivity)))
  have hr₀_lt_r : r₀ < r := by
    have hsqrt_lt : Real.sqrt (Δ / (2 * M_Q)) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
      dsimp [M_Q]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    nlinarith
  have hq0_V : (r₀ / 2, 0) ∈ V \ {(0, 0)} := ⟨hV_ball (mem_ball_zero_iff.mpr (by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_of_pos (half_pos hr₀),
      max_eq_left (half_pos hr₀).le]
    exact (half_lt_self hr₀).trans
      (hr₀_lt_r.trans ((min_le_right _ _).trans_lt (half_lt_self hδ₂))))),
    fun h ↦ (half_pos hr₀).ne' (congrArg Prod.fst h)⟩
  obtain ⟨γ, hγ_curve, hγ_surr⟩ := hper (r₀ / 2, 0) hq0_V
  obtain ⟨T, hT_pos, hT_per⟩ := hγ_surr.1
  have hQ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Q (γ s))
      (2 * ((c ^ 2 + d ^ 2 + Δ) * (γ t).1 - (a * c + b * d) * (γ t).2) * (Y (γ t)).1 +
       2 * (-(a * c + b * d) * (γ t).1 + (a ^ 2 + b ^ 2 + Δ) * (γ t).2) * (Y (γ t)).2) t := by
    intro t
    have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t)
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t)
    have hd12 : HasDerivAt (fun s ↦ c * (γ s).1 - a * (γ s).2)
        (c * (Y (γ t)).1 - a * (Y (γ t)).2) t :=
      (hd1.const_mul c).sub (hd2.const_mul a)
    have hd34 : HasDerivAt (fun s ↦ d * (γ s).1 - b * (γ s).2)
        (d * (Y (γ t)).1 - b * (Y (γ t)).2) t :=
      (hd1.const_mul d).sub (hd2.const_mul b)
    have hQ_eq : (fun s ↦ Q (γ s)) = fun s ↦
        (c * (γ s).1 - a * (γ s).2) ^ 2 + (d * (γ s).1 - b * (γ s).2) ^ 2 +
        Δ * ((γ s).1 ^ 2 + (γ s).2 ^ 2) := rfl
    rw [hQ_eq]
    convert ((HasDerivAt.pow hd12 2).add
      ((HasDerivAt.pow hd34 2).add
        (((HasDerivAt.pow hd1 2).add (HasDerivAt.pow hd2 2)).const_mul Δ))) using 1
    · funext s; simp; ring
    · simp; ring
  have hQ_neg_ball : ∀ w : ℝ × ℝ, ‖w‖ ≤ r → w ≠ (0, 0) →
      2 * ((c ^ 2 + d ^ 2 + Δ) * w.1 - (a * c + b * d) * w.2) * (Y w).1 +
      2 * (-(a * c + b * d) * w.1 + (a ^ 2 + b ^ 2 + Δ) * w.2) * (Y w).2 < 0 := by
    intro w hw hwne
    have hw_ball₁ : w ∈ ball ((0, 0) : ℝ × ℝ) δ₁ := mem_ball_zero_iff.mpr <|
      hw.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    have hb := hrem_ball w hw_ball₁
    rw [show ((0 : ℝ), (0 : ℝ)) + w = w by ext <;> simp, hY0,
      show Y w - ((0 : ℝ), (0 : ℝ)) = Y w by ext <;> simp,
      show (fderiv ℝ Y (0, 0)) w = A w from rfl, hA_apply w] at hb
    exact lyapunov_quad_neg_of_remainder hdet htr hΔ_eq hτ_eq w (Y w) hwne hb
  have hQ0_lt : Q (γ 0) < Δ * r ^ 2 := by
    rw [hγ_curve.1]
    have hub := hQ_ub (r₀ / 2, 0)
    have hsq : (r₀ / 2) ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 * (Δ / (2 * M_Q)) / 4 := by
      dsimp [r₀]; rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg hdet.le (by positivity))]; ring
    rw [hsq] at hub
    have hsimp : M_Q * (r ^ 2 * (Δ / (2 * M_Q)) / 4) = Δ * r ^ 2 / 8 := by
      field_simp [hM_Q_pos.ne']; ring
    linarith [mul_pos hdet (sq_pos_of_pos hr)]
  have hstay_r : ∀ t ≥ 0, ‖γ t‖ ≤ r := by
    intro t ht
    by_contra hgt; push Not at hgt
    let S_r := {s ∈ Icc 0 t | r ≤ ‖γ s‖}
    have hSr_closed : IsClosed S_r :=
      isClosed_Icc.inter (isClosed_le continuous_const hγ_curve.continuous.norm)
    have hSr_ne : S_r.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hgt.le⟩
    have hSr_bdd : BddBelow S_r := ⟨0, fun _ h ↦ h.1.1⟩
    set s_r := sInf S_r
    have hs_in : s_r ∈ S_r := hSr_closed.csInf_mem hSr_ne hSr_bdd
    have hs_pos : 0 < s_r := lt_of_le_of_ne hs_in.1.1 fun h0 ↦ by
      have h0_norm : ‖γ 0‖ = r₀ / 2 := by
        rw [hγ_curve.1, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
          abs_of_pos (half_pos hr₀), max_eq_left (half_pos hr₀).le]
      have hsr0 : s_r = 0 := h0.symm
      rw [hsr0] at hs_in; linarith [hs_in.2]
    have hle_on : ∀ s ∈ Icc 0 s_r, ‖γ s‖ ≤ r := by
      intro s hs
      have hs_le_t : s_r ≤ t := hs_in.1.2
      by_cases hseq : s = s_r
      · obtain rfl := hseq
        by_contra hgt_s; push Not at hgt_s
        obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.isOpen_iff.mp
          (isOpen_lt continuous_const hγ_curve.continuous.norm) s_r hgt_s
        set s' := max (0 : ℝ) (s_r - δ_s / 2)
        have hs'_lt : s' < s_r := max_lt hs_pos (by linarith)
        have hs'_mem : s' ∈ S_r := ⟨⟨le_max_left _ _, hs'_lt.le.trans hs_le_t⟩,
          (hball_s (mem_ball.mpr (by
            rw [Real.dist_eq, abs_lt]
            have hle0 : (0 : ℝ) ≤ s' := le_max_left _ _
            have hle1 : s_r - δ_s / 2 ≤ s' := le_max_right _ _
            constructor <;> linarith))).le⟩
        exact (not_lt.mpr (csInf_le hSr_bdd hs'_mem)) hs'_lt
      · have hlt : s < s_r := lt_of_le_of_ne hs.2 hseq
        by_contra hgt_s; push Not at hgt_s
        exact (not_lt.mpr (csInf_le hSr_bdd ⟨⟨hs.1, hlt.le.trans hs_le_t⟩, hgt_s.le⟩)) hlt
    have hQ_anti : AntitoneOn (fun s ↦ Q (γ s)) (Icc 0 s_r) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 s_r)
        (by
          have hQc : Continuous Q := by dsimp [Q]; fun_prop
          exact (hQc.comp hγ_curve.continuous).continuousOn)
        (fun s _ ↦ (hQ_deriv s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' := interior_subset hs
          rw [(hQ_deriv s).deriv]
          exact (hQ_neg_ball (γ s) (hle_on s hs') (hγ_surr.ne_center s)).le
    have hQ_sr_le : Q (γ s_r) ≤ Q (γ 0) :=
      hQ_anti ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
    have hQ_sr_ge : Δ * r ^ 2 ≤ Q (γ s_r) := by
      have h1 := hQ_lb (γ s_r)
      have h2 : r ^ 2 ≤ (γ s_r).1 ^ 2 + (γ s_r).2 ^ 2 := by
        have hn := hs_in.2
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn
        rcases le_max_iff.mp hn with h | h
        · nlinarith [sq_abs (γ s_r).1, sq_nonneg (γ s_r).2, abs_nonneg (γ s_r).1]
        · nlinarith [sq_abs (γ s_r).2, sq_nonneg (γ s_r).1, abs_nonneg (γ s_r).2]
      nlinarith
    linarith
  have hQ_anti_all : StrictAntiOn (fun t ↦ Q (γ t)) (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (by
        have hQc : Continuous Q := by dsimp [Q]; fun_prop
        exact (hQc.comp hγ_curve.continuous).continuousOn)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hQ_deriv t).deriv]
        exact hQ_neg_ball (γ t) (hstay_r t ht.le) (hγ_surr.ne_center t)
  have hQT : Q (γ T) = Q (γ 0) := by
    dsimp [Q]; rw [show γ T = γ 0 by simpa using hT_per 0]
  exact (hQ_anti_all (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_pos.le) hT_pos).ne hQT

/-- At any non-degenerate planar center `p ∈ Ω` of a `C¹` planar vector field `X` on an open set
`Ω ⊆ ℝ × ℝ`, the linear trace `planarTrace X p` vanishes. -/
theorem planarTrace_eq_zero_of_isNonDegeneratePlanarCenter {X : ℝ × ℝ → ℝ × ℝ}
    {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hc : IsNonDegeneratePlanarCenter X Ω p) :
    planarTrace X p = 0 := by
  have hdet_pos := planarJacobianDet_pos_of_isNonDegeneratePlanarCenter hΩ hX hc
  obtain ⟨hc_orig, hdet_eq, htr_eq⟩ := isNonDegeneratePlanarCenter_comp_add hc
  set Y : ℝ × ℝ → ℝ × ℝ := fun w ↦ X (p + w)
  set Ω' : Set (ℝ × ℝ) := {w | p + w ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_const.add continuous_id)
  have hY_c1 : ContDiffOn ℝ 1 Y Ω' :=
    hX.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hw ↦ hw
  have hdet_Y : 0 < planarJacobianDet Y (0, 0) := hdet_eq.symm ▸ hdet_pos
  rw [← htr_eq]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_isPlanarCenter_of_det_pos_trace_neg hΩ' hY_c1 hc_orig.1.2.1 hdet_Y hlt hc_orig.1
  · have hneg_center : IsPlanarCenter (-Y) Ω' (0, 0) := by
      obtain ⟨h0Ω, hsing, V, hVΩ, hVopen, h0V, hper⟩ := hc_orig.1
      refine ⟨h0Ω, show (-Y) (0, 0) = 0 by simp [show Y (0, 0) = 0 from hsing],
        V, hVΩ, hVopen, h0V, fun r hr ↦ ?_⟩
      obtain ⟨δ, hδ_curve, hδ_surr⟩ := hper r hr
      exact ⟨fun t ↦ δ (-t), hδ_curve.comp_neg, by
        have hrange : Set.range (fun t ↦ δ (-t)) = Set.range δ := by
          ext x; exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩
        obtain ⟨⟨T, hT, hperT⟩, hfill⟩ := hδ_surr
        refine ⟨⟨T, hT, fun t ↦ ?_⟩, hrange ▸ hfill⟩
        have hp := hperT (-t - T)
        simpa [show -t - T + T = -t by ring, show -t - T = -(t + T) by ring] using hp.symm⟩
    exact not_isPlanarCenter_of_det_pos_trace_neg hΩ' hY_c1.neg
      (show (-Y) (0, 0) = 0 by simp [show Y (0, 0) = 0 from hc_orig.1.2.1])
      (by change 0 < planarJacobianDet (-Y) (0, 0); rw [planarJacobianDet_neg]; exact hdet_Y)
      (by change planarTrace (-Y) (0, 0) < 0; rw [planarTrace_neg]; linarith) hneg_center

/-- **Skew-symmetric linear normal form at a non-degenerate planar center**: if `X` is
real-analytic on an open neighborhood `Ω` of `p` and `(X, p)` is a non-degenerate planar center,
then setting `ω := √(planarJacobianDet X p) > 0`, there exists a real-analytic vector field `X_lin`
on `Ω_lin := L.symm ⁻¹' {w | p + w ∈ Ω}` such that `(X, p)` is locally real-analytically
conjugate to `(X_lin, (0, 0))`, `(0, 0)` is a non-degenerate planar center of `X_lin` in `Ω_lin`,
`X_lin (0, 0) = (0, 0)`, and `fderiv ℝ X_lin (0, 0) q = (ω * q.2, -ω * q.1)` for all `q`. -/
theorem exists_linearEquiv_rotational_of_isNonDegeneratePlanarCenter {X : ℝ × ℝ → ℝ × ℝ}
    {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hc : IsNonDegeneratePlanarCenter X Ω p) :
    let ω : ℝ := Real.sqrt (planarJacobianDet X p)
    ∃ (Ω_lin : Set (ℝ × ℝ)) (X_lin : ℝ × ℝ → ℝ × ℝ),
      0 < ω ∧ IsOpen Ω_lin ∧ (0, 0) ∈ Ω_lin ∧
      AnalyticOnNhd ℝ X_lin Ω_lin ∧
      IsNonDegeneratePlanarCenter X_lin Ω_lin (0, 0) ∧
      X_lin (0, 0) = (0, 0) ∧
      (∀ q : ℝ × ℝ, fderiv ℝ X_lin (0, 0) q = (ω * q.2, -ω * q.1)) ∧
      AreLocallyAnalyticallyConjugateAt X X_lin p (0, 0) := by
  intro ω
  have hX_c1 : ContDiffOn ℝ 1 X Ω := fun z hz ↦ (hX z hz).contDiffAt.contDiffWithinAt
  have hdet_pos := planarJacobianDet_pos_of_isNonDegeneratePlanarCenter hΩ hX_c1 hc
  have htr_zero := planarTrace_eq_zero_of_isNonDegeneratePlanarCenter hΩ hX_c1 hc
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hdet_pos
  have hω_sq : ω ^ 2 = planarJacobianDet X p := Real.sq_sqrt hdet_pos.le
  obtain ⟨hc_orig, hdet_eq, htr_eq⟩ := isNonDegeneratePlanarCenter_comp_add hc
  set Y : ℝ × ℝ → ℝ × ℝ := fun w ↦ X (p + w)
  set Ω' : Set (ℝ × ℝ) := {w | p + w ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_const.add continuous_id)
  have hY_an : AnalyticOnNhd ℝ Y Ω' := fun w hw ↦
    (hX (p + w) hw).comp (analyticAt_const.add analyticAt_id)
  set A := fderiv ℝ Y (0, 0)
  set a : ℝ := (A (1, 0)).1
  set b : ℝ := (A (0, 1)).1
  set c : ℝ := (A (1, 0)).2
  set d : ℝ := (A (0, 1)).2
  have hΔ_eq : a * d - b * c = ω ^ 2 := by
    rw [hω_sq, ← hdet_eq]; exact (planarJacobianDet_eq_fderiv Y (0, 0)).symm
  have hτ_eq : a + d = 0 := by
    rw [← htr_eq] at htr_zero; rw [← planarTrace_eq_fderiv Y (0, 0)]; exact htr_zero
  have hb_ne : b ≠ 0 := by
    intro hb; rw [hb] at hΔ_eq
    have hd_eq : d = -a := by linarith
    rw [hd_eq] at hΔ_eq; nlinarith [sq_nonneg a, sq_pos_of_pos hω_pos]
  have hdet_L : 1 * (b / ω) - 0 * (a / ω) ≠ 0 := by
    rw [one_mul, zero_mul, sub_zero]; exact div_ne_zero hb_ne hω_pos.ne'
  let L := linearEquivOfRows 1 0 (a / ω) (b / ω) hdet_L
  obtain ⟨hc_lin, hlin_fd⟩ := isNonDegeneratePlanarCenter_linearConj L hc_orig
  set X_lin : ℝ × ℝ → ℝ × ℝ := fun w ↦ L (Y (L.symm w))
  set Ω_lin : Set (ℝ × ℝ) := L.symm ⁻¹' Ω'
  have hΩ_lin : IsOpen Ω_lin := L.symm.continuous.isOpen_preimage Ω' hΩ'
  have hX_lin_an : AnalyticOnNhd ℝ X_lin Ω_lin := fun w hw ↦
    L.analyticAt _ |>.comp ((hY_an (L.symm w) hw).comp (L.symm.analyticAt w))
  have hA_apply : ∀ q : ℝ × ℝ, A q = (a * q.1 + b * q.2, c * q.1 + d * q.2) := fun q ↦ by
    have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hq, map_add, map_smul, map_smul]
    ext <;> simp [a, b, c, d] <;> ring
  have hL_symm : ∀ q : ℝ × ℝ, L.symm q = (q.1, (ω * q.2 - a * q.1) / b) := fun q ↦ by
    apply L.injective; ext <;> dsimp [L, linearEquivOfRows]
    · simp only [one_mul, zero_mul, sub_zero]; field_simp [hb_ne, hω_pos.ne']
    · simp only [one_mul, zero_mul]; field_simp [hb_ne, hω_pos.ne']; ring
  have hDX_lin : ∀ q : ℝ × ℝ, fderiv ℝ X_lin (0, 0) q = (ω * q.2, -ω * q.1) := fun q ↦ by
    rw [hlin_fd]; dsimp; rw [hL_symm, hA_apply]
    dsimp [L, linearEquivOfRows]
    ext
    · dsimp
      simp only [one_mul, zero_mul, add_zero]
      field_simp [hb_ne, hω_pos.ne']; ring
    · dsimp
      field_simp [hb_ne, hω_pos.ne']
      linear_combination (ω * q.2) * hτ_eq - q.1 * hΔ_eq
  let h_tr := (translateOriginHomeo p).toOpenPartialHomeomorph
  have hh_tr_an : IsAnalyticDiffeomorph h_tr :=
    ⟨fun _ _ ↦ analyticAt_id.sub analyticAt_const, fun _ _ ↦ analyticAt_const.add analyticAt_id⟩
  have hconj_tr : AreLocallyAnalyticallyConjugateAt X Y p (0, 0) := by
    refine areLocallyAnalyticallyConjugateAt_iff.mpr
      ⟨h_tr.restrOpen Ω hΩ, ⟨mem_univ p, hc.1.1⟩,
       by dsimp [h_tr, translateOriginHomeo]; ext <;> simp,
       hh_tr_an.restrOpen Ω hΩ, hX.mono fun _ h ↦ h.2, ?_, fun r hr ↦ ?_⟩
    · intro w hw
      have hsrc := (h_tr.restrOpen Ω hΩ).map_target hw
      rw [OpenPartialHomeomorph.restrOpen_source] at hsrc
      have hrw : p + w ∈ Ω := by
        have := hsrc.2; simpa [h_tr, translateOriginHomeo] using this
      exact hY_an w hrw
    · have hd : HasFDerivAt (h_tr.restrOpen Ω hΩ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) r :=
        ((hasFDerivAt_id r).sub_const p).congr_of_eventuallyEq
          (eventually_of_mem (hΩ.mem_nhds hr.2) fun z _ ↦ rfl)
      rw [hd.fderiv]; simp [h_tr, translateOriginHomeo, Y]
  have hconj_L : AreLocallyAnalyticallyConjugateAt Y X_lin (0, 0) (0, 0) := by
    let h_L := L.toHomeomorph.toOpenPartialHomeomorph
    refine areLocallyAnalyticallyConjugateAt_iff.mpr
      ⟨h_L.restrOpen Ω' hΩ', ⟨mem_univ _, hc_orig.1.1⟩,
       by dsimp [h_L, L, linearEquivOfRows]; ext <;> simp,
       (isAnalyticDiffeomorph_continuousLinearEquiv L).restrOpen Ω' hΩ',
       hY_an.mono fun _ h ↦ h.2, ?_, fun r hr ↦ ?_⟩
    · intro w hw
      have hsrc := (h_L.restrOpen Ω' hΩ').map_target hw
      rw [OpenPartialHomeomorph.restrOpen_source] at hsrc
      exact hX_lin_an w (by simpa [h_L, Ω_lin] using hsrc.2)
    · have hd : HasFDerivAt (h_L.restrOpen Ω' hΩ') L.toContinuousLinearMap r :=
        L.hasFDerivAt.congr_of_eventuallyEq
          (eventually_of_mem (hΩ'.mem_nhds hr.2) fun z _ ↦ rfl)
      rw [hd.fderiv]; simp [h_L, X_lin]
  exact ⟨Ω_lin, X_lin, hω_pos, hΩ_lin, hc_lin.1.1, hX_lin_an, hc_lin, hc_lin.1.2.1,
    hDX_lin, hconj_tr.trans hconj_L⟩

/-- **Sharpness witness**: `(x, y) ↦ (x + y, -x + y)` has `det DX(0, 0) = 2 > 0` and
`tr DX(0, 0) = 2 ≠ 0`, and is not a planar center in any domain `Ω`. -/
theorem not_isNonDegeneratePlanarCenter_trace_one (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω) :
    ¬ IsNonDegeneratePlanarCenter (fun q : ℝ × ℝ ↦ (q.1 + q.2, -q.1 + q.2)) Ω (0, 0) := by
  intro hc
  have htr := planarTrace_eq_zero_of_isNonDegeneratePlanarCenter hΩ
    (by fun_prop : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 + q.2, -q.1 + q.2)) Ω) hc
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + q.2, -q.1 + q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).prodMk
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg.add
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  rw [planarTrace_eq_fderiv, hd.fderiv] at htr
  simp at htr

end MainLinearInvariants

end Dynamics
