module

public import PaperLib.Dynamics.CenterManifoldReduction.Localization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Carr's Jet Approximation Theorem and Local Polynomial Error Bounds

Global jet approximation theorem (`Dynamics.norm_centerManifoldGraph_sub_le_of_invarianceDefect_le`)
for the Lyapunov--Perron center manifold graph map `h : Ec → Eh`, together with its contraction
hypothesis corollary (`Dynamics.norm_centerManifoldGraph_sub_le_of_invarianceDefect_le_of_le_half`)
and local Hilbert-space cubic-Hermite cutoff specializations
(`Dynamics.exists_local_c1_centerManifold_jet` and
`Dynamics.exists_local_c1_centerManifold_approx`).

## Main declarations

* `Dynamics.norm_centerManifoldGraph_sub_le_of_invarianceDefect_le`: Carr's jet approximation
  theorem on real Banach spaces: if `‖u_ξ^*(t)‖ ≤ 2 * Kc * ‖ξ‖ * e^{ν |t|}` and a globally
  `C¹`, `lφ`-Lipschitz map `φ` with `φ 0 = 0` has `‖invarianceDefect ... φ (fderiv ℝ φ x) x‖`
  bounded by `M * ‖x‖^q` on `‖x‖ ≤ r₀` and `M₁ * ‖x‖` globally with `ϑq < 1`, then
  `‖h ξ - φ ξ‖ ≤ Cq * ‖ξ‖^q` and `‖reducedVectorField Ac fc h ξ - reducedVectorField Ac fc φ ξ‖ ≤`
  `Lc * Cq * ‖ξ‖^q` for all `ξ : Ec`.
* `Dynamics.norm_centerManifoldGraph_sub_le_of_invarianceDefect_le_of_le_half`: specialization where
  `θ_ν ≤ 1 / 2` supplies the trajectory growth bound `2 * Kc * ‖ξ‖ * e^{ν |t|}` automatically.
* `Dynamics.exists_local_c1_centerManifold_jet`: local Hilbert-space existence of a single `C¹`
  local center manifold `h` satisfying Carr's `O(‖x‖^q)` bound simultaneously against every local
  `C¹` approximation `φ₀` with `φ₀ 0 = 0`, `HasFDerivAt φ₀ 0 0`, and `O(‖x‖^q)` defect.
* `Dynamics.exists_local_c1_centerManifold_approx`: local Hilbert-space existence and `O(‖x‖^q)`
  error bound for an arbitrary local `C¹` approximation `φ₀` with `φ₀ 0 = 0`.

## References

* Christoffer R. Heckman, Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large
  fluctuation approach*, arXiv:1307.7581 (2013) (source licensed under CC-PDDC).
-/

public section

namespace Dynamics

open Filter Set Topology
open scoped NNReal

section GlobalJetApproximation

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]

private theorem norm_exp_neg_mul_defect_le
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {φ : Ec → Eh} {q : ℕ} (hq : 1 ≤ q) {Kc ν ηq r₀ M M₁ : ℝ}
    (hKc : 0 ≤ Kc) (hqνη : (q : ℝ) * ν ≤ ηq) (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁)
    (hN_loc : ∀ x : Ec, ‖x‖ ≤ r₀ → ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ x) x‖ ≤ M * ‖x‖ ^ q)
    (hN_glob : ∀ x : Ec, ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ x) x‖ ≤ M₁ * ‖x‖)
    {u : ℝ → Ec} {ξ : Ec}
    (hu : ∀ t : ℝ, ‖u t‖ ≤ 2 * Kc * ‖ξ‖ * Real.exp (ν * |t|)) (t : ℝ) :
    Real.exp (-ηq * |t|) * ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ (u t)) (u t)‖ ≤
      max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q := by
  have hexp_mul : Real.exp (-ηq * |t|) * Real.exp (ν * |t|) ^ q ≤ 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    nlinarith [abs_nonneg t]
  have hpow_u : ‖u t‖ ^ q ≤ (2 * Kc) ^ q * ‖ξ‖ ^ q * Real.exp (ν * |t|) ^ q := by
    calc ‖u t‖ ^ q
        ≤ (2 * Kc * ‖ξ‖ * Real.exp (ν * |t|)) ^ q :=
          pow_le_pow_left₀ (norm_nonneg _) (hu t) q
      _ = (2 * Kc) ^ q * ‖ξ‖ ^ q * Real.exp (ν * |t|) ^ q := by ring
  by_cases hle : ‖u t‖ ≤ r₀
  · calc Real.exp (-ηq * |t|) * ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ (u t)) (u t)‖
        ≤ Real.exp (-ηq * |t|) * (M * ‖u t‖ ^ q) :=
          mul_le_mul_of_nonneg_left (hN_loc (u t) hle) (Real.exp_nonneg _)
      _ ≤ Real.exp (-ηq * |t|) * (M * ((2 * Kc) ^ q * ‖ξ‖ ^ q * Real.exp (ν * |t|) ^ q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_u hM) (Real.exp_nonneg _)
      _ = M * (2 * Kc) ^ q * ‖ξ‖ ^ q * (Real.exp (-ηq * |t|) * Real.exp (ν * |t|) ^ q) := by ring
      _ ≤ M * (2 * Kc) ^ q * ‖ξ‖ ^ q * 1 :=
          mul_le_mul_of_nonneg_left hexp_mul (by positivity)
      _ ≤ max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · push Not at hle
    have hpow_r : r₀ ^ (q - 1) ≤ ‖u t‖ ^ (q - 1) :=
      pow_le_pow_left₀ hr₀.le hle.le (q - 1)
    have hlin_u : ‖u t‖ ≤ r₀ ^ (1 - (q : ℤ)) * ‖u t‖ ^ q := by
      have hrpow : r₀ ^ (1 - (q : ℤ)) * r₀ ^ (q - 1) = 1 := by
        rw [← zpow_natCast r₀ (q - 1), ← zpow_add₀ hr₀.ne']
        have hsub : (1 - (q : ℤ)) + ((q - 1 : ℕ) : ℤ) = 0 := by omega
        rw [hsub, zpow_zero]
      have hq_eq : ‖u t‖ ^ (q - 1) * ‖u t‖ = ‖u t‖ ^ q := by
        simpa [Nat.sub_add_cancel hq] using (pow_succ ‖u t‖ (q - 1)).symm
      calc ‖u t‖ = 1 * ‖u t‖ := (one_mul _).symm
        _ = (r₀ ^ (1 - (q : ℤ)) * r₀ ^ (q - 1)) * ‖u t‖ := by rw [hrpow]
        _ ≤ (r₀ ^ (1 - (q : ℤ)) * ‖u t‖ ^ (q - 1)) * ‖u t‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_r (zpow_nonneg hr₀.le _)) (norm_nonneg _)
        _ = r₀ ^ (1 - (q : ℤ)) * (‖u t‖ ^ (q - 1) * ‖u t‖) := by ring
        _ = r₀ ^ (1 - (q : ℤ)) * ‖u t‖ ^ q := by rw [hq_eq]
    calc Real.exp (-ηq * |t|) * ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ (u t)) (u t)‖
        ≤ Real.exp (-ηq * |t|) * (M₁ * ‖u t‖) :=
          mul_le_mul_of_nonneg_left (hN_glob (u t)) (Real.exp_nonneg _)
      _ ≤ Real.exp (-ηq * |t|) * (M₁ * (r₀ ^ (1 - (q : ℤ)) * ‖u t‖ ^ q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin_u hM₁) (Real.exp_nonneg _)
      _ ≤ Real.exp (-ηq * |t|) *
            ((M₁ * r₀ ^ (1 - (q : ℤ))) * ((2 * Kc) ^ q * ‖ξ‖ ^ q * Real.exp (ν * |t|) ^ q)) :=
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_u (zpow_nonneg hr₀.le _))
              hM₁)
            (Real.exp_nonneg _)).trans_eq (by ring)
      _ = (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q *
            (Real.exp (-ηq * |t|) * Real.exp (ν * |t|) ^ q) := by ring
      _ ≤ (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q * 1 :=
          mul_le_mul_of_nonneg_left hexp_mul (by positivity)
      _ ≤ max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

variable [CompleteSpace Ec] [CompleteSpace Eh]

/-- **Carr's Jet Approximation Theorem**: under the Lyapunov--Perron center manifold setting with
`fc 0 = 0`, `fh 0 = 0`, `Commute Ah Ps`, trajectory center growth
`‖(z_ξ^* t).1‖ ≤ 2 * Kc * ‖ξ‖ * exp (ν |t|)` (`ν > γ`, `q * ν < ηq < α`, `1 ≤ q`), and a globally
`C¹`, `lφ`-Lipschitz map `φ : Ec → Eh` (`φ 0 = 0`) whose invariance defect is `≤ M * ‖x‖^q` on
`‖x‖ ≤ r₀` and `≤ M₁ * ‖x‖` globally with `ϑq = 2 * Kh * (Lh + lφ * Lc) / (α - ηq) < 1`, the
center manifold graph `h` and reduced vector field satisfy `‖h ξ - φ ξ‖ ≤ Cq * ‖ξ‖^q` and
`‖R_h ξ - R_φ ξ‖ ≤ Lc * Cq * ‖ξ‖^q` for every `ξ : Ec`. -/
theorem norm_centerManifoldGraph_sub_le_of_invarianceDefect_le
    (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (hAhPs : Commute Ah Ps)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ η α ν ηq : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγη : γ < η) (hηα : η < α)
    (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh)
    (hθ : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
    (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    {q : ℕ} (hq : 1 ≤ q)
    (hγν : γ < ν) (hqνη : (q : ℝ) * ν < ηq) (hηqα : ηq < α)
    (hu_bound : ∀ (ξ : Ec) (t : ℝ),
      ‖(centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ t).1‖ ≤
        2 * Kc * ‖ξ‖ * Real.exp (ν * |t|))
    {φ : Ec → Eh} {lφ : ℝ} (hlφ : 0 ≤ lφ) (hφ_c1 : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hDφ : ∀ x : Ec, ‖fderiv ℝ φ x‖ ≤ lφ)
    {r₀ M M₁ : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁)
    (hN_loc : ∀ x : Ec, ‖x‖ ≤ r₀ →
      ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ x) x‖ ≤ M * ‖x‖ ^ q)
    (hN_glob : ∀ x : Ec, ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ x) x‖ ≤ M₁ * ‖x‖)
    (hϑ : 2 * Kh * ((Lh : ℝ) + lφ * (Lc : ℝ)) / (α - ηq) < 1) (ξ : Ec) :
    let h := centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
    let ϑq := 2 * Kh * ((Lh : ℝ) + lφ * (Lc : ℝ)) / (α - ηq)
    let Cq := 2 * Kh / ((1 - ϑq) * (α - ηq)) * max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q
    ‖h ξ - φ ξ‖ ≤ Cq * ‖ξ‖ ^ q ∧
      ‖reducedVectorField Ac fc h ξ - reducedVectorField Ac fc φ ξ‖ ≤ (Lc : ℝ) * Cq * ‖ξ‖ ^ q := by
  dsimp only
  set h := centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
  set z := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
  set ϑq := 2 * Kh * ((Lh : ℝ) + lφ * (Lc : ℝ)) / (α - ηq)
  set Cq := 2 * Kh / ((1 - ϑq) * (α - ηq)) * max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q
  have hν_pos : 0 < ν := hγ.trans_lt hγν
  have hνηq : ν ≤ ηq := by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  have hηq_pos : 0 ≤ ηq := hν_pos.le.trans hνηq
  have h1ϑ : 0 < 1 - ϑq := sub_pos.2 hϑ
  have hαηq : 0 < α - ηq := sub_pos.2 hηqα
  set θ := max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))
  set LipH := (2 * Kh * (Lh : ℝ) / (α - η)) * (Kc / (1 - θ))
  have hLipH : ∀ x : Ec, ‖h x‖ ≤ LipH * ‖x‖ := fun x ↦ by
    have hh0 : h 0 = 0 := centerManifoldGraph_zero
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hfc0 hfh0
    have hle := norm_centerManifoldGraph_sub_le
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ x 0
    simpa only [h, hh0, sub_zero] using hle
  have hLipH_nonneg : 0 ≤ LipH :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) Lh.coe_nonneg) (sub_pos.2 hηα).le)
      (div_nonneg hKc (sub_pos.2 hθ).le)
  have hφ_lip : LipschitzWith ⟨lφ, hlφ⟩ φ :=
    lipschitzWith_of_contDiff_one_norm_fderiv_le hφ_c1 fun x ↦ hDφ x
  have hφ_norm : ∀ x : Ec, ‖φ x‖ ≤ lφ * ‖x‖ := fun x ↦ by
    have h := hφ_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, hφ0, sub_zero, sub_zero] at h
    exact h
  have hu_cont : Continuous fun t ↦ (z ξ t).1 := continuous_fst.comp (map_continuous (z ξ))
  have hv_cont : Continuous fun t ↦ (z ξ t).2 := continuous_snd.comp (map_continuous (z ξ))
  have hδ_cont : Continuous fun t ↦ (z ξ t).2 - φ (z ξ t).1 :=
    hv_cont.sub (hφ_c1.continuous.comp hu_cont)
  have hδ_bd (t : ℝ) : Real.exp (-ηq * |t|) * ‖(z ξ t).2 - φ (z ξ t).1‖ ≤
      (LipH + lφ) * (2 * Kc * ‖ξ‖) := by
    have hgraph := centerManifoldTrajectory_mem_centerGraph
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hAhPs ξ t
    rw [mem_centerGraph_iff] at hgraph
    have hnorm : ‖(z ξ t).2 - φ (z ξ t).1‖ ≤ (LipH + lφ) * ‖(z ξ t).1‖ := by
      rw [hgraph]
      calc ‖h (z ξ t).1 - φ (z ξ t).1‖ ≤ ‖h (z ξ t).1‖ + ‖φ (z ξ t).1‖ := norm_sub_le _ _
        _ ≤ LipH * ‖(z ξ t).1‖ + lφ * ‖(z ξ t).1‖ := add_le_add (hLipH _) (hφ_norm _)
        _ = (LipH + lφ) * ‖(z ξ t).1‖ := by ring
    have hexp : Real.exp (-ηq * |t|) * Real.exp (ν * |t|) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
    calc Real.exp (-ηq * |t|) * ‖(z ξ t).2 - φ (z ξ t).1‖
        ≤ Real.exp (-ηq * |t|) * ((LipH + lφ) * (2 * Kc * ‖ξ‖ * Real.exp (ν * |t|))) :=
          mul_le_mul_of_nonneg_left
            (hnorm.trans (mul_le_mul_of_nonneg_left (hu_bound ξ t) (add_nonneg hLipH_nonneg hlφ)))
            (Real.exp_nonneg _)
      _ = (LipH + lφ) * (2 * Kc * ‖ξ‖) * (Real.exp (-ηq * |t|) * Real.exp (ν * |t|)) := by ring
      _ ≤ (LipH + lφ) * (2 * Kc * ‖ξ‖) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (LipH + lφ) * (2 * Kc * ‖ξ‖) := mul_one _
  set δ : ExpWeightedMap ηq Eh := ExpWeightedMap.mkOfBound _ hδ_cont _ hδ_bd
  set gδ_fun : ℝ → Eh := fun t ↦
    (fh (z ξ t) - fh ((z ξ t).1, φ (z ξ t).1)) -
      fderiv ℝ φ (z ξ t).1 (fc (z ξ t) - fc ((z ξ t).1, φ (z ξ t).1))
  have hgδ_cont : Continuous gδ_fun := by
    have hzp : Continuous fun t ↦ ((z ξ t).1, φ (z ξ t).1) :=
      hu_cont.prodMk (hφ_c1.continuous.comp hu_cont)
    have hfh_diff : Continuous fun t ↦ fh (z ξ t) - fh ((z ξ t).1, φ (z ξ t).1) :=
      (hfh.continuous.comp (map_continuous (z ξ))).sub (hfh.continuous.comp hzp)
    have hfc_diff : Continuous fun t ↦ fc (z ξ t) - fc ((z ξ t).1, φ (z ξ t).1) :=
      (hfc.continuous.comp (map_continuous (z ξ))).sub (hfc.continuous.comp hzp)
    have hDf : Continuous fun t ↦ fderiv ℝ φ (z ξ t).1 :=
      (hφ_c1.continuous_fderiv one_ne_zero).comp hu_cont
    exact hfh_diff.sub (hDf.clm_apply hfc_diff)
  have hgδ_pt (t : ℝ) : ‖gδ_fun t‖ ≤ ((Lh : ℝ) + lφ * (Lc : ℝ)) * ‖δ t‖ := by
    have hdist : dist (z ξ t) ((z ξ t).1, φ (z ξ t).1) = ‖δ t‖ := by
      rw [dist_eq_norm, Prod.norm_def]
      change max ‖(z ξ t).1 - (z ξ t).1‖ ‖(z ξ t).2 - φ (z ξ t).1‖ = ‖(z ξ t).2 - φ (z ξ t).1‖
      simp only [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    have h1 : ‖fh (z ξ t) - fh ((z ξ t).1, φ (z ξ t).1)‖ ≤ (Lh : ℝ) * ‖δ t‖ := by
      simpa only [← dist_eq_norm, hdist] using hfh.dist_le_mul (z ξ t) ((z ξ t).1, φ (z ξ t).1)
    have h2 : ‖fderiv ℝ φ (z ξ t).1 (fc (z ξ t) - fc ((z ξ t).1, φ (z ξ t).1))‖ ≤
        lφ * (Lc : ℝ) * ‖δ t‖ := by
      have hfc_le : ‖fc (z ξ t) - fc ((z ξ t).1, φ (z ξ t).1)‖ ≤ (Lc : ℝ) * ‖δ t‖ := by
        simpa only [← dist_eq_norm, hdist] using hfc.dist_le_mul (z ξ t) ((z ξ t).1, φ (z ξ t).1)
      calc ‖fderiv ℝ φ (z ξ t).1 (fc (z ξ t) - fc ((z ξ t).1, φ (z ξ t).1))‖
          ≤ ‖fderiv ℝ φ (z ξ t).1‖ * ‖fc (z ξ t) - fc ((z ξ t).1, φ (z ξ t).1)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ lφ * ((Lc : ℝ) * ‖δ t‖) :=
            mul_le_mul (hDφ _) hfc_le (norm_nonneg _) hlφ
        _ = lφ * (Lc : ℝ) * ‖δ t‖ := by ring
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hgδ_bd (t : ℝ) : Real.exp (-ηq * |t|) * ‖gδ_fun t‖ ≤ ((Lh : ℝ) + lφ * (Lc : ℝ)) * ‖δ‖ := by
    calc Real.exp (-ηq * |t|) * ‖gδ_fun t‖
        ≤ Real.exp (-ηq * |t|) * (((Lh : ℝ) + lφ * (Lc : ℝ)) * ‖δ t‖) :=
          mul_le_mul_of_nonneg_left (hgδ_pt t) (Real.exp_nonneg _)
      _ = ((Lh : ℝ) + lφ * (Lc : ℝ)) * (Real.exp (-ηq * |t|) * ‖δ t‖) := by ring
      _ ≤ ((Lh : ℝ) + lφ * (Lc : ℝ)) * ‖δ‖ :=
          mul_le_mul_of_nonneg_left (δ.exp_neg_mul_norm_apply_le t) (by positivity)
  set gδ : ExpWeightedMap ηq Eh := ExpWeightedMap.mkOfBound _ hgδ_cont _ hgδ_bd
  set Nφ_fun : ℝ → Eh := fun t ↦ invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ (z ξ t).1) (z ξ t).1
  have hNφ_cont : Continuous Nφ_fun := by
    have hzp : Continuous fun t ↦ ((z ξ t).1, φ (z ξ t).1) :=
      hu_cont.prodMk (hφ_c1.continuous.comp hu_cont)
    have hDf : Continuous fun t ↦ fderiv ℝ φ (z ξ t).1 :=
      (hφ_c1.continuous_fderiv one_ne_zero).comp hu_cont
    have hred : Continuous fun t ↦ Ac (z ξ t).1 + fc ((z ξ t).1, φ (z ξ t).1) :=
      (Ac.continuous.comp hu_cont).add (hfc.continuous.comp hzp)
    have heq : Nφ_fun = fun t ↦
        (fderiv ℝ φ (z ξ t).1) (Ac (z ξ t).1 + fc ((z ξ t).1, φ (z ξ t).1)) -
          Ah (φ (z ξ t).1) - fh ((z ξ t).1, φ (z ξ t).1) := rfl
    rw [heq]
    exact ((hDf.clm_apply hred).sub (Ah.continuous.comp (hφ_c1.continuous.comp hu_cont))).sub
      (hfh.continuous.comp hzp)
  have hNφ_bd (t : ℝ) : Real.exp (-ηq * |t|) * ‖Nφ_fun t‖ ≤
      max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q :=
    norm_exp_neg_mul_defect_le hq hKc hqνη.le hr₀ hM hM₁ hN_loc hN_glob (hu_bound ξ) t
  set Nφ : ExpWeightedMap ηq Eh := ExpWeightedMap.mkOfBound _ hNφ_cont _ hNφ_bd
  have hδ_deriv (t : ℝ) : HasDerivAt δ (Ah (δ t) + (gδ - Nφ) t) t := by
    have hz := hasDerivAt_centerManifoldTrajectory
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ t
    have hu_d : HasDerivAt (fun s ↦ (z ξ s).1) (Ac (z ξ t).1 + fc (z ξ t)) t :=
      (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t hz
    have hv_d : HasDerivAt (fun s ↦ (z ξ s).2) (Ah (z ξ t).2 + fh (z ξ t)) t :=
      (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t hz
    have hφ_d : HasDerivAt (fun s ↦ φ (z ξ s).1)
        ((fderiv ℝ φ (z ξ t).1) (Ac (z ξ t).1 + fc (z ξ t))) t :=
      (hφ_c1.differentiable one_ne_zero (z ξ t).1).hasFDerivAt.comp_hasDerivAt t hu_d
    refine (hv_d.sub hφ_d).congr_deriv ?_
    simp only [ExpWeightedMap.sub_apply, ExpWeightedMap.mkOfBound_apply, gδ, gδ_fun, Nφ, Nφ_fun,
      δ, invarianceDefect_apply, map_sub, map_add]
    abel
  have hδ_eq : δ = hyperbolicGreenCLM Ah Ps hKh hs hu hηq_pos hηqα (gδ - Nφ) :=
    (eq_hyperbolicGreenCLM_iff Ah Ps hKh hs hu hAhPs hηq_pos hηqα (gδ - Nφ) δ).1 hδ_deriv
  have hgδ_norm : ‖gδ‖ ≤ ((Lh : ℝ) + lφ * (Lc : ℝ)) * ‖δ‖ :=
    ExpWeightedMap.norm_mkOfBound_le _ _ _ hgδ_bd
  have hNφ_norm : ‖Nφ‖ ≤ max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q :=
    ExpWeightedMap.norm_mkOfBound_le _ _ _ hNφ_bd
  have hδ_norm_le : ‖δ‖ ≤
      ϑq * ‖δ‖ +
        2 * Kh / (α - ηq) * (max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q) := by
    calc ‖δ‖ = ‖hyperbolicGreenCLM Ah Ps hKh hs hu hηq_pos hηqα (gδ - Nφ)‖ := by rw [← hδ_eq]
      _ ≤ 2 * Kh / (α - ηq) * ‖gδ - Nφ‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu hηq_pos hηqα)
              (norm_nonneg _))
      _ ≤ 2 * Kh / (α - ηq) * (‖gδ‖ + ‖Nφ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le gδ Nφ) (div_nonneg (by linarith) hαηq.le)
      _ ≤ 2 * Kh / (α - ηq) *
            (((Lh : ℝ) + lφ * (Lc : ℝ)) * ‖δ‖ +
              max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add hgδ_norm hNφ_norm)
            (div_nonneg (by linarith) hαηq.le)
      _ = ϑq * ‖δ‖ +
            2 * Kh / (α - ηq) * (max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q) := by
          dsimp only [ϑq]; ring
  have hδ_final : ‖δ‖ ≤ Cq * ‖ξ‖ ^ q := by
    have hmul : (1 - ϑq) * ‖δ‖ ≤
        2 * Kh / (α - ηq) * (max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q * ‖ξ‖ ^ q) := by
      linarith
    have hdiv := (le_div_iff₀' h1ϑ).2 hmul
    refine hdiv.trans_eq ?_
    dsimp only [Cq]
    field_simp [h1ϑ.ne', hαηq.ne']
  have h0_eq : δ 0 = h ξ - φ ξ := by
    have hz0 := centerManifoldTrajectory_apply_zero
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ
    simp only [δ, ExpWeightedMap.mkOfBound_apply, z, hz0, h]
  have hh_err : ‖h ξ - φ ξ‖ ≤ Cq * ‖ξ‖ ^ q := by
    rw [← h0_eq]
    exact (δ.norm_apply_zero_le).trans hδ_final
  refine ⟨hh_err, ?_⟩
  have hdist_r : dist (ξ, h ξ) (ξ, φ ξ) = ‖h ξ - φ ξ‖ := by
    rw [dist_eq_norm, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  calc ‖reducedVectorField Ac fc h ξ - reducedVectorField Ac fc φ ξ‖
      = ‖fc (ξ, h ξ) - fc (ξ, φ ξ)‖ := by
        simp only [reducedVectorField_apply, add_sub_add_left_eq_sub]
    _ ≤ (Lc : ℝ) * ‖h ξ - φ ξ‖ := by
        simpa only [← dist_eq_norm, hdist_r] using hfc.dist_le_mul (ξ, h ξ) (ξ, φ ξ)
    _ ≤ (Lc : ℝ) * (Cq * ‖ξ‖ ^ q) := mul_le_mul_of_nonneg_left hh_err Lc.coe_nonneg
    _ = (Lc : ℝ) * Cq * ‖ξ‖ ^ q := by ring

/-- **Carr's Jet Approximation Theorem (contraction specialization)**: when the center manifold
contraction rate satisfies `θ_ν ≤ 1 / 2` (with `η = ν`), the growth estimate
`‖(z_ξ^* t).1‖ ≤ 2 * Kc * ‖ξ‖ * exp (ν |t|)` holds automatically from
`norm_centerManifoldTrajectory_sub_le`. -/
theorem norm_centerManifoldGraph_sub_le_of_invarianceDefect_le_of_le_half
    (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (hAhPs : Commute Ah Ps)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {Kc Kh γ ν α ηq : ℝ} {Lc Lh : ℝ≥0}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hγ : 0 ≤ γ) (hγν : γ < ν) (hνα : ν < α)
    (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh)
    (hθ_half : max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)) ≤ 1 / 2)
    (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    {q : ℕ} (hq : 1 ≤ q) (hqνη : (q : ℝ) * ν < ηq) (hηqα : ηq < α)
    {φ : Ec → Eh} {lφ : ℝ} (hlφ : 0 ≤ lφ) (hφ_c1 : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hDφ : ∀ x : Ec, ‖fderiv ℝ φ x‖ ≤ lφ)
    {r₀ M M₁ : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁)
    (hN_loc : ∀ x : Ec, ‖x‖ ≤ r₀ →
      ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ x) x‖ ≤ M * ‖x‖ ^ q)
    (hN_glob : ∀ x : Ec, ‖invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ x) x‖ ≤ M₁ * ‖x‖)
    (hϑ : 2 * Kh * ((Lh : ℝ) + lφ * (Lc : ℝ)) / (α - ηq) < 1) (ξ : Ec) :
    let hθ : max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)) < 1 :=
      lt_of_le_of_lt hθ_half (by norm_num)
    let h := centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ
    let ϑq := 2 * Kh * ((Lh : ℝ) + lφ * (Lc : ℝ)) / (α - ηq)
    let Cq := 2 * Kh / ((1 - ϑq) * (α - ηq)) * max M (M₁ * r₀ ^ (1 - (q : ℤ))) * (2 * Kc) ^ q
    ‖h ξ - φ ξ‖ ≤ Cq * ‖ξ‖ ^ q ∧
      ‖reducedVectorField Ac fc h ξ - reducedVectorField Ac fc φ ξ‖ ≤ (Lc : ℝ) * Cq * ‖ξ‖ ^ q := by
  have hθ : max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)) < 1 :=
    lt_of_le_of_lt hθ_half (by norm_num)
  have hu_bound (ξ' : Ec) (t : ℝ) :
      ‖(centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ ξ' t).1‖ ≤
        2 * Kc * ‖ξ'‖ * Real.exp (ν * |t|) := by
    have hz0 := centerManifoldTrajectory_zero
      Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ hfc0 hfh0
    have hnorm := norm_centerManifoldTrajectory_sub_le
      Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ ξ' 0
    rw [hz0, sub_zero, sub_zero] at hnorm
    have hC_le : Kc / (1 - max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν))) ≤
        2 * Kc := by
      have h12 : 1 / 2 ≤ 1 - max (Kc * (Lc : ℝ) / (ν - γ)) (2 * Kh * (Lh : ℝ) / (α - ν)) := by
        linarith
      exact (div_le_div_of_nonneg_left hKc (by norm_num) h12).trans_eq (by ring)
    calc ‖(centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ ξ' t).1‖
        ≤ ‖centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ ξ' t‖ :=
          norm_fst_le _
      _ ≤ Real.exp (ν * |t|) *
            ‖centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ ξ'‖ :=
          (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα hfc hfh hθ
            ξ').norm_apply_le_exp_mul_norm t
      _ ≤ Real.exp (ν * |t|) * (2 * Kc * ‖ξ'‖) :=
          mul_le_mul_of_nonneg_left
            (hnorm.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))) (Real.exp_nonneg _)
      _ = 2 * Kc * ‖ξ'‖ * Real.exp (ν * |t|) := by ring
  exact norm_centerManifoldGraph_sub_le_of_invarianceDefect_le Ac Ah Ps hAhPs hKc hc hKh hs hu
    hγ hγν hνα hfc hfh hθ hfc0 hfh0 hq hγν hqνη hηqα hu_bound hlφ hφ_c1 hφ0 hDφ hr₀ hM hM₁
    hN_loc hN_glob hϑ ξ

end GlobalJetApproximation

section LocalHilbertJetCutoff

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [InnerProductSpace ℝ Ec]
  [NormedAddCommGroup Eh] [InnerProductSpace ℝ Eh]

private noncomputable def centerCutoffMap (r : ℝ) (φ : Ec → Eh) (x : Ec) : Eh :=
  cubicHermiteCutoff (‖x‖ ^ 2 / r ^ 2) • φ x

private theorem contDiff_centerCutoffMap {V₀ : Set Ec} {r : ℝ} (hr : 0 < r) {φ : Ec → Eh}
    (hφ : ContDiffOn ℝ 1 φ V₀) (hball : ∀ x : Ec, ‖x‖ ≤ 2 * r → x ∈ V₀) (hV₀ : IsOpen V₀) :
    ContDiff ℝ 1 (centerCutoffMap r φ) := by
  have hchi : ContDiff ℝ 1 (fun x : Ec ↦ cubicHermiteCutoff (‖x‖ ^ 2 / r ^ 2)) :=
    contDiff_cubicHermiteCutoff.comp ((contDiff_norm_sq ℝ).div_const (r ^ 2))
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hgt : 2 * r < ‖x‖
  · have hopen : IsOpen {w : Ec | 2 * r < ‖w‖} := isOpen_lt continuous_const continuous_norm
    refine contDiffAt_const (c := (0 : Eh)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hgt] with w hw
    have h4 : 4 ≤ ‖w‖ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr)]
      nlinarith [norm_nonneg w]
    simp [centerCutoffMap, cubicHermiteCutoff_of_four_le h4]
  · exact hchi.contDiffAt.smul (hφ.contDiffAt (hV₀.mem_nhds (hball x (not_lt.1 hgt))))

private theorem norm_fderiv_centerCutoffMap_le {V₀ : Set Ec} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    {φ : Ec → Eh} (hφ : ContDiffOn ℝ 1 φ V₀) (hφ0 : φ 0 = 0)
    (hball : ∀ x : Ec, ‖x‖ ≤ 2 * r → x ∈ V₀) (hV₀ : IsOpen V₀)
    (hDφ : ∀ x : Ec, ‖x‖ ≤ 2 * r → ‖fderiv ℝ φ x‖ ≤ δ) (x : Ec) :
    ‖fderiv ℝ (centerCutoffMap r φ) x‖ ≤ 5 * δ := by
  by_cases hgt : 2 * r < ‖x‖
  · have hopen : IsOpen {w : Ec | 2 * r < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hzero : HasFDerivAt (centerCutoffMap r φ) (0 : Ec →L[ℝ] Eh) x := by
      refine (hasFDerivAt_const (0 : Eh) x).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with w hw
      have h4 : 4 ≤ ‖w‖ ^ 2 / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [norm_nonneg w]
      simp [centerCutoffMap, cubicHermiteCutoff_of_four_le h4]
    rw [hzero.fderiv, norm_zero]; positivity
  · push Not at hgt
    set s : ℝ := ‖x‖ ^ 2 / r ^ 2
    set dsq : Ec →L[ℝ] ℝ := (r ^ 2)⁻¹ • (2 • innerSL ℝ x)
    have hdsq : HasFDerivAt (fun w : Ec ↦ ‖w‖ ^ 2 / r ^ 2) dsq x := by
      have hraw := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (r ^ 2)⁻¹
      exact hraw.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ div_eq_inv_mul _ _)
    have hchi_deriv : HasFDerivAt (fun w : Ec ↦ cubicHermiteCutoff (‖w‖ ^ 2 / r ^ 2))
        (deriv cubicHermiteCutoff s • dsq) x := by
      have hd := (hasDerivAt_cubicHermiteCutoff s).hasFDerivAt.comp x hdsq
      rw [← (hasDerivAt_cubicHermiteCutoff s).deriv] at hd
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [mul_comm]
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ x) x :=
      ((hφ.contDiffAt (hV₀.mem_nhds (hball x hgt))).differentiableAt one_ne_zero).hasFDerivAt
    have hprod : HasFDerivAt (centerCutoffMap r φ)
        (cubicHermiteCutoff s • fderiv ℝ φ x +
          (deriv cubicHermiteCutoff s • dsq).smulRight (φ x)) x := hchi_deriv.smul hφ_at
    rw [hprod.fderiv]
    have hchi_le : |cubicHermiteCutoff s| ≤ 1 := by
      rw [abs_of_nonneg (cubicHermiteCutoff_nonneg s)]; exact cubicHermiteCutoff_le_one s
    have hdsq_norm : ‖dsq‖ ≤ 4 / r := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have hval : dsq w = (r ^ 2)⁻¹ * (2 * @inner ℝ Ec _ x w) := by
        simp [dsq, innerSL_apply_apply]
      rw [hval, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg r))]
      have h1 : ‖2 * @inner ℝ Ec _ x w‖ ≤ 2 * (2 * r) * ‖w‖ := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        calc 2 * ‖@inner ℝ Ec _ x w‖ ≤ 2 * (‖x‖ * ‖w‖) := by gcongr; exact norm_inner_le_norm x w
          _ ≤ 2 * ((2 * r) * ‖w‖) := by gcongr
          _ = 2 * (2 * r) * ‖w‖ := by ring
      calc (r ^ 2)⁻¹ * ‖2 * @inner ℝ Ec _ x w‖ ≤ (r ^ 2)⁻¹ * (2 * (2 * r) * ‖w‖) := by gcongr
        _ = 4 / r * ‖w‖ := by field_simp [hr.ne']; ring
    have hφx_bound : ‖φ x‖ ≤ 2 * δ * r := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := Metric.closedBall (0 : Ec) (2 * r))
        (fun w hw ↦ (hφ.contDiffAt (hV₀.mem_nhds (hball w
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)))).differentiableAt
          one_ne_zero)
        (fun w hw ↦ hDφ w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
        (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hgt)
      rw [hφ0, sub_zero, sub_zero] at hmvt
      exact (hmvt.trans (mul_le_mul_of_nonneg_left hgt hδ)).trans_eq (by ring)
    have htri : ‖cubicHermiteCutoff s • fderiv ℝ φ x +
        (deriv cubicHermiteCutoff s • dsq).smulRight (φ x)‖ ≤
        ‖cubicHermiteCutoff s‖ * ‖fderiv ℝ φ x‖ +
          ‖deriv cubicHermiteCutoff s • dsq‖ * ‖φ x‖ := by
      calc ‖cubicHermiteCutoff s • fderiv ℝ φ x +
              (deriv cubicHermiteCutoff s • dsq).smulRight (φ x)‖
          ≤ ‖cubicHermiteCutoff s • fderiv ℝ φ x‖ +
              ‖(deriv cubicHermiteCutoff s • dsq).smulRight (φ x)‖ := norm_add_le _ _
        _ ≤ ‖cubicHermiteCutoff s‖ * ‖fderiv ℝ φ x‖ +
              ‖deriv cubicHermiteCutoff s • dsq‖ * ‖φ x‖ :=
            add_le_add (norm_smul_le _ _) (by rw [ContinuousLinearMap.norm_smulRight_apply])
    calc ‖cubicHermiteCutoff s • fderiv ℝ φ x +
            (deriv cubicHermiteCutoff s • dsq).smulRight (φ x)‖
        ≤ ‖cubicHermiteCutoff s‖ * ‖fderiv ℝ φ x‖ +
            ‖deriv cubicHermiteCutoff s • dsq‖ * ‖φ x‖ := htri
      _ ≤ 1 * δ + ((1 / 2 : ℝ) * (4 / r)) * (2 * δ * r) := by
          refine add_le_add (mul_le_mul hchi_le (hDφ x hgt) (norm_nonneg _) zero_le_one)
            (mul_le_mul ?_ hφx_bound (norm_nonneg _) (by positivity))
          rw [norm_smul]
          exact mul_le_mul (abs_deriv_cubicHermiteCutoff_le s) hdsq_norm (norm_nonneg _)
            (by norm_num)
      _ = 5 * δ := by field_simp [hr.ne']; ring

private theorem global_defect_bound_of_cutoff
    (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    {fcTilde : Ec × Eh → Ec} {fhTilde : Ec × Eh → Eh} {L : ℝ≥0}
    (hfc_lip : LipschitzWith L fcTilde) (hfh_lip : LipschitzWith L fhTilde)
    (hfc0 : fcTilde 0 = 0) (hfh0 : fhTilde 0 = 0)
    {φ : Ec → Eh} {lφ : ℝ} (hlφ : 0 ≤ lφ) (hφ_c1 : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hDφ : ∀ x : Ec, ‖fderiv ℝ φ x‖ ≤ lφ) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ x : Ec, ‖invarianceDefect Ac Ah fcTilde fhTilde φ (fderiv ℝ φ x) x‖ ≤ M₁ * ‖x‖ := by
  have hφ_lip : LipschitzWith ⟨lφ, hlφ⟩ φ :=
    lipschitzWith_of_contDiff_one_norm_fderiv_le hφ_c1 fun x ↦ hDφ x
  have hφ_norm (x : Ec) : ‖φ x‖ ≤ lφ * ‖x‖ := by
    have h := hφ_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, hφ0, sub_zero, sub_zero] at h
    exact h
  have hxz (x : Ec) : ‖((x, φ x) : Ec × Eh)‖ ≤ max 1 lφ * ‖x‖ := by
    rw [Prod.norm_mk, max_mul_of_nonneg _ _ (norm_nonneg x), one_mul]
    exact max_le_max le_rfl (hφ_norm x)
  have hfc_norm (x : Ec) : ‖fcTilde (x, φ x)‖ ≤ (L : ℝ) * max 1 lφ * ‖x‖ := by
    have h := hfc_lip.dist_le_mul (x, φ x) 0
    rw [dist_eq_norm, dist_eq_norm, hfc0, sub_zero, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hxz x) L.coe_nonneg).trans_eq (by ring))
  have hfh_norm (x : Ec) : ‖fhTilde (x, φ x)‖ ≤ (L : ℝ) * max 1 lφ * ‖x‖ := by
    have h := hfh_lip.dist_le_mul (x, φ x) 0
    rw [dist_eq_norm, dist_eq_norm, hfh0, sub_zero, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hxz x) L.coe_nonneg).trans_eq (by ring))
  refine ⟨lφ * (‖Ac‖ + (L : ℝ) * max 1 lφ) + ‖Ah‖ * lφ + (L : ℝ) * max 1 lφ, by positivity,
    fun x ↦ ?_⟩
  rw [invarianceDefect_apply]
  have h1 : ‖fderiv ℝ φ x (Ac x + fcTilde (x, φ x))‖ ≤
      lφ * (‖Ac‖ + (L : ℝ) * max 1 lφ) * ‖x‖ := by
    calc ‖fderiv ℝ φ x (Ac x + fcTilde (x, φ x))‖
        ≤ ‖fderiv ℝ φ x‖ * ‖Ac x + fcTilde (x, φ x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ lφ * (‖Ac‖ * ‖x‖ + (L : ℝ) * max 1 lφ * ‖x‖) :=
          mul_le_mul (hDφ x) ((norm_add_le _ _).trans (add_le_add (Ac.le_opNorm x) (hfc_norm x)))
            (norm_nonneg _) hlφ
      _ = lφ * (‖Ac‖ + (L : ℝ) * max 1 lφ) * ‖x‖ := by ring
  have h2 : ‖Ah (φ x)‖ ≤ ‖Ah‖ * lφ * ‖x‖ :=
    (Ah.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hφ_norm x) (norm_nonneg Ah)).trans_eq
      (by ring))
  calc ‖fderiv ℝ φ x (Ac x + fcTilde (x, φ x)) - Ah (φ x) - fhTilde (x, φ x)‖
      ≤ (‖fderiv ℝ φ x (Ac x + fcTilde (x, φ x))‖ + ‖Ah (φ x)‖) + ‖fhTilde (x, φ x)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (lφ * (‖Ac‖ + (L : ℝ) * max 1 lφ) * ‖x‖ + ‖Ah‖ * lφ * ‖x‖) +
          (L : ℝ) * max 1 lφ * ‖x‖ := add_le_add (add_le_add h1 h2) (hfh_norm x)
    _ = (lφ * (‖Ac‖ + (L : ℝ) * max 1 lφ) + ‖Ah‖ * lφ + (L : ℝ) * max 1 lφ) * ‖x‖ := by ring

variable [CompleteSpace Ec] [CompleteSpace Eh]

private theorem centerCutoff_approx_of_scales
    (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (hAhPs : Commute Ah Ps)
    {Kc Kh γ ν ηq α : ℝ} {L : ℝ≥0} (hKc : 0 ≤ Kc) (hKh : 0 ≤ Kh)
    (hγ : 0 ≤ γ) (hγν : γ < ν) (hνα : ν < α)
    {q : ℕ} (hq : 1 ≤ q) (hqνηq : (q : ℝ) * ν < ηq) (hηqα : ηq < α)
    (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {r : ℝ} (hr_pos : 0 < r) {fcTilde : Ec × Eh → Ec} {fhTilde : Ec × Eh → Eh}
    (hfcTilde_lip : LipschitzWith L fcTilde) (hfhTilde_lip : LipschitzWith L fhTilde)
    (hfcTilde0 : fcTilde 0 = 0) (hfhTilde0 : fhTilde 0 = 0)
    (hagree : ∀ z : Ec × Eh, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ r ^ 2 → fcTilde z = fc z ∧ fhTilde z = fh z)
    (hθ_half : max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) ≤ 1 / 2)
    (φ₀ : Ec → Eh) {V₀ : Set Ec} (hV₀ : IsOpen V₀) (h0V₀ : (0 : Ec) ∈ V₀)
    (hφ₀_c1 : ContDiffOn ℝ 1 φ₀ V₀) (hφ₀0 : φ₀ 0 = 0)
    {r₀ M s₁ B₀ : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hs₁ : 0 < s₁) (hB₀ : 0 < B₀)
    (hDφ_loc : ∀ x : Ec, ‖x‖ ≤ s₁ → ‖fderiv ℝ φ₀ x‖ ≤ B₀)
    (hNφ_loc : ∀ x : Ec, ‖x‖ ≤ r₀ → x ∈ V₀ ∧
      ‖invarianceDefect Ac Ah fc fh φ₀ (fderiv ℝ φ₀ x) x‖ ≤ M * ‖x‖ ^ q)
    (hϑ : 2 * Kh * ((L : ℝ) + (5 * B₀) * (L : ℝ)) / (α - ηq) < 1) :
    let hθ : max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) < 1 :=
      lt_of_le_of_lt hθ_half (by norm_num)
    ∃ r' > 0, ∃ C ≥ 0, ∀ x : Ec, ‖x‖ ≤ r' →
      ‖centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγν hνα
        hfcTilde_lip hfhTilde_lip hθ x - φ₀ x‖ ≤ C * ‖x‖ ^ q := by
  obtain ⟨s₀, hs₀_pos, hs₀_ball⟩ := Metric.isOpen_iff.1 hV₀ 0 h0V₀
  set lφ : ℝ := 5 * B₀
  have hlφ_pos : 0 < lφ := by positivity
  set r_den : ℝ := 2 * Real.sqrt (1 + B₀ ^ 2)
  have hr_den_pos : 0 < r_den := by positivity
  set rφ := min (min (min s₀ s₁) r₀) (r / r_den) / 4
  have hminφ_pos : 0 < min (min (min s₀ s₁) r₀) (r / r_den) :=
    lt_min (lt_min (lt_min hs₀_pos hs₁) hr₀) (div_pos hr_pos hr_den_pos)
  have hrφ_pos : 0 < rφ := by positivity
  have h2rφ_lt : 2 * rφ < min (min (min s₀ s₁) r₀) (r / r_den) := by dsimp [rφ]; linarith
  have hball_V₀ (x : Ec) (hx : ‖x‖ ≤ 2 * rφ) : x ∈ V₀ := hs₀_ball <| Metric.mem_ball.2 <| by
    rw [dist_zero_right]
    exact hx.trans_lt
      (h2rφ_lt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
  have hDφ_ball (x : Ec) (hx : ‖x‖ ≤ 2 * rφ) : ‖fderiv ℝ φ₀ x‖ ≤ B₀ :=
    hDφ_loc x (hx.trans (h2rφ_lt.le.trans
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))))
  set φ : Ec → Eh := centerCutoffMap rφ φ₀
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_centerCutoffMap hrφ_pos hφ₀_c1 hball_V₀ hV₀
  have hφ0 : φ 0 = 0 := by simp [φ, centerCutoffMap, hφ₀0]
  have hDφ_glob (x : Ec) : ‖fderiv ℝ φ x‖ ≤ lφ :=
    norm_fderiv_centerCutoffMap_le hrφ_pos hB₀.le hφ₀_c1 hφ₀0 hball_V₀ hV₀ hDφ_ball x
  have hφ_agree (x : Ec) (hx : ‖x‖ ≤ rφ) : φ x = φ₀ x := by
    have hle1 : ‖x‖ ^ 2 / rφ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hrφ_pos)).2
      (by nlinarith [norm_nonneg x])
    simp [φ, centerCutoffMap, cubicHermiteCutoff_of_le_one hle1]
  have hφ_open_eq_on {x : Ec} (hx : ‖x‖ ≤ rφ / 2) : φ =ᶠ[𝓝 x] φ₀ := by
    have hopen : IsOpen {w : Ec | ‖w‖ < rφ} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds (show ‖x‖ < rφ by linarith)] with w hw using hφ_agree w hw.le
  have hφ_norm (x : Ec) (hx : ‖x‖ ≤ rφ) : ‖φ₀ x‖ ≤ B₀ * ‖x‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.closedBall (0 : Ec) (2 * rφ))
      (fun w hw ↦ (hφ₀_c1.contDiffAt (hV₀.mem_nhds (hball_V₀ w
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)))).differentiableAt
        one_ne_zero)
      (fun w hw ↦ hDφ_ball w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
      (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    simpa [hφ₀0] using hmvt
  obtain ⟨M₁, hM₁_nonneg, hN_glob⟩ := global_defect_bound_of_cutoff Ac Ah hfcTilde_lip
    hfhTilde_lip hfcTilde0 hfhTilde0 hlφ_pos.le hφ_c1 hφ0 hDφ_glob
  have hN_loc_tilde : ∀ x : Ec, ‖x‖ ≤ rφ / 2 →
      ‖invarianceDefect Ac Ah fcTilde fhTilde φ (fderiv ℝ φ x) x‖ ≤ M * ‖x‖ ^ q := by
    intro x hx
    have hxr : ‖x‖ ≤ rφ := by linarith
    have hxr0 : ‖x‖ ≤ r₀ := hxr.trans (by
      have := h2rφ_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith)
    have hxr_den : ‖x‖ ≤ r / r_den := hxr.trans (by
      have := h2rφ_lt.le.trans (min_le_right _ _)
      linarith)
    have hmem_ball : ‖x‖ ^ 2 + ‖φ₀ x‖ ^ 2 ≤ r ^ 2 := by
      have hφx := hφ_norm x hxr
      have hsq : ‖x‖ ^ 2 + ‖φ₀ x‖ ^ 2 ≤ (1 + B₀ ^ 2) * ‖x‖ ^ 2 := by
        nlinarith [norm_nonneg (φ₀ x), sq_nonneg ‖x‖]
      have hden_sq : r_den ^ 2 = 4 * (1 + B₀ ^ 2) := by
        dsimp only [r_den]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hxsq : (1 + B₀ ^ 2) * ‖x‖ ^ 2 ≤ (1 + B₀ ^ 2) * (r / r_den) ^ 2 := by gcongr
      calc ‖x‖ ^ 2 + ‖φ₀ x‖ ^ 2 ≤ (1 + B₀ ^ 2) * (r / r_den) ^ 2 := hsq.trans hxsq
        _ = r ^ 2 / 4 := by
          rw [div_pow, hden_sq]
          field_simp [show (4 : ℝ) * (1 + B₀ ^ 2) ≠ 0 by positivity]
        _ ≤ r ^ 2 := by linarith [sq_nonneg r]
    have hag := hagree (x, φ₀ x) hmem_ball
    have hfd : fderiv ℝ φ x = fderiv ℝ φ₀ x := (hφ_open_eq_on hx).fderiv_eq
    rw [invarianceDefect_apply, hfd, hφ_agree x hxr, hag.1, hag.2]
    exact (hNφ_loc x hxr0).2
  set ϑq := 2 * Kh * ((L : ℝ) + lφ * (L : ℝ)) / (α - ηq)
  set Cq := 2 * Kh / ((1 - ϑq) * (α - ηq)) * max M (M₁ * (rφ / 2) ^ (1 - (q : ℤ))) *
    (2 * Kc) ^ q
  refine ⟨rφ / 2, by positivity, Cq, by
    have h1ϑ : 0 < 1 - ϑq := sub_pos.2 hϑ
    have hαηq : 0 < α - ηq := sub_pos.2 hηqα
    positivity, fun x hx ↦ ?_⟩
  have hjet := norm_centerManifoldGraph_sub_le_of_invarianceDefect_le_of_le_half
    Ac Ah Ps hAhPs hKc hc hKh hs hu hγ hγν hνα hfcTilde_lip hfhTilde_lip hθ_half
    hfcTilde0 hfhTilde0 hq hqνηq hηqα hlφ_pos.le hφ_c1 hφ0 hDφ_glob
    (show 0 < rφ / 2 by positivity) hM hM₁_nonneg hN_loc_tilde hN_glob hϑ x
  have hh_err := hjet.1
  have hxr : ‖x‖ ≤ rφ := by linarith
  rwa [hφ_agree x hxr] at hh_err

/-- **Local Hilbert-space `C¹` center manifold with universal `O(‖x‖^q)` jet approximation**:
for any `q ≥ 1` with `(q : ℝ) * γ < α`, there exists a `C¹` local center manifold `h` on an open
neighborhood `U` of `0` (`h 0 = 0`, `HasFDerivAt h 0 0`, solving `invarianceDefect = 0` on `U`)
such that *every* local `C¹` approximation `φ₀` tangent to `0` at `0` (`φ₀ 0 = 0`,
`HasFDerivAt φ₀ 0 0`) with `‖invarianceDefect Ac Ah fc fh φ₀ (fderiv ℝ φ₀ x) x‖ ≤ M * ‖x‖^q` near
`0` satisfies `‖h x - φ₀ x‖ ≤ C * ‖x‖^q` on a neighborhood of `0`. -/
theorem exists_local_c1_centerManifold_jet
    (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (hAhPs : Commute Ah Ps)
    {Kc Kh γ α : ℝ} (hKc : 0 < Kc) (hKh : 0 < Kh) (hγ : 0 ≤ γ)
    (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    {U₀ : Set (Ec × Eh)} (hU₀ : IsOpen U₀) (h0U₀ : (0 : Ec × Eh) ∈ U₀)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    (hfc_c1 : ContDiffOn ℝ 1 fc U₀) (hfh_c1 : ContDiffOn ℝ 1 fh U₀)
    (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    (hfc' : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) 0)
    (hfh' : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0)
    (q : ℕ) (hq : 1 ≤ q) (hqγα : (q : ℝ) * γ < α) :
    ∃ (h : Ec → Eh) (U : Set Ec),
      ContDiff ℝ 1 h ∧ h 0 = 0 ∧ HasFDerivAt h (0 : Ec →L[ℝ] Eh) 0 ∧
      IsOpen U ∧ (0 : Ec) ∈ U ∧
      (∀ x ∈ U, (x, h x) ∈ U₀ ∧ invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0) ∧
      ∀ (φ₀ : Ec → Eh) {V₀ : Set Ec}, IsOpen V₀ → (0 : Ec) ∈ V₀ → ContDiffOn ℝ 1 φ₀ V₀ →
        φ₀ 0 = 0 → HasFDerivAt φ₀ (0 : Ec →L[ℝ] Eh) 0 →
        ∀ {r₀ M : ℝ}, 0 < r₀ → 0 ≤ M →
          (∀ x : Ec, ‖x‖ ≤ r₀ → x ∈ V₀ ∧
            ‖invarianceDefect Ac Ah fc fh φ₀ (fderiv ℝ φ₀ x) x‖ ≤ M * ‖x‖ ^ q) →
          ∃ r' > 0, ∃ C ≥ 0, ∀ x : Ec, ‖x‖ ≤ r' → ‖h x - φ₀ x‖ ≤ C * ‖x‖ ^ q := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hγαq : γ < α / (q : ℝ) := (lt_div_iff₀ hqpos).2 (by rwa [mul_comm])
  set ν : ℝ := (γ + α / (q : ℝ)) / 2
  have hγν : γ < ν := by dsimp [ν]; linarith
  have hqνα : (q : ℝ) * ν < α := by
    rw [mul_comm]
    exact (lt_div_iff₀ hqpos).1 (by dsimp [ν]; linarith)
  have hνα : ν < α := by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq, hγ.trans_lt hγν]
  set η' : ℝ := (ν + α) / 2
  set ηq : ℝ := ((q : ℝ) * ν + α) / 2
  have hνη' : ν < η' := by dsimp [η']; linarith
  have hη'α : η' < α := by dsimp [η']; linarith
  have hqνηq : (q : ℝ) * ν < ηq := by dsimp [ηq]; linarith
  have hηqα : ηq < α := by dsimp [ηq]; linarith
  obtain ⟨r, L, fcTilde, fhTilde, h, U, hr_pos, hfcTilde_c1, hfhTilde_c1, hfcTilde0, hfhTilde0,
      _, hDfcTilde, hDfhTilde, hagree, hCextra, hθ_half, _, hh_graph, hh_c1, hh0, hh',
      hU_open, h0U, hU⟩ :=
    exists_local_c1_centerManifold_on_scales Ac Ah Ps hAhPs hKc hKh hγ hγν hνη' hη'α
      (Cextra := 4 * Kh / (α - ηq)) hc hs hu hU₀ h0U₀ hfc_c1 hfh_c1 hfc0 hfh0 hfc' hfh'
  have hfcTilde_lip := lipschitzWith_of_contDiff_one_norm_fderiv_le hfcTilde_c1 hDfcTilde
  have hfhTilde_lip := lipschitzWith_of_contDiff_one_norm_fderiv_le hfhTilde_c1 hDfhTilde
  have hθ : max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) < 1 :=
    lt_of_le_of_lt hθ_half (by norm_num)
  refine ⟨h, U, hh_c1, hh0, hh', hU_open, h0U, hU, ?_⟩
  intro φ₀ V₀ hV₀ h0V₀ hφ₀_c1 hφ₀0 hφ₀' r₀φ M hr₀φ hM hNφ_loc
  obtain ⟨s₁, hs₁_pos, hs₁_bound⟩ := Metric.continuousAt_iff.1
    ((hφ₀_c1.contDiffAt (hV₀.mem_nhds h0V₀)).continuousAt_fderiv one_ne_zero) (1 / 5 : ℝ)
    (by norm_num)
  have hDφ_loc (x : Ec) (hx : ‖x‖ ≤ s₁ / 2) : ‖fderiv ℝ φ₀ x‖ ≤ 1 / 5 := by
    have hlt := hs₁_bound (by rw [dist_zero_right]; linarith [hs₁_pos])
    rw [hφ₀'.fderiv, dist_zero_right] at hlt
    exact hlt.le
  have hϑ : 2 * Kh * ((L : ℝ) + (5 * (1 / 5 : ℝ)) * (L : ℝ)) / (α - ηq) < 1 := by
    have heq : 2 * Kh * ((L : ℝ) + (5 * (1 / 5 : ℝ)) * (L : ℝ)) / (α - ηq) =
        4 * Kh / (α - ηq) * (L : ℝ) := by ring
    linarith
  obtain ⟨r', hr', C, hC, hbound⟩ := centerCutoff_approx_of_scales Ac Ah Ps hAhPs hKc.le hKh.le
    hγ hγν hνα hq hqνηq hηqα hc hs hu hr_pos hfcTilde_lip hfhTilde_lip hfcTilde0 hfhTilde0
    hagree hθ_half φ₀ hV₀ h0V₀ hφ₀_c1 hφ₀0 hr₀φ hM (half_pos hs₁_pos) (by norm_num) hDφ_loc
    hNφ_loc hϑ
  refine ⟨r', hr', C, hC, fun x hx ↦ ?_⟩
  rw [hh_graph hfcTilde_lip hfhTilde_lip hθ]
  exact hbound x hx

/-- **Local Hilbert-space `C¹` center manifold approximation for a given local `C¹` map**:
for any `q ≥ 1` with `(q : ℝ) * γ < α` and any local `C¹` approximation `φ₀` (`φ₀ 0 = 0`, not
assuming `fderiv ℝ φ₀ 0 = 0`) with `‖invarianceDefect Ac Ah fc fh φ₀ (fderiv ℝ φ₀ x) x‖ ≤ M * ‖x‖^q`
near `0`, there exists a `C¹` local center manifold `h` solving the local invariance PDE near `0`
and satisfying `‖h x - φ₀ x‖ ≤ C * ‖x‖^q` near `0`. -/
theorem exists_local_c1_centerManifold_approx
    (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (hAhPs : Commute Ah Ps)
    {Kc Kh γ α : ℝ} (hKc : 0 < Kc) (hKh : 0 < Kh) (hγ : 0 ≤ γ)
    (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    {U₀ : Set (Ec × Eh)} (hU₀ : IsOpen U₀) (h0U₀ : (0 : Ec × Eh) ∈ U₀)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    (hfc_c1 : ContDiffOn ℝ 1 fc U₀) (hfh_c1 : ContDiffOn ℝ 1 fh U₀)
    (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    (hfc' : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) 0)
    (hfh' : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0)
    (q : ℕ) (hq : 1 ≤ q) (hqγα : (q : ℝ) * γ < α)
    (φ₀ : Ec → Eh) {V₀ : Set Ec} (hV₀ : IsOpen V₀) (h0V₀ : (0 : Ec) ∈ V₀)
    (hφ₀_c1 : ContDiffOn ℝ 1 φ₀ V₀) (hφ₀0 : φ₀ 0 = 0)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hNφ_loc : ∀ x : Ec, ‖x‖ ≤ r₀ → x ∈ V₀ ∧
      ‖invarianceDefect Ac Ah fc fh φ₀ (fderiv ℝ φ₀ x) x‖ ≤ M * ‖x‖ ^ q) :
    ∃ (h : Ec → Eh) (U : Set Ec) (r' C : ℝ),
      ContDiff ℝ 1 h ∧ h 0 = 0 ∧ HasFDerivAt h (0 : Ec →L[ℝ] Eh) 0 ∧
      IsOpen U ∧ (0 : Ec) ∈ U ∧ 0 < r' ∧ 0 ≤ C ∧
      (∀ x ∈ U, (x, h x) ∈ U₀ ∧ invarianceDefect Ac Ah fc fh h (fderiv ℝ h x) x = 0) ∧
      (∀ x : Ec, ‖x‖ ≤ r' → ‖h x - φ₀ x‖ ≤ C * ‖x‖ ^ q) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hγαq : γ < α / (q : ℝ) := (lt_div_iff₀ hqpos).2 (by rwa [mul_comm])
  set ν : ℝ := (γ + α / (q : ℝ)) / 2
  have hγν : γ < ν := by dsimp [ν]; linarith
  have hqνα : (q : ℝ) * ν < α := by
    rw [mul_comm]
    exact (lt_div_iff₀ hqpos).1 (by dsimp [ν]; linarith)
  have hνα : ν < α := by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq, hγ.trans_lt hγν]
  set η' : ℝ := (ν + α) / 2
  set ηq : ℝ := ((q : ℝ) * ν + α) / 2
  have hνη' : ν < η' := by dsimp [η']; linarith
  have hη'α : η' < α := by dsimp [η']; linarith
  have hqνηq : (q : ℝ) * ν < ηq := by dsimp [ηq]; linarith
  have hηqα : ηq < α := by dsimp [ηq]; linarith
  set B₀ : ℝ := ‖fderiv ℝ φ₀ 0‖ + 1
  have hB₀_pos : 0 < B₀ := by positivity
  obtain ⟨r, L, fcTilde, fhTilde, h, U, hr_pos, hfcTilde_c1, hfhTilde_c1, hfcTilde0, hfhTilde0,
      _, hDfcTilde, hDfhTilde, hagree, hCextra, hθ_half, _, hh_graph, hh_c1, hh0, hh',
      hU_open, h0U, hU⟩ :=
    exists_local_c1_centerManifold_on_scales Ac Ah Ps hAhPs hKc hKh hγ hγν hνη' hη'α
      (Cextra := 2 * Kh * (1 + 5 * B₀) / (α - ηq)) hc hs hu hU₀ h0U₀ hfc_c1 hfh_c1
      hfc0 hfh0 hfc' hfh'
  have hfcTilde_lip := lipschitzWith_of_contDiff_one_norm_fderiv_le hfcTilde_c1 hDfcTilde
  have hfhTilde_lip := lipschitzWith_of_contDiff_one_norm_fderiv_le hfhTilde_c1 hDfhTilde
  have hθ : max (Kc * (L : ℝ) / (ν - γ)) (2 * Kh * (L : ℝ) / (α - ν)) < 1 :=
    lt_of_le_of_lt hθ_half (by norm_num)
  obtain ⟨s₁, hs₁_pos, hs₁_bound⟩ := Metric.continuousAt_iff.1
    ((hφ₀_c1.contDiffAt (hV₀.mem_nhds h0V₀)).continuousAt_fderiv one_ne_zero) (1 : ℝ) zero_lt_one
  have hDφ_loc (x : Ec) (hx : ‖x‖ ≤ s₁ / 2) : ‖fderiv ℝ φ₀ x‖ ≤ B₀ := by
    have hlt := hs₁_bound (by rw [dist_zero_right]; linarith [hs₁_pos])
    rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le (fderiv ℝ φ₀ x) (fderiv ℝ φ₀ 0)]
  have hϑ : 2 * Kh * ((L : ℝ) + (5 * B₀) * (L : ℝ)) / (α - ηq) < 1 := by
    have heq : 2 * Kh * ((L : ℝ) + (5 * B₀) * (L : ℝ)) / (α - ηq) =
        2 * Kh * (1 + 5 * B₀) / (α - ηq) * (L : ℝ) := by ring
    linarith
  obtain ⟨r', hr', C, hC, hbound⟩ := centerCutoff_approx_of_scales Ac Ah Ps hAhPs hKc.le hKh.le
    hγ hγν hνα hq hqνηq hηqα hc hs hu hr_pos hfcTilde_lip hfhTilde_lip hfcTilde0 hfhTilde0
    hagree hθ_half φ₀ hV₀ h0V₀ hφ₀_c1 hφ₀0 hr₀ hM (half_pos hs₁_pos) hB₀_pos hDφ_loc hNφ_loc hϑ
  refine ⟨h, U, r', C, hh_c1, hh0, hh', hU_open, h0U, hr', hC, hU, fun x hx ↦ ?_⟩
  rw [hh_graph hfcTilde_lip hfhTilde_lip hθ]
  exact hbound x hx

end LocalHilbertJetCutoff

end Dynamics
