module

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Taylor

/-!
# Fifth-Order WENO5-JS Taylor Remainder, Exactness, and Lax–Friedrichs Operators

Multi-dimensional global Lax–Friedrichs WENO5 operators and shifted 1D Taylor/consistency tools
extending `PaperLib.NumericalAnalysis.FiniteDifference.Weno5`:
1. **WENO5 algebraic weight and deviation extensions**: expanded `weno5LinearFluxNeg_eq_expanded`,
   uniform-indicator nodal recovery `weno5JSWeight_eq_of_beta_eq`, exact deviation
   `weno5ReconPos_sub_weno5LinearFlux`, and linear stencil recovery when `β₀ = β₁ = β₂`.
2. **Quartic cell-average exactness, quintic consistency, and shifted Taylor remainder**:
   `weno5LinearFlux_quartic_cellAvg`, `weno5LinearFluxNeg_quartic_cellAvg_left`,
   `weno5LinearFluxNeg_quartic_cellAvg`, `weno5LinearFlux_diff_quintic`,
   `weno5LinearFluxNeg_diff_quintic`, the general normed-space Taylor remainder bound
   `norm_sub_taylor_sum_le`, and the `(1 / 16) * B * |h| ^ 5` flux-difference consistency bounds
   `abs_weno5LinearFlux_diff_sub_deriv_le`, `abs_weno5LinearFluxNeg_diff_sub_deriv_le`, and
   `exists_weno5LinearDerivPos_sub_deriv_le`.
3. **Multi-dimensional Lax–Friedrichs WENO5 operators (scalar and vector systems)**:
   `weno5LFFlux`, `weno5LFDivOp`, vector-valued `weno5LFFluxVec`, `weno5LFDivOpVec` on
   `Fin m → ℝ` conservative states, constant-state annihilation, 1D telescoping, and exact
   multi-dimensional periodic discrete conservation.
4. **Discontinuity suppression and separation bounds**: step-function weight suppression at
   `ε = 1 / 100` and quartic/quintic and quintic/sextic separation bounds.

## Main declarations

* `PaperLib.NumericalAnalysis.weno5LinearFluxNeg_eq_expanded`, `weno5JSWeight_eq_of_beta_eq`,
  `weno5ReconPos_sub_weno5LinearFlux`, `weno5ReconPos_eq_weno5LinearFlux_of_beta_eq`,
  `weno5ReconNeg_eq_weno5LinearFluxNeg_of_beta_eq`.
* `PaperLib.NumericalAnalysis.weno5LinearFlux_quartic_cellAvg`,
  `weno5LinearFluxNeg_quartic_cellAvg_left`,
  `weno5LinearFluxNeg_quartic_cellAvg`, `weno5LinearFlux_diff_quintic`,
  `weno5LinearFluxNeg_diff_quintic`, `norm_sub_taylor_sum_le`,
  `abs_weno5LinearFlux_diff_sub_deriv_le`, `abs_weno5LinearFluxNeg_diff_sub_deriv_le`,
  `exists_weno5LinearDerivPos_sub_deriv_le`.
* `PaperLib.NumericalAnalysis.weno5LFFlux`, `weno5LFDivOp`, `weno5LFDivOp_const`,
  `weno5LFDivOp_telescoping`, `weno5LFDivOp_sum_periodic_eq_zero`,
  `weno5LFFluxVec`, `weno5LFDivOpVec`, `weno5LFDivOpVec_const`,
  `weno5LFDivOpVec_telescoping`, `weno5LFDivOpVec_sum_periodic_eq_zero`.
* `PaperLib.NumericalAnalysis.weno5JSWeight_revStep_gt_and_lt`,
  `weno5ReconPos_step_lt_one_div_1000`, `weno5LinearFlux_quartic_vs_quintic_cellAvg`,
  `weno5LinearFlux_diff_quintic_vs_sextic`.

## References

* Youngjun Lee, Dongwook Lee, Adam Reyes, *A recursive system-free single-step temporal
  discretization method for finite difference methods*, arXiv:2103.00414 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set NumericalAnalysis
open scoped ContDiff

namespace PaperLib.NumericalAnalysis

private lemma fin3_forall_basic {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ r : Fin 3, P r
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, h⟩ => absurd h (by omega)

/-! ### 1. WENO5 Weight, Deviation, Exactness, and Consistency Extensions -/

section Weno5Extensions

/-- Expanded polynomial form of the right-biased ideal fifth-order linear stencil
`weno5LinearFluxNeg`. -/
theorem weno5LinearFluxNeg_eq_expanded (v : Fin 5 → ℝ) :
    weno5LinearFluxNeg v =
      -(1 / 20 : ℝ) * v 0 + (9 / 20 : ℝ) * v 1 + (47 / 60 : ℝ) * v 2 -
        (13 / 60 : ℝ) * v 3 + (1 / 30 : ℝ) * v 4 := by
  rw [weno5LinearFluxNeg_def, weno5LinearFlux_def]; simp [Fin.rev]; ring

/-- When `β₀ = β₁ = β₂` and `0 < ε`, `weno5JSWeight` recovers `weno5LinearWeight` on all three
substencils. -/
theorem weno5JSWeight_eq_of_beta_eq {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ)
    (h01 : weno5JSBeta 0 v = weno5JSBeta 1 v)
    (h12 : weno5JSBeta 1 v = weno5JSBeta 2 v) (r : Fin 3) :
    weno5JSWeight ε v r = weno5LinearWeight r := by
  rw [weno5JSWeight_def]
  refine weno5PowerWeight_of_const_beta_of_ne_zero
    (add_pos_of_pos_of_nonneg hε (weno5JSBeta_nonneg 0 v)).ne' (fun s t ↦ ?_) r
  revert s t
  exact fin3_forall_basic
    (fin3_forall_basic rfl h01 (h01.trans h12))
    (fin3_forall_basic h01.symm rfl h12)
    (fin3_forall_basic (h01.trans h12).symm h12.symm rfl)

/-- Exact deviation of `weno5ReconPos` from the ideal linear stencil `weno5LinearFlux`. -/
theorem weno5ReconPos_sub_weno5LinearFlux {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) :
    weno5ReconPos ε v - weno5LinearFlux v =
      (weno5JSWeight ε v 0 - 1 / 10 : ℝ) *
          ((1 / 3 : ℝ) * v 0 - v 1 + v 2 - (1 / 3 : ℝ) * v 3) +
        (weno5JSWeight ε v 2 - 3 / 10 : ℝ) *
          ((1 / 6 : ℝ) * v 1 - (1 / 2 : ℝ) * v 2 + (1 / 2 : ℝ) * v 3 - (1 / 6 : ℝ) * v 4) := by
  rw [weno5ReconPos_def, weno5Recon_sub_linearFlux (sum_weno5JSWeight_eq_one hε v) v
    (weno5FluxCand 1 v)]
  rw [Fin.sum_univ_three, weno5LinearWeight_zero, weno5LinearWeight_two]
  simp only [sub_self, mul_zero, add_zero, weno5FluxCand_zero, weno5FluxCand_one,
    weno5FluxCand_two]
  ring

/-- When `β₀ = β₁ = β₂` and `0 < ε`, `weno5ReconPos` equals `weno5LinearFlux`. -/
theorem weno5ReconPos_eq_weno5LinearFlux_of_beta_eq {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ)
    (h01 : weno5JSBeta 0 v = weno5JSBeta 1 v)
    (h12 : weno5JSBeta 1 v = weno5JSBeta 2 v) :
    weno5ReconPos ε v = weno5LinearFlux v := by
  have h := weno5ReconPos_sub_weno5LinearFlux hε v
  rw [weno5JSWeight_eq_of_beta_eq hε v h01 h12 0, weno5JSWeight_eq_of_beta_eq hε v h01 h12 2,
    weno5LinearWeight_zero, weno5LinearWeight_two] at h
  linarith

/-- When `β₀ = β₁ = β₂` (on the reversed stencil) and `0 < ε`, `weno5ReconNeg` equals
`weno5LinearFluxNeg`. -/
theorem weno5ReconNeg_eq_weno5LinearFluxNeg_of_beta_eq {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ)
    (h01 : weno5JSBeta 0 (fun j ↦ v j.rev) = weno5JSBeta 1 (fun j ↦ v j.rev))
    (h12 : weno5JSBeta 1 (fun j ↦ v j.rev) = weno5JSBeta 2 (fun j ↦ v j.rev)) :
    weno5ReconNeg ε v = weno5LinearFluxNeg v := by
  rw [weno5ReconNeg_def, weno5LinearFluxNeg_def]
  exact weno5ReconPos_eq_weno5LinearFlux_of_beta_eq hε _ h01 h12

/-- Quartic cell-average exactness of `weno5LinearFlux`: for any degree-4 polynomial
`p(t) = c₀ + c₁ t + c₂ t² + c₃ t³ + c₄ t⁴`, applying `weno5LinearFlux` to the exact cell averages
`p̄(y) = h⁻¹ ∫_{y - h/2}^{y + h/2} p(t) dt` at `x - 2 h, x - h, x, x + h, x + 2 h` recovers
`p(x + h / 2)` identically. -/
theorem weno5LinearFlux_quartic_cellAvg (c₀ c₁ c₂ c₃ c₄ x h : ℝ) :
    let cellAvg := fun y ↦
      c₀ + c₁ * y + c₂ * (y ^ 2 + h ^ 2 / 12) + c₃ * (y ^ 3 + y * h ^ 2 / 4) +
        c₄ * (y ^ 4 + y ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)
    weno5LinearFlux (weno5Stencil cellAvg x h) =
      c₀ + c₁ * (x + h / 2) + c₂ * (x + h / 2) ^ 2 + c₃ * (x + h / 2) ^ 3 +
        c₄ * (x + h / 2) ^ 4 := by
  dsimp only; rw [weno5LinearFlux_def]; simp; ring

/-- Quartic cell-average exactness of `weno5LinearFluxNeg` at the left cell face `x - h / 2` from
the centered stencil `x - 2 h, x - h, x, x + h, x + 2 h`. -/
theorem weno5LinearFluxNeg_quartic_cellAvg_left (c₀ c₁ c₂ c₃ c₄ x h : ℝ) :
    let cellAvg := fun y ↦
      c₀ + c₁ * y + c₂ * (y ^ 2 + h ^ 2 / 12) + c₃ * (y ^ 3 + y * h ^ 2 / 4) +
        c₄ * (y ^ 4 + y ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)
    weno5LinearFluxNeg (weno5Stencil cellAvg x h) =
      c₀ + c₁ * (x - h / 2) + c₂ * (x - h / 2) ^ 2 + c₃ * (x - h / 2) ^ 3 +
        c₄ * (x - h / 2) ^ 4 := by
  dsimp only; rw [weno5LinearFluxNeg_eq_expanded]; simp; ring

/-- Quartic cell-average exactness of `weno5LinearFluxNeg` at the right cell face `x + h / 2` from
the right-shifted stencil `x - h, x, x + h, x + 2 h, x + 3 h`. -/
theorem weno5LinearFluxNeg_quartic_cellAvg (c₀ c₁ c₂ c₃ c₄ x h : ℝ) :
    let cellAvg := fun y ↦
      c₀ + c₁ * y + c₂ * (y ^ 2 + h ^ 2 / 12) + c₃ * (y ^ 3 + y * h ^ 2 / 4) +
        c₄ * (y ^ 4 + y ^ 2 * h ^ 2 / 2 + h ^ 4 / 80)
    weno5LinearFluxNeg (weno5Stencil cellAvg (x + h) h) =
      c₀ + c₁ * (x + h / 2) + c₂ * (x + h / 2) ^ 2 + c₃ * (x + h / 2) ^ 3 +
        c₄ * (x + h / 2) ^ 4 := by
  dsimp only; rw [weno5LinearFluxNeg_eq_expanded]; simp; ring

/-- Exact quintic flux-difference derivative recovery of `weno5LinearFlux` across
`[x - h/2, x + h/2]` for `h ≠ 0`. -/
theorem weno5LinearFlux_diff_quintic (c₀ c₁ c₂ c₃ c₄ c₅ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let f := fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 + c₅ * y ^ 5
    (weno5LinearFlux (weno5Stencil f x h) - weno5LinearFlux (weno5Stencil f (x - h) h)) / h =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3 + 5 * c₅ * x ^ 4 := by
  dsimp only; rw [weno5LinearFlux_def, weno5LinearFlux_def]; simp; field_simp; ring

/-- Exact quintic flux-difference derivative recovery of `weno5LinearFluxNeg` across
`[x - h/2, x + h/2]` for `h ≠ 0`. -/
theorem weno5LinearFluxNeg_diff_quintic (c₀ c₁ c₂ c₃ c₄ c₅ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let f := fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 + c₅ * y ^ 5
    (weno5LinearFluxNeg (weno5Stencil f (x + h) h) -
        weno5LinearFluxNeg (weno5Stencil f x h)) / h =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3 + 5 * c₅ * x ^ 4 := by
  dsimp only; rw [weno5LinearFluxNeg_eq_expanded, weno5LinearFluxNeg_eq_expanded]
  simp; field_simp; ring

/-- Shifted one-dimensional Taylor remainder bound for `C^{n+1}` maps `f : ℝ → E` into any
normed real vector space `E`, valid for both positive and negative shifts `d` with `|d| ≤ R`. -/
theorem norm_sub_taylor_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} {x d R M : ℝ} (hd : |d| ≤ R)
    (hf : ContDiff ℝ (n + 1) f)
    (hbd : ∀ y ∈ Icc (x - R) (x + R), ‖iteratedDeriv (n + 1) f y‖ ≤ M) :
    ‖f (x + d) -
        ∑ k ∈ Finset.range (n + 1), ((Nat.factorial k : ℝ)⁻¹ * d ^ k) • iteratedDeriv k f x‖ ≤
      M * |d| ^ (n + 1) / (Nat.factorial n : ℝ) := by
  rcases lt_trichotomy d 0 with hd_neg | rfl | hd_pos
  · let r : ℝ := -d
    have hr : 0 < r := neg_pos.mpr hd_neg
    have hrR : r ≤ R := by simpa [r, abs_of_neg hd_neg] using hd
    let g : ℝ → E := fun t ↦ f (x - t)
    have hg : ContDiff ℝ (n + 1) g := hf.comp (contDiff_const.sub contDiff_id)
    have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) r) := uniqueDiffOn_Icc hr
    have hbd_g : ∀ y ∈ Icc (0 : ℝ) r,
        ‖iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) r) y‖ ≤ M := by
      intro y hy
      have hy_sub : x - y ∈ Icc (x - R) (x + R) := ⟨by linarith [hy.2], by linarith [hy.1, hrR]⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hy]
      rw [show iteratedDeriv (n + 1) g y = (-1 : ℝ) ^ (n + 1) • iteratedDeriv (n + 1) f (x - y) from
        congrFun (iteratedDeriv_comp_const_sub (n + 1) f x) y]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hbd (x - y) hy_sub
    have ht := taylor_mean_remainder_bound hg.contDiffOn ⟨hr.le, le_rfl⟩ hbd_g
    have heval : taylorWithinEval g n (Icc (0 : ℝ) r) 0 r =
        ∑ k ∈ Finset.range (n + 1), ((Nat.factorial k : ℝ)⁻¹ * d ^ k) • iteratedDeriv k f x := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
        exact_mod_cast (Finset.mem_range.mp hk).le
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le hk_le).contDiffAt ⟨le_rfl, hr.le⟩,
        show iteratedDeriv k g 0 = (-1 : ℝ) ^ k • iteratedDeriv k f x by
          simpa using congrFun (iteratedDeriv_comp_const_sub k f x) 0,
        smul_smul, sub_zero]
      congr 1
      rw [show d = -r by simp [r], neg_eq_neg_one_mul r, mul_pow]
      ring
    rw [heval] at ht
    simpa only [g, show x - r = x + d by simp [r], sub_zero, abs_of_neg hd_neg] using ht
  · have hsum : ∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (0 : ℝ) ^ k) • iteratedDeriv k f x = f x := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    simp [hsum]
  · have hdR : d ≤ R := by simpa [abs_of_pos hd_pos] using hd
    have hu : UniqueDiffOn ℝ (Icc x (x + d)) := uniqueDiffOn_Icc (by linarith)
    have hbd_f : ∀ y ∈ Icc x (x + d),
        ‖iteratedDerivWithin (n + 1) f (Icc x (x + d)) y‖ ≤ M := by
      intro y hy
      have hy_sub : y ∈ Icc (x - R) (x + R) := ⟨by linarith [hy.1, hdR], by linarith [hy.2]⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hy]
      exact hbd y hy_sub
    have ht := taylor_mean_remainder_bound hf.contDiffOn ⟨by linarith, le_rfl⟩ hbd_f
    have heval : taylorWithinEval f n (Icc x (x + d)) x (x + d) =
        ∑ k ∈ Finset.range (n + 1), ((Nat.factorial k : ℝ)⁻¹ * d ^ k) • iteratedDeriv k f x := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
        exact_mod_cast (Finset.mem_range.mp hk).le
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le hk_le).contDiffAt
        ⟨le_rfl, by linarith⟩, add_sub_cancel_left]
    rw [heval, add_sub_cancel_left] at ht
    simpa [abs_of_pos hd_pos] using ht

/-- Fifth-order $\mathcal{O}(h^5)$ conservative flux-difference consistency for `weno5LinearFlux`
on `C⁶` functions with uniformly bounded sixth derivative `B` (wrapping
`abs_weno5LinearDerivPos_sub_deriv_le` with sharp constant `1 / 16`). -/
theorem abs_weno5LinearFlux_diff_sub_deriv_le {f : ℝ → ℝ} {h B : ℝ}
    (hh : h ≠ 0) (hf : ContDiff ℝ 6 f) (hbd : ∀ y, |iteratedDeriv 6 f y| ≤ B) (x : ℝ) :
    |(weno5LinearFlux (weno5Stencil f x h) -
        weno5LinearFlux (weno5Stencil f (x - h) h)) / h -
      deriv f x| ≤ (1 / 16 : ℝ) * B * |h| ^ 5 := by
  rw [← weno5LinearDerivPos_def]
  exact abs_weno5LinearDerivPos_sub_deriv_le hh hf (fun y _ ↦ hbd y)

/-- Fifth-order $\mathcal{O}(h^5)$ conservative flux-difference consistency for `weno5LinearFluxNeg`
on `C⁶` functions with uniformly bounded sixth derivative `B` (wrapping
`abs_weno5LinearDerivNeg_sub_deriv_le` with sharp constant `1 / 16`). -/
theorem abs_weno5LinearFluxNeg_diff_sub_deriv_le {f : ℝ → ℝ} {h B : ℝ}
    (hh : h ≠ 0) (hf : ContDiff ℝ 6 f) (hbd : ∀ y, |iteratedDeriv 6 f y| ≤ B) (x : ℝ) :
    |(weno5LinearFluxNeg (weno5Stencil f (x + h) h) -
        weno5LinearFluxNeg (weno5Stencil f x h)) / h -
      deriv f x| ≤ (1 / 16 : ℝ) * B * |h| ^ 5 := by
  rw [← weno5LinearDerivNeg_def]
  exact abs_weno5LinearDerivNeg_sub_deriv_le hh hf (fun y _ ↦ hbd y)

/-- Local $\mathcal{O}(h^5)$ conservative flux-difference consistency for `weno5LinearDerivPos` on
any `C⁶` function `f : ℝ → ℝ` without a global derivative bound (`0 < R`, `|h| ≤ R`). -/
theorem exists_weno5LinearDerivPos_sub_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f)
    (x : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R →
      |(weno5LinearFlux (weno5Stencil f x h) -
          weno5LinearFlux (weno5Stencil f (x - h) h)) / h -
        deriv f x| ≤ C * |h| ^ 5 := by
  have hcont : ContinuousOn (iteratedDeriv 6 f) (Icc (x - 3 * R) (x + 3 * R)) :=
    (hf.continuous_iteratedDeriv 6 (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hx_mem : x ∈ Icc (x - 3 * R) (x + 3 * R) := ⟨by linarith, by linarith⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM x hx_mem)
  refine ⟨(1 / 16 : ℝ) * M, by positivity, fun hh hhR ↦ ?_⟩
  rw [← weno5LinearDerivPos_def]
  exact abs_weno5LinearDerivPos_sub_deriv_le hh hf fun y hy ↦ by
    have hy' : y ∈ Icc (x - 3 * R) (x + 3 * R) :=
      ⟨by linarith [hy.1, hhR], by linarith [hy.2, hhR]⟩
    have hb := hM y hy'
    rwa [Real.norm_eq_abs] at hb

end Weno5Extensions

/-! ### 2. Multi-Dimensional Lax–Friedrichs WENO5 Operators (Scalar and Vector Systems) -/

section MultiDLF5

private lemma gridShift_add_single {d : ℕ} (h : ℝ) (k : Fin d) (m : ℤ) (P : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridShift h k m (x + EuclideanSpace.single k P) =
      gridShift h k m x + EuclideanSpace.single k P := by
  simp only [gridShift_apply]; rw [add_right_comm]

private def finPrevEquiv5 (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨if i.val = 0 then n - 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if i.val + 1 = n then 0 else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩
  left_inv i := Fin.ext (by
    dsimp only; have := i.isLt
    by_cases h : i.val = 0 <;> simp only [h, ↓reduceIte] <;> split_ifs <;> omega)
  right_inv i := Fin.ext (by
    dsimp only; have := i.isLt
    by_cases h : i.val + 1 = n
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel])

private def gridShiftPrevEquiv5 {d : ℕ} (N : Fin d → ℕ) (k : Fin d) :
    ((j : Fin d) → Fin (N j)) ≃ ((j : Fin d) → Fin (N j)) :=
  Equiv.piCongrRight fun j ↦ if j = k then finPrevEquiv5 (N j) else Equiv.refl (Fin (N j))

private lemma gridShiftPrevEquiv5_apply {d : ℕ} (N : Fin d → ℕ) (k : Fin d)
    (p : (j : Fin d) → Fin (N j)) (j : Fin d) :
    gridShiftPrevEquiv5 N k p j = if j = k then finPrevEquiv5 (N j) (p j) else p j := by
  by_cases h : j = k <;> simp [gridShiftPrevEquiv5, h]

private lemma sum_single_apply5 {d : ℕ} (f : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, EuclideanSpace.single i (f i)) j = f j := by
  change (WithLp.ofLp (∑ i : Fin d, EuclideanSpace.single i (f i))) j = f j
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]

private lemma xGrid_gridShiftPrevEquiv5 {d : ℕ} (dx : Fin d → ℝ) (N : Fin d → ℕ) (k : Fin d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : (j : Fin d) → Fin (N j)) :
    let xGrid : ((j : Fin d) → Fin (N j)) → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ x₀ + ∑ j : Fin d, EuclideanSpace.single j (((q j : ℕ) : ℝ) * dx j)
    xGrid (gridShiftPrevEquiv5 N k p) =
      gridShift (dx k) k (-1) (xGrid p) +
        if (p k).val = 0 then EuclideanSpace.single k ((N k : ℝ) * dx k) else 0 := by
  intro xGrid
  have hpos : 0 < N k := Nat.pos_of_ne_zero (by have := (p k).isLt; omega)
  ext j
  simp only [xGrid, gridShift_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    sum_single_apply5, PiLp.single_apply, gridShiftPrevEquiv5_apply]
  by_cases hjk : j = k
  · subst hjk
    by_cases hp0 : (p j).val = 0
    · simp only [↓reduceIte, finPrevEquiv5, Equiv.coe_fn_mk, hp0, Nat.cast_zero, zero_mul,
        PiLp.single_apply, Int.cast_neg, Int.cast_one, Nat.cast_sub (Nat.succ_le_of_lt hpos),
        Nat.cast_one]
      ring
    · have hp1 : 1 ≤ (p j).val := Nat.one_le_iff_ne_zero.mpr hp0
      simp only [↓reduceIte, finPrevEquiv5, Equiv.coe_fn_mk, hp0, PiLp.zero_apply, Int.cast_neg,
        Int.cast_one, Nat.cast_sub hp1, Nat.cast_one]
      ring
  · split_ifs <;> simp [hjk]

section ScalarLF5
variable {d : ℕ}

/-- Right-interface (`i + 1/2`) global Lax–Friedrichs WENO5-JS numerical flux in coordinate
direction `k` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weno5LFFlux (ε h α : ℝ)
    (Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let fP : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxPos α (Fk y (u y)) (u y)
  let fM : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxNeg α (Fk y (u y)) (u y)
  weno5ReconPos ε
      ![fP (gridShift h k (-2) x), fP (gridShift h k (-1) x), fP x,
        fP (gridShift h k 1 x), fP (gridShift h k 2 x)] +
    weno5ReconNeg ε
      ![fM (gridShift h k (-1) x), fM x, fM (gridShift h k 1 x),
        fM (gridShift h k 2 x), fM (gridShift h k 3 x)]

lemma weno5LFFlux_def (ε h α : ℝ)
    (Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFFlux ε h α Fk u k x =
      let fP : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxPos α (Fk y (u y)) (u y)
      let fM : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxNeg α (Fk y (u y)) (u y)
      weno5ReconPos ε
          ![fP (gridShift h k (-2) x), fP (gridShift h k (-1) x), fP x,
            fP (gridShift h k 1 x), fP (gridShift h k 2 x)] +
        weno5ReconNeg ε
          ![fM (gridShift h k (-1) x), fM x, fM (gridShift h k 1 x),
            fM (gridShift h k 2 x), fM (gridShift h k 3 x)] := by
  rw [weno5LFFlux]

private lemma vec5_const (a : ℝ) : ![a, a, a, a, a] = (fun _ : Fin 5 ↦ a) := by
  ext i; fin_cases i <;> rfl

/-- On a constant state `u ≡ c` and spatially constant flux `Fk y c = fc`, `weno5LFFlux` equals
`fc` for `0 < ε`. -/
theorem weno5LFFlux_const {ε : ℝ} (hε : 0 < ε) (h α c fc : ℝ)
    {Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hF : ∀ y, Fk y c = fc)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFFlux ε h α Fk (fun _ ↦ c) k x = fc := by
  rw [weno5LFFlux_def]
  simp only [hF, vec5_const, weno5ReconPos_const hε, weno5ReconNeg_const hε,
    lfFluxPos_add_lfFluxNeg]

@[simp] lemma weno5LFFlux_const_flux {ε : ℝ} (hε : 0 < ε) (h α c fc : ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFFlux ε h α (fun _ _ ↦ fc) (fun _ ↦ c) k x = fc :=
  weno5LFFlux_const hε h α c fc (fun _ ↦ rfl) k x

/-- Periodicity of `weno5LFFlux` under a shift `P` along direction `k`. -/
theorem weno5LFFlux_periodic (ε h α P : ℝ)
    {Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d}
    (hu : ∀ y, u (y + EuclideanSpace.single k P) = u y)
    (hF : ∀ y s, Fk (y + EuclideanSpace.single k P) s = Fk y s)
    (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFFlux ε h α Fk u k (x + EuclideanSpace.single k P) = weno5LFFlux ε h α Fk u k x := by
  rw [weno5LFFlux_def, weno5LFFlux_def]
  simp only [gridShift_add_single, hu, hF]

/-- Multi-dimensional conservative Lax–Friedrichs WENO5 divergence operator on
`EuclideanSpace ℝ (Fin d)`: `∑ k, (F̂_k(x) - F̂_k(x - dx_k e_k)) / dx_k`. -/
noncomputable def weno5LFDivOp (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d,
    (weno5LFFlux ε (dx k) (α k) (F k) u k x -
      weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) x)) / dx k

lemma weno5LFDivOp_def (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFDivOp ε dx α F u x =
      ∑ k : Fin d,
        (weno5LFFlux ε (dx k) (α k) (F k) u k x -
          weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) x)) / dx k := by
  rw [weno5LFDivOp]

/-- Zero divergence on constant states when each flux component is spatially constant (`0 < ε`). -/
theorem weno5LFDivOp_const {ε : ℝ} (hε : 0 < ε) (dx α : Fin d → ℝ) (c : ℝ) (fc : Fin d → ℝ)
    {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hF : ∀ k y, F k y c = fc k)
    (x : EuclideanSpace ℝ (Fin d)) : weno5LFDivOp ε dx α F (fun _ ↦ c) x = 0 := by
  rw [weno5LFDivOp_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [weno5LFFlux_const hε _ _ c (fc k) (hF k), weno5LFFlux_const hε _ _ c (fc k) (hF k),
    sub_self, zero_div]

@[simp] lemma weno5LFDivOp_const_flux {ε : ℝ} (hε : 0 < ε) (dx α : Fin d → ℝ) (c : ℝ)
    (fc : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFDivOp ε dx α (fun k _ _ ↦ fc k) (fun _ ↦ c) x = 0 :=
  weno5LFDivOp_const hε dx α c fc (fun _ _ ↦ rfl) x

/-- Exact 1D telescoping flux conservation along any coordinate direction `k : Fin d` with
`dx k ≠ 0`. -/
theorem weno5LFDivOp_telescoping (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d) (hdx : dx k ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    dx k *
      (∑ j ∈ Finset.range N,
        (weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k (j : ℤ) x₀) -
          weno5LFFlux ε (dx k) (α k) (F k) u k
            (gridShift (dx k) k (-1) (gridShift (dx k) k (j : ℤ) x₀))) / dx k) =
      weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k ((N : ℤ) - 1) x₀) -
        weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) x₀) := by
  let g : ℕ → ℝ := fun j ↦
    weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k ((j : ℤ) - 1) x₀)
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range N,
      dx k *
        ((weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k (j : ℤ) x₀) -
          weno5LFFlux ε (dx k) (α k) (F k) u k
            (gridShift (dx k) k (-1) (gridShift (dx k) k (j : ℤ) x₀))) / dx k) =
        g (j + 1) - g j := fun j _ ↦ by
    rw [mul_div_cancel₀ _ hdx, gridShift_add]
    simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_add_eq_sub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g N]; simp [g]

/-- Exact multi-dimensional discrete conservation on any periodic Cartesian grid: when `u` and
each `F k` are periodic along axis `k` with period `(N k : ℝ) * dx k`, the sum of `weno5LFDivOp`
over the periodic grid vanishes identically. -/
theorem weno5LFDivOp_sum_periodic_eq_zero (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : Fin d → ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hu : ∀ k y, u (y + EuclideanSpace.single k ((N k : ℝ) * dx k)) = u y)
    (hF : ∀ k y s, F k (y + EuclideanSpace.single k ((N k : ℝ) * dx k)) s = F k y s) :
    ∑ p : (j : Fin d) → Fin (N j),
      weno5LFDivOp ε dx α F u
        (x₀ + ∑ j : Fin d, EuclideanSpace.single j (((p j : ℕ) : ℝ) * dx j)) = 0 := by
  let xGrid : ((j : Fin d) → Fin (N j)) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ x₀ + ∑ j : Fin d, EuclideanSpace.single j (((p j : ℕ) : ℝ) * dx j)
  change ∑ p, weno5LFDivOp ε dx α F u (xGrid p) = 0
  simp_rw [weno5LFDivOp_def]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  suffices hshift :
      ∑ p : (j : Fin d) → Fin (N j),
        weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) (xGrid p)) =
      ∑ p : (j : Fin d) → Fin (N j), weno5LFFlux ε (dx k) (α k) (F k) u k (xGrid p) by
    rw [hshift, sub_self, zero_div]
  have hcomp : ∀ p : (j : Fin d) → Fin (N j),
      weno5LFFlux ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) (xGrid p)) =
        weno5LFFlux ε (dx k) (α k) (F k) u k (xGrid (gridShiftPrevEquiv5 N k p)) := fun p ↦ by
    have hx : xGrid (gridShiftPrevEquiv5 N k p) = gridShift (dx k) k (-1) (xGrid p) +
        if (p k).val = 0 then EuclideanSpace.single k ((N k : ℝ) * dx k) else 0 :=
      xGrid_gridShiftPrevEquiv5 dx N k x₀ p
    by_cases hp0 : (p k).val = 0
    · simp only [hp0, ↓reduceIte] at hx
      rw [hx, weno5LFFlux_periodic ε (dx k) (α k) ((N k : ℝ) * dx k) (hu k) (hF k)]
    · simp only [hp0, ↓reduceIte, add_zero] at hx
      rw [hx]
  simp_rw [hcomp]
  exact Equiv.sum_comp (gridShiftPrevEquiv5 N k)
    (fun p ↦ weno5LFFlux ε (dx k) (α k) (F k) u k (xGrid p))

end ScalarLF5

section VectorLF5
variable {d m : ℕ}

/-- Componentwise right-interface (`i + 1/2`) global Lax–Friedrichs WENO5-JS numerical flux for a
system of conservation laws `F_k : (Fin m → ℝ) → (Fin m → ℝ)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weno5LFFluxVec (ε h α : ℝ)
    (Fk : (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (c : Fin m) : ℝ :=
  let fP : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxPos α (Fk (u y) c) (u y c)
  let fM : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxNeg α (Fk (u y) c) (u y c)
  weno5ReconPos ε
      ![fP (gridShift h k (-2) x), fP (gridShift h k (-1) x), fP x,
        fP (gridShift h k 1 x), fP (gridShift h k 2 x)] +
    weno5ReconNeg ε
      ![fM (gridShift h k (-1) x), fM x, fM (gridShift h k 1 x),
        fM (gridShift h k 2 x), fM (gridShift h k 3 x)]

lemma weno5LFFluxVec_def (ε h α : ℝ)
    (Fk : (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (c : Fin m) :
    weno5LFFluxVec ε h α Fk u k x c =
      let fP : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxPos α (Fk (u y) c) (u y c)
      let fM : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxNeg α (Fk (u y) c) (u y c)
      weno5ReconPos ε
          ![fP (gridShift h k (-2) x), fP (gridShift h k (-1) x), fP x,
            fP (gridShift h k 1 x), fP (gridShift h k 2 x)] +
        weno5ReconNeg ε
          ![fM (gridShift h k (-1) x), fM x, fM (gridShift h k 1 x),
            fM (gridShift h k 2 x), fM (gridShift h k 3 x)] := by
  rw [weno5LFFluxVec]

lemma weno5LFFluxVec_eq_scalar (ε h α : ℝ)
    (Fk : (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (c : Fin m) :
    weno5LFFluxVec ε h α Fk u k x c =
      weno5LFFlux ε h α (fun y _ ↦ Fk (u y) c) (fun y ↦ u y c) k x := by
  rw [weno5LFFluxVec_def, weno5LFFlux_def]

/-- Multi-dimensional conservative Lax–Friedrichs WENO5 divergence operator for a system of
conservation laws `F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weno5LFDivOpVec (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin m) : ℝ :=
  ∑ k : Fin d,
    (weno5LFFluxVec ε (dx k) (α k) (F k) u k x c -
      weno5LFFluxVec ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) x) c) / dx k

lemma weno5LFDivOpVec_def (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin m) :
    weno5LFDivOpVec ε dx α F u x c =
      ∑ k : Fin d,
        (weno5LFFluxVec ε (dx k) (α k) (F k) u k x c -
          weno5LFFluxVec ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) x) c) / dx k := by
  rw [weno5LFDivOpVec]

lemma weno5LFDivOpVec_eq_scalar (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin m) :
    weno5LFDivOpVec ε dx α F u x c =
      weno5LFDivOp ε dx α (fun k y _ ↦ F k (u y) c) (fun y ↦ u y c) x := by
  rw [weno5LFDivOpVec_def, weno5LFDivOp_def]
  simp_rw [weno5LFFluxVec_eq_scalar]

/-- Constant-state consistency of `weno5LFFluxVec` (`0 < ε`). -/
@[simp] theorem weno5LFFluxVec_const {ε : ℝ} (hε : 0 < ε) (h α : ℝ)
    (Fk : (Fin m → ℝ) → (Fin m → ℝ)) (v₀ : Fin m → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFFluxVec ε h α Fk (fun _ ↦ v₀) k x = Fk v₀ := by
  ext c
  rw [weno5LFFluxVec_eq_scalar]
  exact weno5LFFlux_const hε h α (v₀ c) (Fk v₀ c) (fun _ ↦ rfl) k x

/-- Constant-state annihilation of `weno5LFDivOpVec` (`0 < ε`). -/
@[simp] theorem weno5LFDivOpVec_const {ε : ℝ} (hε : 0 < ε) (dx α : Fin d → ℝ)
    (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (v₀ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFDivOpVec ε dx α F (fun _ ↦ v₀) x = 0 := by
  ext c
  rw [weno5LFDivOpVec_eq_scalar]
  exact weno5LFDivOp_const hε dx α (v₀ c) (fun k ↦ F k v₀ c) (fun _ _ ↦ rfl) x

/-- Periodicity of `weno5LFFluxVec` under a shift `P` along direction `k`. -/
theorem weno5LFFluxVec_periodic (ε h α P : ℝ)
    (Fk : (Fin m → ℝ) → (Fin m → ℝ)) {u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)} {k : Fin d}
    (hu : ∀ y, u (y + EuclideanSpace.single k P) = u y)
    (x : EuclideanSpace ℝ (Fin d)) :
    weno5LFFluxVec ε h α Fk u k (x + EuclideanSpace.single k P) =
      weno5LFFluxVec ε h α Fk u k x := by
  ext c
  rw [weno5LFFluxVec_eq_scalar, weno5LFFluxVec_eq_scalar]
  exact weno5LFFlux_periodic ε h α P (fun y ↦ by rw [hu y]) (fun y _ ↦ by rw [hu y]) x

/-- Exact 1D telescoping flux conservation for `weno5LFDivOpVec` along direction `k` (`dx k ≠ 0`).
-/
theorem weno5LFDivOpVec_telescoping (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (k : Fin d) (hdx : dx k ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    dx k •
      (∑ j ∈ Finset.range N,
        (weno5LFFluxVec ε (dx k) (α k) (F k) u k (gridShift (dx k) k (j : ℤ) x₀) -
          weno5LFFluxVec ε (dx k) (α k) (F k) u k
            (gridShift (dx k) k (-1) (gridShift (dx k) k (j : ℤ) x₀))) /
          fun _ ↦ dx k) =
      weno5LFFluxVec ε (dx k) (α k) (F k) u k (gridShift (dx k) k ((N : ℤ) - 1) x₀) -
        weno5LFFluxVec ε (dx k) (α k) (F k) u k (gridShift (dx k) k (-1) x₀) := by
  ext c
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.div_apply, Pi.sub_apply]
  exact weno5LFDivOp_telescoping ε dx α (fun j y _ ↦ F j (u y) c) (fun y ↦ u y c) k hdx x₀ N

/-- Exact multi-dimensional discrete conservation for vector systems on any periodic Cartesian
grid: when `u` is periodic along each axis `k` with period `(N k : ℝ) * dx k`, the sum of
`weno5LFDivOpVec` over the periodic grid vanishes identically in `Fin m → ℝ`. -/
theorem weno5LFDivOpVec_sum_periodic_eq_zero (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (N : Fin d → ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hu : ∀ k y, u (y + EuclideanSpace.single k ((N k : ℝ) * dx k)) = u y) :
    ∑ p : (j : Fin d) → Fin (N j),
      weno5LFDivOpVec ε dx α F u
        (x₀ + ∑ j : Fin d, EuclideanSpace.single j (((p j : ℕ) : ℝ) * dx j)) = 0 := by
  ext c
  simp only [Finset.sum_apply, Pi.zero_apply, weno5LFDivOpVec_eq_scalar]
  exact weno5LFDivOp_sum_periodic_eq_zero ε dx α (fun k y _ ↦ F k (u y) c) (fun y ↦ u y c)
    N x₀ (fun k y ↦ by rw [hu k y]) (fun k y _ ↦ by rw [hu k y])

end VectorLF5
end MultiDLF5

/-! ### 3. WENO5 Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-oscillatory weight concentration near steps at `ε = 1 / 100`: on `(0, 0, 0, 1, 1)` the
smooth left substencil receives `weno5JSWeight ... 0 > 999 / 1000` while the cross-jump right
substencil receives `< 1 / 10000`, and symmetrically on `(1, 1, 0, 0, 0)`. -/
theorem weno5JSWeight_revStep_gt_and_lt :
    ((999 / 1000 : ℝ) < weno5JSWeight (1 / 100) ![0, 0, 0, 1, 1] 0 ∧
      weno5JSWeight (1 / 100) ![0, 0, 0, 1, 1] 2 < 1 / 10000) ∧
      ((999 / 1000 : ℝ) < weno5JSWeight (1 / 100) ![1, 1, 0, 0, 0] 2 ∧
        weno5JSWeight (1 / 100) ![1, 1, 0, 0, 0] 0 < 1 / 10000) := by
  simp only [weno5JSWeight_def, weno5PowerWeight_def, Fin.sum_univ_three, weno5PowerAlpha_def,
    weno5LinearWeight_zero, weno5LinearWeight_one, weno5LinearWeight_two,
    weno5JSBeta_zero, weno5JSBeta_one, weno5JSBeta_two]
  norm_num

/-- Strict separation witness: on `(0, 0, 0, 1, 1)` at `ε = 1 / 100`, nonlinear `weno5ReconPos`
remains `< 1 / 1000` whereas the ideal linear stencil equals `2 / 5`. -/
theorem weno5ReconPos_step_lt_one_div_1000 :
    weno5ReconPos (1 / 100) ![0, 0, 0, 1, 1] < 1 / 1000 ∧
      weno5LinearFlux ![0, 0, 0, 1, 1] = 2 / 5 ∧
      weno5ReconPos (1 / 100) ![0, 0, 0, 1, 1] ≠ weno5LinearFlux ![0, 0, 0, 1, 1] := by
  simp only [weno5ReconPos_def, weno5Recon_def, Fin.sum_univ_three, weno5LinearFlux_def,
    weno5JSWeight_def, weno5PowerWeight_def, weno5PowerAlpha_def, weno5LinearWeight_zero,
    weno5LinearWeight_one, weno5LinearWeight_two, weno5JSBeta_zero, weno5JSBeta_one,
    weno5JSBeta_two, weno5FluxCand_zero, weno5FluxCand_one, weno5FluxCand_two]
  norm_num

/-- Quartic-quintic cell-average separation witness: `weno5LinearFlux` is exact on cell averages of
`t ↦ t ^ 4` at `x = 0, h = 1` (recovering `(1 / 2) ^ 4 = 1 / 16`), while on cell averages of
`t ↦ t ^ 5` (`y ^ 5 + 5 / 6 * y ^ 3 + 1 / 16 * y`) it yields `-63 / 32 ≠ (1 / 2) ^ 5`. -/
theorem weno5LinearFlux_quartic_vs_quintic_cellAvg :
    let cellAvg4 := fun y : ℝ ↦ y ^ 4 + y ^ 2 / 2 + 1 / 80
    let cellAvg5 := fun y : ℝ ↦ y ^ 5 + 5 / 6 * y ^ 3 + 1 / 16 * y
    weno5LinearFlux (weno5Stencil cellAvg4 0 1) = (1 / 2 : ℝ) ^ 4 ∧
      weno5LinearFlux (weno5Stencil cellAvg5 0 1) = -(63 / 32 : ℝ) ∧
      weno5LinearFlux (weno5Stencil cellAvg5 0 1) ≠ (1 / 2 : ℝ) ^ 5 := by
  dsimp only; simp only [weno5LinearFlux_def, weno5Stencil_zero, weno5Stencil_one,
    weno5Stencil_two, weno5Stencil_three, weno5Stencil_four]
  norm_num

/-- Quintic-sextic flux-difference separation witness: the conservative difference of
`weno5LinearFlux` is exact on `t ↦ t ^ 5` at `x = 0` (`= 0`) while on `t ↦ t ^ 6` it produces
`-12 * h ^ 5` (`≠ 0` for `h ≠ 0`). -/
theorem weno5LinearFlux_diff_quintic_vs_sextic {h : ℝ} (hh : h ≠ 0) :
    (weno5LinearFlux (weno5Stencil (fun y : ℝ ↦ y ^ 5) 0 h) -
        weno5LinearFlux (weno5Stencil (fun y : ℝ ↦ y ^ 5) (-h) h)) / h = 0 ∧
      (weno5LinearFlux (weno5Stencil (fun y : ℝ ↦ y ^ 6) 0 h) -
        weno5LinearFlux (weno5Stencil (fun y : ℝ ↦ y ^ 6) (-h) h)) / h = -(12 : ℝ) * h ^ 5 ∧
      -(12 : ℝ) * h ^ 5 ≠ 0 := by
  simp only [weno5LinearFlux_def, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two,
    weno5Stencil_three, weno5Stencil_four]
  refine ⟨by field_simp; ring, by field_simp; ring, ?_⟩
  exact mul_ne_zero (by norm_num : -(12 : ℝ) ≠ 0) (pow_ne_zero 5 hh)

/-- Non-vacuity witness for the 2-component 1D/2D conservative Lax–Friedrichs WENO5 system operator
with acoustic-wave flux `F_k(u) = (u₁, c² u₀)`: constant states are annihilated and periodic
grid sums vanish identically. -/
private theorem weno5LFDivOpVec_twoComp_witness (c ε : ℝ) (hε : 0 < ε) (dx α : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) (N : Fin 2 → ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (hu : ∀ k y, u (y + EuclideanSpace.single k ((N k : ℝ) * dx k)) = u y) (v₀ : Fin 2 → ℝ) :
    let F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ v ↦ ![v 1, c ^ 2 * v 0]
    weno5LFDivOpVec ε dx α F (fun _ ↦ v₀) x₀ = 0 ∧
      ∑ p : (j : Fin 2) → Fin (N j),
        weno5LFDivOpVec ε dx α F u
          (x₀ + ∑ j : Fin 2, EuclideanSpace.single j (((p j : ℕ) : ℝ) * dx j)) = 0 := by
  intro F
  exact ⟨weno5LFDivOpVec_const hε dx α F v₀ x₀,
    weno5LFDivOpVec_sum_periodic_eq_zero ε dx α F u N x₀ hu⟩

end Witnesses

end PaperLib.NumericalAnalysis
