module

public import PaperLib.NumericalAnalysis.FiniteVolume.GodunovFlux
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Scalar Riemann-Fan Invariant Domains and Entropy Inequalities for 3-Point Monotone Schemes

Develops scalar invariant-domain and discrete entropy theory for directional finite-volume Riemann
averages and Godlewski–Raviart three-point monotone conservative schemes with flux
`f: ℝ → EuclideanSpace ℝ (Fin d)` (`d: ℕ`):

1. **Harten–Lax–van Leer / Lax–Friedrichs Riemann-fan averages**
: `riemannFanAvg`, extremum/domain preservation
   (`riemannFanAvg_mem_uIcc`, `riemannFanAvg_mem_Icc`), Kružkov inequalities
   (`riemannFanAvg_kruzkov_le`), and convex entropy inequalities (`riemannFanAvg_entropy_le_of_*`).
2. **Godlewski–Raviart 3-point monotone conservative schemes**:
   `IsMonotoneConservativeFlux` (`L₁, L₂` Lipschitz bounds, duality `neg`, `continuousOn_diag`),
   `threePointStep`, sharp-CFL monotonicity and invariant domains under `L₁ + L₂ ≤ 2 * α`,
   `kruzkovNumericalFlux` (`threePointStep_kruzkov_le`), and `numericalEntropyFlux` for $C^2$
   convex entropies (`threePointStep_entropy_le`).
3. **Directional Godunov / Rusanov bridges and sharpness witnesses**:
   `godunovDirFlux`, `rusanovDirFlux`, `threePointStep_rusanovDirFlux_eq`, 2D Burgers dissipation
   witness, and CFL-violation counterexamples.

## References

* Florent Renac, *Maximum principle preserving time implicit DGSEM for nonlinear scalar
  conservation laws*, arXiv:2406.14317 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace NNReal Topology

namespace NumericalAnalysis.FiniteVolume

/-! ### Private Helpers -/

section Helpers

private lemma inner_lip_bound {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M)) (n : EuclideanSpace ℝ (Fin d))
    {u v : ℝ} (hu : u ∈ Set.Icc m M) (hv : v ∈ Set.Icc m M) :
    |⟪f u - f v, n⟫_ℝ| ≤ (Lf : ℝ) * ‖n‖ * |u - v| :=
  ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (by simpa only [dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul u hu v hv)
    (norm_nonneg n))).trans_eq (by ring)

private lemma directional_lipschitzOnWith {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M)) (n : EuclideanSpace ℝ (Fin d)) :
    LipschitzOnWith (Lf * ‖n‖₊) (fun u ↦ ⟪f u, n⟫_ℝ) (Set.Icc m M) :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← inner_sub_left, NNReal.coe_mul, coe_nnNorm]
    exact inner_lip_bound hLip n hu hv

private lemma abs_inner_deriv_le_alpha {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hCFL : (Lf : ℝ) * ‖n‖ ≤ α) {f'_n : ℝ → ℝ}
    (hf' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt (fun w ↦ ⟪f w, n⟫_ℝ) (f'_n u) (Set.Icc m M) u)
    {x : ℝ} (hx : x ∈ Set.Ioo m M) : |f'_n x| ≤ α := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp
    ((hf' x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))).abs ?_
  filter_upwards [inter_mem_nhdsWithin {x}ᶜ (isOpen_Ioo.mem_nhds hx)] with y hy
  rw [slope_def_field, abs_div, ← inner_sub_left, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy.1))]
  exact (inner_lip_bound hLip n ⟨hy.2.1.le, hy.2.2.le⟩ ⟨hx.1.le, hx.2.le⟩).trans
    (mul_le_mul_of_nonneg_right hCFL (abs_nonneg _))

private lemma convexOn_derivWithin_mono {η η' : ℝ → ℝ} {m M : ℝ}
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η)
    (hη' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt η (η' u) (Set.Icc m M) u) :
    MonotoneOn η' (Set.Icc m M) := fun x hx y hy hxy ↦
  (eq_or_lt_of_le hxy).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    (hη_conv.le_slope_of_hasDerivWithinAt hx hy hlt (hη' x hx)).trans
      (hη_conv.slope_le_of_hasDerivWithinAt hx hy hlt (hη' y hy))

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {g g' : ℝ → ℝ} {m M a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc m M)
    (hg : ∀ x ∈ Set.Icc m M, HasDerivWithinAt g (g' x) (Set.Icc m M) x)
    (hg'_int : IntervalIntegrable g' volume a b) : ∫ x in a..b, g' x = g b - g a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun x hx ↦ (hg x (hsub hx)).continuousWithinAt.mono hsub)
    (fun x hx ↦ ((hg x (hsub ⟨hx.1.le, hx.2.le⟩)).hasDerivAt (Icc_mem_nhds
      ((hsub (left_mem_Icc.mpr hab)).1.trans_lt hx.1)
      (hx.2.trans_le (hsub (right_mem_Icc.mpr hab)).2))).hasDerivWithinAt) hg'_int

private lemma intervalIntegral_max_sub_eq {η η' η'' : ℝ → ℝ} {m M w : ℝ}
    (hmw : m ≤ w) (hwM : w ≤ M)
    (hη' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt η (η' u) (Set.Icc m M) u)
    (hη'' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt η' (η'' u) (Set.Icc m M) u)
    (hη''_cont : ContinuousOn η'' (Set.Icc m M)) :
    η m + η' m * (w - m) + ∫ K in m..M, η'' K * max (w - K) 0 = η w := by
  have hsub : Set.Icc m w ⊆ Set.Icc m M := Set.Icc_subset_Icc_right hwM
  have hint : ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ Set.Icc m M →
      IntervalIntegrable (fun K ↦ η'' K * max (w - K) 0) volume a b := fun hab hs ↦
    ((hη''_cont.mono hs).mul
      (by fun_prop : Continuous fun K ↦ max (w - K) 0).continuousOn).intervalIntegrable_of_Icc hab
  have hzero : ∫ K in w..M, η'' K * max (w - K) 0 = 0 := (intervalIntegral.integral_congr
    fun K hK ↦ by rw [Set.uIcc_of_le hwM] at hK; simp [max_eq_right (sub_nonpos.mpr hK.1)]).trans
    intervalIntegral.integral_zero
  have hleft : ∫ K in m..w, η'' K * max (w - K) 0 = ∫ K in m..w, (w - K) * η'' K :=
    intervalIntegral.integral_congr fun K hK ↦ by
      rw [Set.uIcc_of_le hmw] at hK; rw [max_eq_left (sub_nonneg.mpr hK.2), mul_comm]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun K _ ↦ ((hasDerivWithinAt_id K (Set.uIcc m w)).const_sub w :
      HasDerivWithinAt (fun x ↦ w - x) (-1) (Set.uIcc m w) K))
    (fun K hK ↦ by rw [Set.uIcc_of_le hmw] at hK ⊢; exact (hη'' K (hsub hK)).mono hsub)
    intervalIntegrable_const ((hη''_cont.mono hsub).intervalIntegrable_of_Icc hmw)
  dsimp only [id_eq] at hibp
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hmw hsub hη'
    (ContinuousOn.intervalIntegrable_of_Icc hmw fun K hK ↦
      (hη'' K (hsub hK)).continuousWithinAt.mono hsub)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hmw hsub)
    (hint hwM (Set.Icc_subset_Icc_left hmw)), hzero, add_zero, hleft, hibp]
  simp only [sub_self, zero_mul, neg_mul, intervalIntegral.integral_neg, zero_sub,
    sub_neg_eq_add, one_mul]; linarith

private lemma integral_ibp_cutoff_eq {φ η' η'' ψ : ℝ → ℝ} {m M w : ℝ}
    (hmw : m ≤ w) (hwM : w ≤ M) (hφ_cont : ContinuousOn φ (Set.Icc m M))
    (hη'' : ∀ x ∈ Set.Icc m M, HasDerivWithinAt η' (η'' x) (Set.Icc m M) x)
    (hη''_cont : ContinuousOn η'' (Set.Icc m M))
    (hψ_left : ∀ K ∈ Set.Icc m w, ψ K = φ w - φ K) (hψ_right : ∀ K ∈ Set.Icc w M, ψ K = 0) :
    IntervalIntegrable (fun K ↦ η'' K * ψ K) volume m M ∧
      ∫ K in m..M, η'' K * ψ K = η' w * φ w - η' m * φ w - ∫ K in m..w, η'' K * φ K := by
  have hsub : Set.Icc m w ⊆ Set.Icc m M := Set.Icc_subset_Icc_right hwM
  have hint_L : IntervalIntegrable (fun K ↦ η'' K * ψ K) volume m w := (ContinuousOn.congr
    (f := fun K ↦ η'' K * (φ w - φ K)) ((hη''_cont.mono hsub).mul
      (continuousOn_const.sub (hφ_cont.mono hsub))) fun K hK ↦ by rw [hψ_left K hK])
    |>.intervalIntegrable_of_Icc hmw
  have hint_R : IntervalIntegrable (fun K ↦ η'' K * ψ K) volume w M :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc w M)).congr
      fun K hK ↦ by rw [hψ_right K hK, mul_zero]).intervalIntegrable_of_Icc hwM
  refine ⟨hint_L.trans hint_R, ?_⟩
  have hR0 : ∫ K in w..M, η'' K * ψ K = 0 := (intervalIntegral.integral_congr fun K hK ↦ by
    rw [Set.uIcc_of_le hwM] at hK
    rw [hψ_right K hK, mul_zero]).trans intervalIntegral.integral_zero
  have hcongr : ∫ K in m..w, η'' K * ψ K = ∫ K in m..w, (η'' K * φ w - η'' K * φ K) :=
    intervalIntegral.integral_congr fun K hK ↦ by
      rw [Set.uIcc_of_le hmw] at hK; rw [hψ_left K hK]; ring
  have h1 : IntervalIntegrable (fun K ↦ η'' K * φ w) volume m w :=
    ((hη''_cont.mono hsub).mul_const (φ w)).intervalIntegrable_of_Icc hmw
  have h2 : IntervalIntegrable (fun K ↦ η'' K * φ K) volume m w :=
    ((hη''_cont.mono hsub).mul (hφ_cont.mono hsub)).intervalIntegrable_of_Icc hmw
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R, hR0, add_zero, hcongr,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
    integral_eq_sub_of_hasDerivWithinAt_Icc hmw hsub hη''
      ((hη''_cont.mono hsub).intervalIntegrable_of_Icc hmw)]; ring

private lemma integral_kruzkov_posPart_lift {η'' lhs rhs1 rhs2 rhs3 : ℝ → ℝ} {m M α : ℝ}
    (hmM : m ≤ M) (hη''_nn : ∀ K ∈ Set.Icc m M, 0 ≤ η'' K)
    (h0 : IntervalIntegrable (fun K ↦ η'' K * lhs K) volume m M)
    (h1 : IntervalIntegrable (fun K ↦ η'' K * rhs1 K) volume m M)
    (h2 : IntervalIntegrable (fun K ↦ η'' K * rhs2 K) volume m M)
    (h3 : IntervalIntegrable (fun K ↦ η'' K * rhs3 K) volume m M)
    (hpt : ∀ K ∈ Set.Icc m M, lhs K ≤ rhs1 K - (rhs2 K - rhs3 K) / (2 * α)) :
    ∫ K in m..M, η'' K * lhs K ≤ (∫ K in m..M, η'' K * rhs1 K) -
      ((∫ K in m..M, η'' K * rhs2 K) - (∫ K in m..M, η'' K * rhs3 K)) / (2 * α) := by
  have heq : (fun K ↦ η'' K * (rhs1 K - (rhs2 K - rhs3 K) / (2 * α))) =
      fun K ↦ η'' K * rhs1 K - (1 / (2 * α)) * (η'' K * rhs2 K - η'' K * rhs3 K) := by ext K; ring
  have hm := intervalIntegral.integral_mono_on hmM h0
    (by rw [heq]; exact h1.sub ((h2.sub h3).const_mul _)) fun K hK ↦
      mul_le_mul_of_nonneg_left (hpt K hK) (hη''_nn K hK)
  rw [heq, intervalIntegral.integral_sub h1 ((h2.sub h3).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h2 h3] at hm
  exact hm.trans_eq (by ring)

private lemma abs_max_sub_max_le {a x y : ℝ} : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya <;>
    simp only [max_eq_left, max_eq_right, sub_self, abs_zero, abs_nonneg, *]
  · exact le_rfl
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_sub_comm a y, abs_of_nonneg (by linarith), abs_sub_comm x y,
      abs_of_nonneg (by linarith)]; linarith

private lemma unit_single_norm {d : ℕ} (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.single_apply]
  by nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

end Helpers

/-! ### 1. Harten–Lax–van Leer / Lax–Friedrichs Scalar Riemann-Fan Averages -/

section RiemannFan

variable {d : ℕ}

/-- Directional Harten–Lax–van Leer / Lax–Friedrichs scalar Riemann-fan intermediate average
`(uL + uR) / 2 - ⟪f uR - f uL, n⟫_ℝ / (2 * α)`. -/
noncomputable def riemannFanAvg (f : ℝ → EuclideanSpace ℝ (Fin d)) (uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) : ℝ :=
  (uL + uR) / 2 - ⟪f uR - f uL, n⟫_ℝ / (2 * α)

/-- Definitional unfolding of `riemannFanAvg`. -/
theorem riemannFanAvg_def (f : ℝ → EuclideanSpace ℝ (Fin d)) (uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    riemannFanAvg f uL uR n α = (uL + uR) / 2 - ⟪f uR - f uL, n⟫_ℝ / (2 * α) := by rfl

/-- Diagonal consistency of `riemannFanAvg`: equal left and right states yield `u`. -/
@[simp, grind =]
theorem riemannFanAvg_self (f : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) : riemannFanAvg f u u n α = u := by
  rw [riemannFanAvg_def, sub_self, inner_zero_left, zero_div, sub_zero]; ring

/-- Orientation-reversal invariance of `riemannFanAvg`. -/
theorem riemannFanAvg_neg_dir (f : ℝ → EuclideanSpace ℝ (Fin d)) (uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    riemannFanAvg f uR uL (-n) α = riemannFanAvg f uL uR n α := by
  rw [riemannFanAvg_def, riemannFanAvg_def, inner_neg_right, ← inner_neg_left, neg_sub]; ring

/-- Local extremum / invariant-interval preservation for `riemannFanAvg` under
`(Lf : ℝ) * ‖n‖ ≤ α` (`0 < α`). -/
theorem riemannFanAvg_mem_uIcc_of_mul_le {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hα_pos : 0 < α) (hCFL : (Lf : ℝ) * ‖n‖ ≤ α)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    riemannFanAvg f uL uR n α ∈ Set.uIcc uL uR := by
  have h2α : 0 < 2 * α := by positivity
  have hdiff := (inner_lip_bound hLip n huR huL).trans
    (mul_le_mul_of_nonneg_right hCFL (abs_nonneg _))
  have habs := abs_le.mp (show |⟪f uR - f uL, n⟫_ℝ / (2 * α)| ≤ |uR - uL| / 2 by
    rw [abs_div, abs_of_pos h2α, div_le_div_iff₀ h2α zero_lt_two]; linarith)
  rw [riemannFanAvg_def]; rcases le_total uL uR with h | h
  · rw [Set.uIcc_of_le h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at habs
    exact ⟨by linarith, by linarith⟩
  · rw [Set.uIcc_of_ge h]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at habs
    exact ⟨by linarith, by linarith⟩

/-- Invariant-domain preservation for `riemannFanAvg` on `Set.Icc m M` under
`(Lf : ℝ) * ‖n‖ ≤ α` (`0 < α`). -/
theorem riemannFanAvg_mem_Icc_of_mul_le {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hα_pos : 0 < α) (hCFL : (Lf : ℝ) * ‖n‖ ≤ α)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    riemannFanAvg f uL uR n α ∈ Set.Icc m M :=
  Set.uIcc_subset_Icc huL huR (riemannFanAvg_mem_uIcc_of_mul_le hLip hα_pos hCFL huL huR)

/-- Local extremum preservation for `riemannFanAvg` with `‖n‖ = 1` and `(Lf : ℝ) ≤ α`. -/
theorem riemannFanAvg_mem_uIcc {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hα_pos : 0 < α) (hCFL : (Lf : ℝ) ≤ α)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    riemannFanAvg f uL uR n α ∈ Set.uIcc uL uR :=
  riemannFanAvg_mem_uIcc_of_mul_le hLip hα_pos (by simpa [hn] using hCFL) huL huR

/-- Invariant-domain preservation for `riemannFanAvg` on `Set.Icc m M` with `‖n‖ = 1`. -/
theorem riemannFanAvg_mem_Icc {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hα_pos : 0 < α) (hCFL : (Lf : ℝ) ≤ α)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    riemannFanAvg f uL uR n α ∈ Set.Icc m M :=
  riemannFanAvg_mem_Icc_of_mul_le hLip hα_pos (by simpa [hn] using hCFL) huL huR

/-- Non-differentiable **Kružkov entropy inequality** for `riemannFanAvg` under
`(Lf : ℝ) * ‖n‖ ≤ α` (`0 < α`), valid for every threshold `K : ℝ`. -/
theorem riemannFanAvg_kruzkov_le_of_mul_le {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hα_pos : 0 < α) (hCFL : (Lf : ℝ) * ‖n‖ ≤ α)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) (K : ℝ) :
    |riemannFanAvg f uL uR n α - K| ≤
      (|uL - K| + |uR - K|) / 2 -
        ⟪(if K ≤ uR then (1 : ℝ) else -1) • (f uR - f K) -
          (if K ≤ uL then (1 : ℝ) else -1) • (f uL - f K), n⟫_ℝ / (2 * α) := by
  set uStar := riemannFanAvg f uL uR n α
  have huStar : uStar ∈ Set.Icc m M := riemannFanAvg_mem_Icc_of_mul_le hLip hα_pos hCFL huL huR
  have h2α : 0 < 2 * α := by positivity
  by_cases hK_mem : K ∈ Set.Icc m M
  · have hside : ∀ {u s : ℝ}, u ∈ Set.Icc m M → s = 1 ∨ s = -1 →
        |α * (u - K) + s * ⟪f u - f K, n⟫_ℝ| =
          α * |u - K| + s * ⟪(if K ≤ u then (1 : ℝ) else -1) • (f u - f K), n⟫_ℝ := by
      intro u s hu hs
      have hs_bd : |s * ⟪f u - f K, n⟫_ℝ| ≤ α * |u - K| := by
        rw [abs_mul]; rcases hs with rfl | rfl <;> simpa using
          (inner_lip_bound hLip n hu hK_mem).trans (mul_le_mul_of_nonneg_right hCFL (abs_nonneg _))
      rcases le_or_gt K u with h | h
      · have hnn := (abs_le.mp hs_bd).1; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hnn
        simp [h, abs_of_nonneg (by linarith : 0 ≤ α * (u - K) + s * ⟪f u - f K, n⟫_ℝ),
          abs_of_nonneg (sub_nonneg.mpr h)]
      · have hnp := (abs_le.mp hs_bd).2; rw [abs_of_neg (sub_neg.mpr h)] at hnp
        rw [ite_eq_right_iff.mpr (fun hk ↦ (not_le.mpr h hk).elim),
          abs_of_nonpos (by linarith : α * (u - K) + s * ⟪f u - f K, n⟫_ℝ ≤ 0),
          abs_of_neg (sub_neg.mpr h), neg_one_smul, inner_neg_left]; ring
    have htri : (2 * α) * |uStar - K| ≤ (α * |uL - K| + α * |uR - K|) -
        ⟪(if K ≤ uR then (1 : ℝ) else -1) • (f uR - f K) -
          (if K ≤ uL then (1 : ℝ) else -1) • (f uL - f K), n⟫_ℝ :=
      calc (2 * α) * |uStar - K| = |(2 * α) * (uStar - K)| := by rw [abs_mul, abs_of_pos h2α]
        _ ≤ |α * (uL - K) + 1 * ⟪f uL - f K, n⟫_ℝ| + |α * (uR - K) + (-1) * ⟪f uR - f K, n⟫_ℝ| := by
            rw [show (2 * α) * (uStar - K) = (α * (uL - K) + 1 * ⟪f uL - f K, n⟫_ℝ) +
                (α * (uR - K) + (-1) * ⟪f uR - f K, n⟫_ℝ) by
              dsimp only [uStar]; rw [riemannFanAvg_def, inner_sub_left, inner_sub_left,
                inner_sub_left]; field_simp [h2α.ne']; ring]
            exact abs_add_le _ _
        _ = _ := by rw [hside huL (Or.inl rfl), hside huR (Or.inr rfl), inner_sub_left]; ring
    exact ((div_le_div_of_nonneg_right htri h2α.le).trans_eq' (by field_simp [h2α.ne'])).trans_eq
      (by field_simp [h2α.ne'])
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hK_mem
    rcases hK_mem with hKm | hMK
    · simp only [hKm.le.trans huL.1, hKm.le.trans huR.1, ↓reduceIte, one_smul, inner_sub_left]
      rw [abs_of_nonneg (sub_nonneg.mpr (hKm.le.trans huStar.1)),
        abs_of_nonneg (sub_nonneg.mpr (hKm.le.trans huL.1)),
        abs_of_nonneg (sub_nonneg.mpr (hKm.le.trans huR.1))]
      dsimp only [uStar]; rw [riemannFanAvg_def, inner_sub_left]; field_simp [h2α.ne']; linarith
    · simp only [not_le.mpr (huL.2.trans_lt hMK), not_le.mpr (huR.2.trans_lt hMK), ↓reduceIte,
        neg_one_smul, inner_sub_left, inner_neg_left]
      rw [abs_sub_comm uStar K, abs_of_nonneg (sub_nonneg.mpr (huStar.2.trans hMK.le)),
        abs_sub_comm uL K, abs_of_nonneg (sub_nonneg.mpr (huL.2.trans hMK.le)),
        abs_sub_comm uR K, abs_of_nonneg (sub_nonneg.mpr (huR.2.trans hMK.le))]
      dsimp only [uStar]; rw [riemannFanAvg_def, inner_sub_left]; field_simp [h2α.ne']; linarith

/-- Non-differentiable **Kružkov entropy inequality** for `riemannFanAvg` with `‖n‖ = 1`. -/
theorem riemannFanAvg_kruzkov_le {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hα_pos : 0 < α) (hCFL : (Lf : ℝ) ≤ α)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) (K : ℝ) :
    |riemannFanAvg f uL uR n α - K| ≤
      (|uL - K| + |uR - K|) / 2 -
        ⟪(if K ≤ uR then (1 : ℝ) else -1) • (f uR - f K) -
          (if K ≤ uL then (1 : ℝ) else -1) • (f uL - f K), n⟫_ℝ / (2 * α) :=
  riemannFanAvg_kruzkov_le_of_mul_le hLip hα_pos (by simpa [hn] using hCFL) huL huR K

/-- Positive-part Kružkov inequality `max (u - K) 0` for `riemannFanAvg`. -/
theorem riemannFanAvg_posPart_kruzkov_le_of_mul_le {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {Lf : ℝ≥0} {m M α : ℝ} (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hα_pos : 0 < α) (hCFL : (Lf : ℝ) * ‖n‖ ≤ α)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) (K : ℝ) :
    max (riemannFanAvg f uL uR n α - K) 0 ≤
      (max (uL - K) 0 + max (uR - K) 0) / 2 -
        ⟪(if K ≤ uR then (1 : ℝ) else 0) • (f uR - f K) -
          (if K ≤ uL then (1 : ℝ) else 0) • (f uL - f K), n⟫_ℝ / (2 * α) := by
  have hmax : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := fun x ↦ by
    rcases le_total x 0 with h | h <;>
      [rw [max_eq_right h, abs_of_nonpos h]; rw [max_eq_left h, abs_of_nonneg h]] <;> ring
  have hinner : ⟪(if K ≤ uR then (1 : ℝ) else 0) • (f uR - f K) -
        (if K ≤ uL then (1 : ℝ) else 0) • (f uL - f K), n⟫_ℝ =
      (⟪(if K ≤ uR then (1 : ℝ) else -1) • (f uR - f K) -
          (if K ≤ uL then (1 : ℝ) else -1) • (f uL - f K), n⟫_ℝ + ⟪f uR - f uL, n⟫_ℝ) / 2 := by
    by_cases hR : K ≤ uR <;> by_cases hL : K ≤ uL <;> simp [hR, hL, inner_sub_left] <;> ring
  calc max (riemannFanAvg f uL uR n α - K) 0
      = (|riemannFanAvg f uL uR n α - K| + (riemannFanAvg f uL uR n α - K)) / 2 := hmax _
    _ ≤ ((|uL - K| + |uR - K|) / 2 - ⟪(if K ≤ uR then (1 : ℝ) else -1) • (f uR - f K) -
          (if K ≤ uL then (1 : ℝ) else -1) • (f uL - f K), n⟫_ℝ / (2 * α) +
        (((uL - K) + (uR - K)) / 2 - ⟪f uR - f uL, n⟫_ℝ / (2 * α))) / 2 :=
        div_le_div_of_nonneg_right (add_le_add
          (riemannFanAvg_kruzkov_le_of_mul_le hLip hα_pos hCFL huL huR K)
          (by rw [riemannFanAvg_def]; ring_nf; rfl)) zero_le_two
    _ = _ := by rw [hmax, hmax, hinner]; ring

private lemma monotone_antitone_sign_bound {F F' : ℝ → ℝ} {m M u v : ℝ}
    (hu : u ∈ Set.Icc m M) (hv : v ∈ Set.Icc m M)
    (hF : ∀ w ∈ Set.Icc m M, HasDerivWithinAt F (F' w) (Set.Icc m M) w)
    (hpos : ∀ w ∈ Set.Ioo u v, 0 ≤ F' w) (hneg : ∀ w ∈ Set.Ioo v u, F' w ≤ 0) : F u ≤ F v := by
  rcases le_total u v with hle | hge
  · have hsub := Set.Icc_subset_Icc hu.1 hv.2
    exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
      (fun w hw ↦ (hF w (hsub hw)).continuousWithinAt.mono hsub)
      (fun w hw ↦ by rw [interior_Icc] at hw ⊢
                     exact (hF w (Ioo_subset_Icc_self.trans hsub hw)).mono
                       (Ioo_subset_Icc_self.trans hsub))
      (fun w hw ↦ hpos w (by rwa [interior_Icc] at hw)))
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · have hsub := Set.Icc_subset_Icc hv.1 hu.2
    exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc v u)
      (fun w hw ↦ (hF w (hsub hw)).continuousWithinAt.mono hsub)
      (fun w hw ↦ by rw [interior_Icc] at hw ⊢
                     exact (hF w (Ioo_subset_Icc_self.trans hsub hw)).mono
                       (Ioo_subset_Icc_self.trans hsub))
      (fun w hw ↦ hneg w (by rwa [interior_Icc] at hw)))
      (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge

/-- Smooth / `HasDerivWithinAt` **convex entropy inequality** for `riemannFanAvg` under
`(Lf : ℝ) * ‖n‖ ≤ α` (`0 < α`). -/
theorem riemannFanAvg_entropy_le_of_hasDerivWithinAt {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {Lf : ℝ≥0} {m M α : ℝ} {η η' f'_n : ℝ → ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hα_pos : 0 < α) (hCFL : (Lf : ℝ) * ‖n‖ ≤ α)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η)
    (hη' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt η (η' u) (Set.Icc m M) u)
    (hf' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt (fun w ↦ ⟪f w, n⟫_ℝ) (f'_n u) (Set.Icc m M) u)
    (hq' : ∀ u ∈ Set.Icc m M,
      HasDerivWithinAt (fun w ↦ ⟪q w, n⟫_ℝ) (η' u * f'_n u) (Set.Icc m M) u)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (riemannFanAvg f uL uR n α) ≤ (η uL + η uR) / 2 - ⟪q uR - q uL, n⟫_ℝ / (2 * α) := by
  set uStar := riemannFanAvg f uL uR n α
  have huStar : uStar ∈ Set.Icc m M := riemannFanAvg_mem_Icc_of_mul_le hLip hα_pos hCFL huL huR
  have hη'_mono := convexOn_derivWithin_mono hη_conv hη'
  let g : ℝ → ℝ := fun w ↦ η w - η uStar - η' uStar * (w - uStar)
  let r : ℝ → ℝ := fun w ↦ ⟪q w, n⟫_ℝ - η' uStar * ⟪f w, n⟫_ℝ
  have hmono_err : ∀ (s u : ℝ), u ∈ Set.Icc m M → (s = 1 ∨ s = -1) →
      α * g uStar + s * r uStar ≤ α * g u + s * r u := fun s u hu hs ↦ by
    have hbd : ∀ w ∈ Set.Ioo m M, 0 ≤ α + s * f'_n w := fun w hw ↦ by
      have := abs_le.mp (abs_inner_deriv_le_alpha hLip hCFL hf' hw)
      rcases hs with rfl | rfl <;> linarith
    exact monotone_antitone_sign_bound (F := fun w ↦ α * g w + s * r w) huStar hu
      (fun w hw ↦ (((((hη' w hw).sub_const (η uStar)).sub
        (((hasDerivWithinAt_id w (Set.Icc m M)).sub_const uStar).const_mul (η' uStar))).const_mul
          α).add (((hq' w hw).sub ((hf' w hw).const_mul (η' uStar))).const_mul s)).congr_deriv
        (by ring))
      (fun w hw ↦ mul_nonneg (sub_nonneg.mpr (hη'_mono huStar
        ⟨huStar.1.trans hw.1.le, hw.2.le.trans hu.2⟩ hw.1.le))
        (hbd w ⟨huStar.1.trans_lt hw.1, hw.2.trans_le hu.2⟩))
      (fun w hw ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hη'_mono
        ⟨hu.1.trans hw.1.le, hw.2.le.trans huStar.2⟩ huStar hw.2.le))
        (hbd w ⟨hu.1.trans_lt hw.1, hw.2.trans_le huStar.2⟩))
  have h1 := hmono_err (-1) uR huR (Or.inr rfl)
  have h2 := hmono_err 1 uL huL (Or.inl rfl)
  have hg0 : g uStar = 0 := by simp [g]
  have h2α : 0 < 2 * α := by positivity
  have hcancel : α * (g uR + g uL) - (r uR - r uL) =
      α * (η uL + η uR - 2 * η uStar) - ⟪q uR - q uL, n⟫_ℝ := by
    have huStar_eq : 2 * α * uStar = α * (uL + uR) - (⟪f uR, n⟫_ℝ - ⟪f uL, n⟫_ℝ) := by
      dsimp only [uStar]; rw [riemannFanAvg_def, inner_sub_left]; field_simp [h2α.ne']
    dsimp only [g, r]; rw [inner_sub_left]; linear_combination η' uStar * huStar_eq
  exact ((div_le_div_of_nonneg_right (by linarith : (2 * α) * η uStar ≤
    α * (η uL + η uR) - ⟪q uR - q uL, n⟫_ℝ) h2α.le).trans_eq'
    (by field_simp [h2α.ne'])).trans_eq (by field_simp [h2α.ne'])

/-- `HasDerivAt` convex entropy inequality for `riemannFanAvg` with `‖n‖ = 1` and `Lf ≤ α`. -/
theorem riemannFanAvg_entropy_le_of_hasDerivAt {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {Lf : ℝ≥0} {m M α : ℝ} {η η' f'_n : ℝ → ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hα_pos : 0 < α) (hCFL : (Lf : ℝ) ≤ α)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η)
    (hη' : ∀ u ∈ Set.Icc m M, HasDerivAt η (η' u) u)
    (hf' : ∀ u ∈ Set.Icc m M, HasDerivAt (fun w ↦ ⟪f w, n⟫_ℝ) (f'_n u) u)
    (hq' : ∀ u ∈ Set.Icc m M, HasDerivAt (fun w ↦ ⟪q w, n⟫_ℝ) (η' u * f'_n u) u)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (riemannFanAvg f uL uR n α) ≤ (η uL + η uR) / 2 - ⟪q uR - q uL, n⟫_ℝ / (2 * α) :=
  riemannFanAvg_entropy_le_of_hasDerivWithinAt hLip hα_pos (by simpa [hn] using hCFL) hη_conv
    (fun u hu ↦ (hη' u hu).hasDerivWithinAt) (fun u hu ↦ (hf' u hu).hasDerivWithinAt)
    (fun u hu ↦ (hq' u hu).hasDerivWithinAt) huL huR

/-- `ContDiffOn ℝ 1` convex entropy inequality for `riemannFanAvg` on an open set `s ⊇ [m, M]`. -/
theorem riemannFanAvg_entropy_le_of_contDiffOn {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {Lf : ℝ≥0} {m M α : ℝ} {η : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_sub : Set.Icc m M ⊆ s)
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hα_pos : 0 < α) (hCFL : (Lf : ℝ) ≤ α)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cd : ContDiffOn ℝ 1 η s)
    (hf_cd : ContDiffOn ℝ 1 f s)
    (hq' : ∀ u ∈ Set.Icc m M,
      HasDerivAt (fun w ↦ ⟪q w, n⟫_ℝ) (deriv η u * deriv (fun w ↦ ⟪f w, n⟫_ℝ) u) u)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (riemannFanAvg f uL uR n α) ≤ (η uL + η uR) / 2 - ⟪q uR - q uL, n⟫_ℝ / (2 * α) :=
  riemannFanAvg_entropy_le_of_hasDerivAt hLip hn hα_pos hCFL hη_conv
    (fun u hu ↦ (((hη_cd.differentiableOn one_ne_zero) u (hs_sub hu)).differentiableAt
      (hs_open.mem_nhds (hs_sub hu))).hasDerivAt)
    (fun u hu ↦ ((((hf_cd.inner ℝ (contDiffOn_const (c := n))).differentiableOn one_ne_zero) u
      (hs_sub hu)).differentiableAt (hs_open.mem_nhds (hs_sub hu))).hasDerivAt)
    hq' huL huR

/-- `ContDiff ℝ 1` convex entropy inequality for `riemannFanAvg` with unit direction `‖n‖ = 1`. -/
theorem riemannFanAvg_entropy_le_of_contDiff {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {Lf : ℝ≥0} {m M α : ℝ} {η : ℝ → ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hα_pos : 0 < α) (hCFL : (Lf : ℝ) ≤ α)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cd : ContDiff ℝ 1 η) (hf_cd : ContDiff ℝ 1 f)
    (hq' : ∀ u ∈ Set.Icc m M,
      HasDerivAt (fun w ↦ ⟪q w, n⟫_ℝ) (deriv η u * deriv (fun w ↦ ⟪f w, n⟫_ℝ) u) u)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (riemannFanAvg f uL uR n α) ≤ (η uL + η uR) / 2 - ⟪q uR - q uL, n⟫_ℝ / (2 * α) :=
  riemannFanAvg_entropy_le_of_contDiffOn isOpen_univ (subset_univ _) hLip hn hα_pos hCFL
    hη_conv hη_cd.contDiffOn hf_cd.contDiffOn hq' huL huR

/-- Integration-by-parts $C^2$ convex entropy inequality for `riemannFanAvg` requiring only
`LipschitzOnWith Lf f (Set.Icc m M)`, proved by integrating
`riemannFanAvg_posPart_kruzkov_le_of_mul_le` against `0 ≤ η''`. -/
theorem riemannFanAvg_entropy_le_of_ibp {f q : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0}
    {m M α : ℝ} {η η' η'' : ℝ → ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hα_pos : 0 < α) (hCFL : (Lf : ℝ) * ‖n‖ ≤ α)
    (hη' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt η (η' u) (Set.Icc m M) u)
    (hη'' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt η' (η'' u) (Set.Icc m M) u)
    (hη''_cont : ContinuousOn η'' (Set.Icc m M))
    (hη''_nonneg : ∀ u ∈ Set.Icc m M, 0 ≤ η'' u)
    (hibp : ∀ u ∈ Set.Icc m M, ⟪q u - q m, n⟫_ℝ =
      η' u * ⟪f u, n⟫_ℝ - η' m * ⟪f m, n⟫_ℝ - ∫ K in m..u, η'' K * ⟪f K, n⟫_ℝ)
    {uL uR : ℝ} (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (riemannFanAvg f uL uR n α) ≤ (η uL + η uR) / 2 - ⟪q uR - q uL, n⟫_ℝ / (2 * α) := by
  set uStar := riemannFanAvg f uL uR n α
  have huStar : uStar ∈ Set.Icc m M := riemannFanAvg_mem_Icc_of_mul_le hLip hα_pos hCFL huL huR
  have hmM : m ≤ M := huL.1.trans huL.2
  have hrep : ∀ {w : ℝ}, w ∈ Set.Icc m M →
      η m + η' m * (w - m) + ∫ K in m..M, η'' K * max (w - K) 0 = η w := fun hw ↦
    intervalIntegral_max_sub_eq hw.1 hw.2 hη' hη'' hη''_cont
  let kFlux : ℝ → ℝ → ℝ := fun K w ↦ ⟪(if K ≤ w then (1 : ℝ) else 0) • (f w - f K), n⟫_ℝ
  have hk_cut : ∀ {w : ℝ}, w ∈ Set.Icc m M →
      IntervalIntegrable (fun K ↦ η'' K * kFlux K w) volume m M ∧
        ∫ K in m..M, η'' K * kFlux K w =
          η' w * ⟪f w, n⟫_ℝ - η' m * ⟪f w, n⟫_ℝ - ∫ K in m..w, η'' K * ⟪f K, n⟫_ℝ := fun hw ↦
    integral_ibp_cutoff_eq hw.1 hw.2 (directional_lipschitzOnWith hLip n).continuousOn hη''
      hη''_cont (fun K hK ↦ by simp [kFlux, hK.2, inner_sub_left])
      (fun K hK ↦ by rcases eq_or_lt_of_le hK.1 with rfl | hlt <;> simp [kFlux, not_le.mpr, *])
  have hint_pos : ∀ w : ℝ, IntervalIntegrable (fun K ↦ η'' K * max (w - K) 0) volume m M :=
    fun w ↦ (hη''_cont.mul
      (by fun_prop : Continuous fun K : ℝ ↦ max (w - K) 0).continuousOn).intervalIntegrable_of_Icc
      hmM
  have havg_fn : (fun K ↦ η'' K * ((max (uL - K) 0 + max (uR - K) 0) / 2)) =
      fun K ↦ (1 / 2 : ℝ) * (η'' K * max (uL - K) 0 + η'' K * max (uR - K) 0) := by ext K; ring
  have hint_mono := integral_kruzkov_posPart_lift (α := α) hmM hη''_nonneg (hint_pos uStar)
    (by rw [havg_fn]; exact ((hint_pos uL).add (hint_pos uR)).const_mul _)
    (hk_cut huR).1 (hk_cut huL).1 fun K _ ↦ by
      have hpos := riemannFanAvg_posPart_kruzkov_le_of_mul_le hLip hα_pos hCFL huL huR K
      dsimp only [kFlux]; rw [← inner_sub_left]; exact hpos
  rw [havg_fn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint_pos uL) (hint_pos uR)] at hint_mono
  have hq_rep : ∀ {w : ℝ}, w ∈ Set.Icc m M → ⟪q w - q m, n⟫_ℝ =
      η' m * (⟪f w, n⟫_ℝ - ⟪f m, n⟫_ℝ) + ∫ K in m..M, η'' K * kFlux K w := fun hw ↦ by
    rw [(hk_cut hw).2, hibp _ hw]; ring
  have hle := add_le_add (le_refl (η m + η' m * (uStar - m))) hint_mono
  rw [hrep huStar, show uStar - m = ((uL - m) + (uR - m)) / 2 -
    ((⟪f uR, n⟫_ℝ - ⟪f m, n⟫_ℝ) - (⟪f uL, n⟫_ℝ - ⟪f m, n⟫_ℝ)) / (2 * α) by
      dsimp only [uStar]; rw [riemannFanAvg_def, inner_sub_left]; ring] at hle
  rw [← hrep huL, ← hrep huR, show ⟪q uR - q uL, n⟫_ℝ = ⟪q uR - q m, n⟫_ℝ - ⟪q uL - q m, n⟫_ℝ by
    rw [← inner_sub_left]; congr 1; abel, hq_rep huR, hq_rep huL]
  exact hle.trans_eq (by ring)

end RiemannFan

/-! ### 2. Godlewski–Raviart 3-Point Monotone Conservative Schemes -/

section ThreePointMonotone

variable {d : ℕ}

/-- A directional numerical flux `h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ` is **monotone
and conservative** on `[m, M]` wrt `f` and direction `n` with Lipschitz bounds `L₁, L₂ ≥ 0` if
it is consistent, conservative, nondecreasing and `L₁`-Lipschitz in `uL`, and nonincreasing and
`L₂`-Lipschitz in `uR`. -/
def IsMonotoneConservativeFlux (f : ℝ → EuclideanSpace ℝ (Fin d))
    (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (m M L₁ L₂ : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    (∀ u ∈ Set.Icc m M, h u u n = ⟪f u, n⟫_ℝ) ∧
    (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, h uL uR n = -h uR uL (-n)) ∧
    (∀ uL₁ ∈ Set.Icc m M, ∀ uL₂ ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
      uL₁ ≤ uL₂ → h uL₁ uR n ≤ h uL₂ uR n) ∧
    (∀ uL ∈ Set.Icc m M, ∀ uR₁ ∈ Set.Icc m M, ∀ uR₂ ∈ Set.Icc m M,
      uR₁ ≤ uR₂ → h uL uR₂ n ≤ h uL uR₁ n) ∧
    (∀ uL₁ ∈ Set.Icc m M, ∀ uL₂ ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
      |h uL₁ uR n - h uL₂ uR n| ≤ L₁ * |uL₁ - uL₂|) ∧
    (∀ uL ∈ Set.Icc m M, ∀ uR₁ ∈ Set.Icc m M, ∀ uR₂ ∈ Set.Icc m M,
      |h uL uR₁ n - h uL uR₂ n| ≤ L₂ * |uR₁ - uR₂|)

/-- Unfolding characterization of `IsMonotoneConservativeFlux`. -/
@[grind =]
theorem isMonotoneConservativeFlux_iff {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} :
    IsMonotoneConservativeFlux f h m M L₁ L₂ n ↔
      0 ≤ L₁ ∧ 0 ≤ L₂ ∧
        (∀ u ∈ Set.Icc m M, h u u n = ⟪f u, n⟫_ℝ) ∧
        (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, h uL uR n = -h uR uL (-n)) ∧
        (∀ uL₁ ∈ Set.Icc m M, ∀ uL₂ ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
          uL₁ ≤ uL₂ → h uL₁ uR n ≤ h uL₂ uR n) ∧
        (∀ uL ∈ Set.Icc m M, ∀ uR₁ ∈ Set.Icc m M, ∀ uR₂ ∈ Set.Icc m M,
          uR₁ ≤ uR₂ → h uL uR₂ n ≤ h uL uR₁ n) ∧
        (∀ uL₁ ∈ Set.Icc m M, ∀ uL₂ ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
          |h uL₁ uR n - h uL₂ uR n| ≤ L₁ * |uL₁ - uL₂|) ∧
        (∀ uL ∈ Set.Icc m M, ∀ uR₁ ∈ Set.Icc m M, ∀ uR₂ ∈ Set.Icc m M,
          |h uL uR₁ n - h uL uR₂ n| ≤ L₂ * |uR₁ - uR₂|) := by rfl

namespace IsMonotoneConservativeFlux

variable {f : ℝ → EuclideanSpace ℝ (Fin d)} {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {m M L₁ L₂ : ℝ} {n : EuclideanSpace ℝ (Fin d)}

/-- Nonnegativity of `L₁`. -/
theorem nonneg_left (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) : 0 ≤ L₁ := hf.1

/-- Nonnegativity of `L₂`. -/
theorem nonneg_right (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) : 0 ≤ L₂ := hf.2.1

/-- Diagonal consistency `h u u n = ⟪f u, n⟫_ℝ` on `[m, M]`. -/
theorem consistent (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {u : ℝ}
    (hu : u ∈ Set.Icc m M) : h u u n = ⟪f u, n⟫_ℝ := hf.2.2.1 u hu

/-- Reflection conservation `h uL uR n = -h uR uL (-n)` on `[m, M]`. -/
theorem conservative (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {uL uR : ℝ}
    (huL : uL ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    h uL uR n = -h uR uL (-n) := hf.2.2.2.1 uL huL uR huR

/-- Nondecreasing monotonicity in the left argument on `[m, M]`. -/
theorem mono_left (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {uL₁ uL₂ uR : ℝ}
    (h1 : uL₁ ∈ Set.Icc m M) (h2 : uL₂ ∈ Set.Icc m M) (h3 : uR ∈ Set.Icc m M)
    (hle : uL₁ ≤ uL₂) : h uL₁ uR n ≤ h uL₂ uR n := hf.2.2.2.2.1 uL₁ h1 uL₂ h2 uR h3 hle

/-- Nonincreasing antitonicity in the right argument on `[m, M]`. -/
theorem anti_right (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {uL uR₁ uR₂ : ℝ}
    (h1 : uL ∈ Set.Icc m M) (h2 : uR₁ ∈ Set.Icc m M) (h3 : uR₂ ∈ Set.Icc m M)
    (hle : uR₁ ≤ uR₂) : h uL uR₂ n ≤ h uL uR₁ n := hf.2.2.2.2.2.1 uL h1 uR₁ h2 uR₂ h3 hle

/-- Lipschitz continuity in `uL` on `[m, M]` with constant `L₁`. -/
theorem lip_left (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {uL₁ uL₂ uR : ℝ}
    (h1 : uL₁ ∈ Set.Icc m M) (h2 : uL₂ ∈ Set.Icc m M) (h3 : uR ∈ Set.Icc m M) :
    |h uL₁ uR n - h uL₂ uR n| ≤ L₁ * |uL₁ - uL₂| := hf.2.2.2.2.2.2.1 uL₁ h1 uL₂ h2 uR h3

/-- Lipschitz continuity in `uR` on `[m, M]` with constant `L₂`. -/
theorem lip_right (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {uL uR₁ uR₂ : ℝ}
    (h1 : uL ∈ Set.Icc m M) (h2 : uR₁ ∈ Set.Icc m M) (h3 : uR₂ ∈ Set.Icc m M) :
    |h uL uR₁ n - h uL uR₂ n| ≤ L₂ * |uR₁ - uR₂| := hf.2.2.2.2.2.2.2 uL h1 uR₁ h2 uR₂ h3

/-- Widening `(L₁, L₂)` preserves `IsMonotoneConservativeFlux`. -/
theorem mono_lip (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {L₁' L₂' : ℝ}
    (hL₁ : L₁ ≤ L₁') (hL₂ : L₂ ≤ L₂') : IsMonotoneConservativeFlux f h m M L₁' L₂' n :=
  ⟨hf.nonneg_left.trans hL₁, hf.nonneg_right.trans hL₂, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
    hf.2.2.2.2.2.1, fun _ h1 _ h2 _ h3 ↦ (hf.lip_left h1 h2 h3).trans
      (mul_le_mul_of_nonneg_right hL₁ (abs_nonneg _)), fun _ h1 _ h2 _ h3 ↦
      (hf.lip_right h1 h2 h3).trans (mul_le_mul_of_nonneg_right hL₂ (abs_nonneg _))⟩

/-- Restricting `[m', M'] ⊆ [m, M]` preserves `IsMonotoneConservativeFlux`. -/
theorem mono_Icc (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) {m' M' : ℝ}
    (hsub : Set.Icc m' M' ⊆ Set.Icc m M) : IsMonotoneConservativeFlux f h m' M' L₁ L₂ n :=
  ⟨hf.nonneg_left, hf.nonneg_right, fun _ hu ↦ hf.consistent (hsub hu),
    fun _ huL _ huR ↦ hf.conservative (hsub huL) (hsub huR),
    fun _ h1 _ h2 _ h3 ↦ hf.mono_left (hsub h1) (hsub h2) (hsub h3),
    fun _ h1 _ h2 _ h3 ↦ hf.anti_right (hsub h1) (hsub h2) (hsub h3),
    fun _ h1 _ h2 _ h3 ↦ hf.lip_left (hsub h1) (hsub h2) (hsub h3),
    fun _ h1 _ h2 _ h3 ↦ hf.lip_right (hsub h1) (hsub h2) (hsub h3)⟩

/-- Direction-reversal duality: `(n, L₁, L₂)` implies `(-n, L₂, L₁)`. -/
theorem neg (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) :
    IsMonotoneConservativeFlux f h m M L₂ L₁ (-n) :=
  ⟨hf.nonneg_right, hf.nonneg_left,
    fun _ hu ↦ by rw [inner_neg_right, ← hf.consistent hu]; linarith [hf.conservative hu hu],
    fun _ hL _ hR ↦ by have hc := hf.conservative hR hL; rw [neg_neg]; linarith,
    fun _ h1 _ h2 _ h3 hle ↦ by
      linarith [hf.conservative h3 h1, hf.conservative h3 h2, hf.anti_right h3 h1 h2 hle],
    fun _ h1 _ h2 _ h3 hle ↦ by
      linarith [hf.conservative h2 h1, hf.conservative h3 h1, hf.mono_left h2 h3 h1 hle],
    fun u₁ h1 u₂ h2 _ h3 ↦ by
      rw [show h u₁ _ (-n) - h u₂ _ (-n) = h _ u₂ n - h _ u₁ n by
          linarith [hf.conservative h3 h1, hf.conservative h3 h2], abs_sub_comm u₁ u₂]
      exact hf.lip_right h3 h2 h1,
    fun _ h1 u₁ h2 u₂ h3 ↦ by
      rw [show h _ u₁ (-n) - h _ u₂ (-n) = h u₂ _ n - h u₁ _ n by
          linarith [hf.conservative h2 h1, hf.conservative h3 h1], abs_sub_comm u₁ u₂]
      exact hf.lip_left h3 h2 h1⟩

private lemma continuousOn_h_max (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    {a b : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) :
    ContinuousOn (fun K ↦ h (max a K) (max b K) n) (Set.Icc m M) := by
  refine Metric.continuousOn_iff.mpr fun K hK ε hε ↦ ?_
  have hL : 0 < L₁ + L₂ + 1 := by linarith [hf.nonneg_left, hf.nonneg_right]
  refine ⟨ε / (L₁ + L₂ + 1), div_pos hε hL, fun K' hK' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hm : ∀ {x y : ℝ}, x ∈ Set.Icc m M → y ∈ Set.Icc m M → max x y ∈ Set.Icc m M :=
    fun hx hy ↦ ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩
  have h1 := (abs_sub_le (h (max a K') (max b K') n) (h (max a K) (max b K') n)
      (h (max a K) (max b K) n)).trans (add_le_add
    ((hf.lip_left (hm ha hK') (hm ha hK) (hm hb hK')).trans
      (mul_le_mul_of_nonneg_left abs_max_sub_max_le hf.nonneg_left))
    ((hf.lip_right (hm ha hK) (hm hb hK') (hm hb hK)).trans
      (mul_le_mul_of_nonneg_left abs_max_sub_max_le hf.nonneg_right)))
  have h3 := (mul_lt_mul_of_pos_right (lt_add_one (L₁ + L₂)) (div_pos hε hL)).trans_eq
    (mul_div_cancel₀ _ hL.ne')
  linarith [mul_le_mul_of_nonneg_left hdist.le (add_nonneg hf.nonneg_left hf.nonneg_right),
    show L₁ * |K' - K| + L₂ * |K' - K| = (L₁ + L₂) * |K' - K| by ring]

/-- Automatic continuity of `u ↦ ⟪f u, n⟫_ℝ` on `[m, M]` from `IsMonotoneConservativeFlux`. -/
theorem continuousOn_diag (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n) :
    ContinuousOn (fun u ↦ ⟪f u, n⟫_ℝ) (Set.Icc m M) := by
  rcases Set.eq_empty_or_nonempty (Set.Icc m M) with he | ⟨_, hu⟩
  · simp [he]
  · exact (hf.continuousOn_h_max ⟨le_rfl, hu.1.trans hu.2⟩ ⟨le_rfl, hu.1.trans hu.2⟩).congr
      fun K hK ↦ by dsimp only; rw [max_eq_right hK.1, hf.consistent hK]

end IsMonotoneConservativeFlux

/-- Explicit three-point conservative finite-volume update
`u - (h u uR n - h uL u n) / (2 * α)`. -/
noncomputable def threePointStep (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (uL u uR : ℝ) (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) : ℝ :=
  u - (h u uR n - h uL u n) / (2 * α)

/-- Function-level unfolding of `threePointStep`. -/
theorem threePointStep_def (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    threePointStep h = fun uL u uR n α ↦ u - (h u uR n - h uL u n) / (2 * α) := by rfl

/-- Pointwise evaluation formula for `threePointStep`. -/
theorem threePointStep_apply (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (uL u uR : ℝ) (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    threePointStep h uL u uR n α = u - (h u uR n - h uL u n) / (2 * α) := by rfl

/-- Constant-state preservation for `threePointStep`. -/
@[simp, grind =]
theorem threePointStep_const (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (n : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    threePointStep h c c c n α = c := by
  rw [threePointStep_apply, sub_self, zero_div, sub_zero]

/-- **Sharp CFL Monotonicity** of `threePointStep` on `[m, M]³` under `L₁ + L₂ ≤ 2 * α`
(`0 < α`). -/
theorem threePointStep_mono {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α)
    {uL₁ u₁ uR₁ uL₂ u₂ uR₂ : ℝ}
    (hL₁ : uL₁ ∈ Set.Icc m M) (hM₁ : u₁ ∈ Set.Icc m M) (hR₁ : uR₁ ∈ Set.Icc m M)
    (hL₂ : uL₂ ∈ Set.Icc m M) (hM₂ : u₂ ∈ Set.Icc m M) (hR₂ : uR₂ ∈ Set.Icc m M)
    (hL : uL₁ ≤ uL₂) (hM : u₁ ≤ u₂) (hR : uR₁ ≤ uR₂) :
    threePointStep h uL₁ u₁ uR₁ n α ≤ threePointStep h uL₂ u₂ uR₂ n α := by
  have h2α : 0 < 2 * α := by positivity
  have h1 := div_le_div_of_nonneg_right (hf.mono_left hL₁ hL₂ hM₁ hL) h2α.le
  have h2 := div_le_div_of_nonneg_right (hf.anti_right hM₁ hR₁ hR₂ hR) h2α.le
  have hL_le : h u₂ uR₂ n - h u₁ uR₂ n ≤ L₁ * (u₂ - u₁) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (hf.mono_left hM₁ hM₂ hR₂ hM)),
      ← abs_of_nonneg (sub_nonneg.mpr hM)]; exact hf.lip_left hM₂ hM₁ hR₂
  have hR_le : h uL₂ u₁ n - h uL₂ u₂ n ≤ L₂ * (u₂ - u₁) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (hf.anti_right hL₂ hM₁ hM₂ hM)),
      ← abs_of_nonneg (sub_nonneg.mpr hM), abs_sub_comm u₂ u₁]; exact hf.lip_right hL₂ hM₁ hM₂
  have h3 := (div_le_iff₀ h2α).mpr ((add_le_add hL_le hR_le).trans
    (by rw [← add_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hCFL (sub_nonneg.mpr hM)))
  rw [add_div, sub_div, sub_div] at h3
  rw [threePointStep_apply, threePointStep_apply, sub_div, sub_div]
  linarith

/-- Monotonicity of `threePointStep` under `L₁ ≤ α` and `L₂ ≤ α` (`0 < α`). -/
theorem threePointStep_mono_of_le {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hL₁ : L₁ ≤ α) (hL₂ : L₂ ≤ α)
    {uL₁ u₁ uR₁ uL₂ u₂ uR₂ : ℝ}
    (h1L : uL₁ ∈ Set.Icc m M) (h1M : u₁ ∈ Set.Icc m M) (h1R : uR₁ ∈ Set.Icc m M)
    (h2L : uL₂ ∈ Set.Icc m M) (h2M : u₂ ∈ Set.Icc m M) (h2R : uR₂ ∈ Set.Icc m M)
    (hL : uL₁ ≤ uL₂) (hM : u₁ ≤ u₂) (hR : uR₁ ≤ uR₂) :
    threePointStep h uL₁ u₁ uR₁ n α ≤ threePointStep h uL₂ u₂ uR₂ n α :=
  threePointStep_mono hf hα_pos (by linarith) h1L h1M h1R h2L h2M h2R hL hM hR

/-- **Local Stencil Discrete Maximum Principle** for `threePointStep` under `L₁ + L₂ ≤ 2 * α`. -/
theorem threePointStep_mem_uIcc_stencil {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    threePointStep h uL u uR n α ∈ Set.Icc (min uL (min u uR)) (max uL (max u uR)) := by
  have ha : min uL (min u uR) ∈ Set.Icc m M :=
    ⟨le_min huL.1 (le_min hu.1 huR.1), (min_le_left _ _).trans huL.2⟩
  have hb : max uL (max u uR) ∈ Set.Icc m M :=
    ⟨huL.1.trans (le_max_left _ _), max_le huL.2 (max_le hu.2 huR.2)⟩
  refine ⟨?_, ?_⟩
  · simpa [threePointStep_const] using threePointStep_mono hf hα_pos hCFL ha ha ha huL hu huR
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  · simpa [threePointStep_const] using threePointStep_mono hf hα_pos hCFL huL hu huR hb hb hb
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))

/-- **Invariant-Domain / Maximum Principle** for `threePointStep` on `Set.Icc m M` under
`L₁ + L₂ ≤ 2 * α` (`0 < α`). -/
theorem threePointStep_mem_Icc {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    threePointStep h uL u uR n α ∈ Set.Icc m M :=
  let hst := threePointStep_mem_uIcc_stencil hf hα_pos hCFL huL hu huR
  ⟨(le_min huL.1 (le_min hu.1 huR.1)).trans hst.1, hst.2.trans (max_le huL.2 (max_le hu.2 huR.2))⟩

/-- Invariant-domain preservation for `threePointStep` under `L₁ ≤ α` and `L₂ ≤ α` (`0 < α`). -/
theorem threePointStep_mem_Icc_of_le {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hL₁ : L₁ ≤ α) (hL₂ : L₂ ≤ α)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    threePointStep h uL u uR n α ∈ Set.Icc m M :=
  threePointStep_mem_Icc hf hα_pos (by linarith) huL hu huR

/-- Crandall–Majda / Godlewski–Raviart numerical Kružkov entropy flux
`Q_K(a, b, n) = h(max a K, max b K, n) - h(min a K, min b K, n)`. -/
def kruzkovNumericalFlux (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (K a b : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h (max a K) (max b K) n - h (min a K) (min b K) n

/-- Function-level unfolding of `kruzkovNumericalFlux`. -/
theorem kruzkovNumericalFlux_def (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) :
    kruzkovNumericalFlux h K = fun a b n ↦ h (max a K) (max b K) n - h (min a K) (min b K) n := by
  rfl

/-- Pointwise evaluation formula for `kruzkovNumericalFlux`. -/
theorem kruzkovNumericalFlux_apply (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (K a b : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    kruzkovNumericalFlux h K a b n = h (max a K) (max b K) n - h (min a K) (min b K) n := by rfl

/-- Consistency of `kruzkovNumericalFlux` for states `u, K ∈ [m, M]`. -/
theorem kruzkovNumericalFlux_self {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    {u K : ℝ} (hu : u ∈ Set.Icc m M) (hK : K ∈ Set.Icc m M) :
    kruzkovNumericalFlux h K u u n = ⟪(if K ≤ u then (1 : ℝ) else -1) • (f u - f K), n⟫_ℝ := by
  rw [kruzkovNumericalFlux_apply, hf.consistent ⟨hu.1.trans (le_max_left _ _), max_le hu.2 hK.2⟩,
    hf.consistent ⟨le_min hu.1 hK.1, (min_le_left _ _).trans hu.2⟩]
  by_cases hKu : K ≤ u
  · simp [hKu, inner_sub_left]
  · simp [hKu, (not_le.mp hKu).le, inner_sub_left]

/-- Reflection conservation of `kruzkovNumericalFlux` for `a, b, K ∈ [m, M]`. -/
theorem kruzkovNumericalFlux_conservative {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    {a b K : ℝ} (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) (hK : K ∈ Set.Icc m M) :
    kruzkovNumericalFlux h K b a (-n) = -kruzkovNumericalFlux h K a b n := by
  rw [kruzkovNumericalFlux_apply, kruzkovNumericalFlux_apply]
  linarith [hf.conservative ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hK.2⟩
    ⟨hb.1.trans (le_max_left _ _), max_le hb.2 hK.2⟩,
    hf.conservative ⟨le_min ha.1 hK.1, (min_le_left _ _).trans ha.2⟩
    ⟨le_min hb.1 hK.1, (min_le_left _ _).trans hb.2⟩]

/-- Positive-part discrete entropy inequality for `max (· - K) 0` and `threePointStep`. -/
theorem threePointStep_posPart_kruzkov_le {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α)
    {uL u uR K : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M)
    (huR : uR ∈ Set.Icc m M) (hK : K ∈ Set.Icc m M) :
    max (threePointStep h uL u uR n α - K) 0 ≤
      max (u - K) 0 - (h (max u K) (max uR K) n - h (max uL K) (max u K) n) / (2 * α) := by
  have hm : ∀ {x : ℝ}, x ∈ Set.Icc m M → max x K ∈ Set.Icc m M := fun hx ↦
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hK.2⟩
  have h1 := threePointStep_mono hf hα_pos hCFL huL hu huR (hm huL) (hm hu) (hm huR)
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  have h2 : K ≤ threePointStep h (max uL K) (max u K) (max uR K) n α := by
    simpa [threePointStep_const] using threePointStep_mono hf hα_pos hCFL hK hK hK
      (hm huL) (hm hu) (hm huR) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  refine (max_le (sub_le_sub_right h1 K) (sub_nonneg.mpr h2)).trans_eq ?_
  rw [threePointStep_apply]; rcases le_total u K with hle | hle <;>
    [rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle)];
     rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]] <;> ring

/-- Negative-part discrete entropy inequality for `max (K - ·) 0` and `threePointStep`. -/
theorem threePointStep_negPart_kruzkov_le {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α)
    {uL u uR K : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M)
    (huR : uR ∈ Set.Icc m M) (hK : K ∈ Set.Icc m M) :
    max (K - threePointStep h uL u uR n α) 0 ≤
      max (K - u) 0 + (h (min u K) (min uR K) n - h (min uL K) (min u K) n) / (2 * α) := by
  have hm : ∀ {x : ℝ}, x ∈ Set.Icc m M → min x K ∈ Set.Icc m M := fun hx ↦
    ⟨le_min hx.1 hK.1, (min_le_left _ _).trans hx.2⟩
  have h1 := threePointStep_mono hf hα_pos hCFL (hm huL) (hm hu) (hm huR) huL hu huR
    (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
  have h2 : threePointStep h (min uL K) (min u K) (min uR K) n α ≤ K := by
    simpa [threePointStep_const] using threePointStep_mono hf hα_pos hCFL (hm huL) (hm hu)
      (hm huR) hK hK hK (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
  refine (max_le (sub_le_sub_left h1 K) (sub_nonneg.mpr h2)).trans_eq ?_
  rw [threePointStep_apply]; rcases le_total u K with hle | hle <;>
    [rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)];
     rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle)]] <;> ring

/-- **Discrete Kružkov Entropy Inequality** for `threePointStep` under `L₁ + L₂ ≤ 2 * α`
(`0 < α`), valid for **every** threshold `K : ℝ`. -/
theorem threePointStep_kruzkov_le {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m M L₁ L₂ α : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M)
    (huR : uR ∈ Set.Icc m M) (K : ℝ) :
    |threePointStep h uL u uR n α - K| ≤
      |u - K| - (kruzkovNumericalFlux h K u uR n - kruzkovNumericalFlux h K uL u n) / (2 * α) := by
  set uNew := threePointStep h uL u uR n α
  have huNew : uNew ∈ Set.Icc m M := threePointStep_mem_Icc hf hα_pos hCFL huL hu huR
  by_cases hK : K ∈ Set.Icc m M
  · have hpos := threePointStep_posPart_kruzkov_le hf hα_pos hCFL huL hu huR hK
    have hneg := threePointStep_negPart_kruzkov_le hf hα_pos hCFL huL hu huR hK
    have habs : ∀ x : ℝ, |x - K| = max (x - K) 0 + max (K - x) 0 := fun x ↦ by
      rcases le_total K x with h | h <;>
        [rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
           max_eq_right (sub_nonpos.mpr h), add_zero];
         rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
           max_eq_left (sub_nonneg.mpr h), zero_add]]
    rw [habs uNew, habs u, kruzkovNumericalFlux_apply, kruzkovNumericalFlux_apply]
    simp only [sub_div] at hpos hneg ⊢; linarith
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hK
    rcases hK with hKm | hMK
    · rw [abs_of_nonneg (sub_nonneg.mpr (hKm.le.trans huNew.1)),
        abs_of_nonneg (sub_nonneg.mpr (hKm.le.trans hu.1)), kruzkovNumericalFlux_apply,
        kruzkovNumericalFlux_apply, max_eq_left (hKm.le.trans hu.1),
        max_eq_left (hKm.le.trans huR.1), min_eq_right (hKm.le.trans hu.1),
        min_eq_right (hKm.le.trans huR.1), max_eq_left (hKm.le.trans huL.1),
        min_eq_right (hKm.le.trans huL.1)]
      dsimp only [uNew]; rw [threePointStep_apply]; ring_nf; rfl
    · rw [abs_sub_comm uNew K, abs_of_nonneg (sub_nonneg.mpr (huNew.2.trans hMK.le)),
        abs_sub_comm u K, abs_of_nonneg (sub_nonneg.mpr (hu.2.trans hMK.le)),
        kruzkovNumericalFlux_apply, kruzkovNumericalFlux_apply,
        max_eq_right (hu.2.trans hMK.le), max_eq_right (huR.2.trans hMK.le),
        min_eq_left (hu.2.trans hMK.le), min_eq_left (huR.2.trans hMK.le),
        max_eq_right (huL.2.trans hMK.le), min_eq_left (huL.2.trans hMK.le)]
      dsimp only [uNew]; rw [threePointStep_apply]; ring_nf; rfl

/-- Explicit consistent conservative numerical entropy flux associated with a $C^2$ convex
entropy `η` and entropy flux `q` on `[m, M]`. -/
noncomputable def numericalEntropyFlux (f q : ℝ → EuclideanSpace ℝ (Fin d))
    (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ) (m M a b : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv η m * (h a b n - ⟪f m, n⟫_ℝ) +
    (∫ K in m..M, deriv (deriv η) K * (h (max a K) (max b K) n - ⟪f K, n⟫_ℝ)) + ⟪q m, n⟫_ℝ

/-- Definitional unfolding of `numericalEntropyFlux`. -/
theorem numericalEntropyFlux_def (f q : ℝ → EuclideanSpace ℝ (Fin d))
    (h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ) (m M a b : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    numericalEntropyFlux f q h η m M a b n =
      deriv η m * (h a b n - ⟪f m, n⟫_ℝ) +
        (∫ K in m..M, deriv (deriv η) K * (h (max a K) (max b K) n - ⟪f K, n⟫_ℝ)) +
        ⟪q m, n⟫_ℝ := by rfl

/-- Reflection conservation of `numericalEntropyFlux` for `a, b ∈ [m, M]`. -/
theorem numericalEntropyFlux_conservative {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ}
    {m M L₁ L₂ a b : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) :
    numericalEntropyFlux f q h η m M b a (-n) = -numericalEntropyFlux f q h η m M a b n := by
  have hcongr : ∫ K in m..M, deriv (deriv η) K * (h (max b K) (max a K) (-n) - ⟪f K, -n⟫_ℝ) =
      ∫ K in m..M, -(deriv (deriv η) K * (h (max a K) (max b K) n - ⟪f K, n⟫_ℝ)) :=
    intervalIntegral.integral_congr fun K hK ↦ by
      rw [Set.uIcc_of_le (ha.1.trans ha.2)] at hK
      rw [hf.conservative ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hK.2⟩
        ⟨hb.1.trans (le_max_left _ _), max_le hb.2 hK.2⟩, inner_neg_right]; ring
  rw [numericalEntropyFlux_def, numericalEntropyFlux_def, hf.conservative ha hb, hcongr,
    intervalIntegral.integral_neg, inner_neg_right, inner_neg_right]; ring

/-- Diagonal consistency of `numericalEntropyFlux` under integration-by-parts compatibility. -/
theorem numericalEntropyFlux_self_of_ibp {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ}
    {m M L₁ L₂ u : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hη'' : ∀ x ∈ Set.Icc m M, HasDerivWithinAt (deriv η) (deriv (deriv η) x) (Set.Icc m M) x)
    (hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M)) (hu : u ∈ Set.Icc m M)
    (hibp : ⟪q u - q m, n⟫_ℝ = deriv η u * ⟪f u, n⟫_ℝ - deriv η m * ⟪f m, n⟫_ℝ -
      ∫ K in m..u, deriv (deriv η) K * ⟪f K, n⟫_ℝ) :
    numericalEntropyFlux f q h η m M u u n = ⟪q u, n⟫_ℝ := by
  have hint := (integral_ibp_cutoff_eq hu.1 hu.2 hf.continuousOn_diag hη'' hη''_cont
    (ψ := fun K ↦ h (max u K) (max u K) n - ⟪f K, n⟫_ℝ)
    (fun K hK ↦ by rw [max_eq_left hK.2, hf.consistent hu])
    (fun K hK ↦ by
      rw [max_eq_right hK.1, hf.consistent ⟨hu.1.trans hK.1, hK.2⟩, sub_self])).2
  have hq : ⟪q u, n⟫_ℝ = ⟪q u - q m, n⟫_ℝ + ⟪q m, n⟫_ℝ := by rw [inner_sub_left]; ring
  rw [numericalEntropyFlux_def, hint, hf.consistent hu, hq, hibp]; ring

/-- Diagonal consistency of `numericalEntropyFlux` for `HasDerivWithinAt` pairs. -/
theorem numericalEntropyFlux_self_of_hasDerivAt {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η f'_n : ℝ → ℝ}
    {m M L₁ L₂ u : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hη'' : ∀ x ∈ Set.Icc m M, HasDerivWithinAt (deriv η) (deriv (deriv η) x) (Set.Icc m M) x)
    (hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M))
    (hf' : ∀ x ∈ Set.Icc m M, HasDerivWithinAt (fun w ↦ ⟪f w, n⟫_ℝ) (f'_n x) (Set.Icc m M) x)
    (hf'_int : IntervalIntegrable f'_n volume m M)
    (hq' : ∀ x ∈ Set.Icc m M,
      HasDerivWithinAt (fun w ↦ ⟪q w, n⟫_ℝ) (deriv η x * f'_n x) (Set.Icc m M) x)
    (hu : u ∈ Set.Icc m M) :
    numericalEntropyFlux f q h η m M u u n = ⟪q u, n⟫_ℝ := by
  have hsub : Set.Icc m u ⊆ Set.Icc m M := Set.Icc_subset_Icc_right hu.2
  have hf'_mu : IntervalIntegrable f'_n volume m u :=
    hf'_int.mono_set (by rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le (hu.1.trans hu.2)]; exact hsub)
  refine numericalEntropyFlux_self_of_ibp hf hη'' hη''_cont hu ?_
  have h1 : ∫ K in m..u, deriv η K * f'_n K = ⟪q u - q m, n⟫_ℝ := by
    rw [inner_sub_left]; exact integral_eq_sub_of_hasDerivWithinAt_Icc hu.1 hsub hq'
      (hf'_mu.continuousOn_mul fun K hK ↦ by
        rw [Set.uIcc_of_le hu.1] at hK ⊢; exact (hη'' K (hsub hK)).continuousWithinAt.mono hsub)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun K hK ↦ by rw [Set.uIcc_of_le hu.1] at hK ⊢; exact (hη'' K (hsub hK)).mono hsub)
    (fun K hK ↦ by rw [Set.uIcc_of_le hu.1] at hK ⊢; exact (hf' K (hsub hK)).mono hsub)
    ((hη''_cont.mono hsub).intervalIntegrable_of_Icc hu.1) hf'_mu
  linarith

/-- Diagonal consistency of `numericalEntropyFlux` for a $C^2$ entropy `η` and $C^1$ flux `f`. -/
theorem numericalEntropyFlux_self_of_contDiffOn {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ} {s : Set ℝ}
    {m M L₁ L₂ u : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hs_open : IsOpen s) (hs_sub : Set.Icc m M ⊆ s)
    (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hη_cd : ContDiffOn ℝ 2 η s) (hf_cd : ContDiffOn ℝ 1 f s)
    (hq' : ∀ x ∈ Set.Icc m M,
      HasDerivAt (fun w ↦ ⟪q w, n⟫_ℝ) (deriv η x * deriv (fun w ↦ ⟪f w, n⟫_ℝ) x) x)
    (hu : u ∈ Set.Icc m M) :
    numericalEntropyFlux f q h η m M u u n = ⟪q u, n⟫_ℝ := by
  have hη'_cd := hη_cd.deriv_of_isOpen hs_open (m := 1) (by norm_num)
  have hfn_cd := hf_cd.inner ℝ (contDiffOn_const (c := n))
  exact numericalEntropyFlux_self_of_hasDerivAt hf
    (fun x hx ↦ (((hη'_cd.differentiableOn one_ne_zero) x (hs_sub hx)).differentiableAt
      (hs_open.mem_nhds (hs_sub hx))).hasDerivAt.hasDerivWithinAt)
    ((hη'_cd.continuousOn_deriv_of_isOpen hs_open le_rfl).mono hs_sub)
    (fun x hx ↦ (((hfn_cd.differentiableOn one_ne_zero) x (hs_sub hx)).differentiableAt
      (hs_open.mem_nhds (hs_sub hx))).hasDerivAt.hasDerivWithinAt)
    (((hfn_cd.continuousOn_deriv_of_isOpen hs_open le_rfl).mono hs_sub).intervalIntegrable_of_Icc
      (hu.1.trans hu.2)) (fun x hx ↦ (hq' x hx).hasDerivWithinAt) hu

/-- **Discrete Entropy Inequality** for `threePointStep` with `HasDerivWithinAt` hypotheses
and `0 ≤ deriv (deriv η)` on `[m, M]` under `L₁ + L₂ ≤ 2 * α` (`0 < α`). -/
theorem threePointStep_entropy_le_of_hasDerivAt {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ}
    {m M L₁ L₂ α : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α)
    (hη' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt η (deriv η u) (Set.Icc m M) u)
    (hη'' : ∀ u ∈ Set.Icc m M, HasDerivWithinAt (deriv η) (deriv (deriv η) u) (Set.Icc m M) u)
    (hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M))
    (hη''_nonneg : ∀ u ∈ Set.Icc m M, 0 ≤ deriv (deriv η) u)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (threePointStep h uL u uR n α) ≤
      η u - (numericalEntropyFlux f q h η m M u uR n -
        numericalEntropyFlux f q h η m M uL u n) / (2 * α) := by
  set uNew := threePointStep h uL u uR n α
  have huNew : uNew ∈ Set.Icc m M := threePointStep_mem_Icc hf hα_pos hCFL huL hu huR
  have hmM : m ≤ M := hu.1.trans hu.2
  have hint_pos : ∀ w : ℝ, IntervalIntegrable
      (fun K ↦ deriv (deriv η) K * max (w - K) 0) volume m M := fun w ↦ (hη''_cont.mul
    (by fun_prop : Continuous fun K : ℝ ↦ max (w - K) 0).continuousOn).intervalIntegrable_of_Icc hmM
  have hint_flux : ∀ a b : ℝ, a ∈ Set.Icc m M → b ∈ Set.Icc m M →
      IntervalIntegrable (fun K ↦ deriv (deriv η) K * (h (max a K) (max b K) n - ⟪f K, n⟫_ℝ))
        volume m M := fun a b ha hb ↦
    (hη''_cont.mul ((hf.continuousOn_h_max ha hb).sub
      hf.continuousOn_diag)).intervalIntegrable_of_Icc hmM
  have hint_mono := integral_kruzkov_posPart_lift (α := α) hmM hη''_nonneg (hint_pos uNew)
    (hint_pos u) (hint_flux u uR hu huR) (hint_flux uL u huL hu) fun K hK ↦
    (threePointStep_posPart_kruzkov_le hf hα_pos hCFL huL hu huR hK).trans_eq (by ring)
  have hle := add_le_add (le_refl (η m + deriv η m * (uNew - m))) hint_mono
  rw [intervalIntegral_max_sub_eq huNew.1 huNew.2 hη' hη'' hη''_cont,
    show uNew - m = (u - m) - (h u uR n - h uL u n) / (2 * α) by
      dsimp only [uNew]; rw [threePointStep_apply]; ring] at hle
  rw [← intervalIntegral_max_sub_eq hu.1 hu.2 hη' hη'' hη''_cont,
    numericalEntropyFlux_def, numericalEntropyFlux_def]
  exact hle.trans_eq (by ring)

/-- **Discrete Entropy Inequality** for `threePointStep` and any $C^2$ convex entropy `η` on
an open set `s ⊇ [m, M]` with `0 ≤ deriv (deriv η)` on `[m, M]`, under `L₁ + L₂ ≤ 2 * α`. -/
theorem threePointStep_entropy_le {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ} {s : Set ℝ}
    {m M L₁ L₂ α : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hs_open : IsOpen s) (hs_sub : Set.Icc m M ⊆ s)
    (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α) (hη_cd : ContDiffOn ℝ 2 η s)
    (hη''_nonneg : ∀ u ∈ Set.Icc m M, 0 ≤ deriv (deriv η) u)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (threePointStep h uL u uR n α) ≤
      η u - (numericalEntropyFlux f q h η m M u uR n -
        numericalEntropyFlux f q h η m M uL u n) / (2 * α) := by
  have hη'_cd := hη_cd.deriv_of_isOpen hs_open (m := 1) (by norm_num)
  exact threePointStep_entropy_le_of_hasDerivAt hf hα_pos hCFL
    (fun u hu ↦ (((hη_cd.differentiableOn (by norm_num)) u (hs_sub hu)).differentiableAt
      (hs_open.mem_nhds (hs_sub hu))).hasDerivAt.hasDerivWithinAt)
    (fun u hu ↦ (((hη'_cd.differentiableOn one_ne_zero) u (hs_sub hu)).differentiableAt
      (hs_open.mem_nhds (hs_sub hu))).hasDerivAt.hasDerivWithinAt)
    ((hη'_cd.continuousOn_deriv_of_isOpen hs_open le_rfl).mono hs_sub) hη''_nonneg huL hu huR

/-- `ContDiff ℝ 2` specialization of `threePointStep_entropy_le` on all of `ℝ`. -/
theorem threePointStep_entropy_le_of_contDiff {f q : ℝ → EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ}
    {m M L₁ L₂ α : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hf : IsMonotoneConservativeFlux f h m M L₁ L₂ n)
    (hα_pos : 0 < α) (hCFL : L₁ + L₂ ≤ 2 * α) (hη_cd : ContDiff ℝ 2 η)
    (hη''_nonneg : ∀ u ∈ Set.Icc m M, 0 ≤ deriv (deriv η) u)
    {uL u uR : ℝ} (huL : uL ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (huR : uR ∈ Set.Icc m M) :
    η (threePointStep h uL u uR n α) ≤
      η u - (numericalEntropyFlux f q h η m M u uR n -
        numericalEntropyFlux f q h η m M uL u n) / (2 * α) :=
  threePointStep_entropy_le isOpen_univ (subset_univ _) hf hα_pos hCFL hη_cd.contDiffOn
    hη''_nonneg huL hu huR

end ThreePointMonotone

/-! ### 3. Directional Godunov / Rusanov Bridges and Sharpness Witnesses -/

section ConcreteFluxesAndWitnesses

variable {d : ℕ}

/-- Directional Godunov exact Riemann numerical flux `godunovFlux (fun u ↦ ⟪f u, n⟫_ℝ) uL uR`. -/
noncomputable def godunovDirFlux (f : ℝ → EuclideanSpace ℝ (Fin d)) (uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  godunovFlux (fun u ↦ ⟪f u, n⟫_ℝ) uL uR

/-- Definitional unfolding of `godunovDirFlux`. -/
theorem godunovDirFlux_def (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    godunovDirFlux f = fun uL uR n ↦ godunovFlux (fun u ↦ ⟪f u, n⟫_ℝ) uL uR := by rfl

/-- Diagonal consistency of `godunovDirFlux`: `godunovDirFlux f u u n = ⟪f u, n⟫_ℝ`. -/
@[simp, grind =]
theorem godunovDirFlux_self (f : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : godunovDirFlux f u u n = ⟪f u, n⟫_ℝ := by
  rw [godunovDirFlux_def]; exact godunovFlux_self (fun w ↦ ⟪f w, n⟫_ℝ) u

/-- Reflection conservation of `godunovDirFlux` for continuous directional fluxes. -/
theorem godunovDirFlux_conservative {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {n : EuclideanSpace ℝ (Fin d)} {uL uR : ℝ}
    (hf : ContinuousOn (fun u ↦ ⟪f u, n⟫_ℝ) (Set.uIcc uL uR)) :
    godunovDirFlux f uL uR n = -godunovDirFlux f uR uL (-n) := by
  have hneg : (fun u ↦ ⟪f u, -n⟫_ℝ) = fun u ↦ -⟪f u, n⟫_ℝ := funext fun u ↦ inner_neg_right _ _
  rw [godunovDirFlux_def]; dsimp only
  rw [hneg, godunovFlux_neg (by rwa [Set.uIcc_comm]), neg_neg]

/-- `godunovDirFlux` satisfies `IsMonotoneConservativeFlux` on `[m, M]` with
`L₁ = L₂ = (Lf : ℝ) * ‖n‖`. -/
theorem isMonotoneConservativeFlux_godunovDirFlux_of_mul_norm
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0} {m M : ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M)) (n : EuclideanSpace ℝ (Fin d)) :
    IsMonotoneConservativeFlux f (godunovDirFlux f) m M ((Lf : ℝ) * ‖n‖)
      ((Lf : ℝ) * ‖n‖) n := by
  have hfn_lip := directional_lipschitzOnWith hLip n
  have hfn_cont := hfn_lip.continuousOn
  exact ⟨mul_nonneg Lf.coe_nonneg (norm_nonneg n), mul_nonneg Lf.coe_nonneg (norm_nonneg n),
    fun u _ ↦ godunovDirFlux_self f u n,
    fun uL huL uR huR ↦ godunovDirFlux_conservative (hfn_cont.mono (Set.uIcc_subset_Icc huL huR)),
    fun _ h1 _ h2 _ h3 hle ↦ godunovFlux_mono_left hle
      (hfn_cont.mono (Set.Icc_subset_Icc (le_min h1.1 h3.1) (max_le h2.2 h3.2))),
    fun _ h1 _ h2 _ h3 hle ↦ godunovFlux_anti_right hle
      (hfn_cont.mono (Set.Icc_subset_Icc (le_min h1.1 h2.1) (max_le h1.2 h3.2))),
    fun _ h1 _ h2 _ h3 ↦ by rw [godunovDirFlux_def]; exact
      (abs_godunovFlux_sub_left_le hfn_lip h1 h2 h3).trans_eq (by simp),
    fun _ h1 _ h2 _ h3 ↦ by rw [godunovDirFlux_def]; exact
      (abs_godunovFlux_sub_right_le hfn_lip h1 h2 h3).trans_eq (by simp)⟩

/-- For `‖n‖ = 1`, `godunovDirFlux` satisfies `IsMonotoneConservativeFlux` with `L₁ = L₂ = Lf`. -/
theorem isMonotoneConservativeFlux_godunovDirFlux
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0} {m M : ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    IsMonotoneConservativeFlux f (godunovDirFlux f) m M (Lf : ℝ) (Lf : ℝ) n := by
  simpa [hn] using isMonotoneConservativeFlux_godunovDirFlux_of_mul_norm hLip n

/-- Exact 1D bridge: for `d = 1` and `n = EuclideanSpace.single 0 1`, `godunovDirFlux` equals
`godunovFlux (fun u ↦ f u 0) uL uR`. -/
theorem godunovDirFlux_fin_one_eq (f : ℝ → EuclideanSpace ℝ (Fin 1)) (uL uR : ℝ) :
    godunovDirFlux f uL uR (EuclideanSpace.single 0 (1 : ℝ)) =
      godunovFlux (fun u ↦ f u 0) uL uR := by
  simp [godunovDirFlux_def, EuclideanSpace.inner_single_right]

/-- Directional Rusanov / local Lax–Friedrichs numerical flux
`(⟪f uL, n⟫_ℝ + ⟪f uR, n⟫_ℝ) / 2 - (α / 2) * (uR - uL)`. -/
noncomputable def rusanovDirFlux (f : ℝ → EuclideanSpace ℝ (Fin d)) (α uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪f uL, n⟫_ℝ + ⟪f uR, n⟫_ℝ) / 2 - (α / 2) * (uR - uL)

/-- Definitional unfolding of `rusanovDirFlux`. -/
theorem rusanovDirFlux_def (f : ℝ → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    rusanovDirFlux f α = fun uL uR n ↦
      (⟪f uL, n⟫_ℝ + ⟪f uR, n⟫_ℝ) / 2 - (α / 2) * (uR - uL) := by rfl

/-- Diagonal consistency of `rusanovDirFlux`: `rusanovDirFlux f α u u n = ⟪f u, n⟫_ℝ`. -/
@[simp, grind =]
theorem rusanovDirFlux_self (f : ℝ → EuclideanSpace ℝ (Fin d)) (α u : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : rusanovDirFlux f α u u n = ⟪f u, n⟫_ℝ := by
  rw [rusanovDirFlux_def]; ring

/-- Unconditional reflection conservation of `rusanovDirFlux`. -/
theorem rusanovDirFlux_conservative (f : ℝ → EuclideanSpace ℝ (Fin d)) (α uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    rusanovDirFlux f α uL uR n = -rusanovDirFlux f α uR uL (-n) := by
  rw [rusanovDirFlux_def]; dsimp only; rw [inner_neg_right, inner_neg_right]; ring

/-- Bridge between `rusanovDirFlux` and `rusanovFlux` from `OperatorSplitting`. -/
theorem rusanovDirFlux_eq_rusanovFlux (f : ℝ → EuclideanSpace ℝ (Fin d)) (α uL uR : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    rusanovDirFlux f α uL uR n = rusanovFlux (fun u ↦ ⟪f u, n⟫_ℝ) α uL uR := by
  rw [rusanovDirFlux_def, rusanovFlux_def]; ring

/-- `rusanovDirFlux f α` satisfies `IsMonotoneConservativeFlux` on `[m, M]` with Lipschitz
constants `L₁ = L₂ = ((Lf : ℝ) * ‖n‖ + α) / 2` whenever `(Lf : ℝ) * ‖n‖ ≤ α`. -/
theorem isMonotoneConservativeFlux_rusanovDirFlux_of_mul_norm
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0} {m M α : ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hCFL : (Lf : ℝ) * ‖n‖ ≤ α) :
    IsMonotoneConservativeFlux f (rusanovDirFlux f α) m M
      (((Lf : ℝ) * ‖n‖ + α) / 2) (((Lf : ℝ) * ‖n‖ + α) / 2) n := by
  have hα_nn : 0 ≤ α := (mul_nonneg Lf.coe_nonneg (norm_nonneg n)).trans hCFL
  have hbd : ∀ {u v : ℝ}, u ∈ Set.Icc m M → v ∈ Set.Icc m M → u ≤ v →
      |⟪f v - f u, n⟫_ℝ| ≤ α * (v - u) := fun {u v} hu hv hle ↦
    (inner_lip_bound hLip n hv hu).trans
      ((mul_le_mul_of_nonneg_right hCFL (abs_nonneg _)).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]))
  have hnum : ∀ {u₁ u₂ s : ℝ}, u₁ ∈ Set.Icc m M → u₂ ∈ Set.Icc m M → |s| = 1 →
      |⟪f u₁ - f u₂, n⟫_ℝ + s * α * (u₁ - u₂)| ≤ ((Lf : ℝ) * ‖n‖ + α) * |u₁ - u₂| := fun h1 h2 hs ↦
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hα_nn, add_mul]
      exact add_le_add (inner_lip_bound hLip n h1 h2) le_rfl
  refine ⟨by positivity, by positivity, fun u _ ↦ rusanovDirFlux_self f α u n,
    fun uL _ uR _ ↦ rusanovDirFlux_conservative f α uL uR n,
    fun _ h1 _ h2 _ _ hle ↦ by
      have := (abs_le.mp (hbd h1 h2 hle)).1; rw [inner_sub_left] at this
      rw [rusanovDirFlux_def]; dsimp only; linarith,
    fun _ _ _ h2 _ h3 hle ↦ by
      have := (abs_le.mp (hbd h2 h3 hle)).2; rw [inner_sub_left] at this
      rw [rusanovDirFlux_def]; dsimp only; linarith,
    fun uL₁ h1 uL₂ h2 uR _ ↦ by
      rw [rusanovDirFlux_def, show (⟪f uL₁, n⟫_ℝ + ⟪f uR, n⟫_ℝ) / 2 - α / 2 * (uR - uL₁) -
          ((⟪f uL₂, n⟫_ℝ + ⟪f uR, n⟫_ℝ) / 2 - α / 2 * (uR - uL₂)) =
          (⟪f uL₁ - f uL₂, n⟫_ℝ + 1 * α * (uL₁ - uL₂)) / 2 by rw [inner_sub_left]; ring,
        abs_div, abs_two]
      exact (div_le_div_of_nonneg_right (hnum h1 h2 abs_one) zero_le_two).trans_eq (by ring),
    fun uL _ uR₁ h2 uR₂ h3 ↦ by
      rw [rusanovDirFlux_def, show (⟪f uL, n⟫_ℝ + ⟪f uR₁, n⟫_ℝ) / 2 - α / 2 * (uR₁ - uL) -
          ((⟪f uL, n⟫_ℝ + ⟪f uR₂, n⟫_ℝ) / 2 - α / 2 * (uR₂ - uL)) =
          (⟪f uR₁ - f uR₂, n⟫_ℝ + (-1) * α * (uR₁ - uR₂)) / 2 by rw [inner_sub_left]; ring,
        abs_div, abs_two]
      exact (div_le_div_of_nonneg_right (hnum h2 h3 (by norm_num)) zero_le_two).trans_eq (by ring)⟩

/-- Exact Rusanov Lipschitz constants `L₁ = L₂ = (Lf : ℝ)` when `‖n‖ = 1` and `α = (Lf : ℝ)`. -/
theorem isMonotoneConservativeFlux_rusanovDirFlux
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0} {m M : ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M)) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    IsMonotoneConservativeFlux f (rusanovDirFlux f (Lf : ℝ)) m M (Lf : ℝ) (Lf : ℝ) n := by
  have h := isMonotoneConservativeFlux_rusanovDirFlux_of_mul_norm hLip (α := (Lf : ℝ))
    (by rw [hn, mul_one])
  rwa [hn, mul_one, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h

/-- For `‖n‖ = 1` and `(Lf : ℝ) ≤ α`, `rusanovDirFlux f α` satisfies
`IsMonotoneConservativeFlux` with `L₁ = L₂ = α`. -/
theorem isMonotoneConservativeFlux_rusanovDirFlux_le
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {Lf : ℝ≥0} {m M α : ℝ}
    (hLip : LipschitzOnWith Lf f (Set.Icc m M))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hCFL : (Lf : ℝ) ≤ α) :
    IsMonotoneConservativeFlux f (rusanovDirFlux f α) m M α α n := by
  refine (isMonotoneConservativeFlux_rusanovDirFlux_of_mul_norm hLip (α := α)
    (by simpa [hn] using hCFL)).mono_lip ?_ ?_ <;> (rw [hn, mul_one]; linarith)

/-- Exact Riemann-fan midpoint decomposition of `threePointStep` for `rusanovDirFlux`. -/
theorem threePointStep_rusanovDirFlux_eq (f : ℝ → EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : α ≠ 0) (uL u uR : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    threePointStep (rusanovDirFlux f α) uL u uR n α =
      (riemannFanAvg f uL u n α + riemannFanAvg f u uR n α) / 2 := by
  rw [threePointStep_apply, rusanovDirFlux_def, riemannFanAvg_def, riemannFanAvg_def]
  dsimp only; rw [inner_sub_left, inner_sub_left]; field_simp [hα]; ring

/-- **Positive Non-Vacuity Witness (2D Burgers Shock)** on `EuclideanSpace ℝ (Fin 2)`. -/
theorem burgers2D_riemannFanAvg_and_threePointStep_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ ((1 / 2 : ℝ) * u ^ 2) • e₀
    let η : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ ((1 / 3 : ℝ) * u ^ 3) • e₀
    ‖e₀‖ = 1 ∧ LipschitzOnWith 1 f (Set.Icc (-1 : ℝ) 1) ∧
      IsMonotoneConservativeFlux f (godunovDirFlux f) (-1) 1 1 1 e₀ ∧
      IsMonotoneConservativeFlux f (rusanovDirFlux f 1) (-1) 1 1 1 e₀ ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1,
        numericalEntropyFlux f q (godunovDirFlux f) η (-1) 1 u u e₀ = ⟪q u, e₀⟫_ℝ) ∧
      riemannFanAvg f 1 (-1) e₀ 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      threePointStep (godunovDirFlux f) 1 0 (-1) e₀ 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      η (threePointStep (godunovDirFlux f) 1 0 (-1) e₀ 1) <
        η 0 - (numericalEntropyFlux f q (godunovDirFlux f) η (-1) 1 0 (-1) e₀ -
          numericalEntropyFlux f q (godunovDirFlux f) η (-1) 1 1 0 e₀) / (2 * 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ ((1 / 2 : ℝ) * u ^ 2) • e₀
  let η : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ ((1 / 3 : ℝ) * u ^ 3) • e₀
  have he₀_norm : ‖e₀‖ = 1 := unit_single_norm 0
  have he₀_in : ∀ c : ℝ, ⟪c • e₀, e₀⟫_ℝ = c := fun c ↦ by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]; norm_num
  have hLip : LipschitzOnWith 1 f (Set.Icc (-1 : ℝ) 1) :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun u hu v hv ↦ by
      rw [show f u - f v = ((1 / 2 : ℝ) * (u + v) * (u - v)) • e₀ by
          dsimp only [f]; rw [← sub_smul]; congr 1; ring, norm_smul, he₀_norm, mul_one,
        NNReal.coe_one, one_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans_eq (one_mul _)
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [abs_add_le u v, abs_le.mpr hu, abs_le.mpr hv]
  have hgod := isMonotoneConservativeFlux_godunovDirFlux hLip he₀_norm
  have hrus := isMonotoneConservativeFlux_rusanovDirFlux hLip he₀_norm
  have hdη : ∀ u : ℝ, deriv η u = u := fun u ↦
    (by simpa [η] using (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ) : HasDerivAt η u u).deriv
  have hq'_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun w ↦ ⟪q w, e₀⟫_ℝ)
      (deriv η u * deriv (fun w ↦ ⟪f w, e₀⟫_ℝ) u) u := fun u _ ↦ by
    have hdf : HasDerivAt (fun w ↦ ⟪f w, e₀⟫_ℝ) u u := by
      simp only [f, he₀_in]; simpa using (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
    simp only [q, he₀_in]; rw [hdη u, hdf.deriv, ← sq]
    simpa using (hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ)
  have hgod_val : ∀ uL uR : ℝ, godunovDirFlux f uL uR e₀ =
      (1 / 2 : ℝ) * max (max uL 0 ^ 2) (min uR 0 ^ 2) := fun uL uR ↦ by
    rw [godunovDirFlux_def]; dsimp only
    simp only [f, he₀_in, godunovFlux_convexBurgers_eq zero_le_one]
  have hd2η : ∀ u : ℝ, deriv (deriv η) u = 1 := fun u ↦ by
    rw [show deriv η = id from funext hdη]; exact (hasDerivAt_id u).deriv
  have hq_0m1 : numericalEntropyFlux f q (godunovDirFlux f) η (-1) 1 0 (-1) e₀ = -(1 / 3) := by
    rw [numericalEntropyFlux_def, hdη (-1), hgod_val 0 (-1), he₀_in, he₀_in]
    simp only [hd2η, one_mul]
    rw [(intervalIntegral.integral_congr fun K hK ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hK; rw [hgod_val, he₀_in, max_eq_right hK.1]
      rcases le_total K 0 with h | h <;>
        [rw [max_eq_left h, max_self, min_eq_left h, zero_pow two_ne_zero,
           max_eq_right (sq_nonneg K)];
         rw [max_eq_right h, max_eq_left h, min_eq_right h, zero_pow two_ne_zero,
           max_eq_left (sq_nonneg K)]] <;> ring).trans intervalIntegral.integral_zero]
    norm_num
  have hq_10 : numericalEntropyFlux f q (godunovDirFlux f) η (-1) 1 1 0 e₀ = 1 / 3 := by
    rw [numericalEntropyFlux_def, hdη (-1), hgod_val 1 0, he₀_in, he₀_in]
    simp only [hd2η, one_mul]
    rw [intervalIntegral.integral_congr (g := fun K ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * K ^ 2)
        fun K hK ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hK
          rw [hgod_val, he₀_in, max_eq_left hK.2, min_eq_right (le_max_left 0 K)]; norm_num,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (1 / 2 : ℝ) * t - (1 / 6 : ℝ) * t ^ 3)
        (fun x _ ↦ (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).sub
          ((hasDerivAt_pow 3 x).const_mul (1 / 6 : ℝ))).congr_deriv (by norm_num; ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num
  refine ⟨he₀_norm, hLip, hgod, hrus,
    fun u hu ↦ numericalEntropyFlux_self_of_contDiffOn isOpen_univ (subset_univ _) hgod
      (by dsimp only [η]; fun_prop : ContDiff ℝ 2 η).contDiffOn
      (by dsimp only [f]; fun_prop : ContDiff ℝ 1 f).contDiffOn hq'_eq hu,
    riemannFanAvg_mem_Icc hLip he₀_norm zero_lt_one le_rfl (by norm_num) (by norm_num),
    threePointStep_mem_Icc hgod zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_⟩
  rw [show threePointStep (godunovDirFlux f) 1 0 (-1) e₀ 1 = 0 by
      rw [threePointStep_apply, hgod_val 0 (-1), hgod_val 1 0]; norm_num, hq_0m1, hq_10]
  dsimp only [η]; norm_num

/-- **Riemann-Fan CFL Violation Witness** (`f(u) = (2 * u) • e₀`, `α = 1 < L_f = 2`). -/
theorem not_riemannFanAvg_mem_Icc_of_lt_lipschitz :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ (2 * u) • e₀
    ‖e₀‖ = 1 ∧ LipschitzOnWith 2 f (Set.Icc (0 : ℝ) 1) ∧
      riemannFanAvg f 0 1 e₀ 1 = -(1 / 2) ∧ riemannFanAvg f 0 1 e₀ 1 ∉ Set.Icc (0 : ℝ) 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ (2 * u) • e₀
  have he₀_norm : ‖e₀‖ = 1 := unit_single_norm 0
  have hLip : LipschitzOnWith 2 f (Set.Icc (0 : ℝ) 1) :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun u _ v _ ↦ by
      rw [show f u - f v = (2 * (u - v)) • e₀ by dsimp only [f]; rw [← sub_smul]; congr 1; ring,
        norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
        Real.norm_eq_abs]; norm_num
  have hval : riemannFanAvg f 0 1 e₀ 1 = -(1 / 2) := by
    rw [riemannFanAvg_def]; dsimp only [f]
    rw [mul_zero, zero_smul, sub_zero, mul_one, inner_smul_left, real_inner_self_eq_norm_sq,
      he₀_norm]; norm_num
  exact ⟨he₀_norm, hLip, hval, by rw [hval, Set.mem_Icc]; norm_num⟩

/-- **Sharpness of `L₁ + L₂ ≤ 2 * α`**: for every `L₁, L₂ ≥ 0` and `0 < α < (L₁ + L₂) / 2`,
some `IsMonotoneConservativeFlux` instance on `[0, 1]` violates `threePointStep ∈ [0, 1]`. -/
theorem threePointStep_cfl_sharp_counterexample {L₁ L₂ α : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hα_pos : 0 < α) (hα_lt : α < (L₁ + L₂) / 2) :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 1)) (h : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (n : EuclideanSpace ℝ (Fin 1)) (uL u uR : ℝ), ‖n‖ = 1 ∧
      IsMonotoneConservativeFlux f h 0 1 L₁ L₂ n ∧
      uL ∈ Set.Icc (0 : ℝ) 1 ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧ uR ∈ Set.Icc (0 : ℝ) 1 ∧
      threePointStep h uL u uR n α ∉ Set.Icc (0 : ℝ) 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ ((L₁ - L₂) * u) • e₀
  let h : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun uL uR v ↦ if 0 ≤ v 0 then L₁ * uL - L₂ * uR else -(L₁ * uR - L₂ * uL)
  have he₀_norm : ‖e₀‖ = 1 := unit_single_norm 0
  have h_pos : ∀ a b, h a b e₀ = L₁ * a - L₂ * b := fun _ _ ↦ by simp [h, e₀]
  have h_neg : ∀ a b, h a b (-e₀) = -(L₁ * b - L₂ * a) := fun _ _ ↦ by simp [h, e₀]
  have hflux : IsMonotoneConservativeFlux f h 0 1 L₁ L₂ e₀ :=
    ⟨hL₁, hL₂, fun u _ ↦ by rw [h_pos]; dsimp only [f]; rw [inner_smul_left,
        real_inner_self_eq_norm_sq, he₀_norm]; norm_num; ring,
      fun _ _ _ _ ↦ by rw [h_pos, h_neg]; ring,
      fun _ _ _ _ _ _ _ ↦ by rw [h_pos, h_pos]; nlinarith,
      fun _ _ _ _ _ _ _ ↦ by rw [h_pos, h_pos]; nlinarith,
      fun u₁ _ u₂ _ uR _ ↦ by
        rw [h_pos, h_pos, show L₁ * u₁ - L₂ * uR - (L₁ * u₂ - L₂ * uR) = L₁ * (u₁ - u₂) by ring,
          abs_mul, abs_of_nonneg hL₁],
      fun uL _ u₁ _ u₂ _ ↦ by
        rw [h_pos, h_pos, show L₁ * uL - L₂ * u₁ - (L₁ * uL - L₂ * u₂) = -(L₂ * (u₁ - u₂)) by ring,
          abs_neg, abs_mul, abs_of_nonneg hL₂]⟩
  have hlt0 : threePointStep h 0 1 0 e₀ α < 0 := by
    rw [threePointStep_apply, h_pos, h_pos,
      show 1 - (L₁ * 1 - L₂ * 0 - (L₁ * 0 - L₂ * 1)) / (2 * α) = 1 - (L₁ + L₂) / (2 * α) by ring,
      sub_lt_zero, lt_div_iff₀ (by positivity)]; linarith
  exact ⟨f, h, e₀, 0, 1, 0, he₀_norm, hflux, by norm_num, by norm_num, by norm_num,
    fun hm ↦ not_le.mpr hlt0 hm.1⟩

/-- Concrete CFL-violation counterexample for `rusanovDirFlux` (`f = 0`, `α = 1 / 4 < 1 / 2`). -/
theorem rusanovDirFlux_cfl_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    IsMonotoneConservativeFlux f (rusanovDirFlux f 1) 0 1 (1 / 2) (1 / 2) e₀ ∧
      threePointStep (rusanovDirFlux f 1) 0 1 0 e₀ (1 / 4) = -1 ∧
      threePointStep (rusanovDirFlux f 1) 0 1 0 e₀ (1 / 4) ∉ Set.Icc (0 : ℝ) 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hflux : IsMonotoneConservativeFlux f (rusanovDirFlux f 1) 0 1 (1 / 2) (1 / 2) e₀ := by
    simpa using isMonotoneConservativeFlux_rusanovDirFlux_of_mul_norm (Lf := 0) (m := 0) (M := 1)
      (fun _ _ _ _ ↦ by simp [f]) (α := 1) (n := e₀) (by norm_num)
  have hval : threePointStep (rusanovDirFlux f 1) 0 1 0 e₀ (1 / 4) = -1 := by
    rw [threePointStep_apply, rusanovDirFlux_def]; simp [f]; norm_num
  exact ⟨hflux, hval, by rw [hval, Set.mem_Icc]; norm_num⟩

/-- Concrete CFL-violation counterexample for `godunovDirFlux` (`f(u) = u • e₀`, `α = 1 / 4`). -/
theorem godunovDirFlux_cfl_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ u • e₀
    IsMonotoneConservativeFlux f (godunovDirFlux f) 0 1 1 0 e₀ ∧
      threePointStep (godunovDirFlux f) 0 1 0 e₀ (1 / 4) = -1 ∧
      threePointStep (godunovDirFlux f) 0 1 0 e₀ (1 / 4) ∉ Set.Icc (0 : ℝ) 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ u • e₀
  have he₀_norm : ‖e₀‖ = 1 := unit_single_norm 0
  have hgod_base := isMonotoneConservativeFlux_godunovDirFlux (f := f) (Lf := 1) (m := 0) (M := 1)
    (lipschitzOnWith_iff_norm_sub_le.mpr fun u _ v _ ↦ by
      dsimp only [f]; rw [← sub_smul, norm_smul, he₀_norm]; simp) he₀_norm
  have hgod_eq : ∀ uL uR : ℝ, godunovDirFlux f uL uR e₀ = uL := fun uL uR ↦ by
    rw [godunovDirFlux_def]; dsimp only
    rw [show (fun u ↦ ⟪f u, e₀⟫_ℝ) = id from funext fun u ↦ by
      dsimp only [f]; rw [inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]; norm_num]
    exact godunovFlux_of_monotoneOn fun x _ y _ hxy ↦ hxy
  have hval : threePointStep (godunovDirFlux f) 0 1 0 e₀ (1 / 4) = -1 := by
    rw [threePointStep_apply, hgod_eq 1 0, hgod_eq 0 1]; norm_num
  exact ⟨⟨zero_le_one, le_rfl, hgod_base.2.2.1, hgod_base.2.2.2.1, hgod_base.2.2.2.2.1,
      hgod_base.2.2.2.2.2.1, hgod_base.2.2.2.2.2.2.1,
      fun _ _ _ _ _ _ ↦ by rw [hgod_eq, hgod_eq, sub_self, abs_zero, zero_mul]⟩,
    hval, by rw [hval, Set.mem_Icc]; norm_num⟩

end ConcreteFluxesAndWitnesses

end NumericalAnalysis.FiniteVolume
