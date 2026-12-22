module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.Calculus.StrongRademacher
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability

/-!
# Blanco–Turnšek–Wójcik Theorem and Smoothness of Finite `PiLp` Spaces

This module proves the Blanco–Turnšek–Wójcik theorem for linear and conjugate-linear
Birkhoff–James orthogonality preservers without any smoothness assumptions on the domain
or codomain, establishes directional norm differentiability, smoothness, and the explicit
Birkhoff–James orthogonality criterion on finite `PiLp p (fun _ : ι ↦ ℝ)` spaces for
`1 < p < ∞`, and supplies positive and sharpness witnesses.

## Main declarations

* `NormedSpace.exists_add_smul_isBirkhoffOrthogonal_of_rclike`: existence of left Birkhoff–James
  directional projections in any normed space over `RCLike 𝕜`.
* `NormedSpace.exists_pos_norm_map_eq_mul_of_preserves_birkhoffOrthogonal`:
  **Blanco–Turnšek–Wójcik theorem**: every nonzero `σ`-semilinear map `V : X →ₛₗ[σ] Y`
  (`σ = RingHom.id 𝕜` or `σ = starRingEnd 𝕜`) preserving `IsBirkhoffOrthogonal 𝕜` is injective
  and satisfies `‖V x‖ = c * ‖x‖` for some `c > 0`.
* `NormedSpace.exists_smul_norm_map_eq_of_preserves_birkhoffOrthogonal`,
  `NormedSpace.linearIsometry_of_preserves_birkhoffOrthogonal`,
  `NormedSpace.exists_pos_smul_linearIsometry_of_preserves_birkhoffOrthogonal`: rescaled
  isometric and `LinearIsometry` specializations.
* `PiLp.hasDerivAt_norm_add_smul`, `PiLp.isSmoothNorm`, `PiLp.isBirkhoffOrthogonal_iff_of_real`:
  directional derivative of the `ℓᵖ` norm, smoothness of `PiLp p (fun _ : ι ↦ ℝ)` for
  `1 < p.toReal`, and explicit Birkhoff–James orthogonality formula.
* `NormedSpace.smul_linearIsometry_preserves_birkhoffOrthogonal`,
  `NormedSpace.exists_linearIsometry_preserves_birkhoffOrthogonal_euclideanFinTwo`,
  `NormedSpace.exists_nonIsometric_preserves_birkhoffOrthogonal_euclideanFinTwo`,
  `NormedSpace.exists_linearEquiv_not_preserves_birkhoffOrthogonal_pi_fin_two`,
  `NormedSpace.exists_linearEquiv_not_preserves_birkhoffOrthogonal_euclideanFinTwo`: positive
  scaled/unscaled inner-product witnesses and diagonal non-preserver sharpness witnesses.

## References

* Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, Svetlana Zhilina, *What does
  Birkhoff-James orthogonality know about the norm?*, arXiv:2109.09414 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace NormedSpace

/-! ### Semilinear automorphism helpers and directional projection over `RCLike` -/

section RCLikeHelpers

private lemma ringHom_norm_map {𝕜 : Type*} [RCLike 𝕜] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) (a : 𝕜) : ‖σ a‖ = ‖a‖ := by
  rcases hσ with rfl | rfl <;> [rfl; exact RCLike.norm_conj a]

private lemma ringHom_involutive {𝕜 : Type*} [RCLike 𝕜] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) (a : 𝕜) : σ (σ a) = a := by
  rcases hσ with rfl | rfl <;> [rfl; exact star_star a]

private lemma ringHom_ofReal {𝕜 : Type*} [RCLike 𝕜] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) (r : ℝ) : σ (r : 𝕜) = (r : 𝕜) := by
  rcases hσ with rfl | rfl <;> [rfl; exact RCLike.conj_ofReal r]

private lemma isClosed_birkhoffOrthogonal_right {𝕜 X : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [ContinuousConstSMul 𝕜 X] (z : X) :
    IsClosed {w : X | IsBirkhoffOrthogonal 𝕜 z w} := by
  rw [show {w : X | IsBirkhoffOrthogonal 𝕜 z w} =
      ⋂ c : 𝕜, {w : X | ‖z‖ ≤ ‖z + c • w‖} by ext w; simp [isBirkhoffOrthogonal_def]]
  exact isClosed_iInter fun c ↦ isClosed_le continuous_const (by fun_prop)

/-- **Left directional projection existence over `RCLike`**: in any seminormed space over `𝕜`
(`ℝ` or `ℂ`), for all `x, y : E` there exists `a : 𝕜` such that `a • x + y` is
Birkhoff--James orthogonal to `x`. -/
theorem exists_add_smul_isBirkhoffOrthogonal_of_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x y : E) :
    ∃ a : 𝕜, IsBirkhoffOrthogonal 𝕜 (a • x + y) x := by
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · refine ⟨0, isBirkhoffOrthogonal_def.mpr fun c ↦ ?_⟩
    have hcx : ‖c • x‖ = 0 := by rw [norm_smul, hx, mul_zero]
    simpa [hcx] using norm_sub_le ((0 : 𝕜) • x + y + c • x) (c • x)
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    let φ : 𝕜 → ℝ := fun a ↦ ‖a • x + y‖
    let R : ℝ := 2 * ‖y‖ / ‖x‖ + 1
    have h0_mem : (0 : 𝕜) ∈ Metric.closedBall (0 : 𝕜) R := by
      simp [Metric.mem_closedBall, (by positivity : 0 < R).le]
    obtain ⟨a, _, ha_min⟩ := (isCompact_closedBall (0 : 𝕜) R).exists_isMinOn ⟨0, h0_mem⟩
      (by fun_prop : Continuous φ).continuousOn
    have ha0 : φ a ≤ ‖y‖ := by simpa [φ] using isMinOn_iff.mp ha_min 0 h0_mem
    refine ⟨a, isBirkhoffOrthogonal_def.mpr fun c ↦ ?_⟩
    have hglob : φ a ≤ φ (a + c) := by
      by_cases hmem : a + c ∈ Metric.closedBall (0 : 𝕜) R
      · exact isMinOn_iff.mp ha_min (a + c) hmem
      · have hR_lt : R < ‖a + c‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
        have htri : ‖a + c‖ * ‖x‖ - ‖y‖ ≤ φ (a + c) := by
          have h1 : ‖(a + c) • x‖ ≤ ‖(a + c) • x + y‖ + ‖y‖ := by
            simpa using norm_sub_le ((a + c) • x + y) y
          rw [norm_smul] at h1; linarith
        have hR_mul : 2 * ‖y‖ < ‖a + c‖ * ‖x‖ := by
          have hmul := mul_lt_mul_of_pos_right hR_lt hx_pos
          have hRx : R * ‖x‖ = 2 * ‖y‖ + ‖x‖ := by dsimp [R]; field_simp [hx]
          linarith
        linarith
    simpa [φ, show (a + c) • x + y = (a • x + y) + c • x by rw [add_smul]; abel] using hglob

end RCLikeHelpers

/-! ### Injectivity and 2D proportionality for Birkhoff--James preservers -/

section BlancoTurnsekWojcik

private lemma tendsto_ofReal_inv_nat_atTop (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : 𝕜)) atTop (𝓝 (0 : 𝕜)) := by
  have h1 : Tendsto (fun r : ℝ ↦ (r : 𝕜)) (𝓝 0) (𝓝 (0 : 𝕜)) := by
    simpa using (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0
  simpa only [Function.comp_def, map_inv₀] using
    h1.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma injective_of_preserves_birkhoffOrthogonal
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) {V : X →ₛₗ[σ] Y} (hV0 : V ≠ 0)
    (hV : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (V x) (V y)) :
    Function.Injective V := by
  have hx_ex : ∃ x : X, V x ≠ 0 := by
    by_contra hall; push Not at hall; exact hV0 (DFunLike.ext V 0 hall)
  obtain ⟨x, hx⟩ := hx_ex
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hz0
  have hnot_zz : ¬ IsBirkhoffOrthogonal 𝕜 z z := by rwa [isBirkhoffOrthogonal_self_iff_eq_zero]
  have hopen : IsOpen {w : X | IsBirkhoffOrthogonal 𝕜 z w}ᶜ :=
    (isClosed_birkhoffOrthogonal_right z).isOpen_compl
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : 𝕜) • x + z) atTop (𝓝 z) := by
    have hsm := (tendsto_ofReal_inv_nat_atTop 𝕜).smul (tendsto_const_nhds (x := x))
    simpa only [zero_smul, zero_add] using hsm.add (tendsto_const_nhds (x := z))
  obtain ⟨N, hN⟩ := (htend.eventually (hopen.mem_nhds hnot_zz)).exists_forall_of_atTop
  let n : ℕ := max N 1
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn_ne : ((n : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hn_pos.ne'
  let w : X := x + ((n : ℝ) : 𝕜) • z
  have hw_eq : w = ((n : ℝ) : 𝕜) • (((n : ℝ)⁻¹ : 𝕜) • x + z) := by
    dsimp [w]; rw [smul_add, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have hnot_zw : ¬ IsBirkhoffOrthogonal 𝕜 z w := by
    rw [hw_eq, isBirkhoffOrthogonal_smul_right_iff hn_ne]; exact hN n (le_max_left N 1)
  obtain ⟨a₀, ha₀⟩ := exists_add_smul_isBirkhoffOrthogonal_of_rclike (𝕜 := 𝕜) w z
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hnot_zw (by simpa [h0] using ha₀)
  have hVorth := hV (a₀ • w + z) w ha₀
  have hVw : V w = V x := by dsimp [w]; rw [map_add, map_smulₛₗ, hz, smul_zero, add_zero]
  have hVlhs : V (a₀ • w + z) = σ a₀ • V x := by rw [map_add, map_smulₛₗ, hVw, hz, add_zero]
  rw [hVlhs, hVw] at hVorth
  have hσa₀ : σ a₀ ≠ 0 := fun h0 ↦ ha₀_ne <| by
    have h1 := congrArg σ h0; rwa [ringHom_involutive hσ, map_zero] at h1
  rw [isBirkhoffOrthogonal_smul_left_iff hσa₀, isBirkhoffOrthogonal_self_iff_eq_zero] at hVorth
  exact hx hVorth

private lemma exists_pos_forall_le_norm_add_smul
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {u v : E} (hv : v ≠ 0) (huv : ∀ α : 𝕜, u + α • v ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ α : 𝕜, m ≤ ‖u + α • v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R : ℝ := (‖u‖ + 1) / ‖v‖
  have hR_pos : 0 < R := by positivity
  have h0_mem : (0 : 𝕜) ∈ Metric.closedBall (0 : 𝕜) R := by
    simp [Metric.mem_closedBall, hR_pos.le]
  obtain ⟨α₀, _, hα₀_min⟩ := (isCompact_closedBall (0 : 𝕜) R).exists_isMinOn ⟨0, h0_mem⟩
    (by fun_prop : Continuous fun α : 𝕜 ↦ ‖u + α • v‖).continuousOn
  refine ⟨min 1 ‖u + α₀ • v‖, lt_min zero_lt_one (norm_pos_iff.mpr (huv α₀)), fun α ↦ ?_⟩
  by_cases hmem : α ∈ Metric.closedBall (0 : 𝕜) R
  · exact (min_le_right 1 _).trans (isMinOn_iff.mp hα₀_min α hmem)
  · have hR_lt : R < ‖α‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
    have htri : ‖α‖ * ‖v‖ - ‖u‖ ≤ ‖u + α • v‖ := by
      have h1 : ‖α • v‖ ≤ ‖u + α • v‖ + ‖u‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (u + α • v) u
      rw [norm_smul] at h1; linarith
    have hR_mul : ‖u‖ + 1 < ‖α‖ * ‖v‖ := by
      have hmul := mul_lt_mul_of_pos_right hR_lt hv_pos
      have hRv : R * ‖v‖ = ‖u‖ + 1 := by dsimp [R]; field_simp [hv_pos.ne']
      linarith
    exact (min_le_left 1 _).trans (by linarith)

private lemma convexOn_norm_add_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (u v : E) :
    ConvexOn ℝ Set.univ (fun α : 𝕜 ↦ ‖u + α • v‖) := by
  refine ⟨convex_univ, fun α _ β _ a b ha hb hab ↦ ?_⟩
  have habk : (a : 𝕜) + (b : 𝕜) = 1 := by exact_mod_cast hab
  have hcomb : u + (a • α + b • β) • v = (a : 𝕜) • (u + α • v) + (b : 𝕜) • (u + β • v) := by
    symm
    rw [smul_add, smul_add, smul_smul, smul_smul, show (a : 𝕜) • u + ((a : 𝕜) * α) • v +
        ((b : 𝕜) • u + ((b : 𝕜) * β) • v) =
        ((a : 𝕜) + (b : 𝕜)) • u + ((a : 𝕜) * α + (b : 𝕜) * β) • v by
      rw [add_smul, add_smul]; abel]
    rw [habk, one_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
  calc ‖u + (a • α + b • β) • v‖
    _ = ‖(a : 𝕜) • (u + α • v) + (b : 𝕜) • (u + β • v)‖ := by rw [hcomb]
    _ ≤ ‖(a : 𝕜) • (u + α • v)‖ + ‖(b : 𝕜) • (u + β • v)‖ := norm_add_le _ _
    _ = a * ‖u + α • v‖ + b * ‖u + β • v‖ := by
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg ha, abs_of_nonneg hb]

private lemma lipschitzWith_norm_add_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (u v : E) :
    LipschitzWith ‖v‖₊ (fun α : 𝕜 ↦ ‖u + α • v‖) := by
  refine LipschitzWith.of_dist_le_mul fun α β ↦ ?_
  calc dist ‖u + α • v‖ ‖u + β • v‖
    _ = |‖u + α • v‖ - ‖u + β • v‖| := Real.dist_eq _ _
    _ ≤ ‖(α - β) • v‖ := (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm (by
      rw [sub_smul]; abel))
    _ = ‖v‖ * dist α β := by rw [norm_smul, dist_eq_norm, mul_comm]

private lemma abs_log_sub_log_le_of_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ m⁻¹ * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm]; conv_rhs => rw [abs_sub_comm]
    exact this hv hu (le_of_not_ge huv)
  have hu_pos : 0 < u := hm.trans_le hu; have hv_pos : 0 < v := hm.trans_le hv
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu_pos huv)),
    abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h1
  have h2 : v / u - 1 ≤ m⁻¹ * (v - u) := by
    rw [show v / u - 1 = u⁻¹ * (v - u) by field_simp [hu_pos.ne']]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hu) (sub_nonneg.mpr huv)
  linarith

private lemma hasDerivAt_norm_one_add_mul {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) :
    HasDerivAt (fun t : ℝ ↦ ‖(1 : 𝕜) + (t : 𝕜) * a‖) (RCLike.re a) 0 := by
  have hnorm_eq : ∀ t : ℝ, ‖(1 : 𝕜) + (t : 𝕜) * a‖ =
      ((1 + t * RCLike.re a) ^ 2 + (t * RCLike.im a) ^ 2) ^ (1 / 2 : ℝ) := fun t ↦ by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _), RCLike.norm_sq_eq_def]; simp [sq]
  simp_rw [hnorm_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * RCLike.re a) (RCLike.re a) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const _)
  have h2 : HasDerivAt (fun t : ℝ ↦ t * RCLike.im a) (RCLike.im a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (RCLike.im a)
  have hrad : HasDerivAt (fun t : ℝ ↦ (1 + t * RCLike.re a) ^ 2 + (t * RCLike.im a) ^ 2)
      (2 * RCLike.re a) 0 := by simpa using (h1.pow 2).fun_add (h2.pow 2)
  convert hrad.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by simp)) using 1
  simp [Real.one_rpow]; ring

private lemma hasDerivAt_inv_one_add_mul_mul {𝕜 : Type*} [RCLike 𝕜] (a γ : 𝕜) :
    HasDerivAt (fun t : ℝ ↦ ((1 : 𝕜) + (t : 𝕜) * a)⁻¹ * ((t : 𝕜) * γ)) γ 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt (fun t : ℝ ↦ ((1 : 𝕜) + (t : 𝕜) * a)⁻¹ * γ) 0 := by
    refine ContinuousAt.mul (ContinuousAt.inv₀ ?_ (by norm_num)) continuousAt_const
    exact continuousAt_const.add (RCLike.continuous_ofReal.continuousAt.mul continuousAt_const)
  have htend : Tendsto (fun t : ℝ ↦ ((1 : 𝕜) + (t : 𝕜) * a)⁻¹ * γ) (𝓝[≠] 0) (𝓝 γ) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [RCLike.ofReal_zero, zero_add, zero_mul, mul_zero, sub_zero]
  symm
  rw [show (t⁻¹ : ℝ) • (((1 : 𝕜) + (t : 𝕜) * a)⁻¹ * ((t : 𝕜) * γ)) =
      (t⁻¹ : 𝕜) * (((1 : 𝕜) + (t : 𝕜) * a)⁻¹ * ((t : 𝕜) * γ)) by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv]]
  have ht_k : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ht
  field_simp [ht_k]

private lemma birkhoff_duality_of_differentiableAt_norm_add_smul
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {u v : E} (hli : ∀ a b : 𝕜, a • u + b • v = 0 → a = 0 ∧ b = 0) {α : 𝕜}
    (hdiff : DifferentiableAt ℝ (fun β : 𝕜 ↦ ‖u + β • v‖) α) :
    let φ : 𝕜 → ℝ := fun β ↦ ‖u + β • v‖
    let Dφ := fderiv ℝ φ α
    let ζ : 𝕜 := (Dφ 1 : 𝕜) - (RCLike.I : 𝕜) * (Dφ RCLike.I : 𝕜)
    let p : E := u + α • v
    IsBirkhoffOrthogonal 𝕜 p (v + (-(ζ / (φ α : 𝕜))) • p) ∧
      ∀ c' : 𝕜, IsBirkhoffOrthogonal 𝕜 p (v + c' • p) → ζ = -((φ α : 𝕜) * c') := by
  intro φ Dφ ζ p
  let M : Submodule 𝕜 E := Submodule.span 𝕜 ({u, v} : Set E)
  let _ : NormedSpace ℝ M := NormedSpace.restrictScalars ℝ 𝕜 M
  let _ : IsScalarTower ℝ 𝕜 M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let uM : M := ⟨u, Submodule.subset_span (by simp)⟩
  let vM : M := ⟨v, Submodule.subset_span (by simp)⟩
  let pM : M := uM + α • vM
  have hp_ne : p ≠ 0 := fun h0 ↦ one_ne_zero (hli 1 α (by simpa [p] using h0)).1
  have hpM_pos : 0 < ‖pM‖ := norm_pos_iff.mpr (fun h0 ↦ hp_ne (congrArg Subtype.val h0))
  have hφ_eq : φ α = ‖pM‖ := rfl
  let F : 𝕜 × 𝕜 →ₗ[𝕜] M :=
    { toFun := fun q ↦ q.1 • pM + q.2 • vM
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul]; rfl }
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro ⟨a, b⟩ hab
    have hval : a • u + (a * α + b) • v = 0 := by
      have h0 := congrArg Subtype.val hab
      change a • (u + α • v) + b • v = 0 at h0
      rwa [smul_add, smul_smul, add_assoc, ← add_smul] at h0
    obtain ⟨ha, hb⟩ := hli a (a * α + b) hval
    ext <;> simp [ha, by simpa [ha] using hb]
  have hF_surj : Function.Surjective F := by
    rintro ⟨m, hm⟩
    obtain ⟨a', b', hab'⟩ := Submodule.mem_span_pair.mp hm
    refine ⟨(a', b' - a' * α), Subtype.ext ?_⟩
    change a' • (u + α • v) + (b' - a' * α) • v = m
    rw [smul_add, sub_smul, smul_smul]
    calc a' • u + (a' * α) • v + (b' • v - (a' * α) • v) = a' • u + b' • v := by abel
      _ = m := hab'
  let e : (𝕜 × 𝕜) ≃ₗ[𝕜] M := LinearEquiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have hFiniteM : FiniteDimensional ℝ M := (e.restrictScalars ℝ).finiteDimensional
  let L_prod : 𝕜 × 𝕜 →ₗ[ℝ] ℝ :=
    (RCLike.reCLM.toLinearMap.smulRight (φ α)).comp (LinearMap.fst ℝ 𝕜 𝕜) +
      Dφ.toLinearMap.comp (LinearMap.snd ℝ 𝕜 𝕜)
  let L₀ : M →ₗ[ℝ] ℝ := L_prod.comp (e.symm.toLinearMap.restrictScalars ℝ)
  let L : StrongDual ℝ M := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  have hL_apply : ∀ a γ : 𝕜, L (a • pM + γ • vM) = RCLike.re a * φ α + Dφ γ := fun a γ ↦ by
    have he : e.symm (a • pM + γ • vM) = (a, γ) := e.symm_apply_apply (a, γ)
    change L_prod (e.symm (a • pM + γ • vM)) = _; rw [he]; simp [L_prod]
  have hL_deriv : ∀ w : M, HasDerivAt (fun t : ℝ ↦ ‖pM + t • w‖) (L w) 0 := by
    intro w
    obtain ⟨⟨a, γ⟩, rfl⟩ := e.surjective w
    change HasDerivAt (fun t : ℝ ↦ ‖pM + t • (a • pM + γ • vM)‖) (L (a • pM + γ • vM)) 0
    rw [hL_apply a γ]
    let g : ℝ → 𝕜 := fun t ↦ ((1 : 𝕜) + (t : 𝕜) * a)⁻¹ * ((t : 𝕜) * γ)
    have hnorm_ev : (fun t : ℝ ↦ ‖pM + t • (a • pM + γ • vM)‖) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ ‖(1 : 𝕜) + (t : 𝕜) * a‖ * φ (α + g t) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 : 𝕜) + (t : 𝕜) * a) := by fun_prop
      filter_upwards [(hcont.tendsto 0).eventually_ne
        (by simp : (1 : 𝕜) + ((0 : ℝ) : 𝕜) * a ≠ 0)] with t ht
      have hmul_g : ((1 : 𝕜) + (t : 𝕜) * a) * g t = (t : 𝕜) * γ := by
        dsimp [g]; field_simp [ht]
      have hcomb : pM + t • (a • pM + γ • vM) = ((1 : 𝕜) + (t : 𝕜) * a) • (pM + g t • vM) := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (E := M)]
        calc pM + (t : 𝕜) • (a • pM + γ • vM)
          _ = ((1 : 𝕜) + (t : 𝕜) * a) • pM + ((t : 𝕜) * γ) • vM := by
            rw [add_smul, one_smul, smul_add, smul_smul, smul_smul]; abel
          _ = ((1 : 𝕜) + (t : 𝕜) * a) • pM + (((1 : 𝕜) + (t : 𝕜) * a) * g t) • vM := by
            rw [hmul_g]
          _ = ((1 : 𝕜) + (t : 𝕜) * a) • (pM + g t • vM) := by
            symm; rw [smul_add, smul_smul]
      have hφ_val : ‖pM + g t • vM‖ = φ (α + g t) := by
        change ‖(u + α • v) + g t • v‖ = ‖u + (α + g t) • v‖; rw [add_smul, add_assoc]
      rw [hcomb, norm_smul, hφ_val]
    have hg_deriv : HasDerivAt g γ 0 := hasDerivAt_inv_one_add_mul_mul a γ
    have hφ_deriv : HasDerivAt (fun t : ℝ ↦ φ (α + g t)) (Dφ γ) 0 := by
      have hαg : HasDerivAt (fun t : ℝ ↦ α + g t) γ 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) α).fun_add hg_deriv
      have hdiff' : HasFDerivAt φ Dφ (α + g 0) := by simpa [g] using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt (0 : ℝ) hαg
    have hmul_deriv := (hasDerivAt_norm_one_add_mul a).mul hφ_deriv
    have hder_eq : RCLike.re a * φ (α + g 0) + ‖(1 : 𝕜) + ((0 : ℝ) : 𝕜) * a‖ * Dφ γ =
        RCLike.re a * φ α + Dφ γ := by simp [g]
    rw [hder_eq] at hmul_deriv
    exact hmul_deriv.congr_of_eventuallyEq hnorm_ev
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul, Real.norm_eq_abs]
    have hle_slope : ∀ᶠ c in 𝓝[>] (0 : ℝ),
        |c⁻¹ • (‖pM + (0 + c) • w‖ - ‖pM + (0 : ℝ) • w‖)| ≤ ‖w‖ := by
      filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      rw [zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc,
        inv_mul_le_iff₀ hc]
      have h1 : |‖pM + c • w‖ - ‖pM‖| ≤ ‖(pM + c • w) - pM‖ := abs_norm_sub_norm_le _ _
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le] at h1
    exact le_of_tendsto (hL_deriv w).tendsto_slope_zero_right.abs hle_slope
  have hLpM : L pM = ‖pM‖ := by simpa [hφ_eq] using hL_apply 1 0
  have hsub_k : (TauCeti.dualitySet 𝕜 pM).Subsingleton :=
    (dualitySet_subsingleton_iff 𝕜).mpr
      ((dualitySet_subsingleton_iff_exists_hasDerivAt hpM_pos).mpr ⟨L, hL_deriv⟩)
  let f : StrongDual 𝕜 M := (‖pM‖ • L).extendRCLike
  have hf_mem : f ∈ TauCeti.dualitySet 𝕜 pM :=
    mem_dualitySet_extendRCLike_iff.mpr (TauCeti.smul_mem_dualitySet hL_norm hLpM)
  have hf_pM : f pM = (‖pM‖ : 𝕜) ^ 2 := (TauCeti.mem_dualitySet_iff.mp hf_mem).1
  have hLvM : L vM = Dφ 1 := by simpa using hL_apply 0 1
  have hLIvM : L ((RCLike.I : 𝕜) • vM) = Dφ RCLike.I := by
    rw [show (RCLike.I : 𝕜) • vM = (0 : 𝕜) • pM + (RCLike.I : 𝕜) • vM by simp]
    simpa using hL_apply 0 RCLike.I
  have hf_vM : f vM = (φ α : 𝕜) * ζ := by
    rw [StrongDual.extendRCLike_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hLvM, hLIvM, RCLike.ofReal_mul,
      hφ_eq, ζ]
    ring
  have hM_iff : ∀ c' : 𝕜, IsBirkhoffOrthogonal 𝕜 p (v + c' • p) ↔
      IsBirkhoffOrthogonal 𝕜 pM (vM + c' • pM) := fun c' ↦ by
    simp only [isBirkhoffOrthogonal_def]; exact forall_congr' fun t ↦ Iff.rfl
  have hφ_ne : (φ α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hφ_eq ▸ hpM_pos.ne')
  refine ⟨?_, fun c' hc' ↦ ?_⟩
  · rw [hM_iff, isBirkhoffOrthogonal_iff_exists_dualitySet]
    refine ⟨f, hf_mem, ?_⟩
    rw [map_add, map_smul, smul_eq_mul, hf_vM, hf_pM, ← hφ_eq]
    field_simp [hφ_ne]; ring
  · rw [hM_iff, isBirkhoffOrthogonal_iff_exists_dualitySet] at hc'
    obtain ⟨f', hf', hf'0⟩ := hc'
    rw [hsub_k hf' hf_mem, map_add, map_smul, smul_eq_mul, hf_vM, hf_pM, ← hφ_eq] at hf'0
    have hfactor : (φ α : 𝕜) * (ζ + (φ α : 𝕜) * c') = 0 := by linear_combination hf'0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfactor).resolve_left hφ_ne)

private lemma fderiv_log_ratio_eq_zero_at_joint_diff
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) {V : X →ₛₗ[σ] Y}
    (hV : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (V x) (V y))
    {x y : X} (hli : ∀ a b : 𝕜, a • x + b • y = 0 → a = 0 ∧ b = 0)
    (hli_V : ∀ a b : 𝕜, a • V x + b • V y = 0 → a = 0 ∧ b = 0)
    (hσ_li : 𝕜 →ₗᵢ[ℝ] 𝕜) (hσ_apply : ∀ α : 𝕜, hσ_li α = σ α)
    {α : 𝕜} (hαΦ : DifferentiableAt ℝ (fun β : 𝕜 ↦ ‖x + β • y‖) α)
    (hαΨ : DifferentiableAt ℝ (fun β : 𝕜 ↦ ‖V (x + β • y)‖) α) :
    fderiv ℝ (fun β : 𝕜 ↦ Real.log ‖V (x + β • y)‖ - Real.log ‖x + β • y‖) α = 0 := by
  let Φ : 𝕜 → ℝ := fun β ↦ ‖x + β • y‖
  let φV : 𝕜 → ℝ := fun β ↦ ‖V x + β • V y‖
  let Ψ : 𝕜 → ℝ := fun β ↦ ‖V (x + β • y)‖
  have hΨ_eq : Ψ = φV ∘ σ := by ext β; simp [Ψ, φV, map_add, map_smulₛₗ]
  have hcomp : φV = Ψ ∘ hσ_li.toContinuousLinearMap := by
    ext β; simp [hΨ_eq, hσ_apply, ringHom_involutive hσ]
  have hσα_eq : hσ_li.toContinuousLinearMap (σ α) = α := by
    change hσ_li (σ α) = α; rw [hσ_apply, ringHom_involutive hσ]
  have hΨ_at : DifferentiableAt ℝ Ψ (hσ_li.toContinuousLinearMap (σ α)) := by
    rwa [hσα_eq]
  have hαφV : DifferentiableAt ℝ φV (σ α) := by
    rw [hcomp]; exact hΨ_at.comp (σ α) hσ_li.toContinuousLinearMap.differentiableAt
  have hD_rel : ∀ γ : 𝕜, fderiv ℝ φV (σ α) γ = fderiv ℝ Ψ α (σ γ) := fun γ ↦ by
    have hd := (hΨ_at.hasFDerivAt.comp (σ α) hσ_li.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hcomp, hd]
    simp [hσα_eq, hσ_apply]
  obtain ⟨horth, _⟩ := birkhoff_duality_of_differentiableAt_norm_add_smul hli hαΦ
  let DΦ := fderiv ℝ Φ α
  let ζΦ : 𝕜 := (DΦ 1 : 𝕜) - (RCLike.I : 𝕜) * (DΦ RCLike.I : 𝕜)
  let c : 𝕜 := -(ζΦ / (Φ α : 𝕜))
  have horth_V : IsBirkhoffOrthogonal 𝕜 (V x + σ α • V y) (V y + σ c • (V x + σ α • V y)) := by
    have h1 := hV _ _ horth
    simp only [map_add, map_smulₛₗ] at h1
    exact h1
  obtain ⟨_, hconv⟩ := birkhoff_duality_of_differentiableAt_norm_add_smul hli_V hαφV
  have hζΨ := hconv (σ c) horth_V
  let DΨ := fderiv ℝ Ψ α
  have hφV_val : φV (σ α) = Ψ α := by simp [hΨ_eq]
  have hDφV1 : fderiv ℝ φV (σ α) 1 = DΨ 1 := by rw [hD_rel 1, map_one]
  have hDφVI : fderiv ℝ φV (σ α) RCLike.I = DΨ (σ RCLike.I) := hD_rel RCLike.I
  have hζ_eq : (DΨ 1 : 𝕜) - (RCLike.I : 𝕜) * (DΨ (σ RCLike.I) : 𝕜) = -((Ψ α : 𝕜) * σ c) := by
    dsimp only [DΨ]; rw [← hDφV1, ← hDφVI, ← hφV_val]; exact hζΨ
  have hσc : σ c = -(((DΦ 1 : 𝕜) - σ RCLike.I * (DΦ RCLike.I : 𝕜)) / (Φ α : 𝕜)) := by
    dsimp [c, ζΦ]
    rw [map_neg, map_div₀, map_sub, map_mul, ringHom_ofReal hσ (DΦ 1),
      ringHom_ofReal hσ (DΦ RCLike.I), ringHom_ofReal hσ (Φ α)]
  have hΦ_ne : Φ α ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ one_ne_zero (hli 1 α (by simpa using h0)).1
  have hΨ_ne : Ψ α ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by
    have h0' : V x + σ α • V y = 0 := by simpa [Ψ, map_add, map_smulₛₗ] using h0
    exact one_ne_zero (hli_V 1 (σ α) (by simpa using h0')).1
  have hΦ_ne_k : (Φ α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hΦ_ne
  have hscaled : (DΨ 1 : 𝕜) - (RCLike.I : 𝕜) * (DΨ (σ RCLike.I) : 𝕜) =
      ((Ψ α / Φ α : ℝ) : 𝕜) * ((DΦ 1 : 𝕜) - σ RCLike.I * (DΦ RCLike.I : 𝕜)) := by
    rw [hζ_eq, hσc, RCLike.ofReal_div]
    field_simp [hΦ_ne_k]
  have hpair : DΨ 1 = (Ψ α / Φ α) * DΦ 1 ∧ DΨ RCLike.I = (Ψ α / Φ α) * DΦ RCLike.I := by
    rcases hσ with rfl | rfl
    · have hre := congrArg RCLike.re hscaled
      simp only [RingHom.id_apply, map_sub, RCLike.ofReal_re, RCLike.mul_re, RCLike.I_re,
        zero_mul, RCLike.ofReal_im, mul_zero, sub_self, sub_zero] at hre
      refine ⟨hre, ?_⟩
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
      · simp [hI0]
      · have him := congrArg RCLike.im hscaled
        simp only [RingHom.id_apply, map_sub, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re,
          hI1, mul_zero, zero_add, one_mul, zero_sub] at him
        linarith
    · have hs := hscaled
      rw [RCLike.conj_I, map_neg DΨ, RCLike.ofReal_neg, mul_neg, sub_neg_eq_add, neg_mul,
        sub_neg_eq_add] at hs
      have hre := congrArg RCLike.re hs
      simp only [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.I_re, zero_mul,
        RCLike.ofReal_im, mul_zero, sub_self, add_zero] at hre
      refine ⟨by simpa using hre, ?_⟩
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
      · simp [hI0]
      · have him := congrArg RCLike.im hs
        simp only [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re, hI1, mul_zero,
          zero_add, one_mul] at him
        simpa using him
  have hD_all : ∀ δ : 𝕜, DΨ δ = (Ψ α / Φ α) * DΦ δ := fun δ ↦ by
    have hδ : δ = RCLike.re δ • (1 : 𝕜) + RCLike.im δ • (RCLike.I : 𝕜) := by
      rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
    conv_lhs => rw [hδ]
    conv_rhs => rw [hδ]
    simp only [map_add, map_smul, smul_eq_mul, hpair.1, hpair.2]; ring
  rw [((hαΨ.hasFDerivAt.log hΨ_ne).fun_sub (hαΦ.hasFDerivAt.log hΦ_ne)).fderiv]
  ext δ
  have hD_δ := hD_all δ
  dsimp only [DΨ, DΦ, Ψ, Φ] at hD_δ hΨ_ne hΦ_ne
  simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply, sub_eq_zero]
  rw [hD_δ]; field_simp [hΨ_ne, hΦ_ne]

private lemma norm_div_eq_of_linearIndependent_two
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) {V : X →ₛₗ[σ] Y}
    (hV_inj : Function.Injective V)
    (hV : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (V x) (V y))
    {x y : X} (hli : ∀ a b : 𝕜, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ‖V x‖ / ‖x‖ = ‖V y‖ / ‖y‖ := by
  have hy_ne : y ≠ 0 := fun h0 ↦ one_ne_zero (hli 0 1 (by simp [h0])).2
  have hVy_ne : V y ≠ 0 := fun h0 ↦ hy_ne (hV_inj (h0.trans (map_zero V).symm))
  have hli_V : ∀ a b : 𝕜, a • V x + b • V y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h0 : V (σ a • x + σ b • y) = 0 := by
      simpa [map_add, map_smulₛₗ, ringHom_involutive hσ] using hab
    obtain ⟨ha', hb'⟩ := hli (σ a) (σ b) (hV_inj (h0.trans (map_zero V).symm))
    exact ⟨by simpa [ringHom_involutive hσ] using congrArg σ ha',
      by simpa [ringHom_involutive hσ] using congrArg σ hb'⟩
  let Φ : 𝕜 → ℝ := fun α ↦ ‖x + α • y‖
  let φV : 𝕜 → ℝ := fun β ↦ ‖V x + β • V y‖
  let Ψ : 𝕜 → ℝ := fun α ↦ ‖V (x + α • y)‖
  have hΨ_eq : Ψ = φV ∘ σ := by ext α; simp [Ψ, φV, map_add, map_smulₛₗ]
  have hΦ_ne : ∀ α : 𝕜, x + α • y ≠ 0 := fun α h0 ↦ one_ne_zero (hli 1 α (by simpa using h0)).1
  have hφV_ne : ∀ β : 𝕜, V x + β • V y ≠ 0 :=
    fun β h0 ↦ one_ne_zero (hli_V 1 β (by simpa using h0)).1
  obtain ⟨mΦ, hmΦ_pos, hmΦ⟩ := exists_pos_forall_le_norm_add_smul hy_ne hΦ_ne
  obtain ⟨mΨ, hmΨ_pos, hmΨ_V⟩ := exists_pos_forall_le_norm_add_smul hVy_ne hφV_ne
  have hmΨ : ∀ α : 𝕜, mΨ ≤ Ψ α := fun α ↦ hΨ_eq ▸ hmΨ_V (σ α)
  let hσ_li : 𝕜 →ₗᵢ[ℝ] 𝕜 :=
    { toFun := σ
      map_add' := map_add σ
      map_smul' := fun r a ↦ by
        change σ (r • a) = r • σ a
        rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, map_mul,
          ringHom_ofReal hσ r]
      norm_map' := ringHom_norm_map hσ }
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := convexOn_norm_add_smul x y
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ := by
    refine ⟨convex_univ, fun α _ β _ a b ha hb hab ↦ ?_⟩
    have hconv := (convexOn_norm_add_smul (V x) (V y)).2 (Set.mem_univ (σ α))
      (Set.mem_univ (σ β)) ha hb hab
    have heq1 : σ (a • α + b • β) = a • σ α + b • σ β := by
      change hσ_li (a • α + b • β) = a • hσ_li α + b • hσ_li β
      rw [hσ_li.map_add, hσ_li.map_smul, hσ_li.map_smul]
    simpa [Ψ, φV, hΨ_eq, heq1] using hconv
  let H : 𝕜 → ℝ := fun α ↦ Real.log (Ψ α) - Real.log (Φ α)
  have hΦ_log_lip : LipschitzWith ⟨mΦ⁻¹ * ‖y‖, by positivity⟩ (fun α ↦ Real.log (Φ α)) := by
    refine LipschitzWith.of_dist_le_mul fun α β ↦ ?_
    rw [Real.dist_eq]
    calc |Real.log (Φ α) - Real.log (Φ β)|
      _ ≤ mΦ⁻¹ * |Φ α - Φ β| := abs_log_sub_log_le_of_le hmΦ_pos (hmΦ α) (hmΦ β)
      _ ≤ mΦ⁻¹ * (‖y‖ * dist α β) := by
        gcongr; simpa [Real.dist_eq] using (lipschitzWith_norm_add_smul x y).dist_le_mul α β
      _ = (mΦ⁻¹ * ‖y‖) * dist α β := (mul_assoc _ _ _).symm
  have hΨ_log_lip : LipschitzWith ⟨mΨ⁻¹ * ‖V y‖, by positivity⟩ (fun α ↦ Real.log (Ψ α)) := by
    refine LipschitzWith.of_dist_le_mul fun α β ↦ ?_
    rw [Real.dist_eq]
    have hdist := (lipschitzWith_norm_add_smul (V x) (V y)).dist_le_mul (σ α) (σ β)
    rw [Real.dist_eq] at hdist
    have hΨ_diff : |Ψ α - Ψ β| ≤ ‖V y‖ * dist (hσ_li α) (hσ_li β) := by
      dsimp only [hσ_li]; simpa [Ψ, map_add, map_smulₛₗ] using hdist
    calc |Real.log (Ψ α) - Real.log (Ψ β)|
      _ ≤ mΨ⁻¹ * |Ψ α - Ψ β| := abs_log_sub_log_le_of_le hmΨ_pos (hmΨ α) (hmΨ β)
      _ ≤ mΨ⁻¹ * (‖V y‖ * dist (hσ_li α) (hσ_li β)) := by gcongr
      _ = (mΨ⁻¹ * ‖V y‖) * dist α β := by rw [hσ_li.isometry.dist_eq, mul_assoc]
  have hH_lip : Metric.IsLipschitz H := hΨ_log_lip.isLipschitz.sub hΦ_log_lip.isLipschitz
  let _ : MeasurableSpace 𝕜 := borel 𝕜; have _ : BorelSpace 𝕜 := ⟨rfl⟩
  let μ : MeasureTheory.Measure 𝕜 := (Basis.ofVectorSpace ℝ 𝕜).addHaar
  have hae_H : ∀ᵐ α ∂μ, ‖fderiv ℝ H α‖ ≤ 0 := by
    filter_upwards [hΦ_conv.ae_differentiableAt_of_mem (μ := μ),
      hΨ_conv.ae_differentiableAt_of_mem (μ := μ)] with α hαΦ hαΨ
    have hz := fderiv_log_ratio_eq_zero_at_joint_diff hσ hV hli hli_V hσ_li (fun _ ↦ rfl)
      (hαΦ (Set.mem_univ α)) (hαΨ (Set.mem_univ α))
    have hnorm0 : ‖fderiv ℝ H α‖ = 0 := by
      rw [show H = fun β ↦ Real.log ‖V (x + β • y)‖ - Real.log ‖x + β • y‖ from rfl, hz, norm_zero]
    exact hnorm0.le
  have hH_const := lipschitzWith_of_ae_norm_fderiv_le (μ := μ) hH_lip le_rfl hae_H
  have hH_eq : ∀ α : 𝕜, H α = H 0 := fun α ↦ by
    have hdist : dist (H α) (H 0) ≤ (0 : ℝ) * dist α 0 := hH_const.dist_le_mul α 0
    rw [zero_mul] at hdist
    exact dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
  have hratio_seq : ∀ n : ℕ, 1 ≤ n →
      ‖((n : ℝ)⁻¹ : 𝕜) • V x + V y‖ / ‖((n : ℝ)⁻¹ : 𝕜) • x + y‖ = ‖V x‖ / ‖x‖ := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn_ne : ((n : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hn_pos.ne'
    have hlog_eq := hH_eq ((n : ℝ) : 𝕜)
    have hΨ_pos : 0 < Ψ ((n : ℝ) : 𝕜) := hmΨ_pos.trans_le (hmΨ _)
    have hΦ_pos : 0 < Φ ((n : ℝ) : 𝕜) := hmΦ_pos.trans_le (hmΦ _)
    have hΨ0_pos : 0 < Ψ 0 := hmΨ_pos.trans_le (hmΨ 0)
    have hΦ0_pos : 0 < Φ 0 := hmΦ_pos.trans_le (hmΦ 0)
    dsimp [H] at hlog_eq
    rw [← Real.log_div hΨ_pos.ne' hΦ_pos.ne', ← Real.log_div hΨ0_pos.ne' hΦ0_pos.ne'] at hlog_eq
    have hdiv_eq := Real.log_injOn_pos (div_pos hΨ_pos hΦ_pos) (div_pos hΨ0_pos hΦ0_pos) hlog_eq
    have hΦn : Φ ((n : ℝ) : 𝕜) = (n : ℝ) * ‖((n : ℝ)⁻¹ : 𝕜) • x + y‖ := by
      have heq : x + ((n : ℝ) : 𝕜) • y = ((n : ℝ) : 𝕜) • (((n : ℝ)⁻¹ : 𝕜) • x + y) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
      rw [show Φ ((n : ℝ) : 𝕜) = ‖x + ((n : ℝ) : 𝕜) • y‖ from rfl, heq, norm_smul,
        RCLike.norm_ofReal, abs_of_pos hn_pos]
    have hΨn : Ψ ((n : ℝ) : 𝕜) = (n : ℝ) * ‖((n : ℝ)⁻¹ : 𝕜) • V x + V y‖ := by
      have heq : V (x + ((n : ℝ) : 𝕜) • y) = ((n : ℝ) : 𝕜) • (((n : ℝ)⁻¹ : 𝕜) • V x + V y) := by
        rw [map_add, map_smulₛₗ, ringHom_ofReal hσ, smul_add, smul_smul,
          mul_inv_cancel₀ hn_ne, one_smul]
      rw [show Ψ ((n : ℝ) : 𝕜) = ‖V (x + ((n : ℝ) : 𝕜) • y)‖ from rfl, heq, norm_smul,
        RCLike.norm_ofReal, abs_of_pos hn_pos]
    rw [hΨn, hΦn, show Φ 0 = ‖x‖ by simp [Φ], show Ψ 0 = ‖V x‖ by simp [Ψ],
      mul_div_mul_left _ _ hn_pos.ne'] at hdiv_eq
    exact hdiv_eq
  have hlim_num : Tendsto (fun n : ℕ ↦ ‖((n : ℝ)⁻¹ : 𝕜) • V x + V y‖) atTop (𝓝 ‖V y‖) := by
    simpa only [zero_smul, zero_add] using (((tendsto_ofReal_inv_nat_atTop 𝕜).smul
      (tendsto_const_nhds (x := V x))).add (tendsto_const_nhds (x := V y))).norm
  have hlim_den : Tendsto (fun n : ℕ ↦ ‖((n : ℝ)⁻¹ : 𝕜) • x + y‖) atTop (𝓝 ‖y‖) := by
    simpa only [zero_smul, zero_add] using (((tendsto_ofReal_inv_nat_atTop 𝕜).smul
      (tendsto_const_nhds (x := x))).add (tendsto_const_nhds (x := y))).norm
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hratio_seq n hn).symm⟩))
    (hlim_num.div hlim_den (norm_ne_zero_iff.mpr hy_ne))

/-- **Blanco–Turnšek–Wójcik Theorem**: every nonzero `σ`-semilinear map `V : X →ₛₗ[σ] Y`
(`σ = RingHom.id 𝕜` or `σ = starRingEnd 𝕜`) between normed spaces over `RCLike 𝕜` that preserves
Birkhoff–James orthogonality is injective and is a positive scalar multiple of an isometry:
`‖V x‖ = c * ‖x‖` for some `c > 0` and all `x : X`. -/
theorem exists_pos_norm_map_eq_mul_of_preserves_birkhoffOrthogonal
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) {V : X →ₛₗ[σ] Y} (hV0 : V ≠ 0)
    (hV : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (V x) (V y)) :
    Function.Injective V ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : X, ‖V x‖ = c * ‖x‖ := by
  have hV_inj := injective_of_preserves_birkhoffOrthogonal hσ hV0 hV
  have hx₀ : ∃ x₀ : X, V x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hV0 (DFunLike.ext V 0 hall)
  obtain ⟨x₀, hVx₀⟩ := hx₀
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hVx₀ (by simp [h0])
  let c : ℝ := ‖V x₀‖ / ‖x₀‖
  refine ⟨hV_inj, c, div_pos (norm_pos_iff.mpr hVx₀) (norm_pos_iff.mpr hx₀_ne), fun y ↦ ?_⟩
  by_cases hdep : ∃ a : 𝕜, y = a • x₀
  · obtain ⟨a, rfl⟩ := hdep
    rw [map_smulₛₗ, norm_smul, norm_smul, ringHom_norm_map hσ]
    have hVx₀_eq : ‖V x₀‖ = c * ‖x₀‖ := (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₀_ne)).symm
    rw [hVx₀_eq]; ring
  · have hli : ∀ a b : 𝕜, a • x₀ + b • y = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.mp hab).resolve_right hx₀_ne, rfl⟩
      · exfalso; apply hdep; refine ⟨-(b⁻¹ * a), ?_⟩
        have hb' : b • y = -(a • x₀) := eq_neg_of_add_eq_zero_right hab
        simpa [smul_smul, inv_mul_cancel₀ hb, smul_neg, neg_smul] using
          congrArg (fun z : X ↦ b⁻¹ • z) hb'
    have hy_ne : y ≠ 0 := fun h0 ↦ hdep ⟨0, by simp [h0]⟩
    have hcy : ‖V y‖ / ‖y‖ = c :=
      (norm_div_eq_of_linearIndependent_two hσ hV_inj hV hli).symm
    exact (div_eq_iff (norm_ne_zero_iff.mpr hy_ne)).mp hcy

/-- Corollary of the Blanco–Turnšek–Wójcik theorem: any nonzero `σ`-semilinear preserver of
Birkhoff–James orthogonality (`σ = RingHom.id 𝕜` or `σ = starRingEnd 𝕜`) can be rescaled by a
nonzero scalar `μ : 𝕜` so that `μ • V` preserves norms everywhere. -/
theorem exists_smul_norm_map_eq_of_preserves_birkhoffOrthogonal
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {σ : 𝕜 →+* 𝕜}
    (hσ : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) {V : X →ₛₗ[σ] Y} (hV0 : V ≠ 0)
    (hV : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (V x) (V y)) :
    ∃ μ : 𝕜, μ ≠ 0 ∧ ∀ x : X, ‖(μ • V) x‖ = ‖x‖ := by
  obtain ⟨_, c, hc_pos, hc⟩ :=
    exists_pos_norm_map_eq_mul_of_preserves_birkhoffOrthogonal hσ hV0 hV
  refine ⟨((c⁻¹ : ℝ) : 𝕜), RCLike.ofReal_ne_zero.mpr (inv_ne_zero hc_pos.ne'), fun x ↦ ?_⟩
  rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc_pos), hc x]
  field_simp [hc_pos.ne']

/-- Specialization of the Blanco–Turnšek–Wójcik theorem to `𝕜`-linear maps: every nonzero
`𝕜`-linear map preserving Birkhoff–James orthogonality is a nonzero scalar pre-multiple of a
`LinearIsometry`. -/
theorem linearIsometry_of_preserves_birkhoffOrthogonal
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {V : X →ₗ[𝕜] Y} (hV0 : V ≠ 0)
    (hV : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (V x) (V y)) :
    ∃ μ : 𝕜, μ ≠ 0 ∧ ∃ T : X →ₗᵢ[𝕜] Y, T.toLinearMap = μ • V := by
  obtain ⟨μ, hμ, hnorm⟩ :=
    exists_smul_norm_map_eq_of_preserves_birkhoffOrthogonal (Or.inl rfl) hV0 hV
  exact ⟨μ, hμ, ⟨μ • V, hnorm⟩, rfl⟩

/-- Positive-scaling form of `linearIsometry_of_preserves_birkhoffOrthogonal`: every nonzero
`𝕜`-linear map preserving Birkhoff–James orthogonality equals `(c : 𝕜) • T.toLinearMap` for some
`c > 0` and linear isometry `T : X →ₗᵢ[𝕜] Y`. -/
theorem exists_pos_smul_linearIsometry_of_preserves_birkhoffOrthogonal
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {V : X →ₗ[𝕜] Y} (hV0 : V ≠ 0)
    (hV : ∀ x y : X, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 (V x) (V y)) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : X →ₗᵢ[𝕜] Y, V = (c : 𝕜) • T.toLinearMap := by
  obtain ⟨_, c, hc_pos, hc⟩ :=
    exists_pos_norm_map_eq_mul_of_preserves_birkhoffOrthogonal (Or.inl rfl) hV0 hV
  let T : X →ₗᵢ[𝕜] Y :=
    { toLinearMap := ((c⁻¹ : ℝ) : 𝕜) • V
      norm_map' := fun x ↦ by
        rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc_pos),
          hc x]
        field_simp [hc_pos.ne'] }
  refine ⟨c, hc_pos, T, LinearMap.ext fun x ↦ ?_⟩
  change V x = (c : 𝕜) • ((c⁻¹ : ℝ) : 𝕜) • V x
  rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', RCLike.ofReal_one, one_smul]

end BlancoTurnsekWojcik

end NormedSpace

/-! ### Smoothness and directional gradient of finite `PiLp` spaces -/

namespace PiLp

section SmoothnessAndGradient

private lemma hasDerivAt_abs_add_mul_rpow {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |a + t * b| ^ q) (q * |a| ^ (q - 1) * Real.sign a * b) 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hev : (fun t : ℝ ↦ |a + t * b| ^ q) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ (-(a + t * b)) ^ q := by
      filter_upwards [((by fun_prop : Continuous fun t : ℝ ↦ a + t * b).tendsto 0).eventually
        (Iio_mem_nhds (by simpa using ha))] with t ht
      rw [abs_of_neg ht]
    have hlin : HasDerivAt (fun t : ℝ ↦ -(a + t * b)) (-b) 0 := by
      simpa using
        ((hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)).fun_neg
    refine ((hlin.rpow_const (p := q) (Or.inl (by linarith))).congr_deriv ?_).congr_of_eventuallyEq
      hev
    rw [zero_mul, add_zero, Real.sign_of_neg ha, abs_of_neg ha]; ring
  · simp only [zero_add, Real.sign_zero, mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hq_sub : 0 < q - 1 := sub_pos.mpr hq
    have hcont : Continuous (fun t : ℝ ↦ |b| ^ q * |t| ^ (q - 1)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hq_sub.le)
    refine (by simpa [Real.zero_rpow hq_sub.ne'] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ |b| ^ q * |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_abs : 0 < |t| := abs_pos.mpr ht
    simp only [zero_add, zero_mul, abs_zero, Real.zero_rpow (by linarith : q ≠ 0), sub_zero,
      smul_eq_mul, abs_mul, Real.mul_rpow ht_abs.le (abs_nonneg b), norm_mul, norm_inv,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht_abs.le q),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg b) q)]
    rw [← Real.rpow_neg_one, ← mul_assoc, ← Real.rpow_add ht_abs, neg_add_eq_sub, mul_comm]
  · have hev : (fun t : ℝ ↦ |a + t * b| ^ q) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ (a + t * b) ^ q := by
      filter_upwards [((by fun_prop : Continuous fun t : ℝ ↦ a + t * b).tendsto 0).eventually
        (Ioi_mem_nhds (by simpa using ha))] with t ht
      rw [abs_of_pos ht]
    have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)
    refine ((hlin.rpow_const (p := q) (Or.inl (by simpa using ha.ne'))).congr_deriv
      ?_).congr_of_eventuallyEq hev
    rw [zero_mul, add_zero, Real.sign_of_pos ha, abs_of_pos ha]; ring

/-- **Directional derivative of the `PiLp` norm**: for `1 < p.toReal` and `x ≠ 0` in
`PiLp p (fun _ : ι ↦ ℝ)`, `t ↦ ‖x + t • y‖` is differentiable at `0` with derivative
`‖x‖ ^ (1 - p.toReal) * ∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i`. -/
theorem hasDerivAt_norm_add_smul {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p.toReal) {x : PiLp p (fun _ : ι ↦ ℝ)} (hx : x ≠ 0)
    (y : PiLp p (fun _ : ι ↦ ℝ)) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖)
      (‖x‖ ^ (1 - p.toReal) * ∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i) 0 := by
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp₁
  have hp_ne : p.toReal ≠ 0 := hp_pos.ne'
  have hnorm_eq : ∀ t : ℝ, ‖x + t • y‖ =
      (∑ i : ι, |x i + t * y i| ^ p.toReal) ^ (1 / p.toReal) := fun t ↦ by
    rw [PiLp.norm_eq_sum hp_pos]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  simp_rw [hnorm_eq]
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, |x i + t * y i| ^ p.toReal)
      (∑ i : ι, p.toReal * |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_abs_add_mul_rpow hp₁ (x i) (y i)
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsum0_eq : ∑ i : ι, |x i + 0 * y i| ^ p.toReal = ‖x‖ ^ p.toReal := by
    have hx_sum : ‖x‖ = (∑ i : ι, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
      simpa [Real.norm_eq_abs] using PiLp.norm_eq_sum hp_pos x
    rw [hx_sum, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div, inv_mul_cancel₀ hp_ne, Real.rpow_one]
    simp
  have hrpow := hsum_deriv.rpow_const (p := 1 / p.toReal)
    (Or.inl (hsum0_eq ▸ (Real.rpow_pos_of_pos hnorm_pos _).ne'))
  have hderiv_eq :
      (∑ i : ι, p.toReal * |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i) * (1 / p.toReal) *
          (∑ i : ι, |x i + 0 * y i| ^ p.toReal) ^ (1 / p.toReal - 1) =
        ‖x‖ ^ (1 - p.toReal) * ∑ i : ι, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i := by
    rw [hsum0_eq, ← Real.rpow_mul hnorm_pos.le]
    have hfac : ∑ i : ι, p.toReal * |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i =
        p.toReal * ∑ i : ι, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hexp : p.toReal * (1 / p.toReal - 1) = 1 - p.toReal := by field_simp [hp_ne]
    rw [hfac, hexp]; field_simp [hp_ne]
  rwa [hderiv_eq] at hrpow

/-- Every finite real `ℓᵖ` space `PiLp p (fun _ : ι ↦ ℝ)` with `1 < p.toReal` has
a smooth norm (`NormedSpace.IsSmoothNorm`). -/
theorem isSmoothNorm {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p.toReal) :
    NormedSpace.IsSmoothNorm (PiLp p (fun _ : ι ↦ ℝ)) := by
  rw [NormedSpace.isSmoothNorm_iff]; intro x
  by_cases hx : x = 0
  · subst hx; simp
  · rw [NormedSpace.dualitySet_subsingleton_iff_exists_hasDerivAt (norm_pos_iff.mpr hx)]
    let g₀ : PiLp p (fun _ : ι ↦ ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ‖x‖ ^ (1 - p.toReal) * ∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i
        map_add' := fun y₁ y₂ ↦ by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [show ∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * (c * y i) =
              c * ∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]; ring }
    have hg₀_cont : Continuous g₀ := by
      change Continuous fun y : PiLp p (fun _ : ι ↦ ℝ) ↦
        ‖x‖ ^ (1 - p.toReal) * ∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i
      fun_prop
    exact ⟨⟨g₀, hg₀_cont⟩, fun y ↦ hasDerivAt_norm_add_smul hp₁ hx y⟩

private lemma convexOn_real_norm_add_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖x + t • y‖) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hcomb : x + (a • s + b • t) • y = a • (x + s • y) + b • (x + t • y) := by
    nth_rw 1 [← one_smul ℝ x, ← hab, add_smul]; simp only [smul_eq_mul]; module
  simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul] using
    (congrArg norm hcomb).trans_le (norm_add_le _ _)

/-- **Explicit Birkhoff–James orthogonality criterion on finite real `ℓᵖ` spaces**: for
`1 < p.toReal` and `x ≠ 0` in `PiLp p (fun _ : ι ↦ ℝ)`, `IsBirkhoffOrthogonal ℝ x y`
holds if and only if `∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i = 0`. -/
theorem isBirkhoffOrthogonal_iff_of_real {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p.toReal) {x : PiLp p (fun _ : ι ↦ ℝ)} (hx : x ≠ 0)
    (y : PiLp p (fun _ : ι ↦ ℝ)) :
    NormedSpace.IsBirkhoffOrthogonal ℝ x y ↔
      ∑ i, |x i| ^ (p.toReal - 1) * Real.sign (x i) * y i = 0 := by
  have hd := hasDerivAt_norm_add_smul hp₁ hx y
  constructor
  · intro horth; rw [NormedSpace.isBirkhoffOrthogonal_def] at horth
    have hmin : IsLocalMin (fun t : ℝ ↦ ‖x + t • y‖) 0 :=
      Eventually.of_forall fun t ↦ by simpa using horth t
    exact (mul_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)).resolve_left
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne'
  · intro hsum; rw [NormedSpace.isBirkhoffOrthogonal_def]; intro c
    have hd0 : HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) 0 0 := by simpa [hsum] using hd
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hc_pos : 0 < -c := neg_pos.mpr hc
      have hd_neg : HasDerivAt (fun t : ℝ ↦ ‖x + t • (-y)‖) 0 0 := by
        rw [show (fun t : ℝ ↦ ‖x + t • (-y)‖) = (fun s : ℝ ↦ ‖x + s • y‖) ∘ Neg.neg by
          ext t; simp [smul_neg, ← neg_smul]]
        simpa using (by simpa using hd0 : HasDerivAt (fun s : ℝ ↦ ‖x + s • y‖) 0 (-0 : ℝ)).comp
          0 (hasDerivAt_neg (0 : ℝ))
      have hslope := (convexOn_real_norm_add_smul x (-y)).le_slope_of_hasDerivAt
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-c)) hc_pos hd_neg
      rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ hc_pos, zero_mul] at hslope
      simpa [neg_smul, ← smul_neg] using hslope
    · simp
    · have hslope := (convexOn_real_norm_add_smul x y).le_slope_of_hasDerivAt
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ c) hc hd0
      rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ hc, zero_mul] at hslope
      linarith

end SmoothnessAndGradient

end PiLp

namespace NormedSpace

/-! ### Positive and sharpness witnesses -/

section Witnesses

private lemma pi_fin_two_norm_eq (a b : ℝ) :
    ‖fun i : Fin 2 ↦ if i = 0 then a else b‖ = max |a| |b| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) (max_le ?_ ?_)
  · fin_cases i <;> simp
  · simpa using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then a else b) 0
  · simpa using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then a else b) 1

private noncomputable def diagOneTwoPi : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun x i ↦ if i = 0 then x 0 else 2 * x 1
  invFun := fun y i ↦ if i = 0 then y 0 else (2 : ℝ)⁻¹ * y 1
  left_inv := fun x ↦ by ext i; fin_cases i <;> simp
  right_inv := fun y ↦ by ext i; fin_cases i <;> simp
  map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
  map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring

/-- Any scalar multiple `μ • T.toLinearMap` of a `LinearIsometry` `T : X →ₗᵢ[𝕜] Y` preserves
Birkhoff–James orthogonality. -/
theorem smul_linearIsometry_preserves_birkhoffOrthogonal
    {𝕜 X Y : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (μ : 𝕜) (T : X →ₗᵢ[𝕜] Y) (x y : X)
    (h : IsBirkhoffOrthogonal 𝕜 x y) :
    IsBirkhoffOrthogonal 𝕜 ((μ • T.toLinearMap) x) ((μ • T.toLinearMap) y) := by
  have hT : IsBirkhoffOrthogonal 𝕜 (T x) (T y) := T.isBirkhoffOrthogonal_iff.mpr h
  simpa only [LinearMap.smul_apply, LinearIsometry.coe_toLinearMap] using hT.smul μ μ

/-- Positive inner-product linear isometry witness: the coordinate swap on
`EuclideanSpace ℝ (Fin 2)` is a nontrivial linear isometry preserving `IsBirkhoffOrthogonal ℝ`. -/
theorem exists_linearIsometry_preserves_birkhoffOrthogonal_euclideanFinTwo :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      T ≠ LinearIsometry.id ∧
        ∀ x y : EuclideanSpace ℝ (Fin 2),
          IsBirkhoffOrthogonal ℝ x y → IsBirkhoffOrthogonal ℝ (T x) (T y) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toLinearIsometry
  refine ⟨T, fun hEq ↦ ?_, fun x y h ↦ T.isBirkhoffOrthogonal_iff.mpr h⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (DFunLike.congr_fun hEq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  simp [T] at h0

/-- Positive scaled inner-product witness: `2 • swap` on `EuclideanSpace ℝ (Fin 2)` is a nonzero
linear bijection preserving `IsBirkhoffOrthogonal ℝ` whose norm scaling constant is `2`. -/
theorem exists_nonIsometric_preserves_birkhoffOrthogonal_euclideanFinTwo :
    ∃ V : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      V ≠ 0 ∧ (∀ x y : EuclideanSpace ℝ (Fin 2),
          IsBirkhoffOrthogonal ℝ x y → IsBirkhoffOrthogonal ℝ (V x) (V y)) ∧
        (¬ ∀ x : EuclideanSpace ℝ (Fin 2), ‖V x‖ = ‖x‖) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ‖V x‖ = 2 * ‖x‖) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toLinearIsometry
  let V : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • T.toLinearMap
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖V x‖ = 2 * ‖x‖ := fun x ↦ by
    simp [V, norm_smul, T.norm_map]
  refine ⟨V, fun h0 ↦ ?_, fun x y h ↦ smul_linearIsometry_preserves_birkhoffOrthogonal 2 T x y h,
    fun h1 ↦ ?_, hnorm⟩
  · have h1 := hnorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)); simp [h0] at h1
  · have h2 := hnorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h3 := h1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)); simp at h2 h3; linarith

/-- Sharpness witness on `Fin 2 → ℝ` (supremum norm): the diagonal linear bijection
`diag(1, 2) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)` fails to preserve `IsBirkhoffOrthogonal ℝ`. -/
theorem exists_linearEquiv_not_preserves_birkhoffOrthogonal_pi_fin_two :
    ∃ e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      (∃ x y : Fin 2 → ℝ, IsBirkhoffOrthogonal ℝ x y ∧ ¬ IsBirkhoffOrthogonal ℝ (e x) (e y)) ∧
        ¬ ∃ c : ℝ, ∀ x : Fin 2 → ℝ, ‖e x‖ = c * ‖x‖ := by
  refine ⟨diagOneTwoPi, ?_, ?_⟩
  · let x : Fin 2 → ℝ := fun _ ↦ 1
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hxy : IsBirkhoffOrthogonal ℝ x y := isBirkhoffOrthogonal_def.mpr fun c ↦ by
      rw [show ‖x‖ = 1 by simp [x]]
      have h0 : |1 + c| ≤ ‖x + c • y‖ := by simpa [x, y] using norm_le_pi_norm (x + c • y) 0
      have h1 : |1 - c| ≤ ‖x + c • y‖ := by
        simpa [x, y, sub_eq_add_neg] using norm_le_pi_norm (x + c • y) 1
      have hle : (1 : ℝ) ≤ max |1 + c| |1 - c| := by
        rcases le_total c 0 with hc | hc
        · exact le_max_of_le_right (by linarith [le_abs_self (1 - c)])
        · exact le_max_of_le_left (by linarith [le_abs_self (1 + c)])
      exact hle.trans (max_le h0 h1)
    refine ⟨x, y, hxy, fun horth ↦ ?_⟩
    have hex_norm : ‖diagOneTwoPi x‖ = 2 := by
      have heq : diagOneTwoPi x = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2 := by
        ext i; fin_cases i <;> simp [diagOneTwoPi, x]
      rw [heq, pi_fin_two_norm_eq]; norm_num
    have hhalf := isBirkhoffOrthogonal_def.mp horth ((1 : ℝ) / 2); rw [hex_norm] at hhalf
    have hle : ‖diagOneTwoPi x + ((1 : ℝ) / 2) • diagOneTwoPi y‖ ≤ (3 : ℝ) / 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        fin_cases i <;> norm_num [diagOneTwoPi, x, y]
    linarith
  · rintro ⟨c, hc⟩
    let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    have h0 := hc e0; have h1 := hc e1
    have he0 : diagOneTwoPi e0 = e0 := by ext i; fin_cases i <;> simp [diagOneTwoPi, e0]
    have he1 : diagOneTwoPi e1 = fun i ↦ if i = 0 then (0 : ℝ) else 2 := by
      ext i; fin_cases i <;> simp [diagOneTwoPi, e1]
    rw [he0] at h0; rw [he1] at h1
    dsimp only [e0, e1] at h0 h1
    simp only [pi_fin_two_norm_eq] at h0 h1
    norm_num at h0 h1; linarith

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the diagonal linear bijection `diag(1, 2)`
lifted from `Fin 2 → ℝ ≃ₗ[ℝ] Fin 2 → ℝ` fails to preserve `IsBirkhoffOrthogonal ℝ` and is not a
scalar multiple of an isometry. -/
theorem exists_linearEquiv_not_preserves_birkhoffOrthogonal_euclideanFinTwo :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∃ x y : EuclideanSpace ℝ (Fin 2),
          IsBirkhoffOrthogonal ℝ x y ∧ ¬ IsBirkhoffOrthogonal ℝ (e x) (e y)) ∧
        ¬ ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖e x‖ = c * ‖x‖ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
      (diagOneTwoPi.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm)
  refine ⟨e, ?_, ?_⟩
  · let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]; let y : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    have hxy : IsBirkhoffOrthogonal ℝ x y := isBirkhoffOrthogonal_iff_inner_eq_zero.mpr <| by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [x, y]
    have hex_inner : ⟪e x, e y⟫_ℝ = -3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e, diagOneTwoPi, x, y]; norm_num
    refine ⟨x, y, hxy, fun horth ↦ ?_⟩
    rw [isBirkhoffOrthogonal_iff_inner_eq_zero, hex_inner] at horth; norm_num at horth
  · rintro ⟨c, hc⟩
    have h0 := hc (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h1 := hc (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    rw [show ‖e (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [e, diagOneTwoPi],
      PiLp.norm_single, norm_one, mul_one] at h0
    rw [show ‖e (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 2 by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [e, diagOneTwoPi],
      PiLp.norm_single, norm_one, mul_one] at h1
    linarith
end Witnesses
end NormedSpace
