module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Leverenz's Hermitian Quadratic-Form Characterization of $\mathcal{P}$

This module formalizes C. R. Leverenz's Hermitian quadratic-form characterization of the normalized
Carathéodory class $\mathcal{P}$ (`Complex.IsNormalizedCaratheodory`) on `Metric.ball (0 : ℂ) 1`.
Given Taylor coefficients `a k = iteratedDeriv k p 0 / k!` and a test sequence `z : ℕ → ℂ` with
subexponential growth ($\limsup_{k \to \infty} |z_k|^{1/k} < 1$), we define the shifted positive
and negative Leverenz linear forms `Complex.leverenzPosTerm` and `Complex.leverenzNegTerm`, prove
Parseval-based positivity for every `p ∈ 𝒫` by passing radially from `ρ < 1` to `1⁻`, establish
finite-support polynomial forms, prove the converse via evaluation at geometric test sequences
`z k = w ^ k`, and package the full equivalence together with domain witnesses.

## Main declarations

- `Complex.leverenzPosTerm`, `Complex.leverenzNegTerm`: shifted positive and negative Leverenz
  quadratic-form entries, with definitional, zero-argument `@[simp]`, and finite-support formulas.
- `Complex.IsNormalizedCaratheodory.summable_leverenz_of_norm_le`,
  `Complex.IsNormalizedCaratheodory.leverenz_tsum_nonneg`,
  `Complex.IsNormalizedCaratheodory.leverenz_finset_nonneg`: forward Leverenz summability and
  nonnegativity for `IsNormalizedCaratheodory p` under geometric, root-test, and finite-support
  hypotheses.
- `Complex.isNormalizedCaratheodory_of_leverenz_tsum_nonneg`,
  `Complex.isNormalizedCaratheodory_iff_leverenz_tsum_nonneg`,
  `Complex.forall_re_pos_iff_leverenz_tsum_nonneg`: converse and full Leverenz equivalence.
- `Complex.leverenz_tsum_nonneg_cayleyCaratheodoryKernel`,
  `Complex.exists_not_leverenz_nonneg_one_add_three_mul`: positive and negative witnesses.

## References

* Milutin Obradović, Nikola Tuneski, *On a conjecture for the fifth coefficients for the class
  ${\mathcal U}(\lambda)$*, arXiv:2011.08700 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### Shifted Leverenz linear forms and finite-support identities -/

section Defs

/-- The `j`-th positive shifted Leverenz linear form
`2 * z j + ∑' k : ℕ, a (k + 1) * z (k + 1 + j)` associated with coefficient sequence `a` and
test sequence `z`. -/
noncomputable def leverenzPosTerm (a z : ℕ → ℂ) (j : ℕ) : ℂ :=
  2 * z j + ∑' k : ℕ, a (k + 1) * z (k + 1 + j)

/-- The `j`-th negative shifted Leverenz linear form
`∑' k : ℕ, a (k + 1) * z (k + j)` associated with coefficient sequence `a` and test sequence `z`.
-/
noncomputable def leverenzNegTerm (a z : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑' k : ℕ, a (k + 1) * z (k + j)

/-- Definitional formula for `Complex.leverenzPosTerm`. -/
theorem leverenzPosTerm_def (a z : ℕ → ℂ) (j : ℕ) :
    leverenzPosTerm a z j = 2 * z j + ∑' k : ℕ, a (k + 1) * z (k + 1 + j) := by
  rw [leverenzPosTerm]

/-- Definitional formula for `Complex.leverenzNegTerm`. -/
theorem leverenzNegTerm_def (a z : ℕ → ℂ) (j : ℕ) :
    leverenzNegTerm a z j = ∑' k : ℕ, a (k + 1) * z (k + j) := by
  rw [leverenzNegTerm]

/-- Evaluating `Complex.leverenzPosTerm` at the zero test sequence gives `0`. -/
@[simp]
theorem leverenzPosTerm_zero_right (a : ℕ → ℂ) (j : ℕ) : leverenzPosTerm a 0 j = 0 := by
  simp [leverenzPosTerm_def]

/-- Evaluating `Complex.leverenzNegTerm` at the zero test sequence gives `0`. -/
@[simp]
theorem leverenzNegTerm_zero_right (a : ℕ → ℂ) (j : ℕ) : leverenzNegTerm a 0 j = 0 := by
  simp [leverenzNegTerm_def]

/-- Evaluating `Complex.leverenzPosTerm` at the zero coefficient sequence gives `2 * z j`. -/
@[simp]
theorem leverenzPosTerm_zero_left (z : ℕ → ℂ) (j : ℕ) : leverenzPosTerm 0 z j = 2 * z j := by
  simp [leverenzPosTerm_def]

/-- Evaluating `Complex.leverenzNegTerm` at the zero coefficient sequence gives `0`. -/
@[simp]
theorem leverenzNegTerm_zero_left (z : ℕ → ℂ) (j : ℕ) : leverenzNegTerm 0 z j = 0 := by
  simp [leverenzNegTerm_def]

/-- Finite-sum reduction of `Complex.leverenzPosTerm` when `z k = 0` for all `k > N`. -/
theorem leverenzPosTerm_eq_sum {a z : ℕ → ℂ} {N : ℕ} (hz : ∀ k, N < k → z k = 0) (j : ℕ) :
    leverenzPosTerm a z j =
      2 * z j + ∑ k ∈ Finset.range (N - j), a (k + 1) * z (k + 1 + j) := by
  rw [leverenzPosTerm_def]
  congr 1
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [hz (k + 1 + j) (by omega), mul_zero]

/-- Finite-sum reduction of `Complex.leverenzNegTerm` when `z k = 0` for all `k > N`. -/
theorem leverenzNegTerm_eq_sum {a z : ℕ → ℂ} {N : ℕ} (hz : ∀ k, N < k → z k = 0) (j : ℕ) :
    leverenzNegTerm a z j = ∑ k ∈ Finset.range (N + 1 - j), a (k + 1) * z (k + j) := by
  rw [leverenzNegTerm_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [hz (k + j) (by omega), mul_zero]

/-- Vanishing of `Complex.leverenzPosTerm` beyond the support bound `N` (`N < j`). -/
theorem leverenzPosTerm_eq_zero_of_lt {a z : ℕ → ℂ} {N j : ℕ}
    (hz : ∀ k, N < k → z k = 0) (hj : N < j) : leverenzPosTerm a z j = 0 := by
  rw [leverenzPosTerm_eq_sum hz j, hz j hj, Nat.sub_eq_zero_of_le hj.le]
  simp

/-- Vanishing of `Complex.leverenzNegTerm` beyond the support bound `N` (`N < j`). -/
theorem leverenzNegTerm_eq_zero_of_lt {a z : ℕ → ℂ} {N j : ℕ}
    (hz : ∀ k, N < k → z k = 0) (hj : N < j) : leverenzNegTerm a z j = 0 := by
  rw [leverenzNegTerm_eq_sum hz j, Nat.sub_eq_zero_of_le hj]
  simp

end Defs

/-! ### Taylor series helpers for `p + 1` and `dslope p 0` -/

section TaylorHelpers

private lemma iteratedDeriv_dslope_zero_div_factorial {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (k : ℕ) :
    iteratedDeriv k (dslope p 0) 0 / (k.factorial : ℂ) =
      iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ) := by
  have hq_diff : DifferentiableOn ℂ (dslope p 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hp_diff
  have hq_an : AnalyticOnNhd ℂ (dslope p 0) (Metric.ball 0 1) :=
    hq_diff.analyticOnNhd isOpen_ball
  have hq_cd : ContDiffAt ℂ (1 + k) (dslope p 0) 0 :=
    (hq_an 0 (mem_ball_self one_pos)).contDiffAt.of_le le_top
  have hp_an : AnalyticOnNhd ℂ p (Metric.ball 0 1) := hp_diff.analyticOnNhd isOpen_ball
  have hp_cd : ContDiffAt ℂ (1 + k) p 0 :=
    (hp_an 0 (mem_ball_self one_pos)).contDiffAt.of_le le_top
  have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (𝕜 := ℂ) (E := ℂ) 1 k
    (a := 0) hq_cd
  have hfun : (fun z : ℂ ↦ (z - 0) ^ 1 • dslope p 0 z) = fun z : ℂ ↦ p z - p 0 := funext fun z ↦ by
    simpa only [sub_zero, pow_one] using sub_smul_dslope p 0 z
  have hsub : iteratedDeriv (1 + k) (fun z : ℂ ↦ p z - p 0) 0 = iteratedDeriv (1 + k) p 0 := by
    rw [show (fun z : ℂ ↦ p z - p 0) = p - fun _ ↦ p 0 from rfl,
      iteratedDeriv_sub hp_cd contDiffAt_const, iteratedDeriv_const]
    simp [Nat.add_eq_zero_iff]
  rw [hfun, hsub, Nat.add_comm 1 k] at hshift
  simpa only [smul_eq_mul, ← div_eq_inv_mul] using hshift.symm

private lemma hasSum_dslope_taylor {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ)) * w ^ k)
      (dslope p 0 w) := by
  have hq_diff : DifferentiableOn ℂ (dslope p 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hp_diff
  refine (Complex.hasSum_taylorSeries_on_ball hq_diff hw).congr_fun fun k ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← iteratedDeriv_dslope_zero_div_factorial hp_diff k]
  ring

private lemma hasSum_add_one_taylor {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      (if k = 0 then (2 : ℂ) else iteratedDeriv k p 0 / (k.factorial : ℂ)) * w ^ k)
      (p w + 1) := by
  have hsum := (Complex.hasSum_taylorSeries_on_ball hp_diff hw).add (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  refine hsum.congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, smul_eq_mul,
      iteratedDeriv_zero, hp0, mul_one]
    norm_num
  · simp only [hk, ite_false, sub_zero, smul_eq_mul, add_zero]
    ring

private lemma dslope_eq_dslope_cayley_mul_add_one {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    IsSchwarzMap (cayleySchwarzMap p) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, dslope p 0 w = dslope (cayleySchwarzMap p) 0 w * (p w + 1) := by
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  set ω : ℂ → ℂ := cayleySchwarzMap p
  have hω : IsSchwarzMap ω :=
    isSchwarzMap_iff.mpr
      ⟨hω_diff, fun z hz ↦
        mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hq_diff : DifferentiableOn ℂ (dslope p 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hp_diff
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      dslope p 0 w = dslope ω 0 w * (p w + 1) := fun w hw hw0 ↦ by
    have h1ω : 1 - ω w ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hw))).ne_zero
    have hpw : p w = (1 + ω w) / (1 - ω w) := hp_eq w hw
    have hp_sub : p w - 1 = ω w * (p w + 1) := by
      rw [hpw]
      field_simp [h1ω]
      ring
    have hq_mul : w * dslope p 0 w = p w - 1 := by
      simpa only [sub_zero, smul_eq_mul, hp0] using sub_smul_dslope p 0 w
    have hω_mul : w * dslope ω 0 w = ω w := by
      simpa only [sub_zero, smul_eq_mul, hω.map_zero] using sub_smul_dslope ω 0 w
    have hmul : w * dslope p 0 w = w * (dslope ω 0 w * (p w + 1)) := by
      rw [hq_mul, hp_sub, ← hω_mul]
      ring
    exact mul_left_cancel₀ hw0 hmul
  refine ⟨hω, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    let u : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
    have hu_mem : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have hu_lim : Tendsto u atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u, Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
    have hLHS : Tendsto (fun n : ℕ ↦ dslope p 0 (u n)) atTop (𝓝 (dslope p 0 0)) :=
      (hq_diff.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.comp hu_lim
    have hRHS_cont : ContinuousOn (fun z ↦ dslope ω 0 z * (p z + 1)) (Metric.ball 0 1) :=
      hψ_diff.continuousOn.mul (hp_diff.continuousOn.add continuousOn_const)
    have hRHS : Tendsto (fun n : ℕ ↦ dslope ω 0 (u n) * (p (u n) + 1)) atTop
        (𝓝 (dslope ω 0 0 * (p 0 + 1))) :=
      (hRHS_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.comp hu_lim
    have hRHS' : Tendsto (fun n : ℕ ↦ dslope p 0 (u n)) atTop (𝓝 (dslope ω 0 0 * (p 0 + 1))) :=
      hRHS.congr' (Eventually.of_forall fun n ↦ (hne (u n) (hu_mem n) (hu_ne n)).symm)
    exact tendsto_nhds_unique hLHS hRHS'
  · exact hne w hw hw0

end TaylorHelpers

/-! ### Fourier and geometric-bound helpers for the forward direction -/

section ForwardHelpers

private lemma fourier_natCast_eq_pow {T : ℝ} (m : ℕ) (x : AddCircle T) :
    AddCircle.fourier (m : ℤ) x = (AddCircle.fourier (T := T) 1 x) ^ m := by
  induction m with
  | zero => simp
  | succ m hm =>
      rw [Nat.cast_succ, AddCircle.fourier_add, hm, pow_succ]

private lemma summable_norm_mul_pow_of_hasSum_ball {u : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ u k * w ^ k) (g w))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ ↦ ‖u k * (ρ : ℂ) ^ k‖) := by
  let ρ₁ : ℝ := (ρ + 1) / 2
  have hρ_lt : ρ < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt hρ0 hρ_lt
  have hρ₁_lt : ρ₁ < 1 := by dsimp [ρ₁]; linarith
  have hmem : (ρ₁ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ₁_pos.le]
    exact hρ₁_lt
  have hlim : Tendsto (fun k : ℕ ↦ ‖u k * (ρ₁ : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using (hg (ρ₁ : ℂ) hmem).summable.tendsto_atTop_zero.norm
  have hev : ∀ᶠ k : ℕ in atTop, ‖u k * (ρ : ℂ) ^ k‖ ≤ (ρ / ρ₁) ^ k := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
    have h_eq : ‖u k * (ρ : ℂ) ^ k‖ = ‖u k * (ρ₁ : ℂ) ^ k‖ * (ρ / ρ₁) ^ k := by
      have hdiv : ρ₁ ^ k * (ρ / ρ₁) ^ k = ρ ^ k := by
        rw [← mul_pow, mul_div_cancel₀ _ hρ₁_pos.ne']
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ0, Real.norm_of_nonneg hρ₁_pos.le, mul_assoc, hdiv]
    rw [h_eq]
    exact mul_le_of_le_one_left (pow_nonneg (div_nonneg hρ0 hρ₁_pos.le) k) hk.le
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (div_nonneg hρ0 hρ₁_pos.le) ((div_lt_one hρ₁_pos).mpr hρ_lt))
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hev)

private lemma integrable_addCircle_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle (1 : ℝ) → E} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma fourierCoeff_tsum_nat_mul {u : ℕ → ℂ}
    (hu : Summable (fun m : ℕ ↦ ‖u m‖)) {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : ∀ x, f x = ∑' m : ℕ, u m * AddCircle.fourier (m : ℤ) x) (hg : Continuous g) (k : ℤ) :
    AddCircle.fourierCoeff (f * g) k = ∑' m : ℕ, u m * AddCircle.fourierCoeff g (k - m) := by
  have hint_m : ∀ m : ℕ, Integrable
      (fun x : AddCircle (1 : ℝ) ↦ u m * (AddCircle.fourier (-(k - (m : ℤ))) x * g x))
      AddCircle.haarAddCircle := fun m ↦
    integrable_addCircle_of_continuous
      (continuous_const.mul ((map_continuous (AddCircle.fourier (-(k - (m : ℤ))))).mul hg))
  have hint_norm : Summable (fun m : ℕ ↦ ∫ x : AddCircle (1 : ℝ),
      ‖u m * (AddCircle.fourier (-(k - (m : ℤ))) x * g x)‖ ∂AddCircle.haarAddCircle) := by
    have hnorm_eq : ∀ m : ℕ, (∫ x : AddCircle (1 : ℝ),
        ‖u m * (AddCircle.fourier (-(k - (m : ℤ))) x * g x)‖ ∂AddCircle.haarAddCircle) =
        ‖u m‖ * ∫ x : AddCircle (1 : ℝ), ‖g x‖ ∂AddCircle.haarAddCircle := fun m ↦ by
      simp_rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, integral_const_mul]
    simp_rw [hnorm_eq]
    exact hu.mul_right _
  calc
    AddCircle.fourierCoeff (f * g) k
        = ∫ x : AddCircle (1 : ℝ), AddCircle.fourier (-k) x * ((∑' m : ℕ, u m * AddCircle.fourier
            (m : ℤ) x) * g x)
            ∂AddCircle.haarAddCircle := by
          simp_rw [AddCircle.fourierCoeff, Pi.mul_apply, smul_eq_mul, hf]
    _ = ∫ x : AddCircle (1 : ℝ), ∑' m : ℕ, u m * (AddCircle.fourier (-(k - (m : ℤ))) x * g x)
          ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hsm : Summable (fun m : ℕ ↦ u m * AddCircle.fourier (m : ℤ) x) :=
          Summable.of_norm (by simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe] using hu)
        rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [show -(k - (m : ℤ)) = -k + (m : ℤ) by ring, AddCircle.fourier_add]
        ring
    _ = ∑' m : ℕ, ∫ x : AddCircle (1 : ℝ), u m * (AddCircle.fourier (-(k - (m : ℤ))) x * g x)
          ∂AddCircle.haarAddCircle :=
        (integral_tsum_of_summable_integral_norm hint_m hint_norm).symm
    _ = ∑' m : ℕ, u m * AddCircle.fourierCoeff g (k - m) := by
        refine tsum_congr fun m ↦ ?_
        rw [integral_const_mul]
        rfl

private lemma l2_integral_eq_tsum_fourierCoeff {f : AddCircle (1 : ℝ) → ℂ} (hf : Continuous f) :
    Summable (fun i : ℤ ↦ ‖AddCircle.fourierCoeff f i‖ ^ 2) ∧
      ∑' i : ℤ, ‖AddCircle.fourierCoeff f i‖ ^ 2 =
        ∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨f, hf⟩
  let FLp := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F
  have hsum : Summable (fun i : ℤ ↦ ‖AddCircle.fourierCoeff f i‖ ^ 2) :=
    (AddCircle.hasSum_sq_fourierCoeff FLp).summable.congr fun i ↦ by
      rw [AddCircle.fourierCoeff_toLp F i]; rfl
  have hint_eq : ∫ x : AddCircle (1 : ℝ), ‖FLp x‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [F.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle] with x hx
    rw [hx]; rfl
  have htsum : ∑' i : ℤ, ‖AddCircle.fourierCoeff f i‖ ^ 2 =
      ∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← hint_eq, ← AddCircle.tsum_sq_fourierCoeff FLp]
    exact tsum_congr fun i ↦ by rw [AddCircle.fourierCoeff_toLp F i]; rfl
  exact ⟨hsum, htsum⟩

private lemma fourierCoeff_and_l2_tsum_neg_nat {v : ℕ → ℂ}
    (hv : Summable (fun m : ℕ ↦ ‖v m‖)) {f : AddCircle (1 : ℝ) → ℂ}
    (hf : ∀ x, f x = ∑' m : ℕ, v m * AddCircle.fourier (-(m : ℤ)) x) :
    Continuous f ∧
      (∀ n : ℤ, AddCircle.fourierCoeff f n = if n ≤ 0 then v n.natAbs else 0) ∧
      ∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle = ∑' m : ℕ, ‖v m‖ ^ 2 := by
  have hf_cont : Continuous f := by
    rw [show f = fun x ↦ ∑' m : ℕ, v m * AddCircle.fourier (-(m : ℤ)) x from funext hf]
    refine continuous_tsum (fun m ↦ continuous_const.mul (map_continuous _)) hv fun m x ↦ ?_
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  let c : ℤ → ℂ := fun n ↦ if n ≤ 0 then v n.natAbs else 0
  have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℤ)) :=
    fun a b h ↦ Int.ofNat.inj (neg_inj.mp h)
  have hc_neg : ∀ m : ℕ, c (-(m : ℤ)) = v m := fun m ↦ by simp [c]
  have hc_zero : ∀ n : ℤ, n ∉ Set.range (fun m : ℕ ↦ -(m : ℤ)) → c n = 0 := fun n hn ↦ by
    have hgt : ¬ n ≤ 0 := fun hle ↦
      hn ⟨n.natAbs, by dsimp; rw [Int.ofNat_natAbs_of_nonpos hle, neg_neg]⟩
    simp [c, hgt]
  have hc_norm : Summable (fun n : ℤ ↦ ‖c n‖) := by
    rw [← hinj.summable_iff fun n hn ↦ by simp [hc_zero n hn]]
    exact hv.congr fun m ↦ by dsimp; rw [hc_neg]
  have hf_sum : ∀ x : AddCircle (1 : ℝ), HasSum (fun i : ℤ ↦ AddCircle.fourier i x • c i)
      (f x) := by
    intro x
    rw [← hinj.hasSum_iff fun i hi ↦ by simp [hc_zero i hi], hf x]
    have hsm : Summable (fun m : ℕ ↦ v m * AddCircle.fourier (-(m : ℤ)) x) :=
      Summable.of_norm (by simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe] using hv)
    refine hsm.hasSum.congr_fun fun m ↦ ?_
    rw [Function.comp_apply, hc_neg, smul_eq_mul, mul_comm]
  have hfc : AddCircle.fourierCoeff f = c :=
      AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm hf_sum hc_norm
  have hl2 := (l2_integral_eq_tsum_fourierCoeff hf_cont).2
  have htsum_eq : ∑' i : ℤ, ‖AddCircle.fourierCoeff f i‖ ^ 2 = ∑' m : ℕ, ‖v m‖ ^ 2 := by
    simp_rw [hfc]
    have hsupp : Function.support (fun i : ℤ ↦ ‖c i‖ ^ 2) ⊆ Set.range (fun m : ℕ ↦ -(m : ℤ)) := by
      intro i hi
      by_contra hmem
      rw [Function.mem_support, hc_zero i hmem] at hi
      simp at hi
    rw [← hinj.tsum_eq hsupp]
    exact tsum_congr fun m ↦ by rw [hc_neg]
  exact ⟨hf_cont, fun n ↦ congrFun hfc n, hl2.symm.trans htsum_eq⟩

private lemma norm_taylor_shift_mul_z_le {a z : ℕ → ℂ} {r C : ℝ}
    (ha : ∀ k : ℕ, ‖a (k + 1)‖ ≤ 2) (hz : ∀ k : ℕ, ‖z k‖ ≤ C * r ^ k) (s k : ℕ) :
    ‖a (k + 1) * z (k + s)‖ ≤ 2 * C * r ^ s * r ^ k := by
  rw [norm_mul]
  calc
    ‖a (k + 1)‖ * ‖z (k + s)‖ ≤ 2 * (C * r ^ (k + s)) :=
      mul_le_mul (ha k) (hz (k + s)) (norm_nonneg _) zero_le_two
    _ = 2 * C * r ^ s * r ^ k := by rw [pow_add]; ring

private lemma leverenz_inner_summable_and_bound {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {z : ℕ → ℂ} {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : ∀ k, ‖z k‖ ≤ C * r ^ k) :
    (∀ j : ℕ, Summable fun k : ℕ ↦
      (iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ)) * z (k + 1 + j)) ∧
    (∀ j : ℕ, Summable fun k : ℕ ↦
      (iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ)) * z (k + j)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      ‖leverenzPosTerm (fun n ↦ iteratedDeriv n p 0 / (n.factorial : ℂ)) z j‖ ≤ M * r ^ j ∧
      ‖leverenzNegTerm (fun n ↦ iteratedDeriv n p 0 / (n.factorial : ℂ)) z j‖ ≤ M * r ^ j) := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n p 0 / (n.factorial : ℂ)
  have ha_le : ∀ k : ℕ, ‖a (k + 1)‖ ≤ 2 := fun k ↦
    hp.norm_iteratedDeriv_zero_div_factorial_le (Nat.succ_pos k)
  have hC0 : 0 ≤ C := (norm_nonneg (z 0)).trans (by simpa using hz 0)
  have hgeom : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hpos_sum : ∀ j : ℕ, Summable fun k : ℕ ↦ a (k + 1) * z (k + 1 + j) := fun j ↦
    Summable.of_norm_bounded (hgeom.mul_left (2 * C * r ^ (1 + j))) fun k ↦ by
      rw [show k + 1 + j = k + (1 + j) by omega]
      exact norm_taylor_shift_mul_z_le ha_le hz (1 + j) k
  have hneg_sum : ∀ j : ℕ, Summable fun k : ℕ ↦ a (k + 1) * z (k + j) := fun j ↦
    Summable.of_norm_bounded (hgeom.mul_left (2 * C * r ^ j)) fun k ↦
      norm_taylor_shift_mul_z_le ha_le hz j k
  let M : ℝ := 2 * C + 2 * C * (1 - r)⁻¹
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hM0 : 0 ≤ M := by positivity
  refine ⟨hpos_sum, hneg_sum, M, hM0, fun j ↦ ⟨?_, ?_⟩⟩
  · rw [leverenzPosTerm_def]
    have hnorm_sum : ‖∑' k : ℕ, a (k + 1) * z (k + 1 + j)‖ ≤
        (2 * C * r ^ (1 + j)) * (1 - r)⁻¹ := by
      refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr0 hr1).mul_left _) fun k ↦ ?_
      rw [show k + 1 + j = k + (1 + j) by omega]
      exact norm_taylor_shift_mul_z_le ha_le hz (1 + j) k
    have hrpow : r ^ (1 + j) ≤ r ^ j := by
      rw [pow_add, pow_one]
      exact mul_le_of_le_one_left (pow_nonneg hr0 j) hr1.le
    calc
      ‖2 * z j + ∑' k : ℕ, a (k + 1) * z (k + 1 + j)‖
          ≤ ‖2 * z j‖ + ‖∑' k : ℕ, a (k + 1) * z (k + 1 + j)‖ := norm_add_le _ _
      _ ≤ 2 * C * r ^ j + (2 * C * r ^ (1 + j)) * (1 - r)⁻¹ := by
          refine add_le_add ?_ hnorm_sum
          rw [norm_mul, Complex.norm_ofNat, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hz j) zero_le_two
      _ ≤ 2 * C * r ^ j + (2 * C * r ^ j) * (1 - r)⁻¹ := by gcongr
      _ = M * r ^ j := by dsimp [M]; ring
  · rw [leverenzNegTerm_def]
    have hnorm_sum : ‖∑' k : ℕ, a (k + 1) * z (k + j)‖ ≤ (2 * C * r ^ j) * (1 - r)⁻¹ :=
      tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr0 hr1).mul_left _) fun k ↦
        norm_taylor_shift_mul_z_le ha_le hz j k
    calc
      ‖∑' k : ℕ, a (k + 1) * z (k + j)‖ ≤ (2 * C * r ^ j) * (1 - r)⁻¹ := hnorm_sum
      _ ≤ 2 * C * r ^ j + (2 * C * r ^ j) * (1 - r)⁻¹ := le_add_of_nonneg_left (by positivity)
      _ = M * r ^ j := by dsimp [M]; ring

private lemma summable_norm_mul_zpow_neg {u : ℕ → ℂ} {r C ρ : ℝ}
    (hr0 : 0 ≤ r) (hrρ : r < ρ) (hu : ∀ m, ‖u m‖ ≤ C * r ^ m) :
    Summable (fun m : ℕ ↦ ‖u m * (ρ : ℂ) ^ (-(m : ℤ))‖) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr0 hrρ
  have hgeom : Summable (fun m : ℕ ↦ (r / ρ) ^ m) :=
    summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le) ((div_lt_one hρ0).mpr hrρ)
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (by simpa using hu 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hgeom.mul_left C)
  rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, zpow_neg,
    zpow_natCast, div_pow, mul_div_assoc', ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hu m) (pow_nonneg hρ0.le m)

private lemma tsum_fourier_nat_of_hasSum_ball {u : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ u k * w ^ k) (g w))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun m : ℕ ↦ ‖u m * (ρ : ℂ) ^ m‖) ∧
      ∀ x : AddCircle (1 : ℝ),
        g ((ρ : ℂ) * AddCircle.fourier 1 x) =
            ∑' m : ℕ, (u m * (ρ : ℂ) ^ m) * AddCircle.fourier (m : ℤ) x := by
  refine ⟨summable_norm_mul_pow_of_hasSum_ball hg hρ0 hρ1, fun x ↦ ?_⟩
  have hx : (ρ : ℂ) * AddCircle.fourier 1 x ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        AddCircle.fourier_apply,
      Circle.norm_coe, mul_one]
    exact hρ1
  refine (hg _ hx).tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
  rw [mul_pow, fourier_natCast_eq_pow]
  ring

private lemma fourierCoeff_tsum_nat_mul_neg_nat {u z : ℕ → ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    {f Z : AddCircle (1 : ℝ) → ℂ}
    (hf_u : Summable (fun m : ℕ ↦ ‖u m * (ρ : ℂ) ^ m‖))
    (hf : ∀ x, f x = ∑' m : ℕ, (u m * (ρ : ℂ) ^ m) * AddCircle.fourier (m : ℤ) x)
    (hZ_cont : Continuous Z)
    (hZ_coeff : ∀ n : ℤ, AddCircle.fourierCoeff Z n =
      if n ≤ 0 then z n.natAbs * (ρ : ℂ) ^ (-(n.natAbs : ℤ)) else 0)
    (j : ℕ) :
    AddCircle.fourierCoeff (f * Z) (-(j : ℤ)) =
        (∑' m : ℕ, u m * z (m + j)) * (ρ : ℂ) ^ (-(j : ℤ)) := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  rw [fourierCoeff_tsum_nat_mul hf_u hf hZ_cont (-(j : ℤ))]
  have hterm : ∀ m : ℕ,
      u m * (ρ : ℂ) ^ m * AddCircle.fourierCoeff Z (-(j : ℤ) - (m : ℤ)) =
        (u m * z (m + j)) * (ρ : ℂ) ^ (-(j : ℤ)) := fun m ↦ by
    have hle : -(j : ℤ) - (m : ℤ) ≤ 0 := by omega
    have habs : (-(j : ℤ) - (m : ℤ)).natAbs = m + j := by
      rw [show -(j : ℤ) - (m : ℤ) = -((m + j : ℕ) : ℤ) by omega, Int.natAbs_neg,
        Int.natAbs_natCast]
    rw [hZ_coeff, ite_eq_left hle, habs]
    have hzpow : (ρ : ℂ) ^ m * (ρ : ℂ) ^ (-((m + j : ℕ) : ℤ)) = (ρ : ℂ) ^ (-(j : ℤ)) := by
      rw [← zpow_natCast (ρ : ℂ) m, ← zpow_add₀ hρ_ne]
      congr 1; omega
    have h1 : u m * (ρ : ℂ) ^ m * (z (m + j) * (ρ : ℂ) ^ (-((m + j : ℕ) : ℤ))) =
        (u m * z (m + j)) * ((ρ : ℂ) ^ m * (ρ : ℂ) ^ (-((m + j : ℕ) : ℤ))) := by ring
    rw [h1, hzpow]
  rw [tsum_congr hterm, tsum_mul_right]

private lemma leverenz_rho_ineq {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {z : ℕ → ℂ} {r C M ρ : ℝ} (hr0 : 0 ≤ r) (hz : ∀ k, ‖z k‖ ≤ C * r ^ k)
    (hM : ∀ j : ℕ,
      ‖leverenzPosTerm (fun n ↦ iteratedDeriv n p 0 / (n.factorial : ℂ)) z j‖ ≤ M * r ^ j)
    (hrρ : r < ρ) (hρ1 : ρ < 1) :
    ∑' j : ℕ, ‖leverenzNegTerm (fun n ↦ iteratedDeriv n p 0 / (n.factorial : ℂ)) z j‖ ^ 2 *
        ρ ^ (-2 * (j : ℤ)) ≤
      ∑' j : ℕ, ‖leverenzPosTerm (fun n ↦ iteratedDeriv n p 0 / (n.factorial : ℂ)) z j‖ ^ 2 *
        ρ ^ (-2 * (j : ℤ)) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr0 hrρ
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n p 0 / (n.factorial : ℂ)
  let b : ℕ → ℂ := fun k ↦ if k = 0 then (2 : ℂ) else a k
  obtain ⟨hω, hq_rel⟩ := dslope_eq_dslope_cayley_mul_add_one hp
  let ψ : ℂ → ℂ := dslope (cayleySchwarzMap p) 0
  let q : ℂ → ℂ := dslope p 0
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hw_mem : ∀ x : AddCircle (1 : ℝ), (ρ : ℂ) * AddCircle.fourier 1 x ∈ Metric.ball
      (0 : ℂ) 1 := fun x ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        AddCircle.fourier_apply,
      Circle.norm_coe, mul_one]
    exact hρ1
  let P_plus : AddCircle (1 : ℝ) → ℂ := fun x ↦ p ((ρ : ℂ) * AddCircle.fourier 1 x) + 1
  let Q_plus : AddCircle (1 : ℝ) → ℂ := fun x ↦ q ((ρ : ℂ) * AddCircle.fourier 1 x)
  let Ψ : AddCircle (1 : ℝ) → ℂ := fun x ↦ ψ ((ρ : ℂ) * AddCircle.fourier 1 x)
  let Z_minus : AddCircle (1 : ℝ) → ℂ :=
    fun x ↦ ∑' m : ℕ, z m * (ρ : ℂ) ^ (-(m : ℤ)) * AddCircle.fourier (-(m : ℤ)) x
  let G_neg : AddCircle (1 : ℝ) → ℂ :=
    fun x ↦ ∑' j : ℕ, leverenzPosTerm a z j * (ρ : ℂ) ^ (-(j : ℤ)) * AddCircle.fourier (-(j : ℤ)) x
  let G_pos : AddCircle (1 : ℝ) → ℂ := fun x ↦ P_plus x * Z_minus x - G_neg x
  have hz_sum := summable_norm_mul_zpow_neg hr0 hrρ hz
  have hG_sum := summable_norm_mul_zpow_neg hr0 hrρ hM
  obtain ⟨hZ_cont, hZ_coeff, _⟩ := fourierCoeff_and_l2_tsum_neg_nat hz_sum fun _ ↦ rfl
  obtain ⟨hG_cont, hG_coeff, hG_l2⟩ := fourierCoeff_and_l2_tsum_neg_nat hG_sum fun _ ↦ rfl
  have hP_cont : Continuous P_plus :=
    (hp_diff.continuousOn.comp_continuous (continuous_const.mul (map_continuous
        (AddCircle.fourier 1)))
      hw_mem).add continuous_const
  have hΨ_cont : Continuous Ψ :=
    hψ_diff.continuousOn.comp_continuous (continuous_const.mul (map_continuous
        (AddCircle.fourier 1))) hw_mem
  have hGpos_cont : Continuous G_pos := (hP_cont.mul hZ_cont).sub hG_cont
  obtain ⟨hP_u, hP_exp⟩ := tsum_fourier_nat_of_hasSum_ball
    (fun _ hw ↦ hasSum_add_one_taylor hp_diff hp0 hw) hρ0.le hρ1
  obtain ⟨hQ_u, hQ_exp⟩ := tsum_fourier_nat_of_hasSum_ball
    (fun _ hw ↦ hasSum_dslope_taylor hp_diff hw) hρ0.le hρ1
  let cψ : ℕ → ℂ := fun m ↦ iteratedDeriv m ψ 0 / (m.factorial : ℂ)
  obtain ⟨hΨ_u, hΨ_exp⟩ := tsum_fourier_nat_of_hasSum_ball (u := cψ)
    (fun w hw ↦ (Complex.hasSum_taylorSeries_on_ball hψ_diff hw).congr_fun fun m ↦ by
      rw [sub_zero, smul_eq_mul, smul_eq_mul]
      dsimp [cψ]
      ring) hρ0.le hρ1
  have hPZ_coeff : ∀ j : ℕ,
      AddCircle.fourierCoeff (P_plus * Z_minus) (-(j : ℤ)) =
          leverenzPosTerm a z j * (ρ : ℂ) ^ (-(j : ℤ)) :=
    fun j ↦ by
      rw [fourierCoeff_tsum_nat_mul_neg_nat hρ0 hP_u hP_exp hZ_cont hZ_coeff j]
      have hbz_sum : Summable (fun m : ℕ ↦ b m * z (m + j)) := by
        have h1 : Summable (fun k : ℕ ↦ b (k + 1) * z (k + 1 + j)) :=
          Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0
            (lt_trans hrρ hρ1)).mul_left (2 * C * r ^ (1 + j))) fun k ↦ by
            rw [show k + 1 + j = k + (1 + j) by omega]
            exact norm_taylor_shift_mul_z_le
              (fun m ↦ hp.norm_iteratedDeriv_zero_div_factorial_le (Nat.succ_pos m)) hz (1 + j) k
        exact (summable_nat_add_iff 1).mp (by simpa [add_assoc] using h1)
      rw [hbz_sum.tsum_eq_zero_add, leverenzPosTerm_def]
      have hb0 : b 0 = 2 := rfl
      have hbs : ∀ k : ℕ, b (k + 1) = a (k + 1) := fun k ↦ ite_eq_right (Nat.succ_ne_zero k)
      simp_rw [hb0, hbs, zero_add]
  have hGpos_coeff : ∀ n : ℤ, n ≤ 0 → AddCircle.fourierCoeff G_pos n = 0 := fun n hn ↦ by
    rw [show G_pos = P_plus * Z_minus - G_neg from rfl, sub_eq_add_neg, AddCircle.fourierCoeff_add
      (integrable_addCircle_of_continuous (hP_cont.mul hZ_cont))
      (integrable_addCircle_of_continuous hG_cont).neg]
    have hneg_coeff : AddCircle.fourierCoeff (-G_neg) n = -AddCircle.fourierCoeff G_neg n := by
      rw [show (-G_neg : AddCircle (1 : ℝ) → ℂ) = fun x ↦ (-1 : ℂ) * G_neg x from
        funext fun _ ↦ by simp, AddCircle.fourierCoeff_const_mul]; ring
    rw [Pi.add_apply, hneg_coeff, ← sub_eq_add_neg,
      show n = -(n.natAbs : ℤ) from by rw [Int.ofNat_natAbs_of_nonpos hn, neg_neg],
      hPZ_coeff n.natAbs, hG_coeff (-(n.natAbs : ℤ)), ite_eq_left (show -(n.natAbs : ℤ) ≤ 0 by
        omega), Int.natAbs_neg, Int.natAbs_natCast, sub_self]
  have hΨGneg_coeff : ∀ j : ℕ,
      AddCircle.fourierCoeff (Ψ * G_neg) (-(j : ℤ)) =
          leverenzNegTerm a z j * (ρ : ℂ) ^ (-(j : ℤ)) :=
    fun j ↦ by
      have hQZ : AddCircle.fourierCoeff (Q_plus * Z_minus) (-(j : ℤ)) =
          leverenzNegTerm a z j * (ρ : ℂ) ^ (-(j : ℤ)) := by
        rw [fourierCoeff_tsum_nat_mul_neg_nat hρ0 hQ_u hQ_exp hZ_cont hZ_coeff j,
          leverenzNegTerm_def]
      have hΨGpos : AddCircle.fourierCoeff (Ψ * G_pos) (-(j : ℤ)) = 0 := by
        rw [fourierCoeff_tsum_nat_mul hΨ_u hΨ_exp hGpos_cont (-(j : ℤ))]
        have h0 : ∀ m : ℕ, AddCircle.fourierCoeff G_pos (-(j : ℤ) - (m : ℤ)) = 0 :=
          fun m ↦ hGpos_coeff _ (by omega)
        simp [h0]
      have hdecomp : Q_plus * Z_minus = Ψ * G_neg + Ψ * G_pos := funext fun x ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, Q_plus, Ψ, G_pos, P_plus]
        dsimp only [q]; rw [hq_rel _ (hw_mem x)]; ring
      have hfc := congrFun (AddCircle.fourierCoeff_add
        (integrable_addCircle_of_continuous (hΨ_cont.mul hG_cont))
        (integrable_addCircle_of_continuous (hΨ_cont.mul hGpos_cont))) (-(j : ℤ))
      rw [← hdecomp, hQZ, Pi.add_apply, hΨGpos, add_zero] at hfc
      exact hfc.symm
  obtain ⟨hF_summable, hF_tsum_eq⟩ := l2_integral_eq_tsum_fourierCoeff (hΨ_cont.mul hG_cont)
  have hinj : Function.Injective (fun j : ℕ ↦ -(j : ℤ)) :=
    fun i j h ↦ Int.ofNat.inj (neg_inj.mp h)
  have hneg_le_F : ∑' j : ℕ, ‖leverenzNegTerm a z j * (ρ : ℂ) ^ (-(j : ℤ))‖ ^ 2 ≤
      ∑' i : ℤ, ‖AddCircle.fourierCoeff (Ψ * G_neg) i‖ ^ 2 := by
    have hsub_sum : Summable (fun j : ℕ ↦ ‖leverenzNegTerm a z j * (ρ : ℂ) ^ (-(j : ℤ))‖ ^ 2) :=
      (hF_summable.comp_injective hinj).congr fun j ↦ by
        rw [Function.comp_apply, ← hΨGneg_coeff j]
    exact hsub_sum.tsum_le_tsum_of_inj (fun j : ℕ ↦ -(j : ℤ)) hinj (fun _ _ ↦ sq_nonneg _)
      (fun j ↦ le_of_eq (by rw [← hΨGneg_coeff j])) hF_summable
  have hint_mono : ∫ x : AddCircle (1 : ℝ), ‖Ψ x * G_neg x‖ ^ 2 ∂AddCircle.haarAddCircle ≤
      ∫ x : AddCircle (1 : ℝ), ‖G_neg x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    refine integral_mono
      (integrable_addCircle_of_continuous ((hΨ_cont.mul hG_cont).norm.pow 2))
      (integrable_addCircle_of_continuous (hG_cont.norm.pow 2)) fun x ↦ ?_
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hω.norm_dslope_le_one (hw_mem x)))
  have hnorm_sq_eq : ∀ (w : ℂ) (j : ℕ),
      ‖w * (ρ : ℂ) ^ (-(j : ℤ))‖ ^ 2 = ‖w‖ ^ 2 * ρ ^ (-2 * (j : ℤ)) := fun w j ↦ by
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_pow,
      ← zpow_natCast (ρ ^ (-(j : ℤ))) 2, ← zpow_mul,
      show (-(j : ℤ)) * ((2 : ℕ) : ℤ) = -2 * (j : ℤ) by omega]
  simp_rw [hnorm_sq_eq] at hneg_le_F hG_l2
  exact hneg_le_F.trans (hF_tsum_eq ▸ hint_mono.trans hG_l2.le)

private lemma tendsto_tsum_norm_sq_mul_zpow {u : ℕ → ℂ} {r r₀ M : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r < r₀) (hr₀1 : r₀ < 1) (hu : ∀ j : ℕ, ‖u j‖ ≤ M * r ^ j) :
    Tendsto (fun ρ : ℝ ↦ ∑' j : ℕ, ‖u j‖ ^ 2 * ρ ^ (-2 * (j : ℤ))) (𝓝[<] (1 : ℝ))
      (𝓝 (∑' j : ℕ, ‖u j‖ ^ 2)) := by
  have hr₀0 : 0 < r₀ := lt_of_le_of_lt hr0 hrr₀
  have hdom_sum : Summable (fun j : ℕ ↦ M ^ 2 * ((r / r₀) ^ 2) ^ j) := by
    have hsq_lt : (r / r₀) ^ 2 < 1 := by
      have hdiv_lt : r / r₀ < 1 := (div_lt_one hr₀0).mpr hrr₀
      nlinarith [div_nonneg hr0 hr₀0.le]
    exact (summable_geometric_of_lt_one (sq_nonneg _) hsq_lt).mul_left (M ^ 2)
  have hIoo_mem : Set.Ioo r₀ 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hr₀1)) self_mem_nhdsWithin
  refine tendsto_tsum_of_dominated_convergence hdom_sum (fun j ↦ ?_) ?_
  · have hpow : Tendsto (fun ρ : ℝ ↦ ρ ^ (-2 * (j : ℤ))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun ρ : ℝ ↦ ρ ^ (-2 * (j : ℤ))) 1 :=
        continuousAt_zpow₀ (1 : ℝ) (-2 * (j : ℤ)) (Or.inl one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul hpow
  · filter_upwards [hIoo_mem] with ρ hρ j
    have hρ_pos : 0 < ρ := hr₀0.trans hρ.1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg hρ_pos.le _))]
    have hzpow_le : ρ ^ (-2 * (j : ℤ)) ≤ r₀ ^ (-2 * (j : ℤ)) := by
      rw [show (-2 * (j : ℤ)) = -((2 * j : ℕ) : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast,
        zpow_natCast]
      exact inv_anti₀ (pow_pos hr₀0 _) (pow_le_pow_left₀ hr₀0.le hρ.1.le _)
    have hrpow : (r ^ j) ^ 2 = (r ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
    have hr₀pow : r₀ ^ (2 * j) = (r₀ ^ 2) ^ j := pow_mul r₀ 2 j
    calc
      ‖u j‖ ^ 2 * ρ ^ (-2 * (j : ℤ))
          ≤ (M * r ^ j) ^ 2 * r₀ ^ (-2 * (j : ℤ)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu j) 2) hzpow_le
          (zpow_nonneg hρ_pos.le _) (sq_nonneg _)
      _ = M ^ 2 * ((r / r₀) ^ 2) ^ j := by
          rw [show (-2 * (j : ℤ)) = -((2 * j : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
            mul_pow, div_pow, div_pow, hrpow, hr₀pow]
          ring

private lemma exists_norm_le_mul_pow_of_tendsto_root {z : ℕ → ℂ}
    (hz : ∃ L : ℝ, L < 1 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L)) :
    ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ C : ℝ, ∀ k, ‖z k‖ ≤ C * r ^ k := by
  obtain ⟨L, hL1, hlim⟩ := hz
  let r : ℝ := (max 0 L + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [le_max_left (0 : ℝ) L]
  have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) L]
  have hr1 : r < 1 := by dsimp [r]; linarith [max_lt zero_lt_one hL1]
  have hLr : L < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) L]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hLr))
  let C : ℝ := 1 + ∑ i ∈ Finset.range (K + 1), ‖z i‖ / r ^ i
  have hC1 : 1 ≤ C := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr0 i))
  refine ⟨r, ⟨hr0, hr1⟩, C, fun k ↦ ?_⟩
  by_cases hk : k ≤ K
  · have hle : ‖z k‖ / r ^ k ≤ C :=
      (Finset.single_le_sum (f := fun i ↦ ‖z i‖ / r ^ i)
        (fun i _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr0 i))
        (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
    exact (div_le_iff₀ (pow_pos hr_pos k)).mp hle
  · have hk1 : K + 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlt := hK k (by omega)
    have hpow_le : ‖z k‖ ≤ r ^ k := by
      have hrpow_eq : ‖z k‖ = (‖z k‖ ^ ((k : ℝ)⁻¹)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_pos.ne',
          Real.rpow_one]
      rw [hrpow_eq]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hlt.le k
    exact hpow_le.trans (le_mul_of_one_le_left (pow_nonneg hr0 k) hC1)

end ForwardHelpers

/-! ### Forward Leverenz inequality on $\mathcal{P}$ -/

section Forward

/-- **Forward Leverenz summability and quadratic-form inequality.** For every normalized
Carathéodory function `p ∈ 𝒫` with Taylor coefficients `a n = p^{(n)}(0) / n!` and every test
sequence `z : ℕ → ℂ` satisfying `‖z k‖ ≤ C * r ^ k` for some `r ∈ [0, 1)`, both inner Leverenz
series and the outer difference-of-squares series are summable, and the total quadratic form is
nonnegative. -/
theorem IsNormalizedCaratheodory.summable_leverenz_of_norm_le
    {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {z : ℕ → ℂ}
    (hz : ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ C : ℝ, ∀ k, ‖z k‖ ≤ C * r ^ k) :
    (∀ j : ℕ, Summable fun k : ℕ ↦
      (iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ)) * z (k + 1 + j)) ∧
    (∀ j : ℕ, Summable fun k : ℕ ↦
      (iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ)) * z (k + j)) ∧
    Summable (fun j : ℕ ↦
      ‖leverenzPosTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
      ‖leverenzNegTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2) ∧
    0 ≤ ∑' j : ℕ,
      (‖leverenzPosTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
       ‖leverenzNegTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2) := by
  obtain ⟨r, ⟨hr0, hr1⟩, C, hz_bd⟩ := hz
  obtain ⟨hpos_sum, hneg_sum, M, hM0, hM⟩ := leverenz_inner_summable_and_bound hp hr0 hr1 hz_bd
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)
  have hr2 : Summable (fun j : ℕ ↦ (r ^ 2) ^ j) :=
    summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
  have hpos_sq_sum : Summable (fun j : ℕ ↦ ‖leverenzPosTerm a z j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun j ↦ (pow_le_pow_left₀ (norm_nonneg _) (hM j).1 2).trans_eq (by ring))
      (hr2.mul_left (M ^ 2))
  have hneg_sq_sum : Summable (fun j : ℕ ↦ ‖leverenzNegTerm a z j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun j ↦ (pow_le_pow_left₀ (norm_nonneg _) (hM j).2 2).trans_eq (by ring))
      (hr2.mul_left (M ^ 2))
  let r₀ : ℝ := (r + 1) / 2
  have hrr₀ : r < r₀ := by dsimp [r₀]; linarith
  have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith
  have hIoo_mem : Set.Ioo r₀ 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hr₀1)) self_mem_nhdsWithin
  have h_ineq_ev : ∀ᶠ ρ : ℝ in 𝓝[<] (1 : ℝ),
      (∑' j : ℕ, ‖leverenzNegTerm a z j‖ ^ 2 * ρ ^ (-2 * (j : ℤ))) ≤
      ∑' j : ℕ, ‖leverenzPosTerm a z j‖ ^ 2 * ρ ^ (-2 * (j : ℤ)) := by
    filter_upwards [hIoo_mem] with ρ hρ
    exact leverenz_rho_ineq hp hr0 hz_bd (fun j ↦ (hM j).1) (hrr₀.trans hρ.1) hρ.2
  have h_lim_pos := tendsto_tsum_norm_sq_mul_zpow hr0 hrr₀ hr₀1 fun j ↦ (hM j).1
  have h_lim_neg := tendsto_tsum_norm_sq_mul_zpow hr0 hrr₀ hr₀1 fun j ↦ (hM j).2
  have hle_tsum : ∑' j : ℕ, ‖leverenzNegTerm a z j‖ ^ 2 ≤
      ∑' j : ℕ, ‖leverenzPosTerm a z j‖ ^ 2 :=
    le_of_tendsto_of_tendsto h_lim_neg h_lim_pos h_ineq_ev
  exact ⟨hpos_sum, hneg_sum, hpos_sq_sum.sub hneg_sq_sum, by
    rw [hpos_sq_sum.tsum_sub hneg_sq_sum]
    exact sub_nonneg.mpr hle_tsum⟩

/-- **Forward Leverenz inequality under root-test growth.** If `IsNormalizedCaratheodory p` and
`z : ℕ → ℂ` satisfies `Filter.Tendsto (fun k ↦ ‖z k‖ ^ (k : ℝ)⁻¹) Filter.atTop (𝓝 L)` for
some `L < 1`, then the Leverenz quadratic form is nonnegative. -/
theorem IsNormalizedCaratheodory.leverenz_tsum_nonneg
    {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {z : ℕ → ℂ}
    (hz : ∃ L : ℝ, L < 1 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L)) :
    0 ≤ ∑' j : ℕ,
      (‖leverenzPosTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
       ‖leverenzNegTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2) :=
  (hp.summable_leverenz_of_norm_le (exists_norm_le_mul_pow_of_tendsto_root hz)).2.2.2

/-- **Finite-support Leverenz inequality on $\mathcal{P}$.** For `IsNormalizedCaratheodory p`
and any finitely supported sequence `z : ℕ → ℂ` (`z k = 0` for `N < k`), the finite `(N + 1)`-term
Leverenz Hermitian quadratic form is nonnegative. -/
theorem IsNormalizedCaratheodory.leverenz_finset_nonneg
    {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {z : ℕ → ℂ} {N : ℕ}
    (hz : ∀ k, N < k → z k = 0) :
    0 ≤ ∑ j ∈ Finset.range (N + 1),
      (‖2 * z j + ∑ k ∈ Finset.range (N - j),
          (iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ)) * z (k + 1 + j)‖ ^ 2 -
       ‖∑ k ∈ Finset.range (N + 1 - j),
          (iteratedDeriv (k + 1) p 0 / ((k + 1).factorial : ℂ)) * z (k + j)‖ ^ 2) := by
  let r : ℝ := 1 / 2
  let C : ℝ := ∑ k ∈ Finset.range (N + 1), ‖z k‖ * (2 : ℝ) ^ k
  have hz_bd : ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ C : ℝ, ∀ k, ‖z k‖ ≤ C * r ^ k := by
    refine ⟨r, ⟨by norm_num, by norm_num⟩, C, fun k ↦ ?_⟩
    by_cases hk : k ≤ N
    · have hle : ‖z k‖ * (2 : ℝ) ^ k ≤ C :=
        Finset.single_le_sum (f := fun i ↦ ‖z i‖ * (2 : ℝ) ^ i)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      calc
        ‖z k‖ = (‖z k‖ * (2 : ℝ) ^ k) * r ^ k := by
          dsimp [r]
          rw [mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num), one_pow, mul_one]
        _ ≤ C * r ^ k := mul_le_mul_of_nonneg_right hle (by positivity)
    · rw [hz k (by omega), norm_zero]
      have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
      positivity
  have hnonneg := (hp.summable_leverenz_of_norm_le hz_bd).2.2.2
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)
  have htsum_eq : ∑' j : ℕ, (‖leverenzPosTerm a z j‖ ^ 2 - ‖leverenzNegTerm a z j‖ ^ 2) =
      ∑ j ∈ Finset.range (N + 1), (‖leverenzPosTerm a z j‖ ^ 2 - ‖leverenzNegTerm a z j‖ ^ 2) := by
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [leverenzPosTerm_eq_zero_of_lt hz (by omega), leverenzNegTerm_eq_zero_of_lt hz (by omega)]
    simp
  rw [htsum_eq] at hnonneg
  refine hnonneg.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [leverenzPosTerm_eq_sum hz j, leverenzNegTerm_eq_sum hz j]

end Forward

/-! ### Converse and Leverenz characterization of $\mathcal{P}$ -/

section Converse

/-- **Converse of Leverenz's theorem.** If `p` is complex differentiable on `Metric.ball (0 : ℂ) 1`
with `p 0 = 1` and satisfies Leverenz's quadratic-form inequality for all test sequences
`z : ℕ → ℂ` with `Tendsto (fun k ↦ ‖z k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 L)` for some `L < 1`, then
`IsNormalizedCaratheodory p`. -/
theorem isNormalizedCaratheodory_of_leverenz_tsum_nonneg {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hlev : ∀ z : ℕ → ℂ, (∃ L : ℝ, L < 1 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L)) →
      0 ≤ ∑' j : ℕ,
        (‖leverenzPosTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
         ‖leverenzNegTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2)) :
    IsNormalizedCaratheodory p := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨hp_diff, fun w hw ↦ ?_⟩, hp0⟩
  by_cases hw0 : w = 0
  · subst hw0
    rw [hp0, one_re]
    exact zero_le_one
  have hw_norm_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hroot : ∃ L : ℝ, L < 1 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖w ^ k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L) := by
    refine ⟨‖w‖, hw_norm_lt, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul hw_norm_pos.le,
      mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
  have hform := hlev (fun k ↦ w ^ k) hroot
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)
  let q : ℂ → ℂ := dslope p 0
  have hq_tsum : ∑' k : ℕ, a (k + 1) * w ^ k = q w := (hasSum_dslope_taylor hp_diff hw).tsum_eq
  have hsub : w * q w = p w - 1 := by
    simpa only [sub_zero, smul_eq_mul, hp0] using sub_smul_dslope p 0 w
  have hpos_eq : ∀ j : ℕ, leverenzPosTerm a (fun k ↦ w ^ k) j = w ^ j * (p w + 1) := fun j ↦ by
    rw [leverenzPosTerm_def, show (fun k : ℕ ↦ a (k + 1) * w ^ (k + 1 + j)) =
        fun k ↦ w ^ (1 + j) * (a (k + 1) * w ^ k) from
        funext fun k ↦ by rw [show k + 1 + j = (1 + j) + k by omega, pow_add]; ring,
      tsum_mul_left, hq_tsum, pow_add, pow_one, mul_assoc w (w ^ j), mul_left_comm w (w ^ j),
      hsub]; ring
  have hneg_eq : ∀ j : ℕ, leverenzNegTerm a (fun k ↦ w ^ k) j = w ^ j * q w := fun j ↦ by
    rw [leverenzNegTerm_def, show (fun k : ℕ ↦ a (k + 1) * w ^ (k + j)) =
        fun k ↦ w ^ j * (a (k + 1) * w ^ k) from funext fun k ↦ by rw [pow_add]; ring,
      tsum_mul_left, hq_tsum]
  have hterm : ∀ j : ℕ,
      ‖leverenzPosTerm a (fun k ↦ w ^ k) j‖ ^ 2 - ‖leverenzNegTerm a (fun k ↦ w ^ k) j‖ ^ 2 =
        (‖w‖ ^ 2) ^ j * (‖p w + 1‖ ^ 2 - ‖q w‖ ^ 2) := fun j ↦ by
    have hpow2 : (‖w‖ ^ j) ^ 2 = (‖w‖ ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
    rw [hpos_eq j, hneg_eq j, norm_mul, norm_mul, norm_pow, mul_pow, mul_pow, hpow2]; ring
  have hw2_lt : ‖w‖ ^ 2 < 1 := by nlinarith
  have hform' : 0 ≤ ∑' j : ℕ,
      (‖leverenzPosTerm a (fun k ↦ w ^ k) j‖ ^ 2 - ‖leverenzNegTerm a (fun k ↦ w ^ k) j‖ ^ 2) :=
    hform
  simp_rw [hterm] at hform'
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sq_nonneg _) hw2_lt] at hform'
  have hdiff_sq : 0 ≤ ‖p w + 1‖ ^ 2 - ‖q w‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hform' (inv_pos.mpr (sub_pos.mpr hw2_lt))
  have hq_le : ‖q w‖ ≤ ‖p w + 1‖ := by
    have hsq : ‖q w‖ ^ 2 ≤ ‖p w + 1‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (q w), norm_nonneg (p w + 1)]
  have hsub_le : ‖p w - 1‖ ≤ ‖p w + 1‖ := by
    rw [← hsub, norm_mul]
    exact (mul_le_mul hw_norm_lt.le hq_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hre_eq : ‖p w + 1‖ ^ 2 - ‖p w - 1‖ ^ 2 = 4 * (p w).re := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]
    ring
  nlinarith [norm_nonneg (p w - 1), norm_nonneg (p w + 1)]

/-- **Leverenz's Hermitian quadratic-form characterization of $\mathcal{P}$.** A holomorphic
function `p` on `Metric.ball (0 : ℂ) 1` with `p 0 = 1` belongs to
`Complex.IsNormalizedCaratheodory` if and only if its Leverenz quadratic form is nonnegative for
every test sequence `z : ℕ → ℂ` with `Tendsto (fun k ↦ ‖z k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 L)` for
some `L < 1`. -/
theorem isNormalizedCaratheodory_iff_leverenz_tsum_nonneg {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1) :
    IsNormalizedCaratheodory p ↔
      ∀ z : ℕ → ℂ, (∃ L : ℝ, L < 1 ∧
        Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L)) →
        0 ≤ ∑' j : ℕ,
          (‖leverenzPosTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
           ‖leverenzNegTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2) :=
  ⟨fun hp _ hz ↦ hp.leverenz_tsum_nonneg hz,
    isNormalizedCaratheodory_of_leverenz_tsum_nonneg hp_diff hp0⟩

/-- **Leverenz's positivity characterization on `Metric.ball (0 : ℂ) 1`.** A holomorphic function
`p` on `Metric.ball (0 : ℂ) 1` with `p 0 = 1` satisfies `0 < (p w).re` throughout
`Metric.ball (0 : ℂ) 1` if and only if its Leverenz quadratic form is nonnegative for every test
sequence `z : ℕ → ℂ` with `Tendsto (fun k ↦ ‖z k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 L)` for some `L < 1`.
-/
theorem forall_re_pos_iff_leverenz_tsum_nonneg {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1) :
    (∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (p w).re) ↔
      ∀ z : ℕ → ℂ, (∃ L : ℝ, L < 1 ∧
        Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L)) →
        0 ≤ ∑' j : ℕ,
          (‖leverenzPosTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
           ‖leverenzNegTerm (fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)) z j‖ ^ 2) := by
  refine Iff.trans ⟨fun hpos ↦ ?_, fun hp w hw ↦ hp.re_pos hw⟩
    (isNormalizedCaratheodory_iff_leverenz_tsum_nonneg hp_diff hp0)
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  exact ⟨⟨hp_diff, fun w hw ↦ (hpos w hw).le⟩, hp0⟩

end Converse

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses

/-- Positive witness: the extremal Cayley–Carathéodory kernel `p_0(z) = (1 + z) / (1 - z)`
satisfies Leverenz's quadratic-form inequality for every root-test sequence. -/
theorem leverenz_tsum_nonneg_cayleyCaratheodoryKernel {z : ℕ → ℂ}
    (hz : ∃ L : ℝ, L < 1 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L)) :
    0 ≤ ∑' j : ℕ,
      (‖leverenzPosTerm
          (fun k ↦ iteratedDeriv k cayleyCaratheodoryKernel 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
       ‖leverenzNegTerm
          (fun k ↦ iteratedDeriv k cayleyCaratheodoryKernel 0 / (k.factorial : ℂ)) z j‖ ^ 2) :=
  isNormalizedCaratheodory_cayleyCaratheodoryKernel.leverenz_tsum_nonneg hz

/-- Negative witness: for `p(w) = 1 + 3 * w`, the finitely supported test sequence
`z k = if k = 0 then 1 else 0` yields a strictly negative Leverenz quadratic form (`-5 < 0`). -/
theorem exists_not_leverenz_nonneg_one_add_three_mul :
    ∃ z : ℕ → ℂ,
      (∃ L : ℝ, L < 1 ∧
        Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L)) ∧
      ∑' j : ℕ,
        (‖leverenzPosTerm
            (fun k ↦ iteratedDeriv k (fun w : ℂ ↦ 1 + 3 * w) 0 / (k.factorial : ℂ)) z j‖ ^ 2 -
         ‖leverenzNegTerm
            (fun k ↦ iteratedDeriv k (fun w : ℂ ↦ 1 + 3 * w) 0 / (k.factorial : ℂ)) z j‖ ^ 2) <
        0 := by
  let z : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  let p : ℂ → ℂ := fun w ↦ 1 + 3 * w
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)
  have hz_root : ∃ L : ℝ, L < 1 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖z k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (𝓝 L) := by
    refine ⟨0, zero_lt_one, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : k ≠ 0 := by omega
    simp [z, hk0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk0))]
  have hz_supp : ∀ k, 0 < k → z k = 0 := fun k hk ↦ by simp [z, hk.ne']
  have ha1 : a 1 = 3 := by
    have hd : HasDerivAt p 3 0 := by
      simpa [p] using ((hasDerivAt_id (0 : ℂ)).const_mul (3 : ℂ)).const_add 1
    simp [a, iteratedDeriv_one, hd.deriv]
  have hpos0 : leverenzPosTerm a z 0 = 2 := by
    rw [leverenzPosTerm_eq_sum hz_supp 0]
    simp [z]
  have hneg0 : leverenzNegTerm a z 0 = 3 := by
    rw [leverenzNegTerm_eq_sum hz_supp 0]
    simp [z, ha1]
  have htsum_eq : ∑' j : ℕ, (‖leverenzPosTerm a z j‖ ^ 2 - ‖leverenzNegTerm a z j‖ ^ 2) = -5 := by
    have hsum : ∑' j : ℕ, (‖leverenzPosTerm a z j‖ ^ 2 - ‖leverenzNegTerm a z j‖ ^ 2) =
        ∑ j ∈ Finset.range 1, (‖leverenzPosTerm a z j‖ ^ 2 - ‖leverenzNegTerm a z j‖ ^ 2) :=
      tsum_eq_sum fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        rw [leverenzPosTerm_eq_zero_of_lt hz_supp (by omega),
          leverenzNegTerm_eq_zero_of_lt hz_supp (by omega)]
        simp
    rw [hsum, Finset.sum_range_one, hpos0, hneg0]
    norm_num
  refine ⟨z, hz_root, ?_⟩
  rw [show (fun k ↦ iteratedDeriv k (fun w : ℂ ↦ 1 + 3 * w) 0 / (k.factorial : ℂ)) = a from rfl,
    htsum_eq]
  norm_num

end Witnesses

end Complex
