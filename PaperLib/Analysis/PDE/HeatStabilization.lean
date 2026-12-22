module

public import PaperLib.Analysis.PDE.HeatBallAverage

import PaperLib.Analysis.Asymptotics.Tauberian.PolynomialSqueeze

/-!
# Pointwise and Uniform Stabilization of the Euclidean Cauchy Heat Potential

On a finite-dimensional real inner product space `E` equipped with its canonical Lebesgue–Haar
measure `volume`, this module establishes the asymptotic stabilization theory of the
Gauss–Weierstrass Cauchy heat potential `TauCeti.heatCauchyPotential` for bounded measurable initial
data in terms of the Euclidean ball-average operator `TauCeti.ballAverage`:

* **Compact spatial propagation and spatial invariance of oscillation**: a scale-invariant spatial
  difference estimate `|u(t, x₁) - u(t, x₂)| ≤ c * M * ‖x₁ - x₂‖ / √t` for `t > 0`, uniform
  stabilization on compact sets whenever `u(t, 0)` stabilizes, and spatial invariance of
  `Filter.liminf` and `Filter.limsup` of `t ↦ u(t, x)` as `t → ∞`.
* **Guarded boundedness and oscillation inequality chains**: explicit `BddAbove`,
  `Filter.IsBoundedUnder`, and `Filter.IsCoboundedUnder` witnesses for `heatCauchyPotential` and
  `ballAverage`, the four-value oscillation inequality chain
  `liminf H_{φ, x} ≤ liminf u(·, x) ≤ limsup u(·, x) ≤ limsup H_{φ, x}`, and for continuous bounded
  radial profiles `φ(y) = φ₀(‖y‖)` on nontrivial `E`, the full six-value chain
  `liminf φ₀ ≤ liminf H_φ ≤ liminf u(·, 0) ≤ limsup u(·, 0) ≤ limsup H_φ ≤ limsup φ₀`.
* **Repnikov–Eidel'man pointwise stabilization and Kamin uniform stabilization**: on nontrivial `E`,
  pointwise convergence `u(t, x) → c` as `t → ∞` is equivalent to
  `ballAverage volume τ φ x → c` as `τ → ∞` (and hence `liminf u(·, x) = limsup u(·, x)` is
  equivalent to `liminf H_{φ, x} = limsup H_{φ, x}`), and uniform convergence
  `⨆ x, |u(t, x) - c| → 0` as `t → ∞` is equivalent to
  `⨆ x, |ballAverage volume τ φ x - c| → 0` as `τ → ∞`.

## Main declarations

* `PDE.bddAbove_range_abs_heatCauchyPotential_sub`,
  `PDE.bddAbove_range_abs_ballAverage_sub`: guarded `BddAbove` witnesses for uniform supremum
  norms of shifted heat potentials and ball averages.
* `PDE.exists_abs_heatCauchyPotential_sub_le_div_sqrt`,
  `PDE.tendstoUniformlyOn_heatCauchyPotential_of_tendsto_zero`,
  `PDE.liminf_and_limsup_heatCauchyPotential_eq_zero`: spatial `O(‖x₁ - x₂‖ / √t)` difference
  estimate, compact spatial propagation of stabilization, and spatial invariance of `liminf` and
  `limsup`.
* `PDE.isBoundedUnder_le_heatCauchyPotential`, `PDE.isBoundedUnder_ge_heatCauchyPotential`,
  `PDE.isCoboundedUnder_le_heatCauchyPotential`,
  `PDE.isCoboundedUnder_ge_heatCauchyPotential`,
  `PDE.isBoundedUnder_le_ballAverage`, `PDE.isBoundedUnder_ge_ballAverage`,
  `PDE.isCoboundedUnder_le_ballAverage`, `PDE.isCoboundedUnder_ge_ballAverage`: guarded
  filter boundedness and coboundedness witnesses at `Filter.atTop`.
* `PDE.oscillation_four_inequalities`, `PDE.oscillation_six_inequalities`,
  `PDE.heatCauchyPotential_liminf_eq_limsup_iff_ballAverage`,
  `PDE.heatCauchyPotential_liminf_lt_limsup_iff_ballAverage`: four-value and radial six-value
  oscillation inequality chains and `liminf`/`limsup` stabilization characterizations.
* `PDE.tendsto_heatCauchyPotential_atTop_iff_ballAverage`,
  `PDE.tendsto_heatCauchyPotential_atTop_zero_iff_ballAverage`: Repnikov–Eidel'man pointwise
  stabilization criterion.
* `PDE.tendsto_iSup_abs_heatCauchyPotential_sub_atTop_iff_ballAverage`,
  `PDE.tendsto_iSup_abs_heatCauchyPotential_atTop_iff_ballAverage`: Kamin uniform stabilization
  criterion.

## References

* Dong-Ho Tsai, *Prescribing Oscillation Behavior of Solutions to the Heat Equation on
  $\mathbb{R}^n$ via the Initial Data and its Average Integral*, arXiv:2103.06448 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace MeasureTheory Metric Module Polynomial Real Set TauCeti
open scoped Convolution Gradient Topology

/-! ### Private algebraic, filter, and integrability helpers -/

private theorem limsup_le_of_forall_pos {f : ℝ → ℝ} {a : ℝ}
    (hc : IsCoboundedUnder (· ≤ ·) atTop f)
    (h : ∀ ε > 0, ∀ᶠ t in atTop, f t ≤ a + ε) :
    Filter.limsup f atTop ≤ a :=
  le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hc (h ε hε)

private theorem le_liminf_of_forall_pos {f : ℝ → ℝ} {a : ℝ}
    (hc : IsCoboundedUnder (· ≥ ·) atTop f)
    (h : ∀ ε > 0, ∀ᶠ t in atTop, a - ε ≤ f t) :
    a ≤ Filter.liminf f atTop :=
  le_of_forall_pos_le_add fun ε hε ↦ sub_le_iff_le_add.mp (Filter.le_liminf_of_le hc (h ε hε))

private theorem limsup_neg_eq_neg_liminf {f : ℝ → ℝ}
    (hb_le : IsBoundedUnder (· ≤ ·) atTop f)
    (hb_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    Filter.limsup (fun t ↦ -f t) atTop = -Filter.liminf f atTop := by
  have hneg_le : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ -f t) := by
    obtain ⟨b, hb⟩ := hb_ge
    refine ⟨-b, ?_⟩
    rw [eventually_map] at hb ⊢
    exact hb.mono fun t ht ↦ neg_le_neg ht
  have hneg_ge : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ -f t) := by
    obtain ⟨b, hb⟩ := hb_le
    refine ⟨-b, ?_⟩
    rw [eventually_map] at hb ⊢
    exact hb.mono fun t ht ↦ neg_le_neg ht
  refine le_antisymm ?_ ?_
  · refine limsup_le_of_forall_pos hneg_ge.isCobounded_le fun ε hε ↦ ?_
    have hlt : Filter.liminf f atTop - ε < Filter.liminf f atTop := by linarith
    exact (eventually_lt_of_lt_liminf hlt hb_ge).mono fun t ht ↦ by linarith
  · rw [neg_le]
    refine le_liminf_of_forall_pos hb_le.isCobounded_ge fun ε hε ↦ ?_
    have hlt : Filter.limsup (fun s ↦ -f s) atTop <
        Filter.limsup (fun s ↦ -f s) atTop + ε := by linarith
    exact (eventually_lt_of_limsup_lt hlt hneg_le).mono fun t ht ↦ by linarith

private theorem exp_step_mul_eq_indicator_closedBall {E : Type*} [NormedAddCommGroup E]
    (ψ : E → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (fun y : E ↦
      (if Real.exp (-1) ≤ Real.exp (-‖y‖ ^ 2 / τ ^ 2) then (1 : ℝ) else 0) * ψ y) =
      (Metric.closedBall (0 : E) τ).indicator ψ := by
  ext y
  have hiff : Real.exp (-1) ≤ Real.exp (-‖y‖ ^ 2 / τ ^ 2) ↔ y ∈ Metric.closedBall (0 : E) τ := by
    rw [Real.exp_le_exp, Metric.mem_closedBall, dist_zero_right,
      le_div_iff₀ (sq_pos_of_pos hτ), neg_one_mul, neg_le_neg_iff,
      sq_le_sq₀ (norm_nonneg y) hτ.le]
  split_ifs with h
  · rw [one_mul, Set.indicator_of_mem (hiff.mp h)]
  · rw [zero_mul, Set.indicator_of_notMem (mt hiff.mpr h)]

section KernelAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gaussian_monomial_eq_heatKernel {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (y : E) :
    (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) * τ ^ Module.finrank ℝ E)⁻¹ *
      (Real.exp (-‖y‖ ^ 2 / τ ^ 2)) ^ (j + 1) =
      (((j + 1 : ℕ) : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        heatKernel (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) y := by
  set n := Module.finrank ℝ E
  set ρ : ℝ := (n : ℝ) / 2
  set a : ℝ := ((j + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  set t : ℝ := τ ^ 2 / (4 * a)
  have ht : 0 < t := by positivity
  have hexp : (Real.exp (-‖y‖ ^ 2 / τ ^ 2)) ^ (j + 1) = Real.exp (-‖y‖ ^ 2 / (4 * t)) := by
    rw [← exp_natCast_mul]
    congr 1
    dsimp only [a, t]
    field_simp [ha.ne', hτ.ne']
  have hprod : a ^ ρ * (4 * Real.pi * t) ^ ρ = Real.pi ^ ρ * τ ^ n := by
    rw [← Real.mul_rpow ha.le (by positivity)]
    have h1 : a * (4 * Real.pi * t) = Real.pi * τ ^ 2 := by
      dsimp only [t]; field_simp [ha.ne']
    have h2 : (τ ^ 2) ^ ρ = τ ^ n := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ.le]
      push_cast
      rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [h1, Real.mul_rpow Real.pi_pos.le (sq_nonneg τ), h2]
  have hconst : (Real.pi ^ ρ * τ ^ n)⁻¹ =
      a ^ (-(n : ℝ) / 2) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
    have hneg : -(n : ℝ) / 2 = -ρ := by dsimp only [ρ]; ring
    rw [hneg, Real.rpow_neg ha.le, Real.rpow_neg (by positivity), ← mul_inv, hprod]
  rw [heatKernel_apply, hexp, hconst, mul_assoc]

end KernelAlgebra

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_heatKernel_one_mul_sub_smul {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x : E) (c : ℝ) :
    Integrable (fun y : E ↦ heatKernel 1 y * φ (x - c • y)) volume := by
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_smul, sub_zero] using
      (integrable_heatKernel (E := E) one_pos).mul_const (φ x)
  · have hsmul_ac : Measure.map (fun y : E ↦ (-c) • y) (volume : Measure E) ≪ volume := by
      rw [Measure.map_addHaar_smul (volume : Measure E) (neg_ne_zero.mpr hc)]
      exact Measure.smul_absolutelyContinuous
    have hqmp_smul : QuasiMeasurePreserving (fun y : E ↦ (-c) • y) (volume : Measure E) volume :=
      ⟨(continuous_const_smul (-c)).aemeasurable, hsmul_ac⟩
    have hmeas_shift : AEStronglyMeasurable (fun y : E ↦ φ (x - c • y)) volume := by
      have heq : (fun y : E ↦ φ (x - c • y)) = fun y ↦ φ (x + (-c) • y) := by
        ext y; rw [neg_smul, sub_eq_add_neg]
      rw [heq]
      exact hφ.comp_quasiMeasurePreserving
        ((measurePreserving_add_left (volume : Measure E) x).quasiMeasurePreserving.comp hqmp_smul)
    refine ((integrable_heatKernel (E := E) one_pos).mul_const M).mono
      ((contDiff_heatKernel (k := 0) (1 : ℝ)).continuous.aestronglyMeasurable.mul hmeas_shift) ?_
    filter_upwards with y
    have hk0 : 0 ≤ heatKernel 1 y := (heatKernel_pos one_pos y).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0,
      Real.norm_of_nonneg (mul_nonneg hk0 hM0)]
    exact mul_le_mul_of_nonneg_left (hM _) hk0

private theorem heatCauchyPotential_comp_add_left (φ : E → ℝ) (a : E) (t : ℝ) (x : E) :
    heatCauchyPotential (fun y ↦ φ (a + y)) t x = heatCauchyPotential φ t (a + x) := by
  rw [heatCauchyPotential_def, heatCauchyPotential_def]
  congr 1; ext y; rw [add_sub_assoc]

private theorem heatCauchyPotential_add_const {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (c t : ℝ) (x : E) :
    heatCauchyPotential (fun y ↦ φ y + c) t x = heatCauchyPotential φ t x + c := by
  rw [heatCauchyPotential_def, heatCauchyPotential_def]
  simp_rw [smul_eq_mul, mul_add]
  rw [integral_add (integrable_heatKernel_one_mul_sub_smul hφ hM0 hM x √t)
    ((integrable_heatKernel (E := E) one_pos).mul_const c),
    integral_mul_const, integral_heatKernel one_pos, one_mul]

private theorem heatCauchyPotential_sub_const {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (c t : ℝ) (x : E) :
    heatCauchyPotential (fun y ↦ φ y - c) t x = heatCauchyPotential φ t x - c := by
  simpa only [sub_eq_add_neg] using heatCauchyPotential_add_const hφ hM0 hM (-c) t x

private theorem abs_heatCauchyPotential_le {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (t : ℝ) (x : E) :
    |heatCauchyPotential φ t x| ≤ M := by
  rw [heatCauchyPotential_def]
  simp_rw [smul_eq_mul]
  calc |∫ y : E, heatKernel 1 y * φ (x - √t • y)|
      ≤ ∫ y : E, |heatKernel 1 y * φ (x - √t • y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : E, heatKernel 1 y * M := by
        refine integral_mono
          (integrable_heatKernel_one_mul_sub_smul hφ hM0 hM x √t).abs
          ((integrable_heatKernel (E := E) one_pos).mul_const M) fun y ↦ ?_
        have hk0 : 0 ≤ heatKernel 1 y := (heatKernel_pos one_pos y).le
        rw [abs_mul, abs_of_nonneg hk0]
        exact mul_le_mul_of_nonneg_left (hM _) hk0
    _ = M := by rw [integral_mul_const, integral_heatKernel one_pos, one_mul]

private theorem integrableOn_ball_of_abs_le {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x : E) (τ : ℝ) :
    IntegrableOn φ (Metric.ball x τ) volume := by
  refine Integrable.mono (integrableOn_const (C := M) measure_ball_lt_top.ne) hφ.restrict ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hM0]
  exact hM y

/-! ### Guarded supremum and filter boundedness lemmas -/

/-- Guarded `BddAbove` witness for the spatial supremum of `|heatCauchyPotential φ t x - c|` under
measurability and uniform boundedness of `φ`. -/
theorem bddAbove_range_abs_heatCauchyPotential_sub {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (t c : ℝ) :
    BddAbove (Set.range fun x : E ↦ |heatCauchyPotential φ t x - c|) := by
  refine ⟨M + |c|, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (abs_heatCauchyPotential_le hφ hM0 hM t x) le_rfl)

/-- Guarded `BddAbove` witness for the spatial supremum of `|ballAverage volume τ φ x - c|` under
measurability and uniform boundedness of `φ`. -/
theorem bddAbove_range_abs_ballAverage_sub {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (τ c : ℝ) :
    BddAbove (Set.range fun x : E ↦ |ballAverage volume τ φ x - c|) := by
  refine ⟨M + |c|, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (abs_ballAverage_le hφ hM0 hM x τ) le_rfl)

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `t ↦ heatCauchyPotential φ t x` is
bounded above at `Filter.atTop`. -/
theorem isBoundedUnder_le_heatCauchyPotential {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ heatCauchyPotential φ t x) :=
  ⟨M, eventually_map.mpr (Filter.Eventually.of_forall fun t ↦
    (le_abs_self _).trans (abs_heatCauchyPotential_le hφ hM0 hM t x))⟩

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `t ↦ heatCauchyPotential φ t x` is
bounded below at `Filter.atTop`. -/
theorem isBoundedUnder_ge_heatCauchyPotential {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun t ↦ heatCauchyPotential φ t x) :=
  ⟨-M, eventually_map.mpr (Filter.Eventually.of_forall fun t ↦
    (abs_le.mp (abs_heatCauchyPotential_le hφ hM0 hM t x)).1)⟩

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `t ↦ heatCauchyPotential φ t x` is
cobounded under `(· ≤ ·)` at `Filter.atTop`. -/
theorem isCoboundedUnder_le_heatCauchyPotential {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ heatCauchyPotential φ t x) :=
  (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM x).isCobounded_le

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `t ↦ heatCauchyPotential φ t x` is
cobounded under `(· ≥ ·)` at `Filter.atTop`. -/
theorem isCoboundedUnder_ge_heatCauchyPotential {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t ↦ heatCauchyPotential φ t x) :=
  (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x).isCobounded_ge

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `τ ↦ ballAverage volume τ φ x` is
bounded above at `Filter.atTop`. -/
theorem isBoundedUnder_le_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun τ ↦ ballAverage volume τ φ x) :=
  ⟨M, eventually_map.mpr (Filter.Eventually.of_forall fun τ ↦
    (le_abs_self _).trans (abs_ballAverage_le hφ hM0 hM x τ))⟩

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `τ ↦ ballAverage volume τ φ x` is
bounded below at `Filter.atTop`. -/
theorem isBoundedUnder_ge_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun τ ↦ ballAverage volume τ φ x) :=
  ⟨-M, eventually_map.mpr (Filter.Eventually.of_forall fun τ ↦
    (abs_le.mp (abs_ballAverage_le hφ hM0 hM x τ)).1)⟩

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `τ ↦ ballAverage volume τ φ x` is
cobounded under `(· ≤ ·)` at `Filter.atTop`. -/
theorem isCoboundedUnder_le_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun τ ↦ ballAverage volume τ φ x) :=
  (isBoundedUnder_ge_ballAverage hφ hM0 hM x).isCobounded_le

/-- For measurable `φ` bounded in absolute value by `M ≥ 0`, `τ ↦ ballAverage volume τ φ x` is
cobounded under `(· ≥ ·)` at `Filter.atTop`. -/
theorem isCoboundedUnder_ge_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun τ ↦ ballAverage volume τ φ x) :=
  (isBoundedUnder_le_ballAverage hφ hM0 hM x).isCobounded_ge

/-! ### Compact spatial propagation and spatial invariance of oscillation -/

/-- **Scale-invariant spatial difference bound for the Cauchy heat potential.** There exists a
dimensional constant `c > 0` depending only on `E` such that for every measurable `φ : E → ℝ`
bounded in absolute value by `M ≥ 0`, every `t > 0`, and all `x₁, x₂ : E`,
`|heatCauchyPotential φ t x₁ - heatCauchyPotential φ t x₂| ≤ c * M * ‖x₁ - x₂‖ / √t`. -/
theorem exists_abs_heatCauchyPotential_sub_le_div_sqrt :
    ∃ c > 0, ∀ {φ : E → ℝ} {M : ℝ},
      AEStronglyMeasurable φ volume → 0 ≤ M → (∀ y, |φ y| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x₁ x₂ : E,
        |heatCauchyPotential φ t x₁ - heatCauchyPotential φ t x₂| ≤
          c * M * ‖x₁ - x₂‖ / √t := by
  obtain ⟨c, hc0, hc⟩ := exists_norm_gradient_heatCauchyPotential_le (E := E)
  refine ⟨c, hc0, fun {φ M} hφ hM0 hM {t} ht x₁ x₂ ↦ ?_⟩
  have hdiff : ∀ x ∈ (Set.univ : Set E), DifferentiableAt ℝ (heatCauchyPotential φ t) x :=
    fun x _ ↦ (hc hφ hM0 hM ht x).1
  have hbound : ∀ x ∈ (Set.univ : Set E),
      ‖fderiv ℝ (heatCauchyPotential φ t) x‖ ≤ c * M / √t := fun x _ ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    exact (hc hφ hM0 hM ht x).2
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (Set.mem_univ x₂) (Set.mem_univ x₁)
  rw [Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by ring)

/-- **Compact spatial propagation of stabilization.** For measurable `φ : E → ℝ` bounded in
absolute value by `M ≥ 0`, if `heatCauchyPotential φ t 0 → c` as `t → ∞`, then
`heatCauchyPotential φ t` converges to the constant `c` uniformly on every compact subset
`K ⊆ E`. -/
theorem tendstoUniformlyOn_heatCauchyPotential_of_tendsto_zero {φ : E → ℝ} {M c : ℝ}
    {K : Set E} (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (hK : IsCompact K)
    (h0 : Filter.Tendsto (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop (nhds c)) :
    TendstoUniformlyOn (fun t x ↦ heatCauchyPotential φ t x) (fun _ ↦ c) Filter.atTop K := by
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_abs_heatCauchyPotential_sub_le_div_sqrt (E := E)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hdec : Tendsto (fun t : ℝ ↦ c₁ * M * R' / √t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0' : ∀ᶠ t in atTop, |heatCauchyPotential φ t 0 - c| < ε / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h0 (ε / 2) (half_pos hε)
  have hdec' : ∀ᶠ t in atTop, c₁ * M * R' / √t < ε / 2 :=
    (tendsto_order.mp hdec).2 (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h0', hdec'] with t ht h0t hdect x hx
  have hxR : ‖x‖ ≤ R' := by
    have hmem := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hdiff := hc₁ hφ hM0 hM ht x 0
  rw [sub_zero] at hdiff
  have hstep : c₁ * M * ‖x‖ / √t ≤ c₁ * M * R' / √t := by gcongr
  rw [Real.dist_eq, abs_sub_comm]
  calc |heatCauchyPotential φ t x - c|
      = |(heatCauchyPotential φ t x - heatCauchyPotential φ t 0) +
          (heatCauchyPotential φ t 0 - c)| := by ring_nf
    _ ≤ |heatCauchyPotential φ t x - heatCauchyPotential φ t 0| +
          |heatCauchyPotential φ t 0 - c| := abs_add_le _ _
    _ ≤ c₁ * M * R' / √t + |heatCauchyPotential φ t 0 - c| :=
        add_le_add (hdiff.trans hstep) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hdect h0t
    _ = ε := add_halves ε

private theorem limsup_heatCauchyPotential_le_zero {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x₁ x₂ : E) :
    Filter.limsup (fun t ↦ heatCauchyPotential φ t x₁) Filter.atTop ≤
      Filter.limsup (fun t ↦ heatCauchyPotential φ t x₂) Filter.atTop := by
  obtain ⟨c₁, _, hc₁⟩ := exists_abs_heatCauchyPotential_sub_le_div_sqrt (E := E)
  have hdec : Tendsto (fun t : ℝ ↦ c₁ * M * ‖x₁ - x₂‖ / √t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  refine limsup_le_of_forall_pos (isCoboundedUnder_le_heatCauchyPotential hφ hM0 hM x₁)
    fun ε hε ↦ ?_
  have hlt : Filter.limsup (fun t ↦ heatCauchyPotential φ t x₂) atTop <
      Filter.limsup (fun t ↦ heatCauchyPotential φ t x₂) atTop + ε / 2 := by linarith
  have hsup := eventually_lt_of_limsup_lt hlt
    (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x₂)
  have hdec' := (tendsto_order.mp hdec).2 (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsup, hdec'] with t ht h2 hd
  have hdiff := (le_abs_self _).trans (hc₁ hφ hM0 hM ht x₁ x₂)
  linarith

/-- **Spatial invariance of asymptotic heat oscillation.** For measurable `φ : E → ℝ` bounded in
absolute value by `M ≥ 0` and every `x : E`, `t ↦ heatCauchyPotential φ t x` has the same
`Filter.liminf` and `Filter.limsup` at `Filter.atTop` as `t ↦ heatCauchyPotential φ t 0`. -/
theorem liminf_and_limsup_heatCauchyPotential_eq_zero {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.liminf (fun t ↦ heatCauchyPotential φ t x) Filter.atTop =
        Filter.liminf (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop ∧
      Filter.limsup (fun t ↦ heatCauchyPotential φ t x) Filter.atTop =
        Filter.limsup (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop := by
  have hsup : Filter.limsup (fun t ↦ heatCauchyPotential φ t x) Filter.atTop =
      Filter.limsup (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop :=
    le_antisymm (limsup_heatCauchyPotential_le_zero hφ hM0 hM x 0)
      (limsup_heatCauchyPotential_le_zero hφ hM0 hM 0 x)
  have hφ_neg : AEStronglyMeasurable (-φ) volume := hφ.neg
  have hM_neg : ∀ y, |(-φ) y| ≤ M := fun y ↦ by simp [hM y]
  have hsup_neg : Filter.limsup (fun t ↦ heatCauchyPotential (-φ) t x) Filter.atTop =
      Filter.limsup (fun t ↦ heatCauchyPotential (-φ) t 0) Filter.atTop :=
    le_antisymm (limsup_heatCauchyPotential_le_zero hφ_neg hM0 hM_neg x 0)
      (limsup_heatCauchyPotential_le_zero hφ_neg hM0 hM_neg 0 x)
  have hneg_eq : ∀ z : E, (fun t ↦ heatCauchyPotential (-φ) t z) =
      fun t ↦ -heatCauchyPotential φ t z := fun z ↦ by
    ext t
    simpa [neg_one_smul] using heatCauchyPotential_smul (-1 : ℝ) φ t z
  rw [hneg_eq x, hneg_eq 0,
    limsup_neg_eq_neg_liminf (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x)
      (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM x),
    limsup_neg_eq_neg_liminf (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM 0)
      (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM 0),
    neg_inj] at hsup_neg
  exact ⟨hsup_neg, hsup⟩

/-! ### Quantitative Fubini tail bounds and the four-value oscillation chain -/

private def gaussBallWeight (z : ℝ) : ℝ :=
  (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
    (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1))

private theorem gaussBallWeight_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ gaussBallWeight (E := E) z := by
  dsimp only [gaussBallWeight]
  have hv : 0 < volume.real (Metric.ball (0 : E) 1) := volume_real_unitBall_pos
  positivity

private theorem integral_Ioi_gaussBallWeight :
    ∫ z in Set.Ioi (0 : ℝ), gaussBallWeight (E := E) z = 1 := by
  dsimp only [gaussBallWeight]
  rw [integral_const_mul]
  exact integral_exp_neg_sq_mul_pow_finrank_add_one (E := E)

private theorem integrableOn_Ioi_gaussBallWeight :
    IntegrableOn (gaussBallWeight (E := E)) (Set.Ioi 0) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_Ioi_gaussBallWeight (E := E)]; exact one_ne_zero)

private theorem tendsto_integral_Ioc_gaussBallWeight_zero :
    Tendsto (fun δ : ℝ ↦ ∫ z in Set.Ioi (0 : ℝ),
      (Set.Ioc 0 δ).indicator (gaussBallWeight (E := E)) z) (𝓝[>] 0) (𝓝 0) := by
  have hmeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      ((Set.Ioc 0 δ).indicator (gaussBallWeight (E := E)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Filter.Eventually.of_forall fun _ ↦
      (integrableOn_Ioi_gaussBallWeight (E := E)).aestronglyMeasurable.indicator measurableSet_Ioc
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖(Set.Ioc 0 δ).indicator (gaussBallWeight (E := E)) z‖ ≤ gaussBallWeight (E := E) z := by
    refine Filter.Eventually.of_forall fun δ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    by_cases h : z ∈ Set.Ioc 0 δ
    · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (gaussBallWeight_nonneg (E := E) hz.out.le)]
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact gaussBallWeight_nonneg (E := E) hz.out.le
  have hlim : ∀ᵐ z ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun δ : ℝ ↦ (Set.Ioc 0 δ).indicator (gaussBallWeight (E := E)) z)
        (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz)] with δ hδ
    exact (Set.indicator_of_notMem
      (fun (h : z ∈ Set.Ioc 0 δ) ↦ (Set.mem_Iio.mp hδ).not_ge h.2)
      (gaussBallWeight (E := E))).symm
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (gaussBallWeight (E := E))
      hmeas hbound (integrableOn_Ioi_gaussBallWeight (E := E)) hlim

private theorem tendsto_mul_integral_Ioc_div_sqrt_zero (C : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ ↦ C * ∫ z in Set.Ioi (0 : ℝ),
      (Set.Ioc 0 (R / √(4 * t))).indicator (gaussBallWeight (E := E)) z) atTop (𝓝 0) := by
  have hδ : Tendsto (fun t : ℝ ↦ R / √(4 * t)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hsq : Tendsto (fun t : ℝ ↦ √(4 * t)) atTop atTop :=
        tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_id)
      exact tendsto_const_nhds.div_atTop hsq
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact Set.mem_Ioi.mpr (div_pos hR (Real.sqrt_pos.mpr (by positivity)))
  have hcomp : Tendsto (fun t : ℝ ↦ ∫ z in Set.Ioi (0 : ℝ),
      (Set.Ioc 0 (R / √(4 * t))).indicator (gaussBallWeight (E := E)) z) atTop (𝓝 0) :=
    (tendsto_integral_Ioc_gaussBallWeight_zero (E := E)).comp hδ
  have hmul := hcomp.const_mul C
  rwa [mul_zero] at hmul

private theorem aestronglyMeasurable_ballAverage_Ioi {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x : E) {c : ℝ} (hc : 0 < c) :
    AEStronglyMeasurable (fun z : ℝ ↦ ballAverage volume (c * z) φ x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  set ψ : E → ℝ := fun y ↦ φ y + M
  have hψ_meas : AEStronglyMeasurable ψ volume := hφ.add aestronglyMeasurable_const
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y ↦ by linarith [(abs_le.mp (hM y)).1]
  have hψ_bound : ∀ y, |ψ y| ≤ 2 * M := fun y ↦ by
    rw [abs_of_nonneg (hψ_nonneg y)]; linarith [(abs_le.mp (hM y)).2]
  set G : ℝ → ℝ := fun τ ↦ if 0 < τ then ∫ y in Metric.ball x τ, ψ y else 0
  have hG_mono : Monotone G := fun τ₁ τ₂ h₁₂ ↦ by
    dsimp only [G]
    split_ifs with h₁ h₂ h₂
    · exact setIntegral_mono_set
        (integrableOn_ball_of_abs_le hψ_meas (by positivity) hψ_bound x τ₂)
        (ae_of_all _ hψ_nonneg) (Filter.Eventually.of_forall (Metric.ball_subset_ball h₁₂))
    · exact absurd (h₁.trans_le h₁₂) h₂
    · exact setIntegral_nonneg measurableSet_ball fun y _ ↦ hψ_nonneg y
    · exact le_rfl
  set F : ℝ → ℝ := fun z ↦
    (((c * z) ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1))⁻¹ * G (c * z)) - M
  have hF_meas : Measurable F :=
    (((((measurable_const.mul measurable_id).pow_const _).mul_const _).inv).mul
      (hG_mono.measurable.comp (measurable_const.mul measurable_id))).sub measurable_const
  refine hF_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hcz : 0 < c * z := mul_pos hc hz
  dsimp only [F, G]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcz h, ← ballAverage_eq_div_of_pos hcz,
    ballAverage_add_const hφ hM0 hM M x hcz, add_sub_cancel_right]

private theorem integrableOn_gaussBallWeight_mul_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x : E) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun z : ℝ ↦ gaussBallWeight (E := E) z * ballAverage volume (√(4 * t) * z) φ x)
      (Set.Ioi 0) volume := by
  have hc : 0 < √(4 * t) := Real.sqrt_pos.mpr (by positivity)
  refine ((integrableOn_Ioi_gaussBallWeight (E := E)).mul_const M).mono
    ((integrableOn_Ioi_gaussBallWeight (E := E)).aestronglyMeasurable.mul
      (aestronglyMeasurable_ballAverage_Ioi hφ hM0 hM x hc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hw0 : 0 ≤ gaussBallWeight (E := E) z := gaussBallWeight_nonneg (E := E) hz.out.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0,
    Real.norm_of_nonneg (mul_nonneg hw0 hM0)]
  exact mul_le_mul_of_nonneg_left (abs_ballAverage_le hφ hM0 hM x _) hw0

private theorem heatCauchyPotential_le_of_ballAverage_le {φ : E → ℝ} {M R b t : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    {x : E} (hb : ∀ τ ≥ R, ballAverage volume τ φ x ≤ b) (ht : 0 < t) :
    heatCauchyPotential φ t x ≤
      b + (M + |b|) * ∫ z in Set.Ioi (0 : ℝ),
        (Set.Ioc 0 (R / √(4 * t))).indicator (gaussBallWeight (E := E)) z := by
  have hc : 0 < √(4 * t) := Real.sqrt_pos.mpr (by positivity)
  have hrepr : heatCauchyPotential φ t x =
      ∫ z in Set.Ioi (0 : ℝ),
        gaussBallWeight (E := E) z * ballAverage volume (√(4 * t) * z) φ x := by
    rw [heatCauchyPotential_eq_integral_ballAverage hφ hM0 hM ht x, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
      dsimp only [gaussBallWeight]; ring
  have hind_int : IntegrableOn
      (fun z : ℝ ↦ gaussBallWeight (E := E) z * b +
        (M + |b|) * (Set.Ioc 0 (R / √(4 * t))).indicator (gaussBallWeight (E := E)) z)
      (Set.Ioi 0) volume :=
    ((integrableOn_Ioi_gaussBallWeight (E := E)).mul_const b).add
      (((integrableOn_Ioi_gaussBallWeight (E := E)).indicator measurableSet_Ioc).const_mul
        (M + |b|))
  rw [hrepr]
  refine (setIntegral_mono_on (integrableOn_gaussBallWeight_mul_ballAverage hφ hM0 hM x ht)
    hind_int measurableSet_Ioi fun z hz ↦ ?_).trans_eq ?_
  · have hz0 : 0 < z := Set.mem_Ioi.mp hz
    have hw0 : 0 ≤ gaussBallWeight (E := E) z := gaussBallWeight_nonneg (E := E) hz0.le
    by_cases hzR : z ≤ R / √(4 * t)
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hz0, hzR⟩)]
      have havg_le : ballAverage volume (√(4 * t) * z) φ x ≤ b + (M + |b|) := by
        have h1 := (le_abs_self _).trans (abs_ballAverage_le hφ hM0 hM x (√(4 * t) * z))
        have h2 := neg_abs_le b
        linarith
      calc gaussBallWeight (E := E) z * ballAverage volume (√(4 * t) * z) φ x
          ≤ gaussBallWeight (E := E) z * (b + (M + |b|)) :=
            mul_le_mul_of_nonneg_left havg_le hw0
        _ = gaussBallWeight (E := E) z * b + (M + |b|) * gaussBallWeight (E := E) z := by ring
    · rw [Set.indicator_of_notMem fun (h : z ∈ Set.Ioc 0 (R / √(4 * t))) ↦ hzR h.2,
        mul_zero, add_zero]
      have hcz : R ≤ √(4 * t) * z := ((div_lt_iff₀' hc).mp (not_le.mp hzR)).le
      exact mul_le_mul_of_nonneg_left (hb _ hcz) hw0
  · rw [integral_add ((integrableOn_Ioi_gaussBallWeight (E := E)).mul_const b)
      (((integrableOn_Ioi_gaussBallWeight (E := E)).indicator measurableSet_Ioc).const_mul
        (M + |b|)),
      integral_mul_const, integral_Ioi_gaussBallWeight (E := E), one_mul, integral_const_mul]

private theorem abs_heatCauchyPotential_le_of_abs_ballAverage_le {φ : E → ℝ} {M R B t : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    {x : E} (hB0 : 0 ≤ B) (hB : ∀ τ ≥ R, |ballAverage volume τ φ x| ≤ B) (ht : 0 < t) :
    |heatCauchyPotential φ t x| ≤
      B + (M + B) * ∫ z in Set.Ioi (0 : ℝ),
        (Set.Ioc 0 (R / √(4 * t))).indicator (gaussBallWeight (E := E)) z := by
  rw [abs_le]
  have hB_abs : |B| = B := abs_of_nonneg hB0
  constructor
  · have hφ_neg : AEStronglyMeasurable (-φ) volume := hφ.neg
    have hM_neg : ∀ y, |(-φ) y| ≤ M := fun y ↦ by simp [hM y]
    have hupper := heatCauchyPotential_le_of_ballAverage_le hφ_neg hM0 hM_neg
      (b := B) (x := x)
      (fun τ hτ ↦ by rw [ballAverage_neg]; linarith [(abs_le.mp (hB τ hτ)).1]) ht
    have hneg_pot : heatCauchyPotential (-φ) t x = -heatCauchyPotential φ t x := by
      simpa [neg_one_smul] using heatCauchyPotential_smul (-1 : ℝ) φ t x
    rw [hneg_pot, hB_abs] at hupper
    linarith
  · have hupper := heatCauchyPotential_le_of_ballAverage_le hφ hM0 hM
      (b := B) (x := x) (fun τ hτ ↦ (abs_le.mp (hB τ hτ)).2) ht
    rwa [hB_abs] at hupper

private theorem limsup_heatCauchyPotential_le_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.limsup (fun t ↦ heatCauchyPotential φ t x) Filter.atTop ≤
      Filter.limsup (fun τ ↦ ballAverage volume τ φ x) Filter.atTop := by
  set q := Filter.limsup (fun τ ↦ ballAverage volume τ φ x) Filter.atTop
  refine limsup_le_of_forall_pos (isCoboundedUnder_le_heatCauchyPotential hφ hM0 hM x)
    fun ε hε ↦ ?_
  have hlt : q < q + ε / 2 := by linarith
  have hev := eventually_lt_of_limsup_lt hlt (isBoundedUnder_le_ballAverage hφ hM0 hM x)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_bound : ∀ τ ≥ R, ballAverage volume τ φ x ≤ q + ε / 2 :=
    fun τ hτ ↦ (hR₀ τ ((le_max_left R₀ 1).trans hτ)).le
  have herr_tend := tendsto_mul_integral_Ioc_div_sqrt_zero (E := E) (M + |q + ε / 2|) hR_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_order.mp herr_tend).2 (ε / 2) (half_pos hε)] with t ht herr
  have hle := heatCauchyPotential_le_of_ballAverage_le hφ hM0 hM hR_bound ht
  linarith

/-- **Four-value oscillation inequality chain.** For measurable `φ : E → ℝ` bounded in absolute
value by `M ≥ 0` and every `x : E`,
`liminf H_{φ, x} ≤ liminf u(·, x) ≤ limsup u(·, x) ≤ limsup H_{φ, x}` at `Filter.atTop`. -/
theorem oscillation_four_inequalities {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.liminf (fun τ ↦ ballAverage volume τ φ x) Filter.atTop ≤
        Filter.liminf (fun t ↦ heatCauchyPotential φ t x) Filter.atTop ∧
      Filter.liminf (fun t ↦ heatCauchyPotential φ t x) Filter.atTop ≤
        Filter.limsup (fun t ↦ heatCauchyPotential φ t x) Filter.atTop ∧
      Filter.limsup (fun t ↦ heatCauchyPotential φ t x) Filter.atTop ≤
        Filter.limsup (fun τ ↦ ballAverage volume τ φ x) Filter.atTop := by
  have hright := limsup_heatCauchyPotential_le_ballAverage hφ hM0 hM x
  have hmid := Filter.liminf_le_limsup
    (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x)
    (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM x)
  have hφ_neg : AEStronglyMeasurable (-φ) volume := hφ.neg
  have hM_neg : ∀ y, |(-φ) y| ≤ M := fun y ↦ by simp [hM y]
  have hneg := limsup_heatCauchyPotential_le_ballAverage hφ_neg hM0 hM_neg x
  have hneg_u : (fun t ↦ heatCauchyPotential (-φ) t x) =
      fun t ↦ -heatCauchyPotential φ t x := by
    ext t; simpa [neg_one_smul] using heatCauchyPotential_smul (-1 : ℝ) φ t x
  have hneg_b : (fun τ ↦ ballAverage volume τ (-φ) x) =
      fun τ ↦ -ballAverage volume τ φ x := by
    ext τ; exact ballAverage_neg τ φ x
  rw [hneg_u, hneg_b,
    limsup_neg_eq_neg_liminf (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x)
      (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM x),
    limsup_neg_eq_neg_liminf (isBoundedUnder_le_ballAverage hφ hM0 hM x)
      (isBoundedUnder_ge_ballAverage hφ hM0 hM x),
    neg_le_neg_iff] at hneg
  exact ⟨hneg, hmid, hright⟩

private theorem integrable_gaussian_poly_mul {ψ : E → ℝ} {M τ : ℝ}
    (hψ : AEStronglyMeasurable ψ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |ψ y| ≤ M)
    (hτ : 0 < τ) (P : ℝ[X]) :
    Integrable (fun y : E ↦
      (Real.exp (-‖y‖ ^ 2 / τ ^ 2) * P.eval (Real.exp (-‖y‖ ^ 2 / τ ^ 2))) * ψ y) volume := by
  set n := Module.finrank ℝ E
  set ρ : ℝ := (n : ℝ) / 2
  set K : ℝ := Real.pi ^ ρ * τ ^ n
  have hK : 0 < K := by positivity
  have hsum_eq : ∀ y : E,
      (Real.exp (-‖y‖ ^ 2 / τ ^ 2) * P.eval (Real.exp (-‖y‖ ^ 2 / τ ^ 2))) * ψ y =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        K * P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-(n : ℝ) / 2)) *
          (heatKernel (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) y * ψ y) := fun y ↦ by
    rw [P.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set u := Real.exp (-‖y‖ ^ 2 / τ ^ 2)
    have hu : u * (P.coeff j * u ^ j) * ψ y =
        P.coeff j * K * (K⁻¹ * u ^ (j + 1)) * ψ y := by
      rw [pow_succ']
      field_simp [hK.ne']
    rw [hu, gaussian_monomial_eq_heatKernel hτ j y]
    ring
  refine (integrable_finsetSum _ fun j _ ↦ ?_).congr (ae_of_all _ fun y ↦ (hsum_eq y).symm)
  set t : ℝ := τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))
  have ht : 0 < t := by positivity
  have hint_j : Integrable (fun y : E ↦ heatKernel t y * ψ y) volume := by
    refine ((integrable_heatKernel (E := E) ht).mul_const M).mono
      ((contDiff_heatKernel (k := 0) t).continuous.aestronglyMeasurable.mul hψ) ?_
    filter_upwards with y
    have hk0 : 0 ≤ heatKernel t y := (heatKernel_pos ht y).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0, Real.norm_of_nonneg (mul_nonneg hk0 hM0)]
    exact mul_le_mul_of_nonneg_left (hM y) hk0
  exact hint_j.const_mul _

private theorem integral_gaussian_poly_eq_sum_heatCauchyPotential {φ : E → ℝ} {M τ : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x : E) (hτ : 0 < τ) (P : ℝ[X]) :
    (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) * τ ^ Module.finrank ℝ E)⁻¹ *
      (∫ y : E, (Real.exp (-‖y‖ ^ 2 / τ ^ 2) * P.eval (Real.exp (-‖y‖ ^ 2 / τ ^ 2))) *
        (φ (x + y) + M)) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-((Module.finrank ℝ E : ℝ) / 2))) *
          (heatCauchyPotential φ (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) x + M) := by
  set n := Module.finrank ℝ E
  set ρ : ℝ := (n : ℝ) / 2
  set K : ℝ := Real.pi ^ ρ * τ ^ n
  set ψ : E → ℝ := fun y ↦ φ (x + y) + M
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (hφ.comp_quasiMeasurePreserving
      (measurePreserving_add_left (volume : Measure E) x).quasiMeasurePreserving).add
      aestronglyMeasurable_const
  have hψ_bound : ∀ y, |ψ y| ≤ 2 * M := fun y ↦ by
    have h1 := hM (x + y)
    rw [abs_le] at h1 ⊢
    exact ⟨by linarith, by linarith⟩
  have hint_j : ∀ j : ℕ, Integrable (fun y : E ↦
      P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
        (heatKernel (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) y * ψ y)) volume := fun j ↦ by
    set t : ℝ := τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))
    have ht : 0 < t := by positivity
    refine (((integrable_heatKernel (E := E) ht).mul_const (2 * M)).mono
      ((contDiff_heatKernel (k := 0) t).continuous.aestronglyMeasurable.mul hψ_meas) ?_).const_mul _
    filter_upwards with y
    have hk0 : 0 ≤ heatKernel t y := (heatKernel_pos ht y).le
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hk0,
      Real.norm_of_nonneg (mul_nonneg hk0 (by positivity))]
    exact mul_le_mul_of_nonneg_left (hψ_bound y) hk0
  have hcongr : ∀ y : E,
      K⁻¹ * ((Real.exp (-‖y‖ ^ 2 / τ ^ 2) * P.eval (Real.exp (-‖y‖ ^ 2 / τ ^ 2))) * ψ y) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
          (heatKernel (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) y * ψ y) := fun y ↦ by
    rw [P.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set u := Real.exp (-‖y‖ ^ 2 / τ ^ 2)
    have hu : K⁻¹ * (u * (P.coeff j * u ^ j) * ψ y) =
        P.coeff j * (K⁻¹ * u ^ (j + 1)) * ψ y := by
      rw [pow_succ']; ring
    rw [hu, gaussian_monomial_eq_heatKernel hτ j y]
    have hneg : -(n : ℝ) / 2 = -ρ := by dsimp only [ρ]; ring
    rw [hneg]; ring
  rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hcongr),
    integral_finsetSum _ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set t : ℝ := τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))
  have ht : 0 < t := by positivity
  rw [integral_const_mul]
  congr 1
  have hconv : ∫ y : E, heatKernel t y * ψ y = heatCauchyPotential ψ t 0 := by
    rw [heatCauchyPotential_eq_convolution ψ ht 0, convolution_def]
    simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub]
    rw [← integral_neg_eq_self (fun y : E ↦ heatKernel t y * ψ (-y)) volume]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [heatKernel_neg, neg_neg]
  rw [hconv]
  have hshift_meas : AEStronglyMeasurable (fun y : E ↦ φ (x + y)) volume :=
    hφ.comp_quasiMeasurePreserving
      (measurePreserving_add_left (volume : Measure E) x).quasiMeasurePreserving
  have hshift_bound : ∀ y, |φ (x + y)| ≤ M := fun y ↦ hM (x + y)
  dsimp only [ψ]
  rw [heatCauchyPotential_add_const hshift_meas hM0 hshift_bound M t 0,
    heatCauchyPotential_comp_add_left φ x t 0, add_zero]

end Basic

/-! ### Karamata polynomial bounds, stabilization theorems, and the six-value radial chain -/

section Nontrivial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private theorem integral_exp_step_eq_ballAverage {ψ : E → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) * τ ^ Module.finrank ℝ E)⁻¹ *
      (∫ y : E, (if Real.exp (-1) ≤ Real.exp (-‖y‖ ^ 2 / τ ^ 2) then (1 : ℝ) else 0) * ψ y) =
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1))⁻¹ * ballAverage volume τ ψ 0 := by
  have hae_ball : (Metric.ball (0 : E) τ : Set E) =ᵐ[volume] Metric.closedBall (0 : E) τ := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
    · rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
        measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
  rw [exp_step_mul_eq_indicator_closedBall ψ hτ, integral_indicator measurableSet_closedBall,
    ← setIntegral_congr_set hae_ball]
  have hvol_pos : 0 < τ ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1) :=
    mul_pos (pow_pos hτ _) volume_real_unitBall_pos
  have hint_eq : ∫ y in Metric.ball (0 : E) τ, ψ y =
      (τ ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1)) *
        ballAverage volume τ ψ 0 := by
    rw [ballAverage_eq_div_of_pos hτ, ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
  rw [hint_eq, ← volume_real_unitBall_div_pi_rpow (E := E)]
  have hp : Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hτn : τ ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hτ.ne'
  field_simp [hp, hτn]

private theorem ballAverage_le_of_upper_poly {φ : E → ℝ} {M τ B T η : ℝ} {N : ℕ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (P : ℝ[X])
    (hP_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, (if Real.exp (-1) ≤ u then (1 : ℝ) else 0) ≤ u * P.eval u)
    (hP_sum : P.sum (fun j c ↦ c * (((j + 1 : ℕ) : ℝ) ^ (-((Module.finrank ℝ E : ℝ) / 2)))) ≤
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1))⁻¹ + η)
    (hdeg : P.natDegree ≤ N) (hT : 0 < T) (x : E)
    (hB : ∀ t ≥ T, |heatCauchyPotential φ t x| ≤ B)
    (hτ_ge : max 1 (2 * √(((N + 1 : ℕ) : ℝ) * T)) ≤ τ) :
    (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1))⁻¹ * ballAverage volume τ φ x ≤
      η * M + (∑ j ∈ Finset.range (P.natDegree + 1),
        |P.coeff j| * (((j + 1 : ℕ) : ℝ) ^ (-((Module.finrank ℝ E : ℝ) / 2)))) * B := by
  set n := Module.finrank ℝ E
  set ρ : ℝ := (n : ℝ) / 2
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hτ_ge)
  have hP_eq := P.sum_over_range
    (f := fun j c ↦ c * (((j + 1 : ℕ) : ℝ) ^ (-ρ))) (fun j ↦ zero_mul _)
  rw [hP_eq] at hP_sum
  set ψ : E → ℝ := fun y ↦ φ (x + y) + M
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (hφ.comp_quasiMeasurePreserving
      (measurePreserving_add_left (volume : Measure E) x).quasiMeasurePreserving).add
      aestronglyMeasurable_const
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y ↦ by linarith [(abs_le.mp (hM (x + y))).1]
  have hψ_bound : ∀ y, |ψ y| ≤ 2 * M := fun y ↦ by
    rw [abs_of_nonneg (hψ_nonneg y)]; linarith [(abs_le.mp (hM (x + y))).2]
  have hstep_int : Integrable (fun y : E ↦
      (if Real.exp (-1) ≤ Real.exp (-‖y‖ ^ 2 / τ ^ 2) then (1 : ℝ) else 0) * ψ y) volume := by
    rw [exp_step_mul_eq_indicator_closedBall ψ hτ,
      integrable_indicator_iff measurableSet_closedBall]
    refine Integrable.mono (integrableOn_const (C := 2 * M) measure_closedBall_lt_top.ne)
      hψ_meas.restrict ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact hψ_bound y
  have hu_mem : ∀ y : E, Real.exp (-‖y‖ ^ 2 / τ ^ 2) ∈ Set.Icc (0 : ℝ) 1 := fun y ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg τ))⟩
  have hup_int := mul_le_mul_of_nonneg_left
    (integral_mono hstep_int
      (integrable_gaussian_poly_mul hψ_meas (by positivity) hψ_bound hτ P)
      fun y ↦ mul_le_mul_of_nonneg_right (hP_le _ (hu_mem y)) (hψ_nonneg y))
    (by positivity : 0 ≤ (Real.pi ^ ρ * τ ^ n)⁻¹)
  have hlhs_eq : (Real.pi ^ ρ * τ ^ n)⁻¹ *
      (∫ y : E, (if Real.exp (-1) ≤ Real.exp (-‖y‖ ^ 2 / τ ^ 2) then (1 : ℝ) else 0) * ψ y) =
      (Real.Gamma (ρ + 1))⁻¹ * (ballAverage volume τ φ x + M) := by
    rw [integral_exp_step_eq_ballAverage hτ]
    have hshift_meas : AEStronglyMeasurable (fun y : E ↦ φ (x + y)) volume :=
      hφ.comp_quasiMeasurePreserving
        (measurePreserving_add_left (volume : Measure E) x).quasiMeasurePreserving
    dsimp only [ψ]
    rw [ballAverage_add_const hshift_meas hM0 (fun y ↦ hM (x + y)) M 0 hτ,
      ballAverage_comp_add_left φ x 0 τ, add_zero]
  rw [hlhs_eq, integral_gaussian_poly_eq_sum_heatCauchyPotential hφ hM0 hM x hτ P] at hup_int
  have hsum_split : (∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
        (heatCauchyPotential φ (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) x + M)) =
      (∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ))) * M +
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
          heatCauchyPotential φ (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_split] at hup_int
  have hrem_le : ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
        heatCauchyPotential φ (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) x ≤
      (∑ j ∈ Finset.range (P.natDegree + 1),
        |P.coeff j| * (((j + 1 : ℕ) : ℝ) ^ (-ρ))) * B := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjN : j ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hdeg
    have ht_ge : T ≤ τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ)) := by
      have hτ2 : 2 * √(((N + 1 : ℕ) : ℝ) * T) ≤ τ := (le_max_right _ _).trans hτ_ge
      have hsq : 4 * (((N + 1 : ℕ) : ℝ) * T) ≤ τ ^ 2 := by
        calc 4 * (((N + 1 : ℕ) : ℝ) * T)
            = (2 * √(((N + 1 : ℕ) : ℝ) * T)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          _ ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) hτ2 2
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
        by exact_mod_cast Nat.add_le_add_right hjN 1
      rw [le_div_iff₀ (by positivity)]
      calc T * (4 * ((j + 1 : ℕ) : ℝ))
          ≤ T * (4 * ((N + 1 : ℕ) : ℝ)) := by gcongr
        _ = 4 * (((N + 1 : ℕ) : ℝ) * T) := by ring
        _ ≤ τ ^ 2 := hsq
    have hrpow : 0 ≤ (((j + 1 : ℕ) : ℝ) ^ (-ρ)) := by positivity
    calc P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
          heatCauchyPotential φ (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) x
        ≤ |P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
            heatCauchyPotential φ (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) x| := le_abs_self _
      _ = |P.coeff j| * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) *
            |heatCauchyPotential φ (τ ^ 2 / (4 * ((j + 1 : ℕ) : ℝ))) x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hrpow]
      _ ≤ |P.coeff j| * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) * B :=
          mul_le_mul_of_nonneg_left (hB _ ht_ge) (by positivity)
  have h1 := hup_int.trans (add_le_add (mul_le_mul_of_nonneg_right hP_sum hM0) hrem_le)
  linarith

private theorem exists_karamata_threshold {φ : E → ℝ} {M ε : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (hε : 0 < ε) :
    ∃ (N : ℕ) (B : ℝ), 0 < B ∧
      ∀ {T : ℝ}, 0 < T → ∀ x : E,
        (∀ t ≥ T, |heatCauchyPotential φ t x| ≤ B) →
        ∀ τ ≥ max 1 (2 * √(((N + 1 : ℕ) : ℝ) * T)),
          |ballAverage volume τ φ x| ≤ ε / 2 := by
  set n := Module.finrank ℝ E
  set ρ : ℝ := (n : ℝ) / 2
  have hρ : 0 ≤ ρ := by positivity
  set Γ₁ := Real.Gamma (ρ + 1)
  have hΓ₁ : 0 < Γ₁ := Real.Gamma_pos_of_pos (by positivity)
  set η : ℝ := ε / (4 * Γ₁ * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨P, hP_le, hP_sum⟩ := Asymptotics.exists_polynomial_ge_exp_step_div hρ hη
  set N : ℕ := P.natDegree
  set C : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (((j + 1 : ℕ) : ℝ) ^ (-ρ))
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  set B : ℝ := ε / (4 * Γ₁ * (C + 1))
  have hB_pos : 0 < B := by positivity
  refine ⟨N, B, hB_pos, fun {T} hT x hB τ hτ_ge ↦ ?_⟩
  have hup := ballAverage_le_of_upper_poly hφ hM0 hM P hP_le hP_sum le_rfl hT x hB hτ_ge
  have hφ_neg : AEStronglyMeasurable (-φ) volume := hφ.neg
  have hM_neg : ∀ y, |(-φ) y| ≤ M := fun y ↦ by simp [hM y]
  have hB_neg : ∀ t ≥ T, |heatCauchyPotential (-φ) t x| ≤ B := fun t ht ↦ by
    have hneg_pot : heatCauchyPotential (-φ) t x = -heatCauchyPotential φ t x := by
      simpa [neg_one_smul] using heatCauchyPotential_smul (-1 : ℝ) φ t x
    rw [hneg_pot, abs_neg]
    exact hB t ht
  have hlow := ballAverage_le_of_upper_poly hφ_neg hM0 hM_neg P hP_le hP_sum le_rfl hT x hB_neg
    hτ_ge
  rw [ballAverage_neg, mul_neg] at hlow
  have habs : |Γ₁⁻¹ * ballAverage volume τ φ x| ≤ η * M + C * B :=
    abs_le.mpr ⟨by linarith, hup⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ₁)] at habs
  have hmul := mul_le_mul_of_nonneg_left habs hΓ₁.le
  rw [← mul_assoc, mul_inv_cancel₀ hΓ₁.ne', one_mul, mul_add] at hmul
  have hηM : Γ₁ * (η * M) ≤ ε / 4 := by
    have hle : M ≤ M + 1 := by linarith
    calc Γ₁ * (η * M) ≤ Γ₁ * (η * (M + 1)) := by gcongr
      _ = ε / 4 := by dsimp only [η]; field_simp [hΓ₁.ne']
  have hCB : Γ₁ * (C * B) ≤ ε / 4 := by
    have hle : C ≤ C + 1 := by linarith
    calc Γ₁ * (C * B) ≤ Γ₁ * ((C + 1) * B) := by gcongr
      _ = ε / 4 := by dsimp only [B]; field_simp [hΓ₁.ne']
  linarith

/-- **Repnikov–Eidel'man pointwise stabilization theorem (zero limit).** On a nontrivial
finite-dimensional real inner product space `E`, for measurable `φ : E → ℝ` bounded in absolute
value by `M ≥ 0` and every `x : E`, `heatCauchyPotential φ t x → 0` as `t → ∞` if and only if
`ballAverage volume τ φ x → 0` as `τ → ∞`. -/
theorem tendsto_heatCauchyPotential_atTop_zero_iff_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.Tendsto (fun t ↦ heatCauchyPotential φ t x) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun τ ↦ ballAverage volume τ φ x) Filter.atTop (nhds 0) := by
  constructor
  · intro hu
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, B, hB_pos, hkar⟩ := exists_karamata_threshold hφ hM0 hM hε
    have hu_ev : ∀ᶠ t in atTop, |heatCauchyPotential φ t x| ≤ B := by
      filter_upwards [Metric.tendsto_nhds.mp hu B hB_pos] with t ht
      rw [Real.dist_eq, sub_zero] at ht
      exact ht.le
    rw [Filter.eventually_atTop] at hu_ev
    obtain ⟨T₀, hT₀⟩ := hu_ev
    set T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
    have hT_bound : ∀ t ≥ T, |heatCauchyPotential φ t x| ≤ B :=
      fun t ht ↦ hT₀ t ((le_max_left T₀ 1).trans ht)
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (2 * √(((N + 1 : ℕ) : ℝ) * T)), fun τ hτ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hkar hT_pos x hT_bound τ hτ).trans_lt (half_lt_self hε)
  · intro hb
    have hlim := oscillation_four_inequalities hφ hM0 hM x
    rw [hb.liminf_eq, hb.limsup_eq] at hlim
    exact tendsto_of_le_liminf_of_limsup_le hlim.1 hlim.2.2
      (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x)
      (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM x)

/-- **Repnikov–Eidel'man pointwise stabilization theorem.** On a nontrivial finite-dimensional real
inner product space `E`, for measurable `φ : E → ℝ` bounded in absolute value by `M ≥ 0`, every
point `x : E`, and every `c : ℝ`, `heatCauchyPotential φ t x → c` as `t → ∞` if and only if
`ballAverage volume τ φ x → c` as `τ → ∞`. -/
theorem tendsto_heatCauchyPotential_atTop_iff_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    (x : E) (c : ℝ) :
    Filter.Tendsto (fun t ↦ heatCauchyPotential φ t x) Filter.atTop (nhds c) ↔
      Filter.Tendsto (fun τ ↦ ballAverage volume τ φ x) Filter.atTop (nhds c) := by
  set ψ : E → ℝ := fun y ↦ φ y - c
  have hψ_meas : AEStronglyMeasurable ψ volume := hφ.sub aestronglyMeasurable_const
  have hMc0 : 0 ≤ M + |c| := by positivity
  have hψ_bound : ∀ y, |ψ y| ≤ M + |c| := fun y ↦
    (abs_sub _ _).trans (add_le_add (hM y) le_rfl)
  have hu_eq : (fun t ↦ heatCauchyPotential ψ t x) = fun t ↦ heatCauchyPotential φ t x - c := by
    ext t; exact heatCauchyPotential_sub_const hφ hM0 hM c t x
  have hb_eq : (fun τ ↦ ballAverage volume τ ψ x) =ᶠ[atTop]
      fun τ ↦ ballAverage volume τ φ x - c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact ballAverage_sub_const hφ hM0 hM c x hτ
  have h0 := tendsto_heatCauchyPotential_atTop_zero_iff_ballAverage hψ_meas hMc0 hψ_bound x
  rw [hu_eq, tendsto_congr' hb_eq, tendsto_sub_nhds_zero_iff, tendsto_sub_nhds_zero_iff] at h0
  exact h0

/-- **Kamin uniform stabilization theorem (zero limit).** On a nontrivial finite-dimensional real
inner product space `E`, for measurable `φ : E → ℝ` bounded in absolute value by `M ≥ 0`,
`⨆ x : E, |heatCauchyPotential φ t x| → 0` as `t → ∞` if and only if
`⨆ x : E, |ballAverage volume τ φ x| → 0` as `τ → ∞`. -/
theorem tendsto_iSup_abs_heatCauchyPotential_atTop_iff_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) :
    Filter.Tendsto (fun t ↦ ⨆ x : E, |heatCauchyPotential φ t x|) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun τ ↦ ⨆ x : E, |ballAverage volume τ φ x|) Filter.atTop (nhds 0) := by
  constructor
  · intro hu
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, B, hB_pos, hkar⟩ := exists_karamata_threshold hφ hM0 hM hε
    have hu_ev : ∀ᶠ t in atTop, (⨆ x : E, |heatCauchyPotential φ t x|) ≤ B := by
      filter_upwards [(tendsto_order.mp hu).2 B hB_pos] with t ht using ht.le
    rw [Filter.eventually_atTop] at hu_ev
    obtain ⟨T₀, hT₀⟩ := hu_ev
    set T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
    have hT_bound : ∀ x : E, ∀ t ≥ T, |heatCauchyPotential φ t x| ≤ B := fun x t ht ↦ by
      have hb_range := bddAbove_range_abs_heatCauchyPotential_sub hφ hM0 hM t 0
      simp only [sub_zero] at hb_range
      exact (le_ciSup hb_range x).trans (hT₀ t ((le_max_left T₀ 1).trans ht))
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (2 * √(((N + 1 : ℕ) : ℝ) * T)), fun τ hτ ↦ ?_⟩
    have hsup_nonneg : 0 ≤ ⨆ x : E, |ballAverage volume τ φ x| := by
      have hb_range := bddAbove_range_abs_ballAverage_sub hφ hM0 hM τ 0
      simp only [sub_zero] at hb_range
      exact (abs_nonneg _).trans (le_ciSup hb_range (0 : E))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    exact (ciSup_le fun x ↦ hkar hT_pos x (hT_bound x) τ hτ).trans_lt (half_lt_self hε)
  · intro hb
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hb_ev : ∀ᶠ τ in atTop, (⨆ x : E, |ballAverage volume τ φ x|) ≤ ε / 4 := by
      filter_upwards [(tendsto_order.mp hb).2 (ε / 4) (by positivity)] with τ hτ using hτ.le
    rw [Filter.eventually_atTop] at hb_ev
    obtain ⟨R₀, hR₀⟩ := hb_ev
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hR_bound : ∀ x : E, ∀ τ ≥ R, |ballAverage volume τ φ x| ≤ ε / 4 := fun x τ hτ ↦ by
      have hb_range := bddAbove_range_abs_ballAverage_sub hφ hM0 hM τ 0
      simp only [sub_zero] at hb_range
      exact (le_ciSup hb_range x).trans (hR₀ τ ((le_max_left R₀ 1).trans hτ))
    have herr_tend := tendsto_mul_integral_Ioc_div_sqrt_zero (E := E) (M + ε / 4) hR_pos
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_order.mp herr_tend).2 (ε / 4) (by positivity)] with t ht herr
    have hsup_nonneg : 0 ≤ ⨆ x : E, |heatCauchyPotential φ t x| := by
      have hb_range := bddAbove_range_abs_heatCauchyPotential_sub hφ hM0 hM t 0
      simp only [sub_zero] at hb_range
      exact (abs_nonneg _).trans (le_ciSup hb_range (0 : E))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    have hsup_le : (⨆ x : E, |heatCauchyPotential φ t x|) ≤ ε / 2 := by
      refine ciSup_le fun x ↦ ?_
      have hle := abs_heatCauchyPotential_le_of_abs_ballAverage_le hφ hM0 hM
        (by positivity : 0 ≤ ε / 4) (hR_bound x) ht
      linarith
    linarith

/-- **Kamin uniform stabilization theorem.** On a nontrivial finite-dimensional real inner product
space `E`, for measurable `φ : E → ℝ` bounded in absolute value by `M ≥ 0` and every `c : ℝ`,
`⨆ x : E, |heatCauchyPotential φ t x - c| → 0` as `t → ∞` if and only if
`⨆ x : E, |ballAverage volume τ φ x - c| → 0` as `τ → ∞`. -/
theorem tendsto_iSup_abs_heatCauchyPotential_sub_atTop_iff_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (c : ℝ) :
    Filter.Tendsto (fun t ↦ ⨆ x : E, |heatCauchyPotential φ t x - c|) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun τ ↦ ⨆ x : E, |ballAverage volume τ φ x - c|) Filter.atTop (nhds 0) := by
  set ψ : E → ℝ := fun y ↦ φ y - c
  have hψ_meas : AEStronglyMeasurable ψ volume := hφ.sub aestronglyMeasurable_const
  have hM'0 : 0 ≤ M + |c| := by positivity
  have hψ_bound : ∀ y, |ψ y| ≤ M + |c| := fun y ↦
    (abs_sub _ _).trans (add_le_add (hM y) le_rfl)
  have hu_eq : (fun t ↦ ⨆ x : E, |heatCauchyPotential ψ t x|) =
      fun t ↦ ⨆ x : E, |heatCauchyPotential φ t x - c| := by
    ext t
    exact iSup_congr fun x ↦ by rw [heatCauchyPotential_sub_const hφ hM0 hM c t x]
  have hb_eq : (fun τ ↦ ⨆ x : E, |ballAverage volume τ ψ x|) =ᶠ[atTop]
      fun τ ↦ ⨆ x : E, |ballAverage volume τ φ x - c| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact iSup_congr fun x ↦ by rw [ballAverage_sub_const hφ hM0 hM c x hτ]
  have h0 := tendsto_iSup_abs_heatCauchyPotential_atTop_iff_ballAverage hψ_meas hM'0 hψ_bound
  rwa [hu_eq, tendsto_congr' hb_eq] at h0

/-- **Stabilization equivalence via `liminf` and `limsup`.** On a nontrivial finite-dimensional real
inner product space `E`, for measurable `φ : E → ℝ` bounded in absolute value by `M ≥ 0` and every
`x : E`, `liminf u(·, x) = limsup u(·, x)` at `Filter.atTop` if and only if
`liminf H_{φ, x} = limsup H_{φ, x}` at `Filter.atTop`. -/
theorem heatCauchyPotential_liminf_eq_limsup_iff_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.liminf (fun t ↦ heatCauchyPotential φ t x) Filter.atTop =
        Filter.limsup (fun t ↦ heatCauchyPotential φ t x) Filter.atTop ↔
      Filter.liminf (fun τ ↦ ballAverage volume τ φ x) Filter.atTop =
        Filter.limsup (fun τ ↦ ballAverage volume τ φ x) Filter.atTop := by
  constructor
  · intro heq
    have hu : Tendsto (fun t ↦ heatCauchyPotential φ t x) atTop
        (𝓝 (Filter.limsup (fun t ↦ heatCauchyPotential φ t x) atTop)) :=
      tendsto_of_liminf_eq_limsup heq rfl
        (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x)
        (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM x)
    have hb := (tendsto_heatCauchyPotential_atTop_iff_ballAverage hφ hM0 hM x _).mp hu
    exact hb.liminf_eq.trans hb.limsup_eq.symm
  · intro heq
    have h4 := oscillation_four_inequalities hφ hM0 hM x
    linarith [h4.1, h4.2.1, h4.2.2]

/-- **Strict non-stabilization equivalence via `liminf` and `limsup`.** On a nontrivial
finite-dimensional real inner product space `E`, for measurable `φ : E → ℝ` bounded in absolute
value by `M ≥ 0` and every `x : E`, `liminf u(·, x) < limsup u(·, x)` at `Filter.atTop` if and only
if `liminf H_{φ, x} < limsup H_{φ, x}` at `Filter.atTop`. -/
theorem heatCauchyPotential_liminf_lt_limsup_iff_ballAverage {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (x : E) :
    Filter.liminf (fun t ↦ heatCauchyPotential φ t x) Filter.atTop <
        Filter.limsup (fun t ↦ heatCauchyPotential φ t x) Filter.atTop ↔
      Filter.liminf (fun τ ↦ ballAverage volume τ φ x) Filter.atTop <
        Filter.limsup (fun τ ↦ ballAverage volume τ φ x) Filter.atTop := by
  have hu_le := Filter.liminf_le_limsup
    (isBoundedUnder_le_heatCauchyPotential hφ hM0 hM x)
    (isBoundedUnder_ge_heatCauchyPotential hφ hM0 hM x)
  have hb_le := Filter.liminf_le_limsup
    (isBoundedUnder_le_ballAverage hφ hM0 hM x)
    (isBoundedUnder_ge_ballAverage hφ hM0 hM x)
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right hu_le, and_iff_right hb_le]
  exact not_congr (heatCauchyPotential_liminf_eq_limsup_iff_ballAverage hφ hM0 hM x)

private theorem limsup_ballAverage_norm_zero_le {φ₀ : ℝ → ℝ} {M : ℝ}
    (hφ₀ : ContinuousOn φ₀ (Set.Ici 0)) (hM0 : 0 ≤ M) (hM : ∀ r ≥ 0, |φ₀ r| ≤ M) :
    Filter.limsup (fun τ ↦ ballAverage volume τ (fun y : E ↦ φ₀ ‖y‖) 0) Filter.atTop ≤
      Filter.limsup φ₀ Filter.atTop := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  set φ : E → ℝ := fun y ↦ φ₀ ‖y‖
  have hφ_cont : Continuous φ := hφ₀.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  have hφ_bound : ∀ y : E, |φ y| ≤ M := fun y ↦ hM ‖y‖ (norm_nonneg y)
  have hφ₀_le : IsBoundedUnder (· ≤ ·) atTop φ₀ :=
    ⟨M, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦
      (le_abs_self _).trans (hM r hr))⟩
  set s := Filter.limsup φ₀ Filter.atTop
  refine limsup_le_of_forall_pos
    (isCoboundedUnder_le_ballAverage hφ_cont.aestronglyMeasurable hM0 hφ_bound 0)
    fun ε hε ↦ ?_
  have hlt : s < s + ε / 2 := by linarith
  have hev := eventually_lt_of_limsup_lt hlt hφ₀_le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_bound : ∀ r ≥ R, φ₀ r ≤ s + ε / 2 :=
    fun r hr ↦ (hR₀ r ((le_max_left R₀ 1).trans hr)).le
  have hpow_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ((n : ℝ) * ∫ r in a..b, r ^ (n - 1)) = b ^ n - a ^ n := fun a b _ _ ↦ by
    have hderiv : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ x ^ n)
        ((n : ℝ) * r ^ (n - 1)) r := fun r _ ↦ hasDerivAt_pow n r
    have hint : IntervalIntegrable (fun r : ℝ ↦ (n : ℝ) * r ^ (n - 1)) volume a b :=
      ((continuous_pow (n - 1)).const_mul (n : ℝ)).intervalIntegrable a b
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have herr_tend : Tendsto (fun τ : ℝ ↦ (M - (s + ε / 2)) * (R / τ) ^ n) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun τ : ℝ ↦ R / τ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpow : Tendsto (fun τ : ℝ ↦ (R / τ) ^ n) atTop (𝓝 0) := by
      simpa only [zero_pow hn_pos.ne'] using hdiv.pow n
    have hmul := hpow.const_mul (M - (s + ε / 2))
    rwa [mul_zero] at hmul
  filter_upwards [eventually_gt_atTop R,
    (tendsto_order.mp herr_tend).2 (ε / 2) (half_pos hε)] with τ hτR herr
  have hτ_pos : 0 < τ := hR_pos.trans hτR
  rw [ballAverage_norm_zero_eq hφ₀ hτ_pos]
  set g : ℝ → ℝ := fun r ↦ φ₀ r * r ^ (n - 1)
  have hg_cont : ContinuousOn g (Set.Ici 0) := hφ₀.mul (continuous_pow (n - 1)).continuousOn
  have hg_0R : IntervalIntegrable g volume 0 R :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hR_pos.le]; exact Set.Icc_subset_Ici_self))
      |>.intervalIntegrable
  have hg_Rτ : IntervalIntegrable g volume R τ :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hτR.le]; exact fun r hr ↦ hR_pos.le.trans hr.1))
      |>.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hg_0R hg_Rτ]
  have h1 : ∫ r in (0 : ℝ)..R, g r ≤ ∫ r in (0 : ℝ)..R, M * r ^ (n - 1) := by
    refine intervalIntegral.integral_mono_on hR_pos.le hg_0R
      (((continuous_pow (n - 1)).const_mul M).intervalIntegrable 0 R) fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM r hr.1)) (pow_nonneg hr.1 _)
  have h2 : ∫ r in R..τ, g r ≤ ∫ r in R..τ, (s + ε / 2) * r ^ (n - 1) := by
    refine intervalIntegral.integral_mono_on hτR.le hg_Rτ
      (((continuous_pow (n - 1)).const_mul (s + ε / 2)).intervalIntegrable R τ) fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_right (hR_bound r hr.1) (pow_nonneg (hR_pos.le.trans hr.1) _)
  have hsum_le : ((n : ℝ) / τ ^ n) * ((∫ r in (0 : ℝ)..R, g r) + (∫ r in R..τ, g r)) ≤
      (s + ε / 2) + (M - (s + ε / 2)) * (R / τ) ^ n := by
    have hcoeff : 0 ≤ (n : ℝ) / τ ^ n := by positivity
    calc ((n : ℝ) / τ ^ n) * ((∫ r in (0 : ℝ)..R, g r) + (∫ r in R..τ, g r))
        ≤ ((n : ℝ) / τ ^ n) *
            ((∫ r in (0 : ℝ)..R, M * r ^ (n - 1)) +
              (∫ r in R..τ, (s + ε / 2) * r ^ (n - 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcoeff
      _ = (M * ((n : ℝ) * ∫ r in (0 : ℝ)..R, r ^ (n - 1)) +
            (s + ε / 2) * ((n : ℝ) * ∫ r in R..τ, r ^ (n - 1))) / τ ^ n := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          ring
      _ = (M * (R ^ n - 0 ^ n) + (s + ε / 2) * (τ ^ n - R ^ n)) / τ ^ n := by
          rw [hpow_int 0 R le_rfl hR_pos.le, hpow_int R τ hR_pos.le hτR.le]
      _ = (s + ε / 2) + (M - (s + ε / 2)) * (R / τ) ^ n := by
          rw [zero_pow hn_pos.ne', sub_zero, div_pow]
          have hτn : τ ^ n ≠ 0 := pow_ne_zero n hτ_pos.ne'
          field_simp [hτn]; ring
  linarith

/-- **Six-value radial oscillation inequality chain.** On a nontrivial finite-dimensional real inner
product space `E`, for `φ₀ : ℝ → ℝ` continuous and bounded in absolute value by `M ≥ 0` on
`[0, ∞)` and `φ(y) = φ₀(‖y‖)`,
`liminf φ₀ ≤ liminf H_φ ≤ liminf u(·, 0) ≤ limsup u(·, 0) ≤ limsup H_φ ≤ limsup φ₀` at
`Filter.atTop`. -/
theorem oscillation_six_inequalities {φ₀ : ℝ → ℝ} {M : ℝ}
    (hφ₀ : ContinuousOn φ₀ (Set.Ici 0)) (hM0 : 0 ≤ M) (hM : ∀ r ≥ 0, |φ₀ r| ≤ M) :
    let φ : E → ℝ := fun y ↦ φ₀ ‖y‖
    Filter.liminf φ₀ Filter.atTop ≤
        Filter.liminf (fun τ ↦ ballAverage volume τ φ 0) Filter.atTop ∧
      Filter.liminf (fun τ ↦ ballAverage volume τ φ 0) Filter.atTop ≤
        Filter.liminf (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop ∧
      Filter.liminf (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop ≤
        Filter.limsup (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop ∧
      Filter.limsup (fun t ↦ heatCauchyPotential φ t 0) Filter.atTop ≤
        Filter.limsup (fun τ ↦ ballAverage volume τ φ 0) Filter.atTop ∧
      Filter.limsup (fun τ ↦ ballAverage volume τ φ 0) Filter.atTop ≤
        Filter.limsup φ₀ Filter.atTop := by
  intro φ
  have hφ_cont : Continuous φ := hφ₀.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  have hφ_bound : ∀ y : E, |φ y| ≤ M := fun y ↦ hM ‖y‖ (norm_nonneg y)
  have h4 := oscillation_four_inequalities hφ_cont.aestronglyMeasurable hM0 hφ_bound 0
  have hsup_outer := limsup_ballAverage_norm_zero_le (E := E) hφ₀ hM0 hM
  have hφ₀_le : IsBoundedUnder (· ≤ ·) atTop φ₀ :=
    ⟨M, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦
      (le_abs_self _).trans (hM r hr))⟩
  have hφ₀_ge : IsBoundedUnder (· ≥ ·) atTop φ₀ :=
    ⟨-M, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦
      (abs_le.mp (hM r hr)).1)⟩
  have hneg_outer := limsup_ballAverage_norm_zero_le (E := E) hφ₀.neg hM0
    (fun r hr ↦ by simp [hM r hr])
  have hneg_b : (fun τ ↦ ballAverage volume τ (fun y : E ↦ (-φ₀) ‖y‖) 0) =
      fun τ ↦ -ballAverage volume τ φ 0 := by
    ext τ
    exact ballAverage_neg τ φ 0
  have hneg_φ₀ : (-φ₀) = fun r ↦ -φ₀ r := rfl
  rw [hneg_b, hneg_φ₀,
    limsup_neg_eq_neg_liminf
      (isBoundedUnder_le_ballAverage hφ_cont.aestronglyMeasurable hM0 hφ_bound 0)
      (isBoundedUnder_ge_ballAverage hφ_cont.aestronglyMeasurable hM0 hφ_bound 0),
    limsup_neg_eq_neg_liminf hφ₀_le hφ₀_ge,
    neg_le_neg_iff] at hneg_outer
  exact ⟨hneg_outer, h4.1, h4.2.1, h4.2.2, hsup_outer⟩

end Nontrivial

end PDE
