module

public import PaperLib.Analysis.Complex.BohrPhenomenon.SubordinationMajorant
public import PaperLib.Analysis.UnivalentFunctions.MaMindaDistortion

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Ma–Minda Bohr Tail Majorant Inequalities and Unique Bohr Equation Roots

Develops the general Bohr-majorant analytic infrastructure for Ma–Minda convex and starlike
classes on `Metric.ball (0 : ℂ) 1` under standard Lean axioms:

1. **General analytic Bohr-tail properties**:
   continuity (`Complex.continuousOn_bohrTailSum_one`) and strict monotonicity
   (`Complex.strictMonoOn_bohrTailSum_one`) of `r ↦ bohrTailSum f 1 r` on `[0, R)`, together
   with the radial point bound `‖f z‖ ≤ bohrTailSum f 1 r`
   (`IsNormalizedAnalytic.norm_le_bohrTailSum_one`).
2. **Ma–Minda coefficient majorants**:
   - Convex tail majorant (Lemma 3.5 / Arora–Vinayak 2025):
     `Complex.IsMaMindaConvex.bohrTailSum_one_le_maMindaConvexExtremal`.
   - Starlike tail majorant (via `dslope` subordination):
     `Complex.IsMaMindaStarlike.bohrTailSum_one_le_maMindaStarlikeExtremal`.
3. **Second Taylor coefficients, quadratic lower bounds, and unique Bohr-equation roots**:
   exact formulas `taylorCoeffZero_two_maMindaConvexExtremal` (`Φ'(0) / 2`) and
   `taylorCoeffZero_two_maMindaStarlikeExtremal` (`Φ'(0)`), strict quadratic lower bounds
   `bohrTailSum_maMindaConvexExtremal_ge_add` and `bohrTailSum_maMindaStarlikeExtremal_ge_add`,
   and unique root existence `existsUnique_bohrTailSum_maMindaConvexExtremal_eq` and
   `existsUnique_bohrTailSum_maMindaStarlikeExtremal_eq` for every `c ∈ (0, 1]`.

## References

* Molla Basir Ahamed, Taimur Rahman, *Bohr inequality and Bohr-Rogosinski inequality for
  $K$-Quasiconformal harmonic mappings*, arXiv:2508.00012 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Continuity, strict monotonicity, and pointwise bound for `bohrTailSum f 1` -/

section TailProperties

/-- Continuity of the shifted Bohr majorant `r ↦ bohrTailSum f 1 r` on `[0, R)` whenever `f` is
holomorphic on `Metric.ball (0 : ℂ) R`. -/
theorem continuousOn_bohrTailSum_one {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    ContinuousOn (bohrTailSum f 1) (Set.Ico (0 : ℝ) R) := by
  intro r₀ hr₀
  let ρ : ℝ := (r₀ + R) / 2
  have hρ_gt : r₀ < ρ := by dsimp [ρ]; linarith [hr₀.2]
  have hρ_nn : 0 ≤ ρ := hr₀.1.trans hρ_gt.le
  have hρ_lt : ρ < R := by dsimp [ρ]; linarith [hr₀.2]
  have hs_ρ : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ * ρ ^ (n + 1)) :=
    summable_bohrTailSum_of_ball hf 1 hρ_nn hρ_lt
  have hcont_Icc : ContinuousOn (fun r : ℝ ↦
      ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) (Set.Icc (0 : ℝ) ρ) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ * ρ ^ (n + 1))
      (fun n ↦ by fun_prop) hs_ρ fun n r hr ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 (n + 1)))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 (n + 1)) (norm_nonneg _)
  have hmem : Set.Icc (0 : ℝ) ρ ∈ 𝓝[Set.Ico (0 : ℝ) R] r₀ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ico (0 : ℝ) R) (Iio_mem_nhds hρ_gt))
      fun r hr ↦ ⟨hr.1.1, hr.2.le⟩
  exact ((hcont_Icc r₀ ⟨hr₀.1, hρ_gt.le⟩).mono_of_mem_nhdsWithin hmem).congr
    (fun r _ ↦ bohrTailSum_apply f 1 r) (bohrTailSum_apply f 1 r₀)

/-- Strict monotonicity of `r ↦ bohrTailSum f 1 r` on `[0, R)` whenever `f` is holomorphic on
`Metric.ball (0 : ℂ) R` and has at least one nonzero Taylor coefficient of degree `≥ 1`. -/
theorem strictMonoOn_bohrTailSum_one {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hne : ∃ n : ℕ, 1 ≤ n ∧ taylorCoeffZero f n ≠ 0) :
    StrictMonoOn (bohrTailSum f 1) (Set.Ico (0 : ℝ) R) := by
  obtain ⟨k, hk1, hk_ne⟩ := hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  intro r₁ hr₁ r₂ hr₂ hlt
  have hs₁ := summable_bohrTailSum_of_ball hf 1 hr₁.1 hr₁.2
  have hs₂ := summable_bohrTailSum_of_ball hf 1 hr₂.1 hr₂.2
  simp only [bohrTailSum_apply]
  refine hs₁.tsum_lt_tsum (i := m) (fun n ↦ ?_) ?_ hs₂
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hlt.le (n + 1)) (norm_nonneg _)
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hr₁.1 (Nat.succ_ne_zero m))
      (norm_pos_iff.mpr hk_ne)

/-- Pointwise radial bound for normalized analytic functions: if `IsNormalizedAnalytic f`,
`0 ≤ r < 1`, and `‖z‖ ≤ r`, then `‖f z‖ ≤ bohrTailSum f 1 r`. -/
theorem IsNormalizedAnalytic.norm_le_bohrTailSum_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ bohrTailSum f 1 r := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr1)
  have hs_full := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz_ball
  have hfz_eq : f z - ∑ i ∈ Finset.range 1, taylorCoeffZero f i * z ^ i = f z := by
    simp [taylorCoeffZero_zero, hf.map_zero]
  have hs_tail : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ (n + 1)) (f z) := by
    rw [← hfz_eq]; exact (hasSum_nat_add_iff' 1).mpr hs_full
  have hs_r := summable_bohrTailSum_of_ball hf.differentiableOn 1 hr0 hr1
  have hle_pt : ∀ n : ℕ, ‖taylorCoeffZero f (n + 1) * z ^ (n + 1)‖ ≤
      ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1) := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz (n + 1)) (norm_nonneg _)
  have hs_norm : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1) * z ^ (n + 1)‖) :=
    hs_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_pt
  rw [← hs_tail.tsum_eq, bohrTailSum_apply]
  exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hle_pt hs_r)

end TailProperties

/-! ### Ma–Minda convex and starlike Bohr tail majorant theorems -/

section MaMindaTailMajorants

/-- **Lemma 3.5 (Arora–Vinayak 2025):** for every Ma–Minda function `Φ`, every
`f ∈ IsMaMindaConvex Φ`, and every `r ∈ [0, 1/3]`,
`bohrTailSum f 1 r ≤ bohrTailSum (maMindaConvexExtremal Φ) 1 r`. -/
theorem IsMaMindaConvex.bohrTailSum_one_le_maMindaConvexExtremal {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaConvex Φ f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum f 1 r ≤ bohrTailSum (maMindaConvexExtremal Φ) 1 r :=
  (hf.deriv_isSubordinate_deriv_maMindaConvexExtremal hΦ).bohrTailSum_one_le_of_deriv
    hf.isNormalizedAnalytic.differentiableOn
    hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn hr

private lemma taylorCoeffZero_succ_eq_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (n : ℕ) : taylorCoeffZero f (n + 1) = taylorCoeffZero (dslope f 0) n := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = 0 then (0 : ℂ) else taylorCoeffZero (dslope f 0) (k - 1)) *
        z ^ k) (f z) := by
    intro z hz
    have hd := (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn_dslope hz).mul_left z
    have hmul : HasSum (fun n : ℕ ↦ taylorCoeffZero (dslope f 0) n * z ^ (n + 1)) (f z) := by
      rw [hf.eq_mul_dslope z]
      refine hd.congr_fun fun n ↦ ?_
      rw [pow_succ']; ring
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa using hmul
  simpa using taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

private lemma bohrTailSum_one_eq_mul_bohrMajorantSum_dslope {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (r : ℝ) :
    bohrTailSum f 1 r = r * bohrMajorantSum (dslope f 0) r := by
  rw [bohrTailSum_apply, bohrMajorantSum_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffZero_succ_eq_dslope hf n, pow_succ']; ring

/-- **Ma–Minda starlike Bohr tail majorant:** for every Ma–Minda function `Φ`, every
`f ∈ IsMaMindaStarlike Φ`, and every `r ∈ [0, 1/3]`,
`bohrTailSum f 1 r ≤ bohrTailSum (maMindaStarlikeExtremal Φ) 1 r`. -/
theorem IsMaMindaStarlike.bohrTailSum_one_le_maMindaStarlikeExtremal {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaStarlike Φ f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum f 1 r ≤ bohrTailSum (maMindaStarlikeExtremal Φ) 1 r := by
  have hk_norm := hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic
  rw [bohrTailSum_one_eq_mul_bohrMajorantSum_dslope hf.isNormalizedAnalytic r,
    bohrTailSum_one_eq_mul_bohrMajorantSum_dslope hk_norm r]
  refine mul_le_mul_of_nonneg_left ?_ hr.1
  exact (hf.dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ).bohrMajorantSum_le
    hf.isNormalizedAnalytic.differentiableOn_dslope hk_norm.differentiableOn_dslope hr

end MaMindaTailMajorants

/-! ### Second Taylor coefficients, lower bounds, and unique Bohr-equation roots -/

section UniqueBohrRoots

private lemma hasDerivAt_cexp_maMindaLogKernel_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    HasDerivAt (fun z : ℂ ↦ Complex.exp (maMindaLogKernel Φ z)) (deriv Φ 0) 0 := by
  have hq : HasDerivAt (maMindaLogKernel Φ) (deriv Φ 0) 0 := by
    simpa [dslope_same] using hΦ.hasDerivAt_maMindaLogKernel (mem_ball_self one_pos)
  simpa [maMindaLogKernel_zero] using hq.cexp

/-- The second Taylor coefficient of `maMindaConvexExtremal Φ` at `0` equals `deriv Φ 0 / 2`. -/
theorem IsMaMindaFunction.taylorCoeffZero_two_maMindaConvexExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    taylorCoeffZero (maMindaConvexExtremal Φ) 2 = deriv Φ 0 / 2 := by
  rw [taylorCoeffZero_def]
  have hev : deriv (maMindaConvexExtremal Φ) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ Complex.exp (maMindaLogKernel Φ z) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun z hz ↦ (hΦ.hasDerivAt_maMindaConvexExtremal hz).deriv
  have hd2 : iteratedDeriv 2 (maMindaConvexExtremal Φ) 0 = deriv Φ 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq,
      (hasDerivAt_cexp_maMindaLogKernel_zero hΦ).deriv]
  rw [hd2]; norm_num

/-- The second Taylor coefficient of `maMindaStarlikeExtremal Φ` at `0` equals `deriv Φ 0`. -/
theorem IsMaMindaFunction.taylorCoeffZero_two_maMindaStarlikeExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    taylorCoeffZero (maMindaStarlikeExtremal Φ) 2 = deriv Φ 0 := by
  rw [taylorCoeffZero_def]
  have hev : deriv (maMindaStarlikeExtremal Φ) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ Complex.exp (maMindaLogKernel Φ z) * Φ z :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun z hz ↦ (hΦ.hasDerivAt_maMindaStarlikeExtremal hz).deriv
  have hΦ0 : HasDerivAt Φ (deriv Φ 0) 0 :=
    (hΦ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hprod := (hasDerivAt_cexp_maMindaLogKernel_zero hΦ).fun_mul hΦ0
  rw [maMindaLogKernel_zero, Complex.exp_zero, hΦ.map_zero, mul_one, one_mul] at hprod
  have hd2 : iteratedDeriv 2 (maMindaStarlikeExtremal Φ) 0 = 2 * deriv Φ 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq, hprod.deriv]; ring
  rw [hd2]; norm_num

private lemma bohrTailSum_one_ge_linear_add_quadratic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    r + ‖taylorCoeffZero f 2‖ * r ^ 2 ≤ bohrTailSum f 1 r := by
  have hs := summable_bohrTailSum_of_ball hf.differentiableOn 1 hr.1 hr.2
  rw [bohrTailSum_apply]
  have hsum_pair : (∑ i ∈ ({0, 1} : Finset ℕ), ‖taylorCoeffZero f (i + 1)‖ * r ^ (i + 1)) ≤
      ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1) :=
    hs.sum_le_tsum {0, 1} fun n _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 (n + 1))
  have h01 : ∑ i ∈ ({0, 1} : Finset ℕ), ‖taylorCoeffZero f (i + 1)‖ * r ^ (i + 1) =
      r + ‖taylorCoeffZero f 2‖ * r ^ 2 := by
    rw [Finset.sum_pair (by decide)]
    simp [taylorCoeffZero_one, hf.deriv_zero]
  exact h01 ▸ hsum_pair

/-- Quadratic lower bound on `[0, 1)` for `bohrTailSum (maMindaConvexExtremal Φ) 1`:
`r + (‖deriv Φ 0‖ / 2) * r ^ 2 ≤ bohrTailSum (maMindaConvexExtremal Φ) 1 r`. -/
theorem IsMaMindaFunction.bohrTailSum_maMindaConvexExtremal_ge_add {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    r + (‖deriv Φ 0‖ / 2) * r ^ 2 ≤ bohrTailSum (maMindaConvexExtremal Φ) 1 r := by
  have hge := bohrTailSum_one_ge_linear_add_quadratic
    hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic hr
  rwa [hΦ.taylorCoeffZero_two_maMindaConvexExtremal, norm_div, Complex.norm_ofNat] at hge

/-- Quadratic lower bound on `[0, 1)` for `bohrTailSum (maMindaStarlikeExtremal Φ) 1`:
`r + ‖deriv Φ 0‖ * r ^ 2 ≤ bohrTailSum (maMindaStarlikeExtremal Φ) 1 r`. -/
theorem IsMaMindaFunction.bohrTailSum_maMindaStarlikeExtremal_ge_add {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    r + ‖deriv Φ 0‖ * r ^ 2 ≤ bohrTailSum (maMindaStarlikeExtremal Φ) 1 r := by
  have hge := bohrTailSum_one_ge_linear_add_quadratic
    hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic hr
  rwa [hΦ.taylorCoeffZero_two_maMindaStarlikeExtremal] at hge

private lemma existsUnique_bohrTailSum_one_eq_of_ge {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hf2 : taylorCoeffZero f 2 ≠ 0) {δ : ℝ}
    (hge : ∀ r ∈ Set.Ico (0 : ℝ) 1, r + δ * r ^ 2 ≤ bohrTailSum f 1 r)
    (hδ : 0 < δ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ bohrTailSum f 1 r = c := by
  have hcont : ContinuousOn (bohrTailSum f 1) (Set.Ico (0 : ℝ) 1) :=
    continuousOn_bohrTailSum_one hf.differentiableOn
  have hmono : StrictMonoOn (bohrTailSum f 1) (Set.Ico (0 : ℝ) 1) :=
    strictMonoOn_bohrTailSum_one hf.differentiableOn ⟨2, by decide, hf2⟩
  have hlim : Tendsto (fun r : ℝ ↦ r + δ * r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (1 + δ)) := by
    have hc : Continuous (fun r : ℝ ↦ r + δ * r ^ 2) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨r₁, hr₁_mem, hr₁_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      (hlim.eventually (lt_mem_nhds (by linarith : c < 1 + δ)))).exists
  have hFr₁_gt : c < bohrTailSum f 1 r₁ :=
    hr₁_gt.trans_le (hge r₁ ⟨hr₁_mem.1.le, hr₁_mem.2⟩)
  have hF0 : bohrTailSum f 1 0 = 0 := bohrTailSum_zero_right f le_rfl
  have hc_mem : c ∈ Set.Icc (bohrTailSum f 1 0) (bohrTailSum f 1 r₁) := by
    rw [hF0]; exact ⟨hc0.le, hFr₁_gt.le⟩
  obtain ⟨r, hr_Icc, hFr⟩ := intermediate_value_Icc hr₁_mem.1.le
    (hcont.mono (Set.Icc_subset_Ico_right hr₁_mem.2)) hc_mem
  have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 fun h0 ↦ by
    rw [← h0, hF0] at hFr; exact hc0.ne' hFr.symm
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr_Icc.2.trans_lt hr₁_mem.2⟩
  refine ⟨r, ⟨hr_mem, hFr⟩, fun r' ⟨hr'_mem, hFr'⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hr'_mem.1.le, hr'_mem.2⟩ ⟨hr_mem.1.le, hr_mem.2⟩ (hFr'.trans hFr.symm)

/-- **Unique Bohr-equation root for `maMindaConvexExtremal Φ`:** for every Ma–Minda function
`Φ` and every target value `c ∈ (0, 1]`, there exists a unique `r ∈ (0, 1)` such that
`bohrTailSum (maMindaConvexExtremal Φ) 1 r = c`. -/
theorem IsMaMindaFunction.existsUnique_bohrTailSum_maMindaConvexExtremal_eq {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ bohrTailSum (maMindaConvexExtremal Φ) 1 r = c :=
  existsUnique_bohrTailSum_one_eq_of_ge
    hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic
    (by
      rw [hΦ.taylorCoeffZero_two_maMindaConvexExtremal]
      exact div_ne_zero hΦ.deriv_zero_ne_zero (by norm_num))
    (fun _ hr ↦ hΦ.bohrTailSum_maMindaConvexExtremal_ge_add hr)
    (half_pos (norm_pos_iff.mpr hΦ.deriv_zero_ne_zero)) hc0 hc1

/-- **Unique Bohr-equation root for `maMindaStarlikeExtremal Φ`:** for every Ma–Minda function
`Φ` and every target value `c ∈ (0, 1]`, there exists a unique `r ∈ (0, 1)` such that
`bohrTailSum (maMindaStarlikeExtremal Φ) 1 r = c`. -/
theorem IsMaMindaFunction.existsUnique_bohrTailSum_maMindaStarlikeExtremal_eq {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ bohrTailSum (maMindaStarlikeExtremal Φ) 1 r = c :=
  existsUnique_bohrTailSum_one_eq_of_ge
    hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic
    (by rw [hΦ.taylorCoeffZero_two_maMindaStarlikeExtremal]; exact hΦ.deriv_zero_ne_zero)
    (fun _ hr ↦ hΦ.bohrTailSum_maMindaStarlikeExtremal_ge_add hr)
    (norm_pos_iff.mpr hΦ.deriv_zero_ne_zero) hc0 hc1

end UniqueBohrRoots

end Complex
