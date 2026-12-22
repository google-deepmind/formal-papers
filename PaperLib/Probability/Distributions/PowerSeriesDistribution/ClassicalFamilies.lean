module

public import PaperLib.Probability.Distributions.PowerSeriesDistribution.MeanParameterization

/-!
# Classical Parametric Power Series Families

This module specializes the mean-parameterized power series distribution machinery of
`PaperLib.Probability.Distributions.PowerSeriesDistribution.MeanParameterization` to the three
classical univariate discrete families:

- **Bernoulli family** ($w(y) = 1 + y$, $R = \infty$): mean domain $(0, 1)$, inverse canonical
  parameter $y(x) = x / (1 - x)$, and quadratic variance function $v(x) = x(1 - x)$.
- **Poisson family** ($w(y) = e^y$, $R = \infty$): mean domain $(0, \infty)$, inverse canonical
  parameter $y(x) = x$, and linear variance function $v(x) = x$.
- **Geometric family** ($w(y) = (1 - y)^{-1}$, $R = 1$): mean domain $(0, \infty)$, inverse
  canonical parameter $y(x) = x / (1 + x)$, and quadratic variance function $v(x) = x(1 + x)$.

## Main definitions

No new definitions are introduced; this module specializes `PaperLib.ProbabilityTheory.meanDomain`,
`PaperLib.ProbabilityTheory.powerSeriesMeanInv`, and
`PaperLib.ProbabilityTheory.powerSeriesVarianceFun`.

## Main results

- `PaperLib.ProbabilityTheory.bernoulliMeanDomain_eq`,
  `PaperLib.ProbabilityTheory.bernoulliMeanInv_eq`,
  `PaperLib.ProbabilityTheory.bernoulliVarianceFun_eq`: mean domain, canonical-parameter inverse,
  and variance function of the Bernoulli family.
- `PaperLib.ProbabilityTheory.poissonMeanDomain_eq`,
  `PaperLib.ProbabilityTheory.poissonMeanInv_eq`,
  `PaperLib.ProbabilityTheory.poissonVarianceFun_eq`: mean domain, canonical-parameter inverse,
  and variance function of the Poisson family.
- `PaperLib.ProbabilityTheory.geometricMeanDomain_eq`,
  `PaperLib.ProbabilityTheory.geometricMeanInv_eq`,
  `PaperLib.ProbabilityTheory.geometricVarianceFun_eq`: mean domain, canonical-parameter inverse,
  and variance function of the geometric family.

## References

- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  DOI `10.1017/9781108591034`.
- N. L. Johnson, A. W. Kemp, and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, DOI `10.1002/0471715816`.
- C. N. Morris, *Natural exponential families with quadratic variance functions*, Ann. Statist.
  **10** (1982), no. 1, 65–80, DOI `10.1214/aos/1176345690`.
- A. Noack, *A class of random variables with discrete distributions*, Ann. Math. Statist. **21**
  (1950), 127–132, DOI `10.1214/aoms/1177729894`.
- G. P. Patil, *Certain properties of the generalized power series distribution II*,
  Ann. Inst. Statist. Math. **14** (1962), 179–182, DOI `10.1007/bf02868639`.
* Oleksandr Volkov, Nataliia Voinalovych, *On a power series distribution with mean
  parameterization*, arXiv:2511.00069 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open FormalMultilinearSeries (ofScalars ofScalars_norm)

section ClassicalExamples

private lemma meanDomain_meanInv_varianceFun_eq_of_inv
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {X : Set ℝ} (hX : IsOpen X) {g g' : ℝ → ℝ}
    (hmaps : ∀ y ∈ natDomain R, powerSeriesMean w y ∈ X)
    (hinv : ∀ x ∈ X, g x ∈ natDomain R ∧ powerSeriesMean w (g x) = x)
    (hderiv : ∀ x ∈ X, HasDerivAt g (g' x) x) :
    meanDomain w R = X ∧
      (∀ x ∈ X, powerSeriesMeanInv w R x = g x) ∧
      (∀ x ∈ X, powerSeriesVarianceFun w R x = g x / g' x) := by
  have hdom : meanDomain w R = X := by
    rw [meanDomain_def]
    refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨g x, (hinv x hx).1, (hinv x hx).2⟩
    rintro x ⟨y, hy, rfl⟩
    exact hmaps y hy
  have hinv_eq : ∀ x ∈ X, powerSeriesMeanInv w R x = g x := fun x hx ↦
    (strictMonoOn_powerSeriesMean hw ha hnd).injOn
      (mem_natDomain.mp (powerSeriesMeanInv_mem_natDomain (hdom ▸ hx)))
      (mem_natDomain.mp (hinv x hx).1)
      (by
        simpa only [powerSeriesMean_def] using
          (powerSeriesMean_powerSeriesMeanInv (hdom ▸ hx)).trans (hinv x hx).2.symm)
  refine ⟨hdom, hinv_eq, fun x hx ↦ ?_⟩
  have hev : powerSeriesMeanInv w R =ᶠ[𝓝 x] g := Filter.Eventually.mono (hX.mem_nhds hx) hinv_eq
  rw [powerSeriesVarianceFun_def, hinv_eq x hx, hev.deriv_eq, (hderiv x hx).deriv]

private lemma hasDerivAt_div_one_add_mul {c x : ℝ} (hx : 1 + c * x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ u / (1 + c * u)) (1 / (1 + c * x) ^ 2) x := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 + c * u) c x := by
    simpa using ((hasDerivAt_id' x).const_mul c).const_add 1
  convert (hasDerivAt_id' x).div hd hx using 1
  field_simp
  ring

private lemma bernoulli_data :
    meanDomain (fun y : ℝ ↦ 1 + y) ⊤ = Set.Ioo 0 1 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, powerSeriesMeanInv (fun y : ℝ ↦ 1 + y) ⊤ x = x / (1 - x)) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        powerSeriesVarianceFun (fun y : ℝ ↦ 1 + y) ⊤ x = x * (1 - x)) := by
  let a : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
  let w : ℝ → ℝ := fun y : ℝ ↦ 1 + y
  have hzero : ∀ k ∉ ({0, 1} : Finset ℕ), a k = 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
    have hk1 : k ≠ 1 := fun h ↦ hk (by simp [h])
    simp [a, show ¬ k ≤ 1 by omega]
  have hw_rad : ⊤ ≤ (ofScalars ℝ a).radius := top_le_iff.mpr <|
    ENNReal.eq_top_of_forall_nnreal_le fun r ↦ (ofScalars ℝ a).le_radius_of_summable_norm
      (summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ by simp [hzero k hk])
  have hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 ⊤ :=
    ⟨hw_rad, ENNReal.zero_lt_top, fun {y} _ ↦ by
      have hs : HasSum (fun k : ℕ ↦ a k * y ^ k) (1 + y) := by
        rw [show (1 + y : ℝ) = ∑ k ∈ ({0, 1} : Finset ℕ), a k * y ^ k by simp [a]]
        exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [hzero k hk]
      simpa [w, mul_comm] using hs⟩
  have ha : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    by_cases hk : k ≤ 1
    · simp [hk]
    · simp [hk]
  have hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k :=
    ⟨0, 1, Nat.zero_ne_one, by norm_num [a], by norm_num [a]⟩
  have hmean : ∀ y : ℝ, powerSeriesMean w y = y / (1 + y) := fun y ↦ by
    have hd : HasDerivAt w 1 y := by simpa [w] using (hasDerivAt_id' y).const_add 1
    rw [powerSeriesMean_def, hd.deriv, mul_one]
  obtain ⟨hdom, hinv, hvar⟩ := meanDomain_meanInv_varianceFun_eq_of_inv hw ha hnd isOpen_Ioo
    (g := fun x : ℝ ↦ x / (1 - x)) (g' := fun x : ℝ ↦ 1 / (1 - x) ^ 2)
    (fun y hy ↦ by
      rw [mem_natDomain] at hy
      rw [hmean]
      exact ⟨div_pos hy.1 (by linarith [hy.1]),
        (div_lt_one (by linarith [hy.1])).mpr (by linarith)⟩)
    (fun x hx ↦ by
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      refine ⟨mem_natDomain.mpr ⟨div_pos hx.1 h1x, ENNReal.ofReal_lt_top⟩, ?_⟩
      rw [hmean]
      have h1x_ne : 1 - x ≠ 0 := h1x.ne'
      field_simp
      ring)
    (fun x hx ↦ by
      have h1x : 1 + (-1 : ℝ) * x ≠ 0 := by linarith [hx.2]
      simpa [sub_eq_add_neg] using hasDerivAt_div_one_add_mul h1x)
  refine ⟨hdom, hinv, fun x hx ↦ ?_⟩
  rw [hvar x hx]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  field_simp

/-- Mean parameter domain of the Bernoulli family $w(y) = 1 + y$ ($R = \infty$) is $(0, 1)$. -/
theorem bernoulliMeanDomain_eq :
    meanDomain (fun y : ℝ ↦ 1 + y) ⊤ = Set.Ioo 0 1 := bernoulli_data.1

/-- Canonical-parameter inverse of the Bernoulli family $w(y) = 1 + y$ on $(0, 1)$ is
$y(x) = x / (1 - x)$. -/
theorem bernoulliMeanInv_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    powerSeriesMeanInv (fun y : ℝ ↦ 1 + y) ⊤ x = x / (1 - x) := bernoulli_data.2.1 x hx

/-- Variance function of the Bernoulli family $w(y) = 1 + y$ ($R = \infty$) on $(0, 1)$ is
$v(x) = x(1 - x)$. -/
theorem bernoulliVarianceFun_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    powerSeriesVarianceFun (fun y : ℝ ↦ 1 + y) ⊤ x = x * (1 - x) := bernoulli_data.2.2 x hx

private lemma poisson_data :
    meanDomain Real.exp ⊤ = Set.Ioi 0 ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), powerSeriesMeanInv Real.exp ⊤ x = x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), powerSeriesVarianceFun Real.exp ⊤ x = x) := by
  let a : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹
  have hw_rad : ⊤ ≤ (ofScalars ℝ a).radius := top_le_iff.mpr <|
    ENNReal.eq_top_of_forall_nnreal_le fun r ↦ (ofScalars ℝ a).le_radius_of_summable_norm <|
      (NormedSpace.expSeries_div_summable (r : ℝ)).congr fun k ↦ by
        simp [a, div_eq_mul_inv, mul_comm]
  have hw : HasFPowerSeriesOnBall Real.exp (ofScalars ℝ a) 0 ⊤ :=
    ⟨hw_rad, ENNReal.zero_lt_top, fun {y} _ ↦ by
      rw [zero_add, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable y).hasSum.congr_fun fun k ↦ by
        simp [a, div_eq_mul_inv]⟩
  have ha : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    positivity
  have hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k :=
    ⟨0, 1, Nat.zero_ne_one, by norm_num [a], by norm_num [a]⟩
  have hmean : ∀ y : ℝ, powerSeriesMean Real.exp y = y := fun y ↦ by
    rw [powerSeriesMean_def, Real.deriv_exp, mul_div_cancel_right₀ y (Real.exp_pos y).ne']
  obtain ⟨hdom, hinv, hvar⟩ := meanDomain_meanInv_varianceFun_eq_of_inv hw ha hnd isOpen_Ioi
    (g := id) (g' := fun _ : ℝ ↦ 1)
    (fun y hy ↦ by
      rw [mem_natDomain] at hy
      simpa [hmean] using hy.1)
    (fun x hx ↦ ⟨mem_natDomain.mpr ⟨hx, ENNReal.ofReal_lt_top⟩, hmean x⟩)
    (fun _ _ ↦ hasDerivAt_id _)
  exact ⟨hdom, hinv, fun x hx ↦ by simpa using hvar x hx⟩

/-- Mean parameter domain of the Poisson family $w(y) = e^y$ ($R = \infty$) is $(0, \infty)$. -/
@[simp]
theorem poissonMeanDomain_eq : meanDomain Real.exp ⊤ = Set.Ioi 0 := poisson_data.1

/-- Canonical-parameter inverse of the Poisson family $w(y) = e^y$ on $(0, \infty)$ is
$y(x) = x$. -/
theorem poissonMeanInv_eq {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    powerSeriesMeanInv Real.exp ⊤ x = x := poisson_data.2.1 x hx

/-- Variance function of the Poisson family $w(y) = e^y$ ($R = \infty$) on $(0, \infty)$ is
$v(x) = x$. -/
theorem poissonVarianceFun_eq {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    powerSeriesVarianceFun Real.exp ⊤ x = x := poisson_data.2.2 x hx

private lemma geometric_data :
    meanDomain (fun y : ℝ ↦ (1 - y)⁻¹) 1 = Set.Ioi 0 ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        powerSeriesMeanInv (fun y : ℝ ↦ (1 - y)⁻¹) 1 x = x / (1 + x)) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        powerSeriesVarianceFun (fun y : ℝ ↦ (1 - y)⁻¹) 1 x = x * (1 + x)) := by
  let a : ℕ → ℝ := fun _ ↦ 1
  let w : ℝ → ℝ := fun y : ℝ ↦ (1 - y)⁻¹
  have hw_rad : (1 : ℝ≥0∞) ≤ (ofScalars ℝ a).radius :=
    ENNReal.le_of_forall_nnreal_lt fun r hr ↦ (ofScalars ℝ a).le_radius_of_summable_norm <| by
      simpa [a, ofScalars_norm, Real.norm_of_nonneg r.coe_nonneg] using
        summable_geometric_of_lt_one r.coe_nonneg (by exact_mod_cast hr : (r : ℝ) < 1)
  have hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 1 := ⟨hw_rad, zero_lt_one, fun {y} hy ↦ by
    have hy1 : ‖y‖ < 1 := by
      simpa [← ofReal_norm, ENNReal.ofReal_lt_one] using mem_eball_zero_iff.mp hy
    simpa [w, a] using hasSum_geometric_of_norm_lt_one hy1⟩
  have hmean : ∀ y : ℝ, y < 1 → powerSeriesMean w y = y / (1 - y) := fun y hy1 ↦ by
    have hd : HasDerivAt w ((1 - y)⁻¹ ^ 2) y := by
      simpa [w] using ((hasDerivAt_id' y).const_sub 1).fun_inv (sub_ne_zero.mpr hy1.ne')
    rw [powerSeriesMean_def, hd.deriv]
    dsimp [w]
    field_simp
  obtain ⟨hdom, hinv, hvar⟩ := meanDomain_meanInv_varianceFun_eq_of_inv
    hw (fun _ ↦ zero_le_one) ⟨0, 1, Nat.zero_ne_one, zero_lt_one, zero_lt_one⟩ isOpen_Ioi
    (g := fun x : ℝ ↦ x / (1 + x)) (g' := fun x : ℝ ↦ 1 / (1 + x) ^ 2)
    (fun y hy ↦ by
      rw [mem_natDomain, ENNReal.ofReal_lt_one] at hy
      rw [hmean y hy.2]
      exact div_pos hy.1 (sub_pos.mpr hy.2))
    (fun x hx ↦ by
      have hx' : 0 < x := hx
      have h1x : 0 < 1 + x := by linarith
      have hlt : x / (1 + x) < 1 := (div_lt_one h1x).mpr (by linarith)
      refine ⟨mem_natDomain.mpr ⟨div_pos hx' h1x, ENNReal.ofReal_lt_one.mpr hlt⟩, ?_⟩
      rw [hmean _ hlt]
      have h1x_ne : 1 + x ≠ 0 := h1x.ne'
      field_simp
      ring)
    (fun x hx ↦ by
      have hx' : 0 < x := hx
      have h1x : 1 + (1 : ℝ) * x ≠ 0 := by linarith
      simpa using hasDerivAt_div_one_add_mul h1x)
  refine ⟨hdom, hinv, fun x hx ↦ ?_⟩
  rw [hvar x hx]
  have hx' : 0 < x := hx
  have h1x : 1 + x ≠ 0 := ne_of_gt (by linarith)
  field_simp

/-- Mean parameter domain of the geometric family $w(y) = (1 - y)^{-1}$ ($R = 1$) is
$(0, \infty)$. -/
theorem geometricMeanDomain_eq :
    meanDomain (fun y : ℝ ↦ (1 - y)⁻¹) 1 = Set.Ioi 0 := geometric_data.1

/-- Canonical-parameter inverse of the geometric family $w(y) = (1 - y)^{-1}$ on $(0, \infty)$ is
$y(x) = x / (1 + x)$. -/
theorem geometricMeanInv_eq {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    powerSeriesMeanInv (fun y : ℝ ↦ (1 - y)⁻¹) 1 x = x / (1 + x) := geometric_data.2.1 x hx

/-- Variance function of the geometric family $w(y) = (1 - y)^{-1}$ ($R = 1$) on $(0, \infty)$ is
$v(x) = x(1 + x)$. -/
theorem geometricVarianceFun_eq {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    powerSeriesVarianceFun (fun y : ℝ ↦ (1 - y)⁻¹) 1 x = x * (1 + x) := geometric_data.2.2 x hx

end ClassicalExamples

end PaperLib.ProbabilityTheory
