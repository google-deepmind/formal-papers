module

public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Average Age of Information in $M/M/1$ Queues

Closed-form stationary average Age of Information (AoI) for first-come-first-served (FCFS)
$M/M/1$ status-update queues (Kaul, Yates, and Gruteser, *Real-Time Status: How Often Should
One Update?*, IEEE INFOCOM 2012):

1. **Definitions**: general stationary average AoI $\Delta(\lambda, \mu)$, normalized
   ($\mu = 1$) average AoI $\Delta_1(\rho) = 1 + \rho^{-1} + \rho^2 (1 - \rho)^{-1}$, and
   characteristic quartic $P_{\mathrm{AoI}}(\rho) = \rho^4 - 2\rho^3 + \rho^2 - 2\rho + 1$.
2. **Algebra, asymptotics, and strict convexity**: scaling $\Delta(\lambda, \mu) =
   \mu^{-1}\Delta_1(\lambda/\mu)$, rational simplification, lower bound $\Delta_1(\rho) > 2$,
   endpoint limits as $\rho \to 0^+$ and $\rho \to 1^-$, first and second derivatives, and
   strict convexity of $\Delta_1$ on $(0, 1)$.
3. **Optimal load factor**: existence, uniqueness, monotonicity intervals, global optimality,
   and rational bounds $531/1000 < \rho_{\mathrm{AoI}}^\star < 532/1000$ for the unique root
   $\rho_{\mathrm{AoI}}^\star \in (0, 1)$ of $P_{\mathrm{AoI}}$.

## Main declarations

- `ProbabilityTheory.mm1AverageAoI`, `ProbabilityTheory.mm1NormAverageAoI`,
  `ProbabilityTheory.mm1AoIPoly`, `ProbabilityTheory.mm1NormOptLoad`.
- `ProbabilityTheory.mm1AverageAoI_eq_inv_mul_mm1NormAverageAoI`,
  `ProbabilityTheory.mm1NormAverageAoI_eq_div`, `ProbabilityTheory.two_lt_mm1NormAverageAoI`,
  `ProbabilityTheory.hasDerivAt_mm1NormAverageAoI`,
  `ProbabilityTheory.strictConvexOn_mm1NormAverageAoI`.
- `ProbabilityTheory.existsUnique_mm1AoIPoly_eq_zero`,
  `ProbabilityTheory.strictAntiOn_mm1NormAverageAoI_Ioc`,
  `ProbabilityTheory.strictMonoOn_mm1NormAverageAoI_Ico`,
  `ProbabilityTheory.isMinOn_mm1NormAverageAoI_mm1NormOptLoad`,
  `ProbabilityTheory.mm1NormOptLoad_bounds`.

## References

* Laura Crosara, Nicola Laurenti, Leonardo Badia, *It Is Rude to Ask a Sensor Its
  Age-of-Information: Status Updates Against an Eavesdropping Node*, arXiv:2306.08475 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ProbabilityTheory

/-! ### 1. Average Age of Information Definitions -/

section Definitions

/-- Stationary average Age of Information
$\mu^{-1}(1 + \mu / \lambda + \lambda^2 / (\mu(\mu - \lambda)))$ of an FCFS $M/M/1$ queue
with arrival rate $\lambda$ and service rate $\mu$. -/
def mm1AverageAoI (lam mu : ℝ) : ℝ :=
  mu⁻¹ * (1 + mu / lam + lam ^ 2 / (mu * (mu - lam)))

lemma mm1AverageAoI_def (lam mu : ℝ) :
    mm1AverageAoI lam mu = mu⁻¹ * (1 + mu / lam + lam ^ 2 / (mu * (mu - lam))) := rfl

@[simp] lemma mm1AverageAoI_zero_mu (lam : ℝ) : mm1AverageAoI lam 0 = 0 := by
  simp [mm1AverageAoI_def]

@[simp] lemma mm1AverageAoI_zero_lam (mu : ℝ) : mm1AverageAoI 0 mu = mu⁻¹ := by
  simp [mm1AverageAoI_def]

/-- Normalized ($\mu = 1$) stationary average Age of Information
$1 + \rho^{-1} + \rho^2 / (1 - \rho)$ of an FCFS $M/M/1$ queue with offered load $\rho$. -/
def mm1NormAverageAoI (ρ : ℝ) : ℝ :=
  1 + ρ⁻¹ + ρ ^ 2 / (1 - ρ)

lemma mm1NormAverageAoI_def (ρ : ℝ) :
    mm1NormAverageAoI ρ = 1 + ρ⁻¹ + ρ ^ 2 / (1 - ρ) := rfl

/-- Characteristic quartic polynomial $\rho^4 - 2\rho^3 + \rho^2 - 2\rho + 1$ whose unique
root in $(0, 1)$ minimizes `mm1NormAverageAoI`. -/
def mm1AoIPoly (ρ : ℝ) : ℝ :=
  ρ ^ 4 - 2 * ρ ^ 3 + ρ ^ 2 - 2 * ρ + 1

lemma mm1AoIPoly_def (ρ : ℝ) :
    mm1AoIPoly ρ = ρ ^ 4 - 2 * ρ ^ 3 + ρ ^ 2 - 2 * ρ + 1 := rfl

@[simp] lemma mm1AoIPoly_zero : mm1AoIPoly 0 = 1 := by
  simp [mm1AoIPoly_def]

@[simp] lemma mm1AoIPoly_one : mm1AoIPoly 1 = -1 := by
  norm_num [mm1AoIPoly_def]

end Definitions

/-! ### 2. Algebraic Identities, Asymptotics, and Strict Convexity -/

section AlgebraAndConvexity

/-- Service-rate scaling $\Delta(\lambda, \mu) = \mu^{-1} \Delta_1(\lambda / \mu)$ for
$\mu \ne 0$. -/
theorem mm1AverageAoI_eq_inv_mul_mm1NormAverageAoI {lam mu : ℝ} (hmu : mu ≠ 0) :
    mm1AverageAoI lam mu = mu⁻¹ * mm1NormAverageAoI (lam / mu) := by
  rw [mm1AverageAoI_def, mm1NormAverageAoI_def]
  congr 1
  by_cases hlam : lam = 0
  · simp [hlam]
  · by_cases hsub : mu - lam = 0
    · have hml : lam = mu := (sub_eq_zero.mp hsub).symm
      simp [hml, hmu]
    · have h1sub : 1 - lam / mu ≠ 0 := by
        rw [one_sub_div hmu]
        exact div_ne_zero hsub hmu
      field_simp [hmu, hlam, hsub, h1sub]

/-- Single-fraction representation $\Delta_1(\rho) = (\rho^3 - \rho^2 + 1) / (\rho(1 - \rho))$
for $\rho \notin \{0, 1\}$. -/
theorem mm1NormAverageAoI_eq_div {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    mm1NormAverageAoI ρ = (ρ ^ 3 - ρ ^ 2 + 1) / (ρ * (1 - ρ)) := by
  have hsub : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
  rw [mm1NormAverageAoI_def]
  field_simp [hρ0, hsub]
  ring

/-- For every $\rho \in (0, 1)$, $\Delta_1(\rho) > 2$. -/
theorem two_lt_mm1NormAverageAoI {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    2 < mm1NormAverageAoI ρ := by
  rw [mm1NormAverageAoI_def]
  have hinv : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hfrac : 0 < ρ ^ 2 / (1 - ρ) := div_pos (sq_pos_of_pos hρ0) (sub_pos.mpr hρ1)
  linarith

/-- For every $\rho \in (0, 1)$, $\Delta_1(\rho) > 0$. -/
lemma mm1NormAverageAoI_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < mm1NormAverageAoI ρ :=
  lt_trans zero_lt_two (two_lt_mm1NormAverageAoI hρ0 hρ1)

/-- Continuity of $\Delta_1$ on $(0, 1)$. -/
lemma continuousOn_mm1NormAverageAoI : ContinuousOn mm1NormAverageAoI (Ioo 0 1) := by
  have heq : mm1NormAverageAoI = fun ρ ↦ 1 + ρ⁻¹ + ρ ^ 2 / (1 - ρ) :=
    funext mm1NormAverageAoI_def
  rw [heq]
  refine ((continuousOn_const.add (continuousOn_id.inv₀ ?_)).add
    ((continuousOn_pow 2).div (continuousOn_const.sub continuousOn_id) ?_))
  · intro x hx
    exact ne_of_gt hx.1
  · intro x hx
    exact ne_of_gt (sub_pos.mpr hx.2)

/-- As $\rho \to 0^+$, $\Delta_1(\rho) \to +\infty$. -/
theorem tendsto_mm1NormAverageAoI_zero_right :
    Tendsto mm1NormAverageAoI (nhdsWithin 0 (Ioi 0)) atTop := by
  have heq : mm1NormAverageAoI = fun ρ ↦ 1 + ρ⁻¹ + ρ ^ 2 / (1 - ρ) :=
    funext mm1NormAverageAoI_def
  rw [heq]
  have hinv : Tendsto (fun ρ : ℝ ↦ 1 + ρ⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_const_nhds.add_atTop tendsto_inv_nhdsGT_zero
  have htail : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 / (1 - ρ)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hcont : ContinuousAt (fun ρ : ℝ ↦ ρ ^ 2 / (1 - ρ)) 0 := by
      fun_prop (disch := norm_num)
    have hval := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    norm_num at hval
    exact hval
  exact Tendsto.atTop_add hinv htail

/-- As $\rho \to 1^-$, $\Delta_1(\rho) \to +\infty$. -/
theorem tendsto_mm1NormAverageAoI_one_left :
    Tendsto mm1NormAverageAoI (nhdsWithin 1 (Iio 1)) atTop := by
  have heq : mm1NormAverageAoI = fun ρ ↦ (1 + ρ⁻¹) + ρ ^ 2 / (1 - ρ) :=
    funext mm1NormAverageAoI_def
  rw [heq]
  have hhead : Tendsto (fun ρ : ℝ ↦ 1 + ρ⁻¹) (nhdsWithin 1 (Iio 1)) (𝓝 2) := by
    have hcont : ContinuousAt (fun ρ : ℝ ↦ 1 + ρ⁻¹) 1 := by
      fun_prop (disch := norm_num)
    have hval := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    norm_num at hval
    exact hval
  have hsub : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩
    have hcont : ContinuousAt (fun ρ : ℝ ↦ 1 - ρ) 1 := by fun_prop
    have hval := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    norm_num at hval
    exact hval
  have htail : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 / (1 - ρ)) (nhdsWithin 1 (Iio 1)) atTop := by
    have hmul : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * (1 - ρ)⁻¹) (nhdsWithin 1 (Iio 1)) atTop := by
      refine Tendsto.pos_mul_atTop zero_lt_one ?_ (tendsto_inv_nhdsGT_zero.comp hsub)
      have hcont : ContinuousAt (fun ρ : ℝ ↦ ρ ^ 2) 1 := by fun_prop
      have hval := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      norm_num at hval
      exact hval
    simpa [div_eq_mul_inv] using hmul
  exact Tendsto.add_atTop hhead htail

/-- As $\rho \to 0^+$, $\rho \Delta_1(\rho) \to 1$. -/
theorem tendsto_mul_mm1NormAverageAoI_zero_right :
    Tendsto (fun ρ ↦ ρ * mm1NormAverageAoI ρ) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ ρ + 1 + ρ ^ 3 / (1 - ρ)) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun ρ : ℝ ↦ ρ + 1 + ρ ^ 3 / (1 - ρ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    norm_num at h0
    exact h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
    ρ hρ0 hρ1
  have hne0 : ρ ≠ 0 := ne_of_gt hρ0
  have hsub : 1 - ρ ≠ 0 := ne_of_gt (sub_pos.mpr hρ1)
  rw [mm1NormAverageAoI_def]
  field_simp [hne0, hsub]

/-- Derivative $\Delta_1'(\rho) = -P_{\mathrm{AoI}}(\rho) / (\rho^2 (1 - \rho)^2)$ for
$\rho \notin \{0, 1\}$. -/
theorem hasDerivAt_mm1NormAverageAoI {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    HasDerivAt mm1NormAverageAoI (-mm1AoIPoly ρ / (ρ ^ 2 * (1 - ρ) ^ 2)) ρ := by
  have hsub : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
  have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 + x⁻¹) (-ρ ^ 2)⁻¹ ρ := by
    simpa using (hasDerivAt_inv hρ0).const_add (1 : ℝ)
  have hd_num : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ)
  have hd_den : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
  have hd_frac := hd_num.div hd_den hsub
  have heq : mm1NormAverageAoI = fun x ↦ (1 + x⁻¹) + x ^ 2 / (1 - x) :=
    funext mm1NormAverageAoI_def
  rw [heq]
  convert hd_inv.add hd_frac using 1
  rw [mm1AoIPoly_def]
  field_simp [hρ0, hsub]
  ring

private lemma hasDerivAt_mm1NormAverageAoI_deriv {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    HasDerivAt (fun x ↦ -mm1AoIPoly x / (x ^ 2 * (1 - x) ^ 2))
      (2 / ρ ^ 3 + 2 / (1 - ρ) ^ 3) ρ := by
  have hsub : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
  have hd_poly : HasDerivAt (fun x ↦ -mm1AoIPoly x)
      (-(4 * ρ ^ 3 - 6 * ρ ^ 2 + 2 * ρ - 2)) ρ := by
    have heq : (fun x ↦ -mm1AoIPoly x) = fun x ↦ -(x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1) :=
      funext fun x ↦ congrArg Neg.neg (mm1AoIPoly_def x)
    rw [heq]
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * ρ ^ 3) ρ := by
      simpa using (hasDerivAt_pow 4 ρ)
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * ρ ^ 2)) ρ :=
      ((hasDerivAt_pow 3 ρ).const_mul 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ)
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul 2)
    convert ((((h4.sub h3).add h2).sub h1).add_const (1 : ℝ)).neg using 1
    ring
  have hd_sq1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ)
  have hd_sq2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - ρ) * (-1)) ρ := by
    have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
    convert h1x.mul h1x using 1
    · funext x; dsimp only [Pi.mul_apply]; ring
    · ring
  have hd_den : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2)
      (2 * ρ * (1 - ρ) ^ 2 + ρ ^ 2 * (2 * (1 - ρ) * (-1))) ρ :=
    hd_sq1.mul hd_sq2
  have hden_ne : ρ ^ 2 * (1 - ρ) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hρ0) (pow_ne_zero 2 hsub)
  convert (hd_poly.div hd_den hden_ne) using 1
  rw [mm1AoIPoly_def]
  field_simp [hρ0, hsub]
  ring

/-- Normalized average AoI $\Delta_1$ is strictly convex on $(0, 1)$. -/
theorem strictConvexOn_mm1NormAverageAoI :
    StrictConvexOn ℝ (Ioo 0 1) mm1NormAverageAoI := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) continuousOn_mm1NormAverageAoI ?_
  intro x hx
  rw [interior_Ioo] at hx
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : x ≠ 1 := ne_of_lt hx.2
  have hd1 : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt mm1NormAverageAoI (-mm1AoIPoly y / (y ^ 2 * (1 - y) ^ 2)) y :=
    fun y hy ↦ hasDerivAt_mm1NormAverageAoI (ne_of_gt hy.1) (ne_of_lt hy.2)
  have heq : deriv mm1NormAverageAoI =ᶠ[𝓝 x]
      fun y ↦ -mm1AoIPoly y / (y ^ 2 * (1 - y) ^ 2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hd1 y hy).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [(hasDerivAt_mm1NormAverageAoI_deriv hx0 hx1 |>.congr_of_eventuallyEq heq).deriv]
  exact add_pos (div_pos zero_lt_two (pow_pos hx.1 3))
    (div_pos zero_lt_two (pow_pos (sub_pos.mpr hx.2) 3))

end AlgebraAndConvexity

/-! ### 3. Optimal Normalized Offered Load -/

section OptimalLoad

private lemma hasDerivAt_mm1AoIPoly (ρ : ℝ) :
    HasDerivAt mm1AoIPoly (4 * ρ ^ 3 - 6 * ρ ^ 2 + 2 * ρ - 2) ρ := by
  have heq : mm1AoIPoly = fun x ↦ x ^ 4 - 2 * x ^ 3 + x ^ 2 - 2 * x + 1 :=
    funext mm1AoIPoly_def
  rw [heq]
  have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * ρ ^ 3) ρ := by
    simpa using (hasDerivAt_pow 4 ρ)
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * ρ ^ 2)) ρ :=
    ((hasDerivAt_pow 3 ρ).const_mul 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ)
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul 2)
  convert (((h4.sub h3).add h2).sub h1).add_const (1 : ℝ) using 1
  ring

private lemma mm1AoIPoly_deriv_neg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    4 * ρ ^ 3 - 6 * ρ ^ 2 + 2 * ρ - 2 < 0 := by
  have hfac : 4 * ρ ^ 3 - 6 * ρ ^ 2 + 2 * ρ - 2 = 2 * ρ * (1 - ρ) * (1 - 2 * ρ) - 2 := by
    ring
  rw [hfac]
  by_cases hhalf : ρ ≤ 1 / 2
  · have h1 : 2 * ρ ≤ 1 := by linarith
    have h2 : 1 - ρ ≤ 1 := by linarith
    have h3 : 1 - 2 * ρ ≤ 1 := by linarith
    have hnn1 : 0 ≤ 2 * ρ := by linarith
    have hnn2 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    have hnn3 : 0 ≤ 1 - 2 * ρ := by linarith
    have hp1 : 2 * ρ * (1 - ρ) ≤ 1 := by nlinarith
    have hp2 : 2 * ρ * (1 - ρ) * (1 - 2 * ρ) ≤ 1 := by nlinarith
    linarith
  · push Not at hhalf
    have hneg : 2 * ρ * (1 - ρ) * (1 - 2 * ρ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith) (sub_nonneg.mpr hρ1)) (by linarith)
    linarith

private lemma strictAntiOn_mm1AoIPoly : StrictAntiOn mm1AoIPoly (Icc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun x _ ↦ (hasDerivAt_mm1AoIPoly x).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_mm1AoIPoly x).deriv]
      exact mm1AoIPoly_deriv_neg (le_of_lt hx.1) (le_of_lt hx.2)

/-- Existence and uniqueness of the root of $P_{\mathrm{AoI}}$ in $(0, 1)$. -/
theorem existsUnique_mm1AoIPoly_eq_zero : ∃! ρ ∈ Ioo (0 : ℝ) 1, mm1AoIPoly ρ = 0 := by
  have hcont : ContinuousOn mm1AoIPoly (Icc 0 1) :=
    fun x _ ↦ (hasDerivAt_mm1AoIPoly x).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Ioo (mm1AoIPoly 1) (mm1AoIPoly 0) := by
    rw [mm1AoIPoly_zero, mm1AoIPoly_one]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ :=
    intermediate_value_Icc' zero_le_one hcont (Ioo_subset_Icc_self hzero_mem)
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0
    subst h0
    rw [mm1AoIPoly_zero] at hρ_eq
    norm_num at hρ_eq
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    subst h1
    rw [mm1AoIPoly_one] at hρ_eq
    norm_num at hρ_eq
  refine ⟨ρ, ⟨⟨lt_of_le_of_ne hρ_mem.1 (Ne.symm hρ_ne0),
    lt_of_le_of_ne hρ_mem.2 hρ_ne1⟩, hρ_eq⟩, ?_⟩
  rintro y ⟨hy, hy_eq⟩
  exact strictAntiOn_mm1AoIPoly.injOn
    (Ioo_subset_Icc_self hy) hρ_mem (hy_eq.trans hρ_eq.symm)

/-- The unique normalized offered load $\rho_{\mathrm{AoI}}^\star \in (0, 1)$ minimizing
stationary average AoI in an FCFS $M/M/1$ queue ($\rho_{\mathrm{AoI}}^\star \approx 0.53101$). -/
def mm1NormOptLoad : ℝ :=
  Classical.choose existsUnique_mm1AoIPoly_eq_zero.exists

lemma mm1NormOptLoad_mem_Ioo : mm1NormOptLoad ∈ Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_mm1AoIPoly_eq_zero.exists).1

lemma mm1AoIPoly_mm1NormOptLoad : mm1AoIPoly mm1NormOptLoad = 0 :=
  (Classical.choose_spec existsUnique_mm1AoIPoly_eq_zero.exists).2

/-- Uniqueness characterization of `mm1NormOptLoad` as the root of `mm1AoIPoly` in $(0, 1)$. -/
theorem mm1NormOptLoad_eq_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hzero : mm1AoIPoly ρ = 0) : ρ = mm1NormOptLoad :=
  existsUnique_mm1AoIPoly_eq_zero.unique ⟨hρ, hzero⟩
    ⟨mm1NormOptLoad_mem_Ioo, mm1AoIPoly_mm1NormOptLoad⟩

/-- On $[0, \rho_{\mathrm{AoI}}^\star)$, $P_{\mathrm{AoI}}(\rho) > 0$. -/
theorem mm1AoIPoly_pos_of_lt_mm1NormOptLoad {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < mm1NormOptLoad) : 0 < mm1AoIPoly ρ := by
  rw [← mm1AoIPoly_mm1NormOptLoad]
  exact strictAntiOn_mm1AoIPoly ⟨hρ0, le_of_lt (lt_trans hρ mm1NormOptLoad_mem_Ioo.2)⟩
    (Ioo_subset_Icc_self mm1NormOptLoad_mem_Ioo) hρ

/-- On $(\rho_{\mathrm{AoI}}^\star, 1]$, $P_{\mathrm{AoI}}(\rho) < 0$. -/
theorem mm1AoIPoly_neg_of_mm1NormOptLoad_lt {ρ : ℝ} (hρ : mm1NormOptLoad < ρ)
    (hρ1 : ρ ≤ 1) : mm1AoIPoly ρ < 0 := by
  rw [← mm1AoIPoly_mm1NormOptLoad]
  exact strictAntiOn_mm1AoIPoly (Ioo_subset_Icc_self mm1NormOptLoad_mem_Ioo)
    ⟨le_of_lt (lt_trans mm1NormOptLoad_mem_Ioo.1 hρ), hρ1⟩ hρ

/-- $\Delta_1$ is strictly decreasing on $(0, \rho_{\mathrm{AoI}}^\star]$. -/
theorem strictAntiOn_mm1NormAverageAoI_Ioc :
    StrictAntiOn mm1NormAverageAoI (Ioc 0 mm1NormOptLoad) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 mm1NormOptLoad) ?_ ?_
  · exact continuousOn_mm1NormAverageAoI.mono
      (Ioc_subset_Ioo_right mm1NormOptLoad_mem_Ioo.2)
  · intro x hx
    rw [interior_Ioc] at hx
    have hx1 : x < 1 := lt_trans hx.2 mm1NormOptLoad_mem_Ioo.2
    rw [(hasDerivAt_mm1NormAverageAoI (ne_of_gt hx.1) (ne_of_lt hx1)).deriv]
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mm1AoIPoly_pos_of_lt_mm1NormOptLoad (le_of_lt hx.1) hx.2))
      (mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_pos (sub_pos.mpr hx1)))

/-- $\Delta_1$ is strictly increasing on $[\rho_{\mathrm{AoI}}^\star, 1)$. -/
theorem strictMonoOn_mm1NormAverageAoI_Ico :
    StrictMonoOn mm1NormAverageAoI (Ico mm1NormOptLoad 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico mm1NormOptLoad 1) ?_ ?_
  · exact continuousOn_mm1NormAverageAoI.mono
      (Ico_subset_Ioo_left mm1NormOptLoad_mem_Ioo.1)
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := lt_trans mm1NormOptLoad_mem_Ioo.1 hx.1
    rw [(hasDerivAt_mm1NormAverageAoI (ne_of_gt hx0) (ne_of_lt hx.2)).deriv]
    exact div_pos
      (neg_pos.mpr (mm1AoIPoly_neg_of_mm1NormOptLoad_lt hx.1 (le_of_lt hx.2)))
      (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos (sub_pos.mpr hx.2)))

/-- $\rho_{\mathrm{AoI}}^\star$ globally minimizes $\Delta_1$ on $(0, 1)$. -/
theorem isMinOn_mm1NormAverageAoI_mm1NormOptLoad :
    IsMinOn mm1NormAverageAoI (Ioo 0 1) mm1NormOptLoad := by
  intro ρ hρ
  rcases le_or_gt ρ mm1NormOptLoad with hle | hgt
  · exact strictAntiOn_mm1NormAverageAoI_Ioc.antitoneOn ⟨hρ.1, hle⟩
      ⟨mm1NormOptLoad_mem_Ioo.1, le_rfl⟩ hle
  · exact strictMonoOn_mm1NormAverageAoI_Ico.monotoneOn
      ⟨le_rfl, mm1NormOptLoad_mem_Ioo.2⟩ ⟨le_of_lt hgt, hρ.2⟩ (le_of_lt hgt)

/-- Any global minimizer of $\Delta_1$ on $(0, 1)$ equals $\rho_{\mathrm{AoI}}^\star$. -/
theorem mm1NormOptLoad_eq_of_isMinOn {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hmin : IsMinOn mm1NormAverageAoI (Ioo 0 1) ρ) : ρ = mm1NormOptLoad := by
  rcases lt_trichotomy ρ mm1NormOptLoad with hlt | rfl | hgt
  · have hlt_val := strictAntiOn_mm1NormAverageAoI_Ioc ⟨hρ.1, le_of_lt hlt⟩
      ⟨mm1NormOptLoad_mem_Ioo.1, le_rfl⟩ hlt
    exact False.elim ((not_lt_of_ge (hmin mm1NormOptLoad_mem_Ioo)) hlt_val)
  · rfl
  · have hlt_val := strictMonoOn_mm1NormAverageAoI_Ico ⟨le_rfl, mm1NormOptLoad_mem_Ioo.2⟩
      ⟨le_of_lt hgt, hρ.2⟩ hgt
    exact False.elim ((not_lt_of_ge (hmin mm1NormOptLoad_mem_Ioo)) hlt_val)

/-- Rational enclosure $531 / 1000 < \rho_{\mathrm{AoI}}^\star < 532 / 1000$. -/
theorem mm1NormOptLoad_bounds :
    (531 : ℝ) / 1000 < mm1NormOptLoad ∧ mm1NormOptLoad < 532 / 1000 := by
  have hlow : 0 < mm1AoIPoly (531 / 1000) := by
    norm_num [mm1AoIPoly_def]
  have hhigh : mm1AoIPoly (532 / 1000) < 0 := by
    norm_num [mm1AoIPoly_def]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hle' : mm1AoIPoly (531 / 1000) ≤ mm1AoIPoly mm1NormOptLoad :=
      strictAntiOn_mm1AoIPoly.antitoneOn (Ioo_subset_Icc_self mm1NormOptLoad_mem_Ioo)
        ⟨by norm_num, by norm_num⟩ hle
    rw [mm1AoIPoly_mm1NormOptLoad] at hle'
    linarith
  · by_contra hle
    push Not at hle
    have hle' : mm1AoIPoly mm1NormOptLoad ≤ mm1AoIPoly (532 / 1000) :=
      strictAntiOn_mm1AoIPoly.antitoneOn ⟨by norm_num, by norm_num⟩
        (Ioo_subset_Icc_self mm1NormOptLoad_mem_Ioo) hle
    rw [mm1AoIPoly_mm1NormOptLoad] at hle'
    linarith

end OptimalLoad

end ProbabilityTheory

end
