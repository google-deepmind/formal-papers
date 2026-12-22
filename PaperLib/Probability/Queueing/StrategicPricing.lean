module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unobservable $M/M/1$ Strategic Cutoff Equilibria and Single-Price Revenue

Strategic joining equilibria, single-price revenue optimization, social welfare, and parametric
convex-mixture threshold crossing in an unobservable $M/M/1$ queue:

1. **Sojourn time & cutoff equilibrium**: $W(\lambda, \mu, T) = (\mu - \lambda T)^{-1}$, strict
   convexity of $T W(\lambda, \mu, T)$ in $\mu$, symmetric cutoff $T(\lambda, \mu, v, p)$,
   truncated joining cutoff $T_+(\lambda, \mu, v, p)$, and indifference equivalence.
2. **Revenue & closed-form optimum**: posted-price revenue $R_p$, full joining revenue $R_+$,
   cutoff revenue $R_T$, derivatives, strict concavity in $p$, $v$, and $T$, and global optimum
   $(p^*, T^*, R^*)$.
3. **Social welfare**: integral representation of $S(\lambda, \mu, v, T)$ and comparison with
   posted-price and cutoff revenues.
4. **Convex-mixture threshold crossing**: unique interior crossing $\alpha_0 \in (0, 1)$ where
   $\sup_{x \in [0, b]} (\alpha f_h(x) + (1 - \alpha) f_l(x)) = \alpha M_h$.
5. **Concrete witnesses**: closed-form evaluation at $(\lambda, \mu, v) = (1, 1, 3)$.

## Main declarations

- `ProbabilityTheory.mm1SojournTime`, `ProbabilityTheory.mm1Cutoff`,
  `ProbabilityTheory.mm1JoinCutoff`, `ProbabilityTheory.mm1Cutoff_iff_indifferent`,
  `ProbabilityTheory.strictConvexOn_cutoff_mul_mm1SojournTime`,
  `ProbabilityTheory.twoPoint_sojourn_convex_diff`.
- `ProbabilityTheory.mm1PriceRevenue`, `ProbabilityTheory.mm1JoinRevenue`,
  `ProbabilityTheory.mm1CutoffRevenue`, `ProbabilityTheory.mm1OptPrice`,
  `ProbabilityTheory.mm1OptCutoff`, `ProbabilityTheory.mm1OptRevenue`,
  `ProbabilityTheory.strictConcaveOn_mm1PriceRevenue`,
  `ProbabilityTheory.strictConcaveOn_mm1PriceRevenue_val`,
  `ProbabilityTheory.strictConcaveOn_mm1CutoffRevenue`,
  `ProbabilityTheory.isMaxOn_mm1JoinRevenue_mm1OptPrice`,
  `ProbabilityTheory.isMaxOn_mm1CutoffRevenue_mm1OptCutoff`.
- `ProbabilityTheory.mm1SocialWelfare`, `ProbabilityTheory.mm1SocialWelfare_eq_integral`,
  `ProbabilityTheory.mm1SocialWelfare_sub_mm1PriceRevenue_eq`,
  `ProbabilityTheory.mm1SocialWelfare_sub_mm1CutoffRevenue_eq`.
- `ProbabilityTheory.existsUnique_threshold_sSup_convexComb_eq_mul`.

## References

* Yumeng Liu, Dongyuan Zhan, *Advance versus Spot Selling in Queueing Systems: the Effect of
  Uncertainty Sources*, arXiv:2610.30156 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ProbabilityTheory

/-! ### 1. Sojourn Time and Symmetric Cutoff Equilibrium -/

section CutoffEquilibrium

/-- Expected sojourn time $(\mu - \lambda T)^{-1}$ in an $M/M/1$ queue with arrival rate
$\lambda$, service rate $\mu$, and joining cutoff $T$. -/
def mm1SojournTime (lam mu T : ℝ) : ℝ := (mu - lam * T)⁻¹

lemma mm1SojournTime_def (lam mu T : ℝ) : mm1SojournTime lam mu T = (mu - lam * T)⁻¹ := rfl

@[simp] lemma mm1SojournTime_zero_lam (mu T : ℝ) : mm1SojournTime 0 mu T = mu⁻¹ := by
  simp [mm1SojournTime_def]

@[simp] lemma mm1SojournTime_zero_cutoff (lam mu : ℝ) : mm1SojournTime lam mu 0 = mu⁻¹ := by
  simp [mm1SojournTime_def]

lemma mm1SojournTime_pos {lam mu T : ℝ} (h : 0 < mu - lam * T) :
    0 < mm1SojournTime lam mu T := inv_pos.mpr h

/-- For $\lambda > 0$, $T \mapsto W(\lambda, \mu, T)$ is strictly increasing on
$(-\infty, \mu / \lambda)$. -/
theorem mm1SojournTime_strictMono_cutoff {lam : ℝ} (hlam : 0 < lam) (mu : ℝ) :
    StrictMonoOn (fun T ↦ mm1SojournTime lam mu T) (Iio (mu / lam)) := fun _ _ _ hT₂ hlt ↦
  inv_strictAnti₀ (sub_pos.mpr ((lt_div_iff₀' hlam).mp hT₂)) (by nlinarith)

/-- The sojourn time $\mu \mapsto W(\lambda, \mu, T)$ is strictly decreasing on
$(\lambda T, \infty)$. -/
theorem mm1SojournTime_strictAnti_mu (lam T : ℝ) :
    StrictAntiOn (fun mu ↦ mm1SojournTime lam mu T) (Ioi (lam * T)) := fun _ hmu₁ _ _ hlt ↦
  inv_strictAnti₀ (sub_pos.mpr hmu₁) (sub_lt_sub_right hlt _)

private lemma hasDerivAt_cutoff_mul_mm1SojournTime {lam T mu : ℝ} (hsub : mu - lam * T ≠ 0) :
    HasDerivAt (fun m ↦ T * mm1SojournTime lam m T) (-(T / (mu - lam * T) ^ 2)) mu := by
  have hd : HasDerivAt (fun m : ℝ ↦ m - lam * T) 1 mu := (hasDerivAt_id mu).sub_const (lam * T)
  have hfun : (fun m ↦ T * mm1SojournTime lam m T) = fun m ↦ T * (m - lam * T)⁻¹ := rfl
  rw [hfun]; convert (hd.inv hsub).const_mul T using 1; ring

/-- For $T > 0$, $\mu \mapsto T\,W(\lambda, \mu, T)$ is strictly convex on
$(\lambda T, \infty)$. -/
theorem strictConvexOn_cutoff_mul_mm1SojournTime {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    StrictConvexOn ℝ (Ioi (lam * T)) (fun mu ↦ T * mm1SojournTime lam mu T) := by
  have hcont : ContinuousOn (fun mu ↦ T * mm1SojournTime lam mu T) (Ioi (lam * T)) := fun mu hmu ↦
    (hasDerivAt_cutoff_mul_mm1SojournTime (sub_pos.mpr hmu).ne').continuousAt.continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) hcont ?_
  rw [interior_Ioi]
  intro mu₁ hmu₁ mu₂ hmu₂ hlt
  have h1 : 0 < mu₁ - lam * T := sub_pos.mpr hmu₁
  have h2 : 0 < mu₂ - lam * T := sub_pos.mpr hmu₂
  rw [(hasDerivAt_cutoff_mul_mm1SojournTime h1.ne').deriv,
    (hasDerivAt_cutoff_mul_mm1SojournTime h2.ne').deriv]
  linarith [div_lt_div_of_pos_left hT (sq_pos_of_pos h1)
    (by nlinarith : (mu₁ - lam * T) ^ 2 < (mu₂ - lam * T) ^ 2)]

/-- Two-point strict Jensen inequality for $\mu \mapsto T\,W(\lambda, \mu, T)$ on
$(\lambda T, \infty)$. -/
theorem twoPoint_sojourn_convex_diff {lam T mu_l mu_h α : ℝ} (hT : 0 < T) (hl : lam * T < mu_l)
    (hlh : mu_l < mu_h) (hα0 : 0 < α) (hα1 : α < 1) :
    T * mm1SojournTime lam (α * mu_h + (1 - α) * mu_l) T <
      α * (T * mm1SojournTime lam mu_h T) + (1 - α) * (T * mm1SojournTime lam mu_l T) := by
  simpa [smul_eq_mul] using (strictConvexOn_cutoff_mul_mm1SojournTime hT lam).2
    (hl.trans hlh) hl hlh.ne' hα0 (sub_pos.mpr hα1) (by ring)

/-- Symmetric interior joining cutoff $\mu (v - p) / (\lambda (v - p) + 1)$. -/
def mm1Cutoff (lam mu v p : ℝ) : ℝ := mu * (v - p) / (lam * (v - p) + 1)

lemma mm1Cutoff_def (lam mu v p : ℝ) :
    mm1Cutoff lam mu v p = mu * (v - p) / (lam * (v - p) + 1) := rfl

@[simp] lemma mm1Cutoff_self (lam mu v : ℝ) : mm1Cutoff lam mu v v = 0 := by simp [mm1Cutoff_def]

@[simp] lemma mm1Cutoff_zero_mu (lam v p : ℝ) : mm1Cutoff lam 0 v p = 0 := by simp [mm1Cutoff_def]

lemma mm1Cutoff_eq_mul_mu (lam mu v p : ℝ) :
    mm1Cutoff lam mu v p = mu * ((v - p) / (lam * (v - p) + 1)) := by
  rw [mm1Cutoff_def, mul_div_assoc']

lemma mm1Cutoff_convexComb_mu (lam mu_h mu_l v p α : ℝ) :
    mm1Cutoff lam (α * mu_h + (1 - α) * mu_l) v p =
      α * mm1Cutoff lam mu_h v p + (1 - α) * mm1Cutoff lam mu_l v p := by
  simp only [mm1Cutoff_def]; ring

lemma mm1Cutoff_nonneg {lam mu v p : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hpv : p ≤ v) :
    0 ≤ mm1Cutoff lam mu v p := by
  rw [mm1Cutoff_def]; have : 0 ≤ v - p := sub_nonneg.mpr hpv; positivity

lemma mm1Cutoff_pos {lam mu v p : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hpv : p < v) :
    0 < mm1Cutoff lam mu v p := by
  rw [mm1Cutoff_def]; have : 0 < v - p := sub_pos.mpr hpv; positivity

lemma mm1Cutoff_lt_div {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hpv : p ≤ v) :
    mm1Cutoff lam mu v p < mu / lam := by
  have hsub : 0 ≤ v - p := sub_nonneg.mpr hpv
  rw [mm1Cutoff_def, div_lt_div_iff₀ (by positivity : 0 < lam * (v - p) + 1) hlam]; nlinarith

lemma mm1Cutoff_lt_one {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : mu ≤ lam)
    (hpv : p ≤ v) : mm1Cutoff lam mu v p < 1 :=
  (mm1Cutoff_lt_div hlam hmu hpv).trans_le ((div_le_one hlam).mpr hle)

/-- Nonnegative equilibrium joining cutoff $\mu \max(v - p, 0) / (\lambda \max(v - p, 0) + 1)$. -/
def mm1JoinCutoff (lam mu v p : ℝ) : ℝ := mm1Cutoff lam mu v (min p v)

lemma mm1JoinCutoff_def (lam mu v p : ℝ) :
    mm1JoinCutoff lam mu v p = mm1Cutoff lam mu v (min p v) := rfl

lemma mm1JoinCutoff_eq_max (lam mu v p : ℝ) :
    mm1JoinCutoff lam mu v p = mu * max (v - p) 0 / (lam * max (v - p) 0 + 1) := by
  rcases le_total p v with h | h <;> simp [mm1JoinCutoff_def, h, mm1Cutoff_def]

lemma mm1JoinCutoff_eq_of_le {lam mu v p : ℝ} (hpv : p ≤ v) :
    mm1JoinCutoff lam mu v p = mm1Cutoff lam mu v p := by rw [mm1JoinCutoff_def, min_eq_left hpv]

lemma mm1JoinCutoff_eq_zero_of_ge {lam mu v p : ℝ} (hvp : v ≤ p) :
    mm1JoinCutoff lam mu v p = 0 := by rw [mm1JoinCutoff_def, min_eq_right hvp, mm1Cutoff_self]

@[simp] lemma mm1JoinCutoff_self (lam mu v : ℝ) : mm1JoinCutoff lam mu v v = 0 :=
  mm1JoinCutoff_eq_zero_of_ge le_rfl

@[simp] lemma mm1JoinCutoff_zero_mu (lam v p : ℝ) : mm1JoinCutoff lam 0 v p = 0 := by
  simp [mm1JoinCutoff_def]

lemma mm1JoinCutoff_nonneg {lam mu v p : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 ≤ mm1JoinCutoff lam mu v p := mm1Cutoff_nonneg hlam hmu (min_le_right p v)

lemma mm1JoinCutoff_lt_div {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    mm1JoinCutoff lam mu v p < mu / lam := mm1Cutoff_lt_div hlam hmu (min_le_right p v)

lemma mm1JoinCutoff_convexComb_mu (lam mu_h mu_l v p α : ℝ) :
    mm1JoinCutoff lam (α * mu_h + (1 - α) * mu_l) v p =
      α * mm1JoinCutoff lam mu_h v p + (1 - α) * mm1JoinCutoff lam mu_l v p :=
  mm1Cutoff_convexComb_mu lam mu_h mu_l v (min p v) α

private lemma continuous_mm1JoinCutoff_aux {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) : Continuous (fun x ↦ mu * max (g x) 0 / (lam * max (g x) 0 + 1)) :=
  Continuous.div (continuous_const.mul (hg.max continuous_const))
    ((continuous_const.mul (hg.max continuous_const)).add continuous_const) fun x ↦ by
    have : 0 ≤ max (g x) 0 := le_max_right _ _; positivity

lemma continuous_mm1JoinCutoff_price {lam : ℝ} (hlam : 0 ≤ lam) (mu v : ℝ) :
    Continuous (fun p ↦ mm1JoinCutoff lam mu v p) := by
  simp only [mm1JoinCutoff_eq_max]
  exact continuous_mm1JoinCutoff_aux hlam mu (continuous_const.sub continuous_id)

lemma continuous_mm1JoinCutoff_val {lam : ℝ} (hlam : 0 ≤ lam) (mu p : ℝ) :
    Continuous (fun v ↦ mm1JoinCutoff lam mu v p) := by
  simp only [mm1JoinCutoff_eq_max]
  exact continuous_mm1JoinCutoff_aux hlam mu (continuous_id.sub continuous_const)

/-- Indifference equation at `mm1Cutoff`: $v - p - T\,W(\lambda, \mu, T) = 0$. -/
theorem mm1Cutoff_indifferent {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hpv : p ≤ v) :
    v - p - mm1Cutoff lam mu v p * mm1SojournTime lam mu (mm1Cutoff lam mu v p) = 0 := by
  rw [mm1SojournTime_def, mm1Cutoff_def]
  have hsub_vp : 0 ≤ v - p := sub_nonneg.mpr hpv
  have hden : 0 < lam * (v - p) + 1 := by positivity
  have hsub : mu - lam * (mu * (v - p) / (lam * (v - p) + 1)) ≠ 0 := by
    have hcalc : mu - lam * (mu * (v - p) / (lam * (v - p) + 1)) = mu / (lam * (v - p) + 1) := by
      field_simp [hden.ne']; ring
    rw [hcalc]; exact (div_pos hmu hden).ne'
  field_simp [hden.ne', hsub]; ring

/-- Unique symmetric cutoff characterization on $[0, \mu / \lambda)$. -/
theorem mm1Cutoff_iff_indifferent {lam mu v p T : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hpv : p ≤ v) (hT : T ∈ Ico 0 (mu / lam)) :
    v - p - T * mm1SojournTime lam mu T = 0 ↔ T = mm1Cutoff lam mu v p := by
  have hsub : 0 < mu - lam * T := sub_pos.mpr ((lt_div_iff₀' hlam).mp hT.2)
  have hsub_vp : 0 ≤ v - p := sub_nonneg.mpr hpv
  have hden : 0 < lam * (v - p) + 1 := by positivity
  rw [mm1SojournTime_def, mm1Cutoff_def]
  refine ⟨fun heq ↦ ?_, fun hTeq ↦ by rw [hTeq]; exact mm1Cutoff_indifferent hlam hmu hpv⟩
  have hmul : (v - p) * (mu - lam * T) - T = 0 := by
    have := congrArg (· * (mu - lam * T)) heq
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hsub.ne', mul_one, zero_mul] at this; linarith
  exact (eq_div_iff hden.ne').mpr (by linarith)

/-- Left inverse of $p(T) = v - T\,W(\lambda, \mu, T)$ on $(-\infty, \mu / \lambda)$. -/
theorem mm1Cutoff_sub_sojourn_eq {lam mu v T : ℝ} (hmu : 0 < mu) (hT : lam * T < mu) :
    mm1Cutoff lam mu v (v - T * mm1SojournTime lam mu T) = T := by
  have hsub : 0 < mu - lam * T := sub_pos.mpr hT
  rw [mm1SojournTime_def, mm1Cutoff_def]
  have hv : v - (v - T * (mu - lam * T)⁻¹) = T * (mu - lam * T)⁻¹ := by ring
  have hden : lam * (T * (mu - lam * T)⁻¹) + 1 = mu / (mu - lam * T) := by
    field_simp [hsub.ne']; ring
  rw [hv, hden]; field_simp [hsub.ne', hmu.ne']
  exact mul_div_cancel_right₀ T (by linarith [hsub] : mu - T * lam ≠ 0)

lemma mm1Cutoff_zero_eq_balkCutoff (lam mu v : ℝ) :
    mm1Cutoff lam mu v 0 = mu * v / (lam * v + 1) := by simp [mm1Cutoff_def]

end CutoffEquilibrium

/-! ### 2. Revenue Functions and Closed-Form Single-Price Optimum -/

section RevenueAndOptimum

/-- Posted-price revenue rate $\lambda p\, \mathrm{mm1Cutoff}(\lambda, \mu, v, p)$ for $p \le v$. -/
def mm1PriceRevenue (lam mu v p : ℝ) : ℝ := lam * p * mm1Cutoff lam mu v p

lemma mm1PriceRevenue_def (lam mu v p : ℝ) :
    mm1PriceRevenue lam mu v p = lam * p * mm1Cutoff lam mu v p := rfl

@[simp] lemma mm1PriceRevenue_zero (lam mu v : ℝ) : mm1PriceRevenue lam mu v 0 = 0 := by
  simp [mm1PriceRevenue_def]

@[simp] lemma mm1PriceRevenue_self (lam mu v : ℝ) : mm1PriceRevenue lam mu v v = 0 := by
  simp [mm1PriceRevenue_def]

@[simp] lemma mm1PriceRevenue_zero_mu (lam v p : ℝ) : mm1PriceRevenue lam 0 v p = 0 := by
  simp [mm1PriceRevenue_def]

lemma mm1PriceRevenue_nonneg {lam mu v p : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hp : 0 ≤ p) (hpv : p ≤ v) : 0 ≤ mm1PriceRevenue lam mu v p :=
  mul_nonneg (mul_nonneg hlam hp) (mm1Cutoff_nonneg hlam hmu hpv)

lemma mm1PriceRevenue_pos {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hp : 0 < p) (hpv : p < v) : 0 < mm1PriceRevenue lam mu v p :=
  mul_pos (mul_pos hlam hp) (mm1Cutoff_pos hlam.le hmu hpv)

lemma mm1PriceRevenue_convexComb_mu (lam mu_h mu_l v p α : ℝ) :
    mm1PriceRevenue lam (α * mu_h + (1 - α) * mu_l) v p =
      α * mm1PriceRevenue lam mu_h v p + (1 - α) * mm1PriceRevenue lam mu_l v p := by
  simp only [mm1PriceRevenue_def, mm1Cutoff_convexComb_mu]; ring

/-- Global posted-price revenue rate $\lambda p\, \mathrm{mm1JoinCutoff}(\lambda, \mu, v, p)$. -/
def mm1JoinRevenue (lam mu v p : ℝ) : ℝ := lam * p * mm1JoinCutoff lam mu v p

lemma mm1JoinRevenue_def (lam mu v p : ℝ) :
    mm1JoinRevenue lam mu v p = lam * p * mm1JoinCutoff lam mu v p := rfl

@[simp] lemma mm1JoinRevenue_zero (lam mu v : ℝ) : mm1JoinRevenue lam mu v 0 = 0 := by
  simp [mm1JoinRevenue_def]

@[simp] lemma mm1JoinRevenue_self (lam mu v : ℝ) : mm1JoinRevenue lam mu v v = 0 := by
  simp [mm1JoinRevenue_def]

@[simp] lemma mm1JoinRevenue_zero_mu (lam v p : ℝ) : mm1JoinRevenue lam 0 v p = 0 := by
  simp [mm1JoinRevenue_def]

lemma mm1JoinRevenue_eq_of_le {lam mu v p : ℝ} (hpv : p ≤ v) :
    mm1JoinRevenue lam mu v p = mm1PriceRevenue lam mu v p := by
  rw [mm1JoinRevenue_def, mm1PriceRevenue_def, mm1JoinCutoff_eq_of_le hpv]

lemma mm1JoinRevenue_eq_zero_of_ge {lam mu v p : ℝ} (hvp : v ≤ p) :
    mm1JoinRevenue lam mu v p = 0 := by
  rw [mm1JoinRevenue_def, mm1JoinCutoff_eq_zero_of_ge hvp, mul_zero]

lemma mm1JoinRevenue_nonneg {lam mu v p : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hp : 0 ≤ p) :
    0 ≤ mm1JoinRevenue lam mu v p :=
  mul_nonneg (mul_nonneg hlam hp) (mm1JoinCutoff_nonneg hlam hmu)

lemma mm1JoinRevenue_convexComb_mu (lam mu_h mu_l v p α : ℝ) :
    mm1JoinRevenue lam (α * mu_h + (1 - α) * mu_l) v p =
      α * mm1JoinRevenue lam mu_h v p + (1 - α) * mm1JoinRevenue lam mu_l v p := by
  simp only [mm1JoinRevenue_def, mm1JoinCutoff_convexComb_mu]; ring

lemma continuous_mm1JoinRevenue_price {lam : ℝ} (hlam : 0 ≤ lam) (mu v : ℝ) :
    Continuous (fun p ↦ mm1JoinRevenue lam mu v p) :=
  (continuous_const.mul continuous_id).mul (continuous_mm1JoinCutoff_price hlam mu v)

lemma continuous_mm1JoinRevenue_val {lam : ℝ} (hlam : 0 ≤ lam) (mu p : ℝ) :
    Continuous (fun v ↦ mm1JoinRevenue lam mu v p) :=
  continuous_const.mul (continuous_mm1JoinCutoff_val hlam mu p)

lemma mm1JoinRevenue_le_mul {lam mu v p : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hp : 0 ≤ p) :
    mm1JoinRevenue lam mu v p ≤ mu * p := by
  rw [mm1JoinRevenue_def, mm1JoinCutoff_eq_max]
  have hmax : 0 ≤ max (v - p) 0 := le_max_right _ _
  have hfrac : lam * max (v - p) 0 / (lam * max (v - p) 0 + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  calc lam * p * (mu * max (v - p) 0 / (lam * max (v - p) 0 + 1))
      = (mu * p) * (lam * max (v - p) 0 / (lam * max (v - p) 0 + 1)) := by ring
    _ ≤ mu * p := mul_le_of_le_one_right (mul_nonneg hmu hp) hfrac

lemma mm1JoinRevenue_le_mul_val {lam mu v p : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hv : 0 ≤ v) : mm1JoinRevenue lam mu v p ≤ mu * v := by
  by_cases hpv : p ≤ v
  · by_cases hp : 0 ≤ p
    · exact (mm1JoinRevenue_le_mul hlam hmu hp).trans (mul_le_mul_of_nonneg_left hpv hmu)
    · rw [mm1JoinRevenue_def]
      exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam
        (lt_of_not_ge hp).le) (mm1JoinCutoff_nonneg hlam hmu)).trans (mul_nonneg hmu hv)
  · rw [mm1JoinRevenue_eq_zero_of_ge (le_of_not_ge hpv)]; exact mul_nonneg hmu hv

/-- Cutoff-parametrized revenue rate $\lambda T (v - T\, W(\lambda, \mu, T))$. -/
def mm1CutoffRevenue (lam mu v T : ℝ) : ℝ := lam * T * (v - T * mm1SojournTime lam mu T)

lemma mm1CutoffRevenue_def (lam mu v T : ℝ) :
    mm1CutoffRevenue lam mu v T = lam * T * (v - T * mm1SojournTime lam mu T) := rfl

@[simp] lemma mm1CutoffRevenue_zero (lam mu v : ℝ) : mm1CutoffRevenue lam mu v 0 = 0 := by
  simp [mm1CutoffRevenue_def]

lemma mm1PriceRevenue_eq_mm1CutoffRevenue {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hpv : p ≤ v) :
    mm1PriceRevenue lam mu v p = mm1CutoffRevenue lam mu v (mm1Cutoff lam mu v p) := by
  have hp_eq : p = v - mm1Cutoff lam mu v p * mm1SojournTime lam mu (mm1Cutoff lam mu v p) := by
    linarith [mm1Cutoff_indifferent hlam hmu hpv]
  rw [mm1PriceRevenue_def, mm1CutoffRevenue_def]
  calc lam * p * mm1Cutoff lam mu v p = lam * mm1Cutoff lam mu v p * p := by ring
    _ = _ := by rw [← hp_eq]

lemma mm1CutoffRevenue_eq_mm1PriceRevenue {lam mu v T : ℝ} (hmu : 0 < mu) (hT : lam * T < mu) :
    mm1CutoffRevenue lam mu v T = mm1PriceRevenue lam mu v (v - T * mm1SojournTime lam mu T) := by
  rw [mm1PriceRevenue_def, mm1Cutoff_sub_sojourn_eq hmu hT, mm1CutoffRevenue_def]; ring

lemma mm1CutoffRevenue_balkCutoff {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 ≤ v) :
    mm1CutoffRevenue lam mu v (mm1Cutoff lam mu v 0) = 0 := by
  rw [← mm1PriceRevenue_eq_mm1CutoffRevenue hlam hmu hv, mm1PriceRevenue_zero]

lemma mm1CutoffRevenue_nonneg_iff {lam mu v T : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hv : 0 ≤ v) (hT : T ∈ Ico 0 (mu / lam)) :
    0 ≤ mm1CutoffRevenue lam mu v T ↔ T ≤ mm1Cutoff lam mu v 0 := by
  rw [mm1CutoffRevenue_def, mm1SojournTime_def, mm1Cutoff_zero_eq_balkCutoff]
  have hsub : 0 < mu - lam * T := sub_pos.mpr ((lt_div_iff₀' hlam).mp hT.2)
  have hden : 0 < lam * v + 1 := by positivity
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · simp [div_nonneg (mul_nonneg hmu.le hv) hden.le]
  · rw [mul_nonneg_iff_of_pos_left (mul_pos hlam hTpos), sub_nonneg, mul_inv_le_iff₀ hsub,
      le_div_iff₀ hden]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma mm1CutoffRevenue_pos_iff {lam mu v T : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hT : T ∈ Ico 0 (mu / lam)) :
    0 < mm1CutoffRevenue lam mu v T ↔ T ∈ Ioo 0 (mm1Cutoff lam mu v 0) := by
  rw [mm1CutoffRevenue_def, mm1SojournTime_def, mm1Cutoff_zero_eq_balkCutoff]
  have hsub : 0 < mu - lam * T := sub_pos.mpr ((lt_div_iff₀' hlam).mp hT.2)
  have hden : 0 < lam * v + 1 := by positivity
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · simp
  · rw [mul_pos_iff_of_pos_left (mul_pos hlam hTpos), sub_pos, mul_inv_lt_iff₀ hsub, mem_Ioo,
      lt_div_iff₀ hden]; exact ⟨fun h ↦ ⟨hTpos, by linarith⟩, fun ⟨_, h⟩ ↦ by linarith⟩

lemma mm1CutoffRevenue_convexComb_val (lam mu v_h v_l T α : ℝ) :
    mm1CutoffRevenue lam mu (α * v_h + (1 - α) * v_l) T =
      α * mm1CutoffRevenue lam mu v_h T + (1 - α) * mm1CutoffRevenue lam mu v_l T := by
  simp only [mm1CutoffRevenue_def]; ring

/-- Closed-form revenue-maximizing posted price $(1 + \lambda v - \sqrt{1 + \lambda v}) / \lambda$.
-/
def mm1OptPrice (lam v : ℝ) : ℝ := (1 + lam * v - Real.sqrt (1 + lam * v)) / lam

lemma mm1OptPrice_def (lam v : ℝ) :
    mm1OptPrice lam v = (1 + lam * v - Real.sqrt (1 + lam * v)) / lam := rfl

@[simp] lemma mm1OptPrice_zero (lam : ℝ) : mm1OptPrice lam 0 = 0 := by simp [mm1OptPrice_def]

/-- Closed-form revenue-maximizing joining cutoff $(\mu / \lambda)(1 - (1 + \lambda v)^{-1/2})$. -/
def mm1OptCutoff (lam mu v : ℝ) : ℝ := (mu / lam) * (1 - (Real.sqrt (1 + lam * v))⁻¹)

lemma mm1OptCutoff_def (lam mu v : ℝ) :
    mm1OptCutoff lam mu v = (mu / lam) * (1 - (Real.sqrt (1 + lam * v))⁻¹) := rfl

@[simp] lemma mm1OptCutoff_zero_mu (lam v : ℝ) : mm1OptCutoff lam 0 v = 0 := by
  simp [mm1OptCutoff_def]

@[simp] lemma mm1OptCutoff_zero_val (lam mu : ℝ) : mm1OptCutoff lam mu 0 = 0 := by
  simp [mm1OptCutoff_def]

/-- Closed-form optimal single-price revenue $\mu (\sqrt{1 + \lambda v} - 1)^2 / \lambda$. -/
def mm1OptRevenue (lam mu v : ℝ) : ℝ := mu * (Real.sqrt (1 + lam * v) - 1) ^ 2 / lam

lemma mm1OptRevenue_def (lam mu v : ℝ) :
    mm1OptRevenue lam mu v = mu * (Real.sqrt (1 + lam * v) - 1) ^ 2 / lam := rfl

@[simp] lemma mm1OptRevenue_zero_mu (lam v : ℝ) : mm1OptRevenue lam 0 v = 0 := by
  simp [mm1OptRevenue_def]

@[simp] lemma mm1OptRevenue_zero_val (lam mu : ℝ) : mm1OptRevenue lam mu 0 = 0 := by
  simp [mm1OptRevenue_def]

private lemma one_lt_sqrt_one_add {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    1 < Real.sqrt (1 + lam * v) := Real.lt_sqrt_of_sq_lt (by nlinarith)

private lemma one_le_sqrt_one_add {lam v : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) :
    1 ≤ Real.sqrt (1 + lam * v) := Real.le_sqrt_of_sq_le (by nlinarith)

lemma mm1OptPrice_nonneg {lam v : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) : 0 ≤ mm1OptPrice lam v := by
  have hs := one_le_sqrt_one_add hlam hv
  have hs2 : Real.sqrt (1 + lam * v) ^ 2 = 1 + lam * v := Real.sq_sqrt (by positivity)
  rw [mm1OptPrice_def]; exact div_nonneg (by nlinarith) hlam

lemma mm1OptPrice_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) : 0 < mm1OptPrice lam v := by
  have hs := one_lt_sqrt_one_add hlam hv
  have hs2 : Real.sqrt (1 + lam * v) ^ 2 = 1 + lam * v := Real.sq_sqrt (by positivity)
  rw [mm1OptPrice_def]; exact div_pos (by nlinarith) hlam

lemma mm1OptPrice_le {lam v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) : mm1OptPrice lam v ≤ v := by
  rw [mm1OptPrice_def, div_le_iff₀ hlam]; linarith [one_le_sqrt_one_add hlam.le hv]

lemma mm1OptPrice_lt {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) : mm1OptPrice lam v < v := by
  rw [mm1OptPrice_def, div_lt_iff₀ hlam]; linarith [one_lt_sqrt_one_add hlam hv]

private lemma sqrt_one_add_strictMono {lam : ℝ} (hlam : 0 < lam) {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁)
    (hlt : v₁ < v₂) : Real.sqrt (1 + lam * v₁) < Real.sqrt (1 + lam * v₂) :=
  Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

lemma mm1OptPrice_strictMono_val {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (mm1OptPrice lam) (Ici 0) := fun v₁ hv₁ v₂ _ hlt ↦ by
  have h1 := one_le_sqrt_one_add hlam.le hv₁
  have h12 := sqrt_one_add_strictMono hlam hv₁ hlt
  have hs1 : Real.sqrt (1 + lam * v₁) ^ 2 = 1 + lam * v₁ :=
    Real.sq_sqrt (by have : 0 ≤ v₁ := hv₁; positivity)
  have hs2 : Real.sqrt (1 + lam * v₂) ^ 2 = 1 + lam * v₂ :=
    Real.sq_sqrt (by have : 0 ≤ v₁ := hv₁; nlinarith)
  rw [mm1OptPrice_def, mm1OptPrice_def]; exact div_lt_div_of_pos_right (by nlinarith) hlam

lemma mm1OptCutoff_eq_mm1Cutoff_optPrice {lam mu v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) :
    mm1OptCutoff lam mu v = mm1Cutoff lam mu v (mm1OptPrice lam v) := by
  have hs_pos : 0 < Real.sqrt (1 + lam * v) :=
    lt_of_lt_of_le zero_lt_one (one_le_sqrt_one_add hlam.le hv)
  have hsub : v - (1 + lam * v - Real.sqrt (1 + lam * v)) / lam =
      (Real.sqrt (1 + lam * v) - 1) / lam := by field_simp [hlam.ne']; ring
  rw [mm1OptCutoff_def, mm1Cutoff_def, mm1OptPrice_def, hsub]
  field_simp [hlam.ne', hs_pos.ne']; ring

lemma mm1OptCutoff_nonneg {lam mu v : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hv : 0 ≤ v) :
    0 ≤ mm1OptCutoff lam mu v := mul_nonneg (div_nonneg hmu hlam)
  (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_sqrt_one_add hlam hv)))

lemma mm1OptCutoff_pos {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    0 < mm1OptCutoff lam mu v := mul_pos (div_pos hmu hlam)
  (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_sqrt_one_add hlam hv)))

lemma mm1OptCutoff_lt_balkCutoff {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    mm1OptCutoff lam mu v < mm1Cutoff lam mu v 0 := by
  have hs := one_lt_sqrt_one_add hlam hv
  have hs2 : Real.sqrt (1 + lam * v) ^ 2 = 1 + lam * v := Real.sq_sqrt (by positivity)
  have hden : 0 < lam * v + 1 := by positivity
  have h1 : 1 - (Real.sqrt (1 + lam * v))⁻¹ =
      (Real.sqrt (1 + lam * v) - 1) / Real.sqrt (1 + lam * v) := by field_simp [hs.ne']
  rw [mm1OptCutoff_def, mm1Cutoff_zero_eq_balkCutoff, div_mul_eq_mul_div,
    div_lt_div_iff₀ hlam hden, h1]
  have hlt : (Real.sqrt (1 + lam * v) - 1) / Real.sqrt (1 + lam * v) * (lam * v + 1) <
      lam * v := by rw [div_mul_eq_mul_div, div_lt_iff₀ (zero_lt_one.trans hs)]; nlinarith
  nlinarith

lemma mm1OptCutoff_lt_div {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 ≤ v) :
    mm1OptCutoff lam mu v < mu / lam := by
  rw [mm1OptCutoff_eq_mm1Cutoff_optPrice hlam hv]
  exact mm1Cutoff_lt_div hlam hmu (mm1OptPrice_le hlam hv)

lemma mm1OptRevenue_nonneg {lam mu v : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 ≤ mm1OptRevenue lam mu v := by rw [mm1OptRevenue_def]; positivity

lemma mm1OptRevenue_pos {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v) :
    0 < mm1OptRevenue lam mu v := div_pos (mul_pos hmu
  (sq_pos_of_pos (sub_pos.mpr (one_lt_sqrt_one_add hlam hv)))) hlam

lemma mm1OptRevenue_linear_mu (lam c mu v : ℝ) :
    mm1OptRevenue lam (c * mu) v = c * mm1OptRevenue lam mu v := by
  simp only [mm1OptRevenue_def]; ring

lemma mm1OptRevenue_convexComb_mu (lam mu_h mu_l v α : ℝ) :
    mm1OptRevenue lam (α * mu_h + (1 - α) * mu_l) v =
      α * mm1OptRevenue lam mu_h v + (1 - α) * mm1OptRevenue lam mu_l v := by
  simp only [mm1OptRevenue_def]; ring

lemma mm1OptRevenue_strictMono_val {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    StrictMonoOn (mm1OptRevenue lam mu) (Ici 0) := fun v₁ hv₁ v₂ _ hlt ↦ by
  have h1 := one_le_sqrt_one_add hlam.le hv₁
  have h12 := sqrt_one_add_strictMono hlam hv₁ hlt
  have hsub : 0 ≤ Real.sqrt (1 + lam * v₁) - 1 := sub_nonneg.mpr h1
  rw [mm1OptRevenue_def, mm1OptRevenue_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) hmu) hlam

/-- First derivative of posted-price revenue $p \mapsto R_p(\lambda, \mu, v, p)$. -/
theorem hasDerivAt_mm1PriceRevenue {lam mu v p : ℝ} (hden : lam * (v - p) + 1 ≠ 0) :
    HasDerivAt (fun x ↦ mm1PriceRevenue lam mu v x)
      (lam * mu * (v - 2 * p + lam * (v - p) ^ 2) / (lam * (v - p) + 1) ^ 2) p := by
  have hsub : HasDerivAt (fun x : ℝ ↦ v - x) (-1) p := (hasDerivAt_id p).const_sub v
  have hu : HasDerivAt (fun x ↦ lam * x * (mu * (v - x))) (lam * mu * (v - 2 * p)) p := by
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x) lam p := by
      simpa using (hasDerivAt_id p).const_mul lam
    convert h1.mul (hsub.const_mul mu) using 1; ring
  have hw : HasDerivAt (fun x ↦ lam * (v - x) + 1) (-lam) p := by
    convert (hsub.const_mul lam).add_const 1 using 1; ring
  have hfun : (fun x ↦ mm1PriceRevenue lam mu v x) =
      fun x ↦ (lam * x * (mu * (v - x))) / (lam * (v - x) + 1) := by
    ext x; rw [mm1PriceRevenue_def, mm1Cutoff_def]; ring
  rw [hfun]; convert hu.div hw hden using 1; field_simp [hden]; ring

private lemma mm1PriceRevenue_deriv_eq {lam mu v p : ℝ} (hden : lam * (v - p) + 1 ≠ 0) :
    lam * mu * (v - 2 * p + lam * (v - p) ^ 2) / (lam * (v - p) + 1) ^ 2 =
      mu * (1 - (1 + lam * v) / (lam * (v - p) + 1) ^ 2) := by field_simp [hden]; ring

/-- Vanishing of the derivative of $p \mapsto R_p(\lambda, \mu, v, p)$ at `mm1OptPrice`. -/
theorem deriv_mm1PriceRevenue_optPrice_eq_zero {lam mu v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) :
    deriv (fun p ↦ mm1PriceRevenue lam mu v p) (mm1OptPrice lam v) = 0 := by
  have hs_pos : 0 < Real.sqrt (1 + lam * v) := by positivity
  have hs2 : Real.sqrt (1 + lam * v) ^ 2 = 1 + lam * v := Real.sq_sqrt (by positivity)
  have hden_eq : lam * (v - mm1OptPrice lam v) + 1 = Real.sqrt (1 + lam * v) := by
    rw [mm1OptPrice_def]; field_simp [hlam.ne']; ring
  have hd := hasDerivAt_mm1PriceRevenue (lam := lam) (mu := mu) (v := v)
    (p := mm1OptPrice lam v) (by rw [hden_eq]; exact hs_pos.ne')
  rw [hd.deriv, mm1PriceRevenue_deriv_eq (by rw [hden_eq]; exact hs_pos.ne'), hden_eq,
    hs2, div_self (by positivity), sub_self, mul_zero]

/-- Strict concavity of $p \mapsto R_p(\lambda, \mu, v, p)$ on $(-\infty, v + \lambda^{-1})$. -/
theorem strictConcaveOn_mm1PriceRevenue {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hv : 0 < 1 + lam * v) :
    StrictConcaveOn ℝ (Iio (v + lam⁻¹)) (fun p ↦ mm1PriceRevenue lam mu v p) := by
  have hden_pos : ∀ p ∈ Iio (v + lam⁻¹), 0 < lam * (v - p) + 1 := fun p hp ↦ by
    have h1 : lam * p < lam * v + 1 := by
      calc lam * p < lam * (v + lam⁻¹) := mul_lt_mul_of_pos_left hp hlam
        _ = lam * v + 1 := by field_simp [hlam.ne']
    linarith
  have hcont : ContinuousOn (fun p ↦ mm1PriceRevenue lam mu v p) (Iio (v + lam⁻¹)) := fun p hp ↦
    (hasDerivAt_mm1PriceRevenue (hden_pos p hp).ne').continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Iio _) hcont ?_
  rw [interior_Iio]
  intro p₁ hp₁ p₂ hp₂ hlt
  have hd1 := hden_pos p₁ hp₁; have hd2 := hden_pos p₂ hp₂
  rw [(hasDerivAt_mm1PriceRevenue hd1.ne').deriv, (hasDerivAt_mm1PriceRevenue hd2.ne').deriv,
    mm1PriceRevenue_deriv_eq hd1.ne', mm1PriceRevenue_deriv_eq hd2.ne']
  have hdec : lam * (v - p₂) + 1 < lam * (v - p₁) + 1 := by
    have : lam * p₁ < lam * p₂ := mul_lt_mul_of_pos_left hlt hlam; linarith
  have hdiv : (1 + lam * v) / (lam * (v - p₁) + 1) ^ 2 <
      (1 + lam * v) / (lam * (v - p₂) + 1) ^ 2 :=
    div_lt_div_of_pos_left hv (sq_pos_of_pos hd2) (by nlinarith)
  nlinarith

/-- Strict concavity of $p \mapsto R_p(\lambda, \mu, v, p)$ on $[0, v]$. -/
theorem strictConcaveOn_mm1PriceRevenue_Icc {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    StrictConcaveOn ℝ (Icc 0 v) (fun p ↦ mm1PriceRevenue lam mu v p) := by
  by_cases hv : 0 ≤ v
  · have hsub : Icc 0 v ⊆ Iio (v + lam⁻¹) := fun p hp ↦
      show p < v + lam⁻¹ by linarith [hp.2, inv_pos.mpr hlam]
    have hbase := strictConcaveOn_mm1PriceRevenue hlam hmu (v := v) (by positivity)
    exact ⟨convex_Icc 0 v, fun _ hx _ hy hne _ _ ha hb hab ↦
      hbase.2 (hsub hx) (hsub hy) hne ha hb hab⟩
  · rw [Icc_eq_empty (by linarith)]
    exact ⟨convex_empty, fun _ hx ↦ False.elim (notMem_empty _ hx)⟩

/-- Value of posted-price revenue at the optimal price $p^*$. -/
theorem mm1PriceRevenue_mm1OptPrice_eq {lam mu v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) :
    mm1PriceRevenue lam mu v (mm1OptPrice lam v) = mm1OptRevenue lam mu v := by
  set s := Real.sqrt (1 + lam * v)
  have hs_pos : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 + lam * v := Real.sq_sqrt (by positivity)
  rw [mm1PriceRevenue_def, mm1Cutoff_def, mm1OptPrice_def, mm1OptRevenue_def]
  have hden : lam * (v - (1 + lam * v - s) / lam) + 1 = s := by field_simp [hlam.ne']; ring
  have hvsub : v - (1 + lam * v - s) / lam = (s - 1) / lam := by field_simp [hlam.ne']; ring
  have hnum : 1 + lam * v - s = s * (s - 1) := by rw [← hs2]; ring
  change lam * ((1 + lam * v - s) / lam) * (mu * (v - (1 + lam * v - s) / lam) /
    (lam * (v - (1 + lam * v - s) / lam) + 1)) = mu * (s - 1) ^ 2 / lam
  rw [hden, hvsub, hnum]; field_simp [hlam.ne', hs_pos.ne']

private lemma mm1OptRevenue_sub_mm1PriceRevenue {lam mu v p : ℝ} (hlam : lam ≠ 0)
    (hv : 0 ≤ 1 + lam * v) (hden : lam * (v - p) + 1 ≠ 0) :
    mm1OptRevenue lam mu v - mm1PriceRevenue lam mu v p =
      mu * (lam * (v - p) + 1 - Real.sqrt (1 + lam * v)) ^ 2 /
        (lam * (lam * (v - p) + 1)) := by
  set s := Real.sqrt (1 + lam * v)
  have hs2 : s ^ 2 = 1 + lam * v := Real.sq_sqrt hv
  rw [mm1OptRevenue_def, mm1PriceRevenue_def, mm1Cutoff_def]
  change mu * (s - 1) ^ 2 / lam - lam * p * (mu * (v - p) / (lam * (v - p) + 1)) =
    mu * (lam * (v - p) + 1 - s) ^ 2 / (lam * (lam * (v - p) + 1))
  field_simp [hlam, hden]
  have h2 : lam * p = s ^ 2 - (lam * (v - p) + 1) := by rw [hs2]; ring
  calc mu * ((s - 1) ^ 2 * (lam * (v - p) + 1) - lam ^ 2 * p * (v - p))
      = mu * ((s - 1) ^ 2 * (lam * (v - p) + 1) -
          (s ^ 2 - (lam * (v - p) + 1)) * ((lam * (v - p) + 1) - 1)) := by rw [← h2]; ring
    _ = mu * (lam * (v - p) + 1 - s) ^ 2 := by ring

/-- Global optimality of `mm1OptRevenue` over $p \in [0, v]$. -/
theorem mm1PriceRevenue_le_mm1OptRevenue {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hv : 0 ≤ v) (hp : p ∈ Icc 0 v) :
    mm1PriceRevenue lam mu v p ≤ mm1OptRevenue lam mu v := by
  have hden : 0 < lam * (v - p) + 1 := by have : 0 ≤ v - p := sub_nonneg.mpr hp.2; positivity
  have hdiff := mm1OptRevenue_sub_mm1PriceRevenue hlam.ne' (by positivity : 0 ≤ 1 + lam * v)
    (mu := mu) (p := p) hden.ne'
  have hrhs : 0 ≤ mu * (lam * (v - p) + 1 - Real.sqrt (1 + lam * v)) ^ 2 /
      (lam * (lam * (v - p) + 1)) := by positivity
  linarith

/-- Uniqueness of the maximizing price on $[0, v]$ for $\lambda, \mu > 0$ and $v \ge 0$. -/
theorem mm1PriceRevenue_eq_mm1OptRevenue_iff {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hv : 0 ≤ v) (hp : p ∈ Icc 0 v) :
    mm1PriceRevenue lam mu v p = mm1OptRevenue lam mu v ↔ p = mm1OptPrice lam v := by
  have hden : 0 < lam * (v - p) + 1 := by have : 0 ≤ v - p := sub_nonneg.mpr hp.2; positivity
  have hdiff := mm1OptRevenue_sub_mm1PriceRevenue hlam.ne' (by positivity : 0 ≤ 1 + lam * v)
    (mu := mu) (p := p) hden.ne'
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, mm1PriceRevenue_mm1OptPrice_eq hlam hv]⟩
  have hzero : mu * (lam * (v - p) + 1 - Real.sqrt (1 + lam * v)) ^ 2 /
      (lam * (lam * (v - p) + 1)) = 0 := by linarith
  have hnum0 : mu * (lam * (v - p) + 1 - Real.sqrt (1 + lam * v)) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (mul_pos hlam hden).ne'
  have hlin : lam * (v - p) + 1 - Real.sqrt (1 + lam * v) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum0).resolve_left hmu.ne')
  rw [mm1OptPrice_def]; field_simp [hlam.ne']; linarith

/-- Global optimality of `mm1OptRevenue` over all nonnegative posted prices $p \ge 0$. -/
theorem mm1JoinRevenue_le_mm1OptRevenue {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hv : 0 ≤ v) (hp : 0 ≤ p) :
    mm1JoinRevenue lam mu v p ≤ mm1OptRevenue lam mu v := by
  by_cases hpv : p ≤ v
  · rw [mm1JoinRevenue_eq_of_le hpv]; exact mm1PriceRevenue_le_mm1OptRevenue hlam hmu hv ⟨hp, hpv⟩
  · rw [mm1JoinRevenue_eq_zero_of_ge (le_of_not_ge hpv)]; exact mm1OptRevenue_nonneg hlam.le hmu

/-- Uniqueness of the maximizing posted price over $p \ge 0$ when $\lambda, \mu, v > 0$. -/
theorem mm1JoinRevenue_eq_mm1OptRevenue_iff {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hv : 0 < v) (hp : 0 ≤ p) :
    mm1JoinRevenue lam mu v p = mm1OptRevenue lam mu v ↔ p = mm1OptPrice lam v := by
  by_cases hpv : p ≤ v
  · rw [mm1JoinRevenue_eq_of_le hpv]
    exact mm1PriceRevenue_eq_mm1OptRevenue_iff hlam hmu hv.le ⟨hp, hpv⟩
  · rw [mm1JoinRevenue_eq_zero_of_ge (le_of_not_ge hpv)]
    have hopt_pos := mm1OptRevenue_pos hlam hmu hv
    have hopt_lt := mm1OptPrice_lt hlam hv
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith [lt_of_not_ge hpv]⟩

/-- `mm1OptPrice lam v` is a global maximizer of `mm1JoinRevenue lam mu v` on $[0, \infty)$. -/
theorem isMaxOn_mm1JoinRevenue_mm1OptPrice {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hv : 0 ≤ v) :
    IsMaxOn (mm1JoinRevenue lam mu v) (Ici 0) (mm1OptPrice lam v) := fun p hp ↦ by
  rw [mm1JoinRevenue_eq_of_le (mm1OptPrice_le hlam hv), mm1PriceRevenue_mm1OptPrice_eq hlam hv]
  exact mm1JoinRevenue_le_mm1OptRevenue hlam hmu hv hp

/-- Derivative of posted-price revenue $v \mapsto R_p(\lambda, \mu, v, p)$ with respect to $v$. -/
theorem hasDerivAt_mm1PriceRevenue_val {lam mu v p : ℝ} (hden : lam * (v - p) + 1 ≠ 0) :
    HasDerivAt (fun x ↦ mm1PriceRevenue lam mu x p)
      (lam * mu * p / (lam * (v - p) + 1) ^ 2) v := by
  have hsub : HasDerivAt (fun x : ℝ ↦ x - p) 1 v := (hasDerivAt_id v).sub_const p
  have hu : HasDerivAt (fun x ↦ lam * p * (mu * (x - p))) (lam * p * mu) v := by
    simpa using (hsub.const_mul mu).const_mul (lam * p)
  have hw : HasDerivAt (fun x ↦ lam * (x - p) + 1) lam v := by
    simpa using (hsub.const_mul lam).add_const 1
  have hfun : (fun x ↦ mm1PriceRevenue lam mu x p) =
      fun x ↦ (lam * p * (mu * (x - p))) / (lam * (x - p) + 1) := by
    ext x; rw [mm1PriceRevenue_def, mm1Cutoff_def]; ring
  rw [hfun]; convert hu.div hw hden using 1; field_simp [hden]; ring

/-- Strict concavity of $v \mapsto R_p(\lambda, \mu, v, p)$ on $(p - \lambda^{-1}, \infty)$. -/
theorem strictConcaveOn_mm1PriceRevenue_val {lam mu p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hp : 0 < p) :
    StrictConcaveOn ℝ (Ioi (p - lam⁻¹)) (fun v ↦ mm1PriceRevenue lam mu v p) := by
  have hden_pos : ∀ v ∈ Ioi (p - lam⁻¹), 0 < lam * (v - p) + 1 := fun v hv ↦ by
    have h1 : -1 < lam * (v - p) := by
      calc -1 = lam * (-lam⁻¹) := by field_simp [hlam.ne']
        _ < lam * (v - p) := mul_lt_mul_of_pos_left (by linarith [show p - lam⁻¹ < v from hv]) hlam
    linarith
  have hcont : ContinuousOn (fun v ↦ mm1PriceRevenue lam mu v p) (Ioi (p - lam⁻¹)) := fun v hv ↦
    (hasDerivAt_mm1PriceRevenue_val (hden_pos v hv).ne').continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi _) hcont ?_
  rw [interior_Ioi]
  intro v₁ hv₁ v₂ hv₂ hlt
  have hd1 := hden_pos v₁ hv₁; have hd2 := hden_pos v₂ hv₂
  rw [(hasDerivAt_mm1PriceRevenue_val hd1.ne').deriv,
    (hasDerivAt_mm1PriceRevenue_val hd2.ne').deriv]
  have hinc : lam * (v₁ - p) + 1 < lam * (v₂ - p) + 1 := by
    have : lam * v₁ < lam * v₂ := mul_lt_mul_of_pos_left hlt hlam; linarith
  exact div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hd1) (by nlinarith)

/-- Two-point strict Jensen inequality for $v \mapsto R_p(\lambda, \mu, v, p)$. -/
theorem twoPoint_mm1PriceRevenue_val_lt {lam mu p v_l v_h α : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hp : 0 < p) (hpl : p ≤ v_l) (hlh : v_l < v_h) (hα0 : 0 < α) (hα1 : α < 1) :
    α * mm1PriceRevenue lam mu v_h p + (1 - α) * mm1PriceRevenue lam mu v_l p <
      mm1PriceRevenue lam mu (α * v_h + (1 - α) * v_l) p := by
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  simpa [smul_eq_mul] using (strictConcaveOn_mm1PriceRevenue_val hlam hmu hp).2
    (show p - lam⁻¹ < v_h by linarith) (show p - lam⁻¹ < v_l by linarith)
    hlh.ne' hα0 (sub_pos.mpr hα1) (by ring)

/-- Derivative of cutoff revenue $T \mapsto R_T(\lambda, \mu, v, T)$ away from
$\mu - \lambda T = 0$. -/
theorem hasDerivAt_mm1CutoffRevenue {lam mu v T : ℝ} (hsub : mu - lam * T ≠ 0) :
    HasDerivAt (fun x ↦ mm1CutoffRevenue lam mu v x)
      (lam * (v - T * (2 * mu - lam * T) / (mu - lam * T) ^ 2)) T := by
  have h1 : HasDerivAt (fun x : ℝ ↦ lam * v * x) (lam * v) T := by
    simpa using (hasDerivAt_id T).const_mul (lam * v)
  have hu : HasDerivAt (fun x : ℝ ↦ lam * x ^ 2) (lam * (2 * T)) T := by
    simpa using (hasDerivAt_pow 2 T).const_mul lam
  have hw : HasDerivAt (fun x : ℝ ↦ mu - lam * x) (-lam) T := by
    have hmx : HasDerivAt (fun x : ℝ ↦ lam * x) lam T := by
      simpa using (hasDerivAt_id T).const_mul lam
    convert (hasDerivAt_const T mu).sub hmx using 1; norm_num
  have hfun : (fun x ↦ mm1CutoffRevenue lam mu v x) =
      fun x ↦ lam * v * x - (lam * x ^ 2) / (mu - lam * x) := by
    ext x; rw [mm1CutoffRevenue_def, mm1SojournTime_def]; ring
  rw [hfun]; convert h1.sub (hu.div hw hsub) using 1; field_simp [hsub]; ring

private lemma mm1CutoffRevenue_deriv_eq {lam mu v T : ℝ} (hsub : mu - lam * T ≠ 0) :
    lam * (v - T * (2 * mu - lam * T) / (mu - lam * T) ^ 2) =
      lam * v + 1 - mu ^ 2 / (mu - lam * T) ^ 2 := by field_simp [hsub]; ring

/-- Vanishing of the derivative of $T \mapsto R_T(\lambda, \mu, v, T)$ at `mm1OptCutoff`. -/
theorem deriv_mm1CutoffRevenue_optCutoff_eq_zero {lam mu v : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hv : 0 ≤ v) :
    deriv (fun T ↦ mm1CutoffRevenue lam mu v T) (mm1OptCutoff lam mu v) = 0 := by
  have hs_pos : 0 < Real.sqrt (1 + lam * v) := by positivity
  have hs2 : Real.sqrt (1 + lam * v) ^ 2 = 1 + lam * v := Real.sq_sqrt (by positivity)
  have hsub_eq : mu - lam * mm1OptCutoff lam mu v = mu / Real.sqrt (1 + lam * v) := by
    rw [mm1OptCutoff_def]; field_simp [hlam.ne', hs_pos.ne']; ring
  have hsub : mu - lam * mm1OptCutoff lam mu v ≠ 0 := by
    rw [hsub_eq]; exact (div_pos hmu hs_pos).ne'
  have hd := hasDerivAt_mm1CutoffRevenue (lam := lam) (mu := mu) (v := v)
    (T := mm1OptCutoff lam mu v) hsub
  rw [hd.deriv, mm1CutoffRevenue_deriv_eq hsub, hsub_eq]
  field_simp [hmu.ne', hs_pos.ne']; rw [hs2]; ring

/-- Strict concavity of $T \mapsto R_T(\lambda, \mu, v, T)$ on $(-\infty, \mu / \lambda)$. -/
theorem strictConcaveOn_mm1CutoffRevenue {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (v : ℝ) :
    StrictConcaveOn ℝ (Iio (mu / lam)) (fun T ↦ mm1CutoffRevenue lam mu v T) := by
  have hsub_pos : ∀ T ∈ Iio (mu / lam), 0 < mu - lam * T := fun T hT ↦
    sub_pos.mpr ((lt_div_iff₀' hlam).mp hT)
  have hcont : ContinuousOn (fun T ↦ mm1CutoffRevenue lam mu v T) (Iio (mu / lam)) := fun T hT ↦
    (hasDerivAt_mm1CutoffRevenue (hsub_pos T hT).ne').continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Iio _) hcont ?_
  rw [interior_Iio]
  intro T₁ hT₁ T₂ hT₂ hlt
  have hs1 := hsub_pos T₁ hT₁; have hs2 := hsub_pos T₂ hT₂
  rw [(hasDerivAt_mm1CutoffRevenue hs1.ne').deriv, (hasDerivAt_mm1CutoffRevenue hs2.ne').deriv,
    mm1CutoffRevenue_deriv_eq hs1.ne', mm1CutoffRevenue_deriv_eq hs2.ne']
  have hdec : mu - lam * T₂ < mu - lam * T₁ := by
    have : lam * T₁ < lam * T₂ := mul_lt_mul_of_pos_left hlt hlam; linarith
  have hdiv : mu ^ 2 / (mu - lam * T₁) ^ 2 < mu ^ 2 / (mu - lam * T₂) ^ 2 :=
    div_lt_div_of_pos_left (sq_pos_of_pos hmu) (sq_pos_of_pos hs2) (by nlinarith)
  linarith

/-- Value of cutoff revenue at the optimal cutoff $T^*$. -/
theorem mm1CutoffRevenue_mm1OptCutoff_eq {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hv : 0 ≤ v) :
    mm1CutoffRevenue lam mu v (mm1OptCutoff lam mu v) = mm1OptRevenue lam mu v := by
  rw [mm1OptCutoff_eq_mm1Cutoff_optPrice hlam hv,
    ← mm1PriceRevenue_eq_mm1CutoffRevenue hlam hmu (mm1OptPrice_le hlam hv),
    mm1PriceRevenue_mm1OptPrice_eq hlam hv]

private lemma mm1OptRevenue_sub_mm1CutoffRevenue {lam mu v T : ℝ} (hlam : lam ≠ 0)
    (hv : 0 ≤ 1 + lam * v) (hsub : mu - lam * T ≠ 0) :
    mm1OptRevenue lam mu v - mm1CutoffRevenue lam mu v T =
      (Real.sqrt (1 + lam * v) * (mu - lam * T) - mu) ^ 2 / (lam * (mu - lam * T)) := by
  set s := Real.sqrt (1 + lam * v)
  have hs2 : s ^ 2 = 1 + lam * v := Real.sq_sqrt hv
  rw [mm1OptRevenue_def, mm1CutoffRevenue_def, mm1SojournTime_def]
  change mu * (s - 1) ^ 2 / lam - lam * T * (v - T * (mu - lam * T)⁻¹) =
    (s * (mu - lam * T) - mu) ^ 2 / (lam * (mu - lam * T))
  field_simp [hlam, hsub]
  have h1 : lam * T = mu - (mu - lam * T) := by ring
  calc mu * (s - 1) ^ 2 * (mu - lam * T) - lam ^ 2 * T * (v * (mu - lam * T) - T)
      = mu * (s - 1) ^ 2 * (mu - lam * T) -
          (mu - (mu - lam * T)) * (s ^ 2 * (mu - lam * T) - mu) := by rw [← h1, hs2]; ring
    _ = (s * (mu - lam * T) - mu) ^ 2 := by ring

/-- Global optimality of `mm1OptRevenue` over cutoffs $T \in [0, \mu / \lambda)$. -/
theorem mm1CutoffRevenue_le_mm1OptRevenue {lam mu v T : ℝ} (hlam : 0 < lam)
    (hv : 0 ≤ v) (hT : T ∈ Ico 0 (mu / lam)) :
    mm1CutoffRevenue lam mu v T ≤ mm1OptRevenue lam mu v := by
  have hsub : 0 < mu - lam * T := sub_pos.mpr ((lt_div_iff₀' hlam).mp hT.2)
  have hdiff := mm1OptRevenue_sub_mm1CutoffRevenue hlam.ne' (by positivity : 0 ≤ 1 + lam * v)
    (mu := mu) (T := T) hsub.ne'
  have hrhs : 0 ≤ (Real.sqrt (1 + lam * v) * (mu - lam * T) - mu) ^ 2 /
      (lam * (mu - lam * T)) := by positivity
  linarith

/-- Uniqueness of the maximizing cutoff on $[0, \mu / \lambda)$. -/
theorem mm1CutoffRevenue_eq_mm1OptRevenue_iff {lam mu v T : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hv : 0 ≤ v) (hT : T ∈ Ico 0 (mu / lam)) :
    mm1CutoffRevenue lam mu v T = mm1OptRevenue lam mu v ↔ T = mm1OptCutoff lam mu v := by
  have hsub : 0 < mu - lam * T := sub_pos.mpr ((lt_div_iff₀' hlam).mp hT.2)
  have hdiff := mm1OptRevenue_sub_mm1CutoffRevenue hlam.ne' (by positivity : 0 ≤ 1 + lam * v)
    (mu := mu) (T := T) hsub.ne'
  have hs_pos : 0 < Real.sqrt (1 + lam * v) := by positivity
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, mm1CutoffRevenue_mm1OptCutoff_eq hlam hmu hv]⟩
  have hzero : (Real.sqrt (1 + lam * v) * (mu - lam * T) - mu) ^ 2 /
      (lam * (mu - lam * T)) = 0 := by linarith
  have hsq0 : (Real.sqrt (1 + lam * v) * (mu - lam * T) - mu) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (mul_pos hlam hsub).ne'
  have hlin : Real.sqrt (1 + lam * v) * (mu - lam * T) - mu = 0 := sq_eq_zero_iff.mp hsq0
  rw [mm1OptCutoff_def]; field_simp [hlam.ne', hs_pos.ne']; linarith

/-- `mm1OptCutoff lam mu v` maximizes `mm1CutoffRevenue lam mu v` on $[0, \mu / \lambda)$. -/
theorem isMaxOn_mm1CutoffRevenue_mm1OptCutoff {lam mu v : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hv : 0 ≤ v) :
    IsMaxOn (mm1CutoffRevenue lam mu v) (Ico 0 (mu / lam)) (mm1OptCutoff lam mu v) := fun _ hT ↦
  (mm1CutoffRevenue_le_mm1OptRevenue hlam hv hT).trans_eq
    (mm1CutoffRevenue_mm1OptCutoff_eq hlam hmu hv).symm

end RevenueAndOptimum

/-! ### 3. Social Welfare Rate and Integral Identity -/

section SocialWelfare

/-- Aggregate social welfare rate $\lambda \bigl(v T - T^2 / (2(\mu - \lambda T))\bigr)$. -/
def mm1SocialWelfare (lam mu v T : ℝ) : ℝ := lam * (v * T - T ^ 2 / (2 * (mu - lam * T)))

lemma mm1SocialWelfare_def (lam mu v T : ℝ) :
    mm1SocialWelfare lam mu v T = lam * (v * T - T ^ 2 / (2 * (mu - lam * T))) := rfl

@[simp] lemma mm1SocialWelfare_zero_cutoff (lam mu v : ℝ) :
    mm1SocialWelfare lam mu v 0 = 0 := by simp [mm1SocialWelfare_def]

/-- Integral representation of social welfare via $\int_0^T c\, W(\lambda, \mu, T)\,\mathrm{d}c$.
-/
theorem mm1SocialWelfare_eq_integral (lam mu v T : ℝ) :
    mm1SocialWelfare lam mu v T =
      lam * (v * T - ∫ c in (0 : ℝ)..T, c * mm1SojournTime lam mu T) := by
  rw [mm1SocialWelfare_def, intervalIntegral.integral_mul_const, integral_id, mm1SojournTime_def,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Welfare minus posted-price revenue equals $\frac{\lambda}{2} (v - p)\, T$ at
$T = \mathrm{mm1Cutoff}(\lambda, \mu, v, p)$. -/
theorem mm1SocialWelfare_sub_mm1PriceRevenue_eq {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hpv : p ≤ v) :
    mm1SocialWelfare lam mu v (mm1Cutoff lam mu v p) - mm1PriceRevenue lam mu v p =
      (lam / 2) * (v - p) * mm1Cutoff lam mu v p := by
  set T := mm1Cutoff lam mu v p
  have hind : T * mm1SojournTime lam mu T = v - p := by
    linarith [mm1Cutoff_indifferent hlam hmu hpv]
  have hterm : T ^ 2 / (2 * (mu - lam * T)) = (v - p) * T / 2 := by
    calc T ^ 2 / (2 * (mu - lam * T))
        = (T * (T * mm1SojournTime lam mu T)) * 2⁻¹ := by
            rw [mm1SojournTime_def, div_eq_mul_inv, mul_inv]; ring
      _ = (v - p) * T / 2 := by rw [hind, div_eq_mul_inv]; ring
  rw [mm1SocialWelfare_def, mm1PriceRevenue_def, hterm]; ring

lemma mm1PriceRevenue_le_mm1SocialWelfare {lam mu v p : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hpv : p ≤ v) :
    mm1PriceRevenue lam mu v p ≤ mm1SocialWelfare lam mu v (mm1Cutoff lam mu v p) := by
  have hdiff := mm1SocialWelfare_sub_mm1PriceRevenue_eq hlam hmu hpv
  have : 0 ≤ v - p := sub_nonneg.mpr hpv
  have : 0 ≤ mm1Cutoff lam mu v p := mm1Cutoff_nonneg hlam.le hmu.le hpv
  have : 0 ≤ (lam / 2) * (v - p) * mm1Cutoff lam mu v p := by positivity
  linarith

/-- Welfare minus cutoff revenue equals $\lambda T^2 / (2 (\mu - \lambda T))$. -/
theorem mm1SocialWelfare_sub_mm1CutoffRevenue_eq (lam mu v T : ℝ) :
    mm1SocialWelfare lam mu v T - mm1CutoffRevenue lam mu v T =
      lam * T ^ 2 / (2 * (mu - lam * T)) := by
  rw [mm1SocialWelfare_def, mm1CutoffRevenue_def, mm1SojournTime_def,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

lemma mm1CutoffRevenue_le_mm1SocialWelfare {lam mu v T : ℝ} (hlam : 0 ≤ lam)
    (hsub : lam * T < mu) : mm1CutoffRevenue lam mu v T ≤ mm1SocialWelfare lam mu v T := by
  have hdiff := mm1SocialWelfare_sub_mm1CutoffRevenue_eq lam mu v T
  have hpos : 0 < mu - lam * T := sub_pos.mpr hsub
  have : 0 ≤ lam * T ^ 2 / (2 * (mu - lam * T)) := by positivity
  linarith

end SocialWelfare

/-! ### 4. Parametric Convex-Mixture Threshold Crossing -/

section ThresholdCrossing

private lemma sSup_convexComb_attained {b : ℝ} (hb : 0 < b) {f_h f_l : ℝ → ℝ}
    (hfh : ContinuousOn f_h (Icc 0 b)) (hfl : ContinuousOn f_l (Icc 0 b)) (α : ℝ) :
    ∃ x ∈ Icc 0 b, sSup ((fun x ↦ α * f_h x + (1 - α) * f_l x) '' Icc 0 b) =
        α * f_h x + (1 - α) * f_l x ∧
      ∀ y ∈ Icc 0 b, α * f_h y + (1 - α) * f_l y ≤ α * f_h x + (1 - α) * f_l x := by
  have hne : (Icc (0 : ℝ) b).Nonempty := ⟨0, left_mem_Icc.mpr hb.le⟩
  have hcont : ContinuousOn (fun x ↦ α * f_h x + (1 - α) * f_l x) (Icc 0 b) :=
    (continuousOn_const.mul hfh).add (continuousOn_const.mul hfl)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨x, hx, le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))
    (le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩),
    fun _ hy ↦ hmax hy⟩

/-- Continuity of $\alpha \mapsto \sup_{x \in [0, b]} (\alpha f_h(x) + (1 - \alpha) f_l(x))$
on $[0, 1]$. -/
theorem continuousOn_sSup_convexComb {b : ℝ} (hb : 0 < b) {f_h f_l : ℝ → ℝ}
    (hfh : ContinuousOn f_h (Icc 0 b)) (hfl : ContinuousOn f_l (Icc 0 b)) :
    ContinuousOn (fun α ↦ sSup ((fun x ↦ α * f_h x + (1 - α) * f_l x) '' Icc 0 b))
      (Icc 0 1) := by
  have hne : (Icc (0 : ℝ) b).Nonempty := ⟨0, left_mem_Icc.mpr hb.le⟩
  obtain ⟨xC, _, hxC_max⟩ := isCompact_Icc.exists_isMaxOn hne (hfh.sub hfl).abs
  let C : ℝ := |f_h xC - f_l xC|
  have hC_nn : 0 ≤ C := abs_nonneg _
  have hle : ∀ α₁ α₂ : ℝ,
      sSup ((fun x ↦ α₁ * f_h x + (1 - α₁) * f_l x) '' Icc 0 b) -
        sSup ((fun x ↦ α₂ * f_h x + (1 - α₂) * f_l x) '' Icc 0 b) ≤ C * |α₁ - α₂| := by
    intro α₁ α₂
    obtain ⟨x₁, hx₁, hM₁, _⟩ := sSup_convexComb_attained hb hfh hfl α₁
    obtain ⟨_, _, hM₂, hmax₂⟩ := sSup_convexComb_attained hb hfh hfl α₂
    have h1 : α₁ * f_h x₁ + (1 - α₁) * f_l x₁ - (α₂ * f_h x₁ + (1 - α₂) * f_l x₁) =
        (α₁ - α₂) * (f_h x₁ - f_l x₁) := by ring
    have h2 : (α₁ - α₂) * (f_h x₁ - f_l x₁) ≤ C * |α₁ - α₂| := (le_abs_self _).trans <| by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hxC_max hx₁) (abs_nonneg _)
    have h3 : α₂ * f_h x₁ + (1 - α₂) * f_l x₁ ≤
        sSup ((fun x ↦ α₂ * f_h x + (1 - α₂) * f_l x) '' Icc 0 b) := by
      rw [hM₂]; exact hmax₂ x₁ hx₁
    linarith
  refine Continuous.continuousOn
    (Metric.continuous_iff.mpr fun α ε hε ↦ ⟨ε / (C + 1), by positivity, fun α' hdist ↦ ?_⟩)
  have hlip := abs_sub_le_iff.mpr ⟨hle α' α, by simpa [abs_sub_comm] using hle α α'⟩
  have hdist' : |α' - α| < ε / (C + 1) := by simpa [Real.dist_eq] using hdist
  have h2 : C * |α' - α| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist'.le hC_nn
  have h3 : C * (ε / (C + 1)) < ε := by
    have : 0 < ε / (C + 1) := by positivity
    have h4 : C * (ε / (C + 1)) + ε / (C + 1) = ε := by field_simp [(by positivity : C + 1 ≠ 0)]
    linarith
  rw [Real.dist_eq]; linarith

/-- Strict anti-monotonicity of $\alpha \mapsto M_1(\alpha) - \alpha M_h$ whenever $f_l \ge 0$
and $f_h < M_h$ on $[0, b]$. -/
theorem strictAntiOn_sSup_convexComb_sub_mul {b : ℝ} (hb : 0 < b) {f_h f_l : ℝ → ℝ}
    (hfh : ContinuousOn f_h (Icc 0 b)) (hfl : ContinuousOn f_l (Icc 0 b)) (M_h : ℝ)
    (hfl_nonneg : ∀ x ∈ Icc 0 b, 0 ≤ f_l x) (hfh_lt : ∀ x ∈ Icc 0 b, f_h x < M_h) :
    StrictAntiOn (fun α ↦ sSup ((fun x ↦ α * f_h x + (1 - α) * f_l x) '' Icc 0 b) - α * M_h)
      (Icc 0 1) := by
  intro α₁ _ α₂ _ hlt
  obtain ⟨_, _, hM₁, hmax₁⟩ := sSup_convexComb_attained hb hfh hfl α₁
  obtain ⟨x₂, hx₂, hM₂, _⟩ := sSup_convexComb_attained hb hfh hfl α₂
  have hle₁ : α₁ * f_h x₂ + (1 - α₁) * f_l x₂ ≤
      sSup ((fun x ↦ α₁ * f_h x + (1 - α₁) * f_l x) '' Icc 0 b) := by
    rw [hM₁]; exact hmax₁ x₂ hx₂
  have hgap : f_h x₂ - f_l x₂ - M_h < 0 := by linarith [hfh_lt x₂ hx₂, hfl_nonneg x₂ hx₂]
  have hprod : (α₂ - α₁) * (f_h x₂ - f_l x₂ - M_h) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hgap
  have hid : (α₂ * f_h x₂ + (1 - α₂) * f_l x₂ - α₂ * M_h) -
      (α₁ * f_h x₂ + (1 - α₁) * f_l x₂ - α₁ * M_h) = (α₂ - α₁) * (f_h x₂ - f_l x₂ - M_h) := by ring
  linarith

private lemma strictAntiOn_zero_trichotomy {φ : ℝ → ℝ} {s : Set ℝ} {α₀ : ℝ}
    (hanti : StrictAntiOn φ s) (hα₀ : α₀ ∈ s) (hzero : φ α₀ = 0) :
    ∀ α ∈ s, (α < α₀ ↔ 0 < φ α) ∧ (α = α₀ ↔ φ α = 0) ∧ (α₀ < α ↔ φ α < 0) := by
  intro α hα
  refine ⟨⟨fun h ↦ hzero ▸ hanti hα hα₀ h, fun h ↦ ?_⟩,
    ⟨fun h ↦ h ▸ hzero, fun h ↦ ?_⟩, ⟨fun h ↦ hzero ▸ hanti hα₀ hα h, fun h ↦ ?_⟩⟩
  · by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt <;> [linarith; linarith [hanti hα₀ hα hgt]]
  · rcases lt_trichotomy α α₀ with hlt | rfl | hgt
    · linarith [hanti hα hα₀ hlt]
    · rfl
    · linarith [hanti hα₀ hα hgt]
  · by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt <;> [linarith; linarith [hanti hα hα₀ hlt]]

/-- Parametric convex-mixture threshold-crossing theorem: for continuous $f_h, f_l$ on $[0, b]$
($b > 0$) with $f_l \ge 0$, $\sup_{[0, b]} f_l > 0$, and $f_h < M_h$ on $[0, b]$, the upper
envelope $M_1(\alpha) = \sup_{x \in [0, b]} (\alpha f_h(x) + (1 - \alpha) f_l(x))$ is continuous
on $[0, 1]$, $\alpha \mapsto M_1(\alpha) - \alpha M_h$ is strictly decreasing on $[0, 1]$, and
there exists a unique interior crossing point $\alpha_0 \in (0, 1)$ with $M_1(\alpha_0) =
\alpha_0 M_h$ and full trichotomy on $[0, 1]$. -/
theorem existsUnique_threshold_sSup_convexComb_eq_mul {b : ℝ} (hb : 0 < b) {f_h f_l : ℝ → ℝ}
    (hfh : ContinuousOn f_h (Icc 0 b)) (hfl : ContinuousOn f_l (Icc 0 b)) (M_h : ℝ)
    (hfl_nonneg : ∀ x ∈ Icc 0 b, 0 ≤ f_l x) (hfl_pos : ∃ x₀ ∈ Icc 0 b, 0 < f_l x₀)
    (hfh_lt : ∀ x ∈ Icc 0 b, f_h x < M_h) :
    let M1 : ℝ → ℝ := fun α ↦ sSup ((fun x ↦ α * f_h x + (1 - α) * f_l x) '' Icc 0 b)
    ContinuousOn M1 (Icc 0 1) ∧ StrictAntiOn (fun α ↦ M1 α - α * M_h) (Icc 0 1) ∧
    ∃ α₀ ∈ Ioo 0 1, M1 α₀ = α₀ * M_h ∧ (∀ α ∈ Ioo 0 1, M1 α = α * M_h → α = α₀) ∧
      ∀ α ∈ Icc 0 1, (α < α₀ ↔ α * M_h < M1 α) ∧ (α = α₀ ↔ α * M_h = M1 α) ∧
        (α₀ < α ↔ M1 α < α * M_h) := by
  intro M1
  have hcont := continuousOn_sSup_convexComb hb hfh hfl
  have hanti := strictAntiOn_sSup_convexComb_sub_mul hb hfh hfl M_h hfl_nonneg hfh_lt
  refine ⟨hcont, hanti, ?_⟩
  let φ : ℝ → ℝ := fun α ↦ M1 α - α * M_h
  have hφ_cont : ContinuousOn φ (Icc 0 1) := hcont.sub (continuousOn_id.mul continuousOn_const)
  have hφ0 : 0 < φ 0 := by
    obtain ⟨x₀, hx₀, hfx₀⟩ := hfl_pos
    obtain ⟨_, _, hM0, hmax0⟩ := sSup_convexComb_attained hb hfh hfl 0
    have hle : f_l x₀ ≤ M1 0 := by
      have : (0 : ℝ) * f_h x₀ + (1 - 0) * f_l x₀ ≤ M1 0 := by
        change _ ≤ sSup ((fun x ↦ (0 : ℝ) * f_h x + (1 - 0) * f_l x) '' Icc 0 b)
        rw [hM0]; exact hmax0 x₀ hx₀
      linarith
    have : φ 0 = M1 0 := by simp [φ]
    linarith
  have hφ1 : φ 1 < 0 := by
    obtain ⟨x₁, hx₁, hM1, _⟩ := sSup_convexComb_attained hb hfh hfl 1
    have heq1 : M1 1 = f_h x₁ := by
      change sSup ((fun x ↦ (1 : ℝ) * f_h x + (1 - 1) * f_l x) '' Icc 0 b) = f_h x₁
      rw [hM1]; ring
    have : φ 1 = f_h x₁ - M_h := by simp [φ, heq1]
    linarith [hfh_lt x₁ hx₁]
  obtain ⟨α₀, hα₀_icc, hα₀_eq⟩ :=
    intermediate_value_Icc' (zero_le_one' ℝ) hφ_cont ⟨hφ1.le, hφ0.le⟩
  have hα₀_ioo : α₀ ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne hα₀_icc.1 (fun h ↦ by rw [← h] at hα₀_eq; linarith),
     lt_of_le_of_ne hα₀_icc.2 (fun h ↦ by rw [h] at hα₀_eq; linarith)⟩
  have htri := strictAntiOn_zero_trichotomy hanti hα₀_icc hα₀_eq
  refine ⟨α₀, hα₀_ioo, sub_eq_zero.mp hα₀_eq,
    fun α hα hMeq ↦ (htri α (Ioo_subset_Icc_self hα)).2.1.mpr (sub_eq_zero.mpr hMeq),
    fun α hα ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := htri α hα
  exact ⟨h1.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    h2.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    h3.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

end ThresholdCrossing

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma sqrt_four : Real.sqrt (1 + (1 : ℝ) * 3) = 2 := by
  have h4 : (1 : ℝ) + 1 * 3 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

/-- Concrete closed-form witness at $(\lambda, \mu, v) = (1, 1, 3)$: optimal price equals $2$. -/
theorem mm1OptPrice_witness : mm1OptPrice 1 3 = 2 := by rw [mm1OptPrice_def, sqrt_four]; norm_num

/-- Concrete closed-form witness at $(\lambda, \mu, v) = (1, 1, 3)$: optimal cutoff equals $1/2$. -/
theorem mm1OptCutoff_witness : mm1OptCutoff 1 1 3 = 1 / 2 := by
  rw [mm1OptCutoff_def, sqrt_four]; norm_num

/-- Concrete closed-form witness at $(\lambda, \mu, v) = (1, 1, 3)$: optimal revenue equals $1$. -/
theorem mm1OptRevenue_witness : mm1OptRevenue 1 1 3 = 1 := by
  rw [mm1OptRevenue_def, sqrt_four]; norm_num

/-- Concrete closed-form witness at $(\lambda, \mu, v) = (1, 1, 3)$: social welfare at $T^* = 1/2$
equals $5/4$. -/
theorem mm1SocialWelfare_witness : mm1SocialWelfare 1 1 3 (1 / 2) = 5 / 4 := by
  rw [mm1SocialWelfare_def]; norm_num

/-- Non-tautology witness: suboptimal price $p = 1$ yields strictly less revenue than $p^* = 2$,
and $p = 4 > v = 3$ causes complete balking. -/
theorem mm1PriceRevenue_suboptimal_and_balk_witness :
    mm1PriceRevenue 1 1 3 1 = 2 / 3 ∧ mm1PriceRevenue 1 1 3 1 < mm1OptRevenue 1 1 3 ∧
      mm1JoinCutoff 1 1 3 4 = 0 := by
  refine ⟨?_, ?_, mm1JoinCutoff_eq_zero_of_ge (by norm_num)⟩
  · rw [mm1PriceRevenue_def, mm1Cutoff_def]; norm_num
  · rw [mm1PriceRevenue_def, mm1Cutoff_def, mm1OptRevenue_witness]; norm_num

end Witnesses

end ProbabilityTheory

