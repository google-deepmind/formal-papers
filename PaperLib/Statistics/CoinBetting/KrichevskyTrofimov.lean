module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Continuous Coin-Betting Game and the Krichevsky–Trofimov Mixture Forecaster

Formalizes the continuous coin-betting game on `[-a, b]` (`a, b ≥ 0`) with extended betting
fractions in `[-1 / b, 1 / a] ⊆ EReal` (`1 / 0 = +∞`, `0 * ∞ = 0`, `∞ / ∞ = 0 / 0 = 1`), and the
Krichevsky–Trofimov (KT) `Beta(1/2, 1/2)` mixture forecaster, its sharp `2 * √T` regret bound,
and joint measurability. Substituting `p = sin² θ` converts integrals against `ktDensity` into
proper integrals on `[0, π / 2]`; integration by parts and Stirling bounds yield the Wallis–KT
monomial lower bound. Expanding `ktIntegrand` over `Finset.powerset (Finset.range t)` gives
polynomial joint measurability (without range hypotheses), `ktMixtureProb ∈ (0, 1)`, the
telescoping identity `ktWealth a b c T = ENNReal.ofReal (ktDenominator a b c T / π)`, and
`ktRegret a b c T ≤ ENNReal.ofReal (2 * √T)` for all `0 ≤ a`, `0 ≤ b` (including `a = b = 0`,
avoiding an unused `0 < a + b` hypothesis).

## References

* Eugenio Clerico, Hamish E Flynn, Patrick Rebeschini, *Uniform mean estimation for monotonic
  processes*, arXiv:2502.01244 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped ENNReal Nat
open MeasureTheory Set Finset Real

namespace ProbabilityTheory

/-! ### Section 1: Extended continuous coin-betting game -/
/-- Allowable extended betting fractions `[-1 / b, 1 / a] ⊆ EReal` for coins in `[-a, b]`
(`1 / 0 = +∞`: lower endpoint `⊥` when `b = 0`, upper endpoint `⊤` when `a = 0`). -/
noncomputable def coinBetDomain (a b : ℝ) : Set EReal :=
  Icc (if b = 0 then (⊥ : EReal) else ((-(1 / b) : ℝ) : EReal))
    (if a = 0 then (⊤ : EReal) else ((1 / a : ℝ) : EReal))

lemma coinBetDomain_def (a b : ℝ) : coinBetDomain a b =
    Icc (if b = 0 then (⊥ : EReal) else ((-(1 / b) : ℝ) : EReal))
      (if a = 0 then (⊤ : EReal) else ((1 / a : ℝ) : EReal)) := rfl

lemma zero_mem_coinBetDomain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (0 : EReal) ∈ coinBetDomain a b :=
  ⟨by by_cases h : b = 0; · simp [h]
      simp only [h, ↓reduceIte]; exact EReal.coe_le_coe_iff.mpr (by rw [neg_nonpos]; positivity),
   by by_cases h : a = 0; · simp [h]
      simp only [h, ↓reduceIte]; exact EReal.coe_le_coe_iff.mpr (by positivity)⟩

lemma top_mem_coinBetDomain_of_zero_left (b : ℝ) :
    (⊤ : EReal) ∈ coinBetDomain 0 b := by simp [coinBetDomain]

lemma bot_mem_coinBetDomain_of_zero_right (a : ℝ) :
    (⊥ : EReal) ∈ coinBetDomain a 0 := by simp [coinBetDomain]

lemma mem_coinBetDomain_iff_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {α : EReal} :
    α ∈ coinBetDomain a b ↔ ∃ r : ℝ, α = (r : EReal) ∧ r ∈ Icc (-(1 / b)) (1 / a) := by
  simp only [coinBetDomain, ha.ne', hb.ne', ↓reduceIte, Set.mem_Icc]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨r, hr, hlo, hhi⟩ ↦
    hr ▸ ⟨EReal.coe_le_coe_iff.mpr hlo, EReal.coe_le_coe_iff.mpr hhi⟩⟩
  have hcoe : (α.toReal : EReal) = α :=
    EReal.coe_toReal (fun h ↦ by simp [h] at hhi) (fun h ↦ by simp [h] at hlo)
  exact ⟨α.toReal, hcoe.symm, by rwa [← EReal.coe_le_coe_iff, hcoe],
    by rwa [← EReal.coe_le_coe_iff, hcoe]⟩

/-- Single-round wealth factor `1 + α * c` in `ℝ≥0∞` using `0 * ∞ = 0` so `c = 0` gives `1`. -/
noncomputable def coinFactor (α : EReal) (c : ℝ) : ℝ≥0∞ :=
  if α = ⊤ then if 0 < c then ⊤ else if c = 0 then 1 else 0
  else if α = ⊥ then if c < 0 then ⊤ else if c = 0 then 1 else 0
  else ENNReal.ofReal (1 + α.toReal * c)

lemma coinFactor_def (α : EReal) (c : ℝ) : coinFactor α c =
    if α = ⊤ then if 0 < c then ⊤ else if c = 0 then 1 else 0
    else if α = ⊥ then if c < 0 then ⊤ else if c = 0 then 1 else 0
    else ENNReal.ofReal (1 + α.toReal * c) := rfl

@[simp, grind =] lemma coinFactor_coe (r c : ℝ) :
    coinFactor (r : EReal) c = ENNReal.ofReal (1 + r * c) := by simp [coinFactor]

@[simp, grind =] lemma coinFactor_top (c : ℝ) :
    coinFactor ⊤ c = if 0 < c then ⊤ else if c = 0 then 1 else 0 := by simp [coinFactor]

@[simp, grind =] lemma coinFactor_bot (c : ℝ) :
    coinFactor ⊥ c = if c < 0 then ⊤ else if c = 0 then 1 else 0 := by simp [coinFactor]

@[simp, grind =] lemma coinFactor_zero_right (α : EReal) :
    coinFactor α 0 = 1 := by induction α using EReal.rec <;> simp

@[simp, grind =] lemma coinFactor_zero_left (c : ℝ) :
    coinFactor 0 c = 1 := by simpa using coinFactor_coe 0 c

/-- Cumulative wealth `∏ t ∈ range T, coinFactor (α t) (c t)` after `T` rounds. -/
noncomputable def coinWealth (α : ℕ → EReal) (c : ℕ → ℝ) (T : ℕ) : ℝ≥0∞ :=
  ∏ t ∈ range T, coinFactor (α t) (c t)
section
variable (α : ℕ → EReal) (c : ℕ → ℝ) (T : ℕ)
lemma coinWealth_def : coinWealth α c T = ∏ t ∈ range T, coinFactor (α t) (c t) := rfl

@[simp, grind =] lemma coinWealth_zero : coinWealth α c 0 = 1 := by simp [coinWealth]

@[simp, grind =] lemma coinWealth_succ :
    coinWealth α c (T + 1) = coinWealth α c T * coinFactor (α T) (c T) := by
  simp [coinWealth, prod_range_succ]

@[simp, grind =] lemma coinWealth_const_zero :
    coinWealth (fun _ ↦ (0 : EReal)) c T = 1 := by simp [coinWealth]

lemma coinWealth_eq_prod_fin : coinWealth α c T = ∏ t : Fin T, coinFactor (α t) (c t) :=
  (Fin.prod_univ_eq_prod_range (fun t ↦ coinFactor (α t) (c t)) T).symm
end
lemma coinWealth_eq_one_of_zero {α : ℕ → EReal} {c : ℕ → ℝ} {T : ℕ} (hc : ∀ t < T, c t = 0) :
    coinWealth α c T = 1 := prod_eq_one fun t ht ↦ by simp [hc t (mem_range.mp ht)]

lemma coinWealth_congr {α₁ α₂ : ℕ → EReal} {c₁ c₂ : ℕ → ℝ} {T : ℕ}
    (hα : ∀ t < T, α₁ t = α₂ t) (hc : ∀ t < T, c₁ t = c₂ t) :
    coinWealth α₁ c₁ T = coinWealth α₂ c₂ T :=
  prod_congr rfl fun t ht ↦ by have h := mem_range.mp ht; rw [hα t h, hc t h]

private lemma prod_range_eq_top_of_mem {f : ℕ → ℝ≥0∞} {T t₀ : ℕ} (ht₀ : t₀ < T)
    (htop : f t₀ = ⊤) (hne : ∀ t < T, f t ≠ 0) : ∏ t ∈ range T, f t = ⊤ := by
  rw [← mul_prod_erase _ _ (mem_range.mpr ht₀), htop, ENNReal.top_mul]
  exact prod_ne_zero_iff.mpr fun t ht ↦ hne t (mem_range.mp (mem_of_mem_erase ht))

lemma coinWealth_const_top_eq_top {c : ℕ → ℝ} {T : ℕ} (hnn : ∀ t < T, 0 ≤ c t)
    (hpos : ∃ t < T, 0 < c t) : coinWealth (fun _ ↦ (⊤ : EReal)) c T = ⊤ :=
  let ⟨_, ht₀, hc₀⟩ := hpos; prod_range_eq_top_of_mem ht₀ (by simp [hc₀]) fun t ht ↦ by
    rcases lt_or_eq_of_le (hnn t ht) with h | h; · simp [h]
    simp [h.symm]

lemma coinWealth_const_bot_eq_top {c : ℕ → ℝ} {T : ℕ} (hnp : ∀ t < T, c t ≤ 0)
    (hneg : ∃ t < T, c t < 0) : coinWealth (fun _ ↦ (⊥ : EReal)) c T = ⊤ :=
  let ⟨_, ht₀, hc₀⟩ := hneg; prod_range_eq_top_of_mem ht₀ (by simp [hc₀]) fun t ht ↦ by
    rcases lt_or_eq_of_le (hnp t ht) with h | h <;> simp [h]

/-- Supremum wealth achievable by a constant fraction `α ∈ coinBetDomain a b` over `T` rounds. -/
noncomputable def coinOptimalWealth (a b : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ≥0∞ :=
  ⨆ α ∈ coinBetDomain a b, coinWealth (fun _ ↦ α) c T

lemma coinOptimalWealth_def (a b : ℝ) (c : ℕ → ℝ) (T : ℕ) :
    coinOptimalWealth a b c T = ⨆ α ∈ coinBetDomain a b, coinWealth (fun _ ↦ α) c T := rfl

/-- Multiplicative regret `coinOptimalWealth / coinWealth` after `T` rounds
(`∞ / ∞ = 0 / 0 = 1`). -/
noncomputable def coinRegret (a b : ℝ) (α : ℕ → EReal) (c : ℕ → ℝ) (T : ℕ) : ℝ≥0∞ :=
  if (coinOptimalWealth a b c T = ⊤ ∧ coinWealth α c T = ⊤) ∨
      (coinOptimalWealth a b c T = 0 ∧ coinWealth α c T = 0) then 1
  else coinOptimalWealth a b c T / coinWealth α c T

lemma coinRegret_def (a b : ℝ) (α : ℕ → EReal) (c : ℕ → ℝ) (T : ℕ) : coinRegret a b α c T =
    if (coinOptimalWealth a b c T = ⊤ ∧ coinWealth α c T = ⊤) ∨
        (coinOptimalWealth a b c T = 0 ∧ coinWealth α c T = 0) then 1
    else coinOptimalWealth a b c T / coinWealth α c T := rfl
section
variable {a b : ℝ} {α : ℕ → EReal} {c : ℕ → ℝ} {T : ℕ}
lemma coinWealth_le_coinOptimalWealth {β : EReal} (hβ : β ∈ coinBetDomain a b)
    (c : ℕ → ℝ) (T : ℕ) : coinWealth (fun _ ↦ β) c T ≤ coinOptimalWealth a b c T :=
  le_iSup₂_of_le β hβ le_rfl

lemma one_le_coinOptimalWealth (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℕ → ℝ) (T : ℕ) :
    1 ≤ coinOptimalWealth a b c T := by
  simpa using coinWealth_le_coinOptimalWealth (zero_mem_coinBetDomain ha hb) c T

lemma coinOptimalWealth_eq_one_of_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ t < T, c t = 0) :
    coinOptimalWealth a b c T = 1 :=
  le_antisymm (iSup₂_le fun _ _ ↦ le_of_eq (coinWealth_eq_one_of_zero hc))
    (one_le_coinOptimalWealth ha hb c T)

lemma coinOptimalWealth_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℕ → ℝ) :
    coinOptimalWealth a b c 0 = 1 :=
  coinOptimalWealth_eq_one_of_zero ha hb fun _ h ↦ (Nat.not_lt_zero _ h).elim

lemma coinOptimalWealth_eq_top_of_zero_left (hnn : ∀ t < T, 0 ≤ c t) (hpos : ∃ t < T, 0 < c t) :
    coinOptimalWealth 0 b c T = ⊤ :=
  top_le_iff.mp <| (coinWealth_const_top_eq_top hnn hpos).symm ▸
    coinWealth_le_coinOptimalWealth (top_mem_coinBetDomain_of_zero_left b) c T

lemma coinOptimalWealth_eq_top_of_zero_right (hnp : ∀ t < T, c t ≤ 0) (hneg : ∃ t < T, c t < 0) :
    coinOptimalWealth a 0 c T = ⊤ :=
  top_le_iff.mp <| (coinWealth_const_bot_eq_top hnp hneg).symm ▸
    coinWealth_le_coinOptimalWealth (bot_mem_coinBetDomain_of_zero_right a) c T

lemma coinRegret_eq_one_of_top (hopt : coinOptimalWealth a b c T = ⊤) (hw : coinWealth α c T = ⊤) :
    coinRegret a b α c T = 1 := by simp [coinRegret, hopt, hw]

lemma coinRegret_eq_div_of_ne (hw0 : coinWealth α c T ≠ 0) (hwtop : coinWealth α c T ≠ ⊤) :
    coinRegret a b α c T = coinOptimalWealth a b c T / coinWealth α c T := by
  simp [coinRegret, hw0, hwtop]

lemma coinRegret_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (α : ℕ → EReal) (c : ℕ → ℝ) :
    coinRegret a b α c 0 = 1 := by simp [coinRegret, coinOptimalWealth_zero ha hb]
end

/-! ### Section 2: `Beta(1/2, 1/2)` mixture weights and Wallis–KT monomial bound -/
/-- Unnormalized `Beta(1/2, 1/2)` prior density `p ↦ (√(p (1 - p)))⁻¹` on `(0, 1)`. -/
noncomputable def ktDensity (p : ℝ) : ℝ := (Real.sqrt (p * (1 - p)))⁻¹

lemma ktDensity_def (p : ℝ) : ktDensity p = (Real.sqrt (p * (1 - p)))⁻¹ := rfl

/-- Normalized KT `Beta(1/2, 1/2)` monomial weight
`(1 / π) ∫ p in Ioo 0 1, p ^ k * (1 - p) ^ m * ktDensity p`. -/
noncomputable def ktWeight (k m : ℕ) : ℝ :=
  (∫ p in Ioo (0 : ℝ) 1, p ^ k * (1 - p) ^ m * ktDensity p) / π

lemma ktWeight_def (k m : ℕ) :
    ktWeight k m = (∫ p in Ioo (0 : ℝ) 1, p ^ k * (1 - p) ^ m * ktDensity p) / π := rfl

private noncomputable def trigInt (k m : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (2 * k) * cos θ ^ (2 * m)

private lemma sinSq_mem_Icc (θ : ℝ) : sin θ ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]⟩

private lemma sinSq_image_Ioo : (fun θ : ℝ ↦ sin θ ^ 2) '' Ioo 0 (π / 2) = Ioo (0 : ℝ) 1 := by
  ext p; simp only [mem_image, Set.mem_Ioo]
  refine ⟨fun ⟨θ, ⟨h0, hpi⟩, hp⟩ ↦ ?_, fun ⟨hp0, hp1⟩ ↦ ?_⟩
  · subst hp
    have hpos := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    have hlt : sin θ < 1 := by
      simpa [sin_pi_div_two] using strictMonoOn_sin
        ⟨by linarith [pi_pos], hpi.le⟩ ⟨by linarith [pi_pos], le_rfl⟩ hpi
    exact ⟨sq_pos_of_pos hpos, by nlinarith⟩
  · have hlt : Real.sqrt p < 1 := sqrt_one ▸ sqrt_lt_sqrt hp0.le hp1
    exact ⟨arcsin (Real.sqrt p), ⟨arcsin_pos.mpr (sqrt_pos.mpr hp0), arcsin_lt_pi_div_two.mpr hlt⟩,
      by rw [sin_arcsin (by linarith [sqrt_nonneg p]) hlt.le, sq_sqrt hp0.le]⟩

private lemma sinSq_injOn_Ioo : InjOn (fun θ : ℝ ↦ sin θ ^ 2) (Ioo 0 (π / 2)) := fun _ h₁ _ h₂ _ ↦
  have := (sin_pos_of_pos_of_lt_pi h₁.1 (by linarith [pi_pos, h₁.2])).le
  have := (sin_pos_of_pos_of_lt_pi h₂.1 (by linarith [pi_pos, h₂.2])).le
  strictMonoOn_sin.injOn ⟨by linarith [pi_pos, h₁.1], h₁.2.le⟩
    ⟨by linarith [pi_pos, h₂.1], h₂.2.le⟩ (by nlinarith)

private lemma hasDerivWithinAt_sinSq (θ : ℝ) : HasDerivWithinAt (fun t : ℝ ↦ sin t ^ 2)
    (2 * sin θ * cos θ) (Ioo 0 (π / 2)) θ :=
  (by convert (hasDerivAt_sin θ).pow 2 using 1; ring :
    HasDerivAt (fun t : ℝ ↦ sin t ^ 2) (2 * sin θ * cos θ) θ).hasDerivWithinAt

private lemma abs_deriv_sinSq_mul_ktDensity {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    |2 * sin θ * cos θ| * ktDensity (sin θ ^ 2) = 2 := by
  have hsin := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
  have hcos := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
  rw [abs_of_pos (by positivity : 0 < 2 * sin θ * cos θ), ktDensity,
    show sin θ ^ 2 * (1 - sin θ ^ 2) = (sin θ * cos θ) ^ 2 by nlinarith [sin_sq_add_cos_sq θ],
    sqrt_sq (mul_pos hsin hcos).le]; field_simp

private lemma integral_Ioo_zero_one_mul_ktDensity (f : ℝ → ℝ) :
    ∫ p in Ioo (0 : ℝ) 1, f p * ktDensity p = ∫ θ in (0 : ℝ)..(π / 2), 2 * f (sin θ ^ 2) := by
  rw [← sinSq_image_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_sinSq θ) sinSq_injOn_Ioo]
  have hcongr := setIntegral_congr_fun (μ := volume) measurableSet_Ioo fun θ hθ ↦ show
    |2 * sin θ * cos θ| • (f (sin θ ^ 2) * ktDensity (sin θ ^ 2)) = 2 * f (sin θ ^ 2) by
      simp only [smul_eq_mul]; linear_combination abs_deriv_sinSq_mul_ktDensity hθ * f (sin θ ^ 2)
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]

private lemma integrableOn_mul_ktDensity_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : IntegrableOn (fun p ↦ f p * ktDensity p) (Ioo 0 1) := by
  rw [← sinSq_image_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_sinSq θ) sinSq_injOn_Ioo]
  have hcont : ContinuousOn (fun θ : ℝ ↦ 2 * f (sin θ ^ 2)) (Icc 0 (π / 2)) :=
    continuousOn_const.mul (hf.comp (continuous_sin.pow 2).continuousOn fun θ _ ↦ sinSq_mem_Icc θ)
  exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun θ hθ ↦ by
    simp only [smul_eq_mul]
    linear_combination -(abs_deriv_sinSq_mul_ktDensity hθ) * f (sin θ ^ 2)) measurableSet_Ioo

private lemma integral_mul_ktDensity_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ f p) (hpos : 0 < f (1 / 2)) :
    0 < ∫ p in Ioo (0 : ℝ) 1, f p * ktDensity p := by
  rw [integral_Ioo_zero_one_mul_ktDensity]
  refine intervalIntegral.integral_pos (by positivity)
    (continuous_const.mul (hf.comp (continuous_sin.pow 2))).continuousOn
    (fun θ _ ↦ mul_nonneg zero_le_two (hnn _ (sinSq_mem_Icc θ)))
    ⟨π / 4, ⟨⟨by positivity, by linarith [pi_pos]⟩, ?_⟩⟩
  rw [show sin (π / 4) ^ 2 = 1 / 2 by
    rw [sin_pi_div_four, div_pow, sq_sqrt zero_le_two]; norm_num]
  exact mul_pos two_pos hpos

/-- The total mass of the unnormalized `Beta(1/2, 1/2)` density on `(0, 1)` equals `π`. -/
theorem integral_ktDensity_eq_pi : ∫ p in Ioo (0 : ℝ) 1, ktDensity p = π := by
  have := integral_Ioo_zero_one_mul_ktDensity (fun _ ↦ 1); simp at this; linarith

private lemma ktWeight_eq_trigInt (k m : ℕ) : ktWeight k m = (2 / π) * trigInt k m := by
  rw [ktWeight, trigInt, integral_Ioo_zero_one_mul_ktDensity]
  have hcongr : ∀ θ : ℝ, 2 * ((sin θ ^ 2) ^ k * (1 - sin θ ^ 2) ^ m) =
      2 * (sin θ ^ (2 * k) * cos θ ^ (2 * m)) := fun θ ↦ by
    rw [show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [sin_sq_add_cos_sq θ], ← pow_mul, ← pow_mul]
  simp_rw [hcongr, intervalIntegral.integral_const_mul]; ring

@[simp, grind =] lemma ktWeight_zero_zero :
    ktWeight 0 0 = 1 := by simp [ktWeight, integral_ktDensity_eq_pi]

lemma ktWeight_comm (k m : ℕ) : ktWeight k m = ktWeight m k := by
  rw [ktWeight_eq_trigInt, ktWeight_eq_trigInt, trigInt, trigInt]; congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ sin θ ^ (2 * k) * cos θ ^ (2 * m)) (π / 2) (a := (0 : ℝ)) (b := π / 2)
  rw [sub_zero, sub_self] at h
  exact h.symm.trans <| intervalIntegral.integral_congr fun θ _ ↦ by
    rw [sin_pi_div_two_sub, cos_pi_div_two_sub, mul_comm]

lemma ktWeight_pos (k m : ℕ) : 0 < ktWeight k m :=
  div_pos (integral_mul_ktDensity_pos (by fun_prop) (fun _ hp ↦
    mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (by linarith [hp.2]) _)) (by positivity)) pi_pos

private lemma trigInt_ibp (k m : ℕ) :
    (2 * (m : ℝ) + 1) * trigInt (k + 1) m = (2 * (k : ℝ) + 1) * trigInt k (m + 1) := by
  let u : ℝ → ℝ := fun θ ↦ sin θ ^ (2 * k + 1)
  let u' : ℝ → ℝ := fun θ ↦ (2 * (k : ℝ) + 1) * sin θ ^ (2 * k) * cos θ
  let v : ℝ → ℝ := fun θ ↦ -cos θ ^ (2 * m + 1)
  let v' : ℝ → ℝ := fun θ ↦ (2 * (m : ℝ) + 1) * cos θ ^ (2 * m) * sin θ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0 : ℝ))
    (b := π / 2) (by fun_prop : Continuous u).continuousOn (by fun_prop : Continuous v).continuousOn
    (fun θ _ ↦ by convert (hasDerivAt_sin θ).pow (2 * k + 1) using 1
                  simp only [u', Nat.add_sub_cancel]; push_cast; ring)
    (fun θ _ ↦ by convert ((hasDerivAt_cos θ).pow (2 * m + 1)).neg using 1
                  simp only [v', Nat.add_sub_cancel]; push_cast; ring)
    ((by fun_prop : Continuous u').intervalIntegrable _ _)
    ((by fun_prop : Continuous v').intervalIntegrable _ _)
  rw [show u (π / 2) * v (π / 2) - u 0 * v 0 = 0 by simp [u, v, cos_pi_div_two, sin_zero],
    zero_sub, ← intervalIntegral.integral_neg] at hibp
  rw [trigInt, trigInt, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_congr fun θ _ ↦ by
    simp only [u, v']; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring).trans
    (hibp.trans <| intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [u', v]; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; ring)

/-- Exact left recurrence for the `Beta(1/2, 1/2)` monomial weight `ktWeight`. -/
theorem ktWeight_succ_left (k m : ℕ) :
    ktWeight (k + 1) m = ((2 * k + 1 : ℝ) / (2 * (k + m + 1))) * ktWeight k m := by
  have hsum : trigInt (k + 1) m + trigInt k (m + 1) = trigInt k m := by
    rw [trigInt, trigInt, trigInt, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [mul_add, pow_add, mul_add, pow_add]; simp only [mul_one]
      linear_combination sin θ ^ (2 * k) * cos θ ^ (2 * m) * sin_sq_add_cos_sq θ
  have hrel : 2 * ((k : ℝ) + m + 1) * trigInt (k + 1) m = (2 * (k : ℝ) + 1) * trigInt k m := by
    linear_combination (2 * (k : ℝ) + 1) * hsum + trigInt_ibp k m
  rw [ktWeight_eq_trigInt, ktWeight_eq_trigInt]
  have : (2 * ((k : ℝ) + m + 1)) ≠ 0 := by positivity
  field_simp [this, pi_ne_zero]; linarith

/-- Exact right recurrence for the `Beta(1/2, 1/2)` monomial weight `ktWeight`. -/
theorem ktWeight_succ_right (k m : ℕ) :
    ktWeight k (m + 1) = ((2 * m + 1 : ℝ) / (2 * (k + m + 1))) * ktWeight k m := by
  rw [ktWeight_comm k (m + 1), ktWeight_succ_left, ktWeight_comm m k]; ring_nf

private lemma factorial_two_mul_succ (n : ℕ) :
    ((2 * (n + 1))! : ℝ) = (2 * (n : ℝ) + 2) * (2 * n + 1) * (2 * n)! := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

private lemma ktWeight_eq_factorial (k m : ℕ) : ktWeight k m =
    (((2 * k)! : ℝ) * (2 * m)!) / (4 ^ (k + m) * (k ! : ℝ) * (m ! : ℝ) * ((k + m)! : ℝ)) := by
  induction k with
  | zero => induction m with
    | zero => simp
    | succ m ih => rw [ktWeight_succ_right, ih, zero_add, zero_add, factorial_two_mul_succ,
        Nat.factorial_succ, pow_succ]; push_cast; field_simp; ring
  | succ k ih => rw [ktWeight_succ_left, ih, factorial_two_mul_succ,
      show k + 1 + m = (k + m) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
                 push_cast; field_simp; ring

private lemma factorial_le_stirling_upper {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ≤ exp 1 * Real.sqrt n * ((n : ℝ) / exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hle : Stirling.stirlingSeq (m + 1) ≤ exp 1 / Real.sqrt 2 := by
    simpa [Stirling.stirlingSeq_one] using Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hle
  exact hle.trans_eq (by rw [← mul_assoc, sqrt_mul zero_le_two]; field_simp)

private lemma one_div_two_sqrt_le_ktWeight_zero {T : ℕ} (hT : 1 ≤ T) :
    1 / (2 * Real.sqrt T) ≤ ktWeight T 0 := by
  induction T, hT using Nat.le_induction with
  | base => simp [show ktWeight 1 0 = 1 / 2 by simpa using ktWeight_succ_left 0 0]
  | succ T hT ih =>
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
    rw [ktWeight_succ_left]; refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have := le_of_sq_le_sq (show (Real.sqrt (T : ℝ) * (2 * (T : ℝ) + 2)) ^ 2 ≤
      ((2 * (T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) ^ 2 by
        rw [mul_pow, mul_pow, sq_sqrt hT_pos.le, sq_sqrt (by linarith)]; nlinarith) (by positivity)
    nlinarith

private lemma monomial_le_pow_div {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    q ^ k * (1 - q) ^ m ≤ ((k : ℝ) / ((k : ℝ) + m)) ^ k * ((m : ℝ) / ((k : ℝ) + m)) ^ m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  set a := (k : ℝ) / ((k : ℝ) + m); set b := (m : ℝ) / ((k : ℝ) + m)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hexp (x c : ℝ) (n : ℕ) (hx : 0 ≤ x) (hc : 0 < c) : (x / c) ^ n ≤ exp (n * (x / c - 1)) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (div_nonneg hx hc.le) (by linarith [add_one_le_exp (x / c - 1)]) n
  have hprod : (q / a) ^ k * ((1 - q) / b) ^ m ≤ 1 := by
    have := mul_le_mul (hexp q a k hq.1 ha) (hexp (1 - q) b m hq1 hb)
      (by positivity) (by positivity)
    rwa [← exp_add, show (k : ℝ) * (q / a - 1) + (m : ℝ) * ((1 - q) / b - 1) = 0 by
      simp only [a, b]; field_simp; ring, exp_zero] at this
  rw [show q ^ k * (1 - q) ^ m = ((q / a) ^ k * ((1 - q) / b) ^ m) * (a ^ k * b ^ m) by
    simp only [div_pow]; field_simp [ha.ne', hb.ne']]
  exact mul_le_of_le_one_left (by positivity) hprod

/-- Beta / Wallis monomial lower bound for `ktWeight`: for all `1 ≤ T`, `k ≤ T`, and
`q ∈ [0, 1]`, `(1 / (2 * √T)) * (q ^ k * (1 - q) ^ (T - k)) ≤ ktWeight k (T - k)`. -/
theorem one_div_two_sqrt_mul_le_ktWeight {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (1 / (2 * Real.sqrt T)) * (q ^ k * (1 - q) ^ (T - k)) ≤ ktWeight k (T - k) := by
  set m := T - k; have hkm : k + m = T := by omega
  by_cases hk0 : k = 0
  · subst hk0; rw [show m = T by omega, pow_zero, one_mul, ktWeight_comm 0 T]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith [hq.2])
      (by linarith [hq.1]))).trans (one_div_two_sqrt_le_ktWeight_zero hT)
  by_cases hm0 : m = 0
  · rw [hm0, pow_zero, mul_one, show k = T by omega]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.1 hq.2)).trans
      (one_div_two_sqrt_le_ktWeight_zero hT)
  have hmon := monomial_le_pow_div hk0 hm0 hq
  rw [show (k : ℝ) + m = T by exact_mod_cast hkm] at hmon
  refine (mul_le_mul_of_nonneg_left hmon (by positivity)).trans ?_
  rw [ktWeight_eq_factorial, hkm]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  set e := exp 1; set P := ((2 * k : ℝ) / e) ^ (2 * k) * ((2 * m : ℝ) / e) ^ (2 * m)
  set Q := ((k : ℝ) / e) ^ k * ((m : ℝ) / e) ^ m * ((T : ℝ) / e) ^ T
  set M := ((k : ℝ) / T) ^ k * ((m : ℝ) / T) ^ m
  have hnum : 4 * π * Real.sqrt k * Real.sqrt m * P ≤ ((2 * k)! : ℝ) * (2 * m)! := by
    have h4pi : Real.sqrt (2 * π * (2 * (k : ℝ))) * Real.sqrt (2 * π * (2 * (m : ℝ))) =
        4 * π * Real.sqrt k * Real.sqrt m := by
      rw [← sqrt_mul (by positivity),
        show 2 * π * (2 * (k : ℝ)) * (2 * π * (2 * (m : ℝ))) = (4 * π) ^ 2 * ((k : ℝ) * m) by ring,
        sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_mul hk_pos.le]; ring
    refine (le_of_eq ?_).trans (mul_le_mul (Stirling.le_factorial_stirling (2 * k))
      (Stirling.le_factorial_stirling (2 * m)) (by positivity) (by positivity))
    push_cast; rw [← h4pi]; simp only [P, e]; ring
  have hden : 4 ^ T * (k ! : ℝ) * (m ! : ℝ) * (T ! : ℝ) ≤
      4 ^ T * (e ^ 3 * Real.sqrt k * Real.sqrt m * Real.sqrt T * Q) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (factorial_le_stirling_upper hk0)
      (factorial_le_stirling_upper hm0) (by positivity) (by positivity))
      (factorial_le_stirling_upper (n := T) (by omega)) (by positivity) (by positivity))
      (show (0 : ℝ) ≤ 4 ^ T by positivity)
    simp only [Q, e]; linarith
  have hpow : P = 4 ^ T * M * Q := by
    have hsq (x : ℝ) (n : ℕ) : x ^ (2 * n) = x ^ n * x ^ n := by rw [two_mul, pow_add]
    simp only [P, Q, M, div_pow, mul_pow]
    rw [show (4 : ℝ) ^ T = 2 ^ (2 * k) * 2 ^ (2 * m) by
        rw [← hkm, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_add, pow_add],
      hsq (k : ℝ), hsq (m : ℝ), hsq e k, hsq e m,
      show (T : ℝ) ^ T = (T : ℝ) ^ k * (T : ℝ) ^ m by rw [← pow_add, hkm],
      show e ^ T = e ^ k * e ^ m by rw [← pow_add, hkm]]
    field_simp [(exp_pos 1).ne', hT_pos.ne']
  have hconst : e ^ 3 ≤ 8 * π := by
    have := pi_gt_three; have := exp_one_lt_d9; have : 0 < e := exp_pos 1; nlinarith [sq_nonneg e]
  calc (1 / (2 * Real.sqrt T)) * M
      ≤ (4 * π / (e ^ 3 * Real.sqrt T)) * M := mul_le_mul_of_nonneg_right (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sqrt_nonneg (T : ℝ)])
        (by positivity)
    _ = (4 * π * Real.sqrt k * Real.sqrt m * P) /
          (4 ^ T * (e ^ 3 * Real.sqrt k * Real.sqrt m * Real.sqrt T * Q)) := by
        have hQ : 0 < Q := by positivity
        rw [hpow]; field_simp [(exp_pos 1).ne', hQ.ne', sqrt_ne_zero'.mpr hk_pos,
          sqrt_ne_zero'.mpr hm_pos, sqrt_ne_zero'.mpr hT_pos]
    _ ≤ (((2 * k)! : ℝ) * (2 * m)!) / (4 ^ T * (k ! : ℝ) * (m ! : ℝ) * (T ! : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden

/-- Integral form of the Beta / Wallis monomial lower bound for `ktDensity`. -/
theorem one_div_two_sqrt_mul_le_integral_ktDensity_div_pi {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    (1 / (2 * Real.sqrt T)) * (q ^ k * (1 - q) ^ (T - k)) ≤
      (∫ p in Ioo (0 : ℝ) 1, p ^ k * (1 - p) ^ (T - k) * ktDensity p) / π :=
  one_div_two_sqrt_mul_le_ktWeight hT hk hq

/-! ### Section 3: Krichevsky–Trofimov `Beta(1/2, 1/2)` mixture forecaster -/
/-- Cumulative wealth polynomial `∏ i ∈ range t, (p * (1 + c i / a) + (1 - p) * (1 - c i / b))`. -/
noncomputable def ktIntegrand (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) (p : ℝ) : ℝ :=
  ∏ i ∈ range t, (p * (1 + c i / a) + (1 - p) * (1 - c i / b))

private lemma affine_bet_factor_eq (a b c p : ℝ) :
    1 + (-1 / b + (1 / a + 1 / b) * p) * c = p * (1 + c / a) + (1 - p) * (1 - c / b) := by ring

private lemma one_add_div_nonneg {a c : ℝ} (ha : 0 < a) (hc : -a ≤ c) : 0 ≤ 1 + c / a := by
  have : -1 ≤ c / a := (le_div_iff₀ ha).mpr (by linarith); linarith

private lemma one_sub_div_nonneg {b c : ℝ} (hb : 0 < b) (hc : c ≤ b) : 0 ≤ 1 - c / b := by
  have : c / b ≤ 1 := (div_le_iff₀ hb).mpr (by linarith); linarith

/-- Denominator integral `∫ p in Ioo 0 1, ktIntegrand a b c t p * ktDensity p`. -/
noncomputable def ktDenominator (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∫ p in Ioo (0 : ℝ) 1, ktIntegrand a b c t p * ktDensity p

/-- Numerator integral `∫ p in Ioo 0 1, p * ktIntegrand a b c t p * ktDensity p`. -/
noncomputable def ktNumerator (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∫ p in Ioo (0 : ℝ) 1, p * ktIntegrand a b c t p * ktDensity p

/-- Posterior mean probability `ktNumerator / ktDenominator` of the KT mixture forecaster. -/
noncomputable def ktMixtureProb (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  ktNumerator a b c t / ktDenominator a b c t

/-- Extended betting fraction of the KT `Beta(1/2, 1/2)` mixture forecaster at round `t`:
`⊤` if `a = 0`, `⊥` if `a ≠ 0` and `b = 0`, else `-1 / b + (1 / a + 1 / b) * ktMixtureProb`. -/
noncomputable def ktBetFraction (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) : EReal :=
  if a = 0 then ⊤ else if b = 0 then ⊥
  else ((-1 / b + (1 / a + 1 / b) * ktMixtureProb a b c t : ℝ) : EReal)

/-- Cumulative wealth of the KT mixture forecaster after `T` rounds. -/
noncomputable def ktWealth (a b : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ≥0∞ :=
  coinWealth (ktBetFraction a b c) c T

/-- Multiplicative regret of the KT mixture forecaster after `T` rounds. -/
noncomputable def ktRegret (a b : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ≥0∞ :=
  coinRegret a b (ktBetFraction a b c) c T

section KTSimp
variable (a b : ℝ) (c : ℕ → ℝ) (t T : ℕ) (p : ℝ)
lemma ktIntegrand_def : ktIntegrand a b c t p =
    ∏ i ∈ range t, (p * (1 + c i / a) + (1 - p) * (1 - c i / b)) := rfl

@[simp, grind =] lemma ktIntegrand_zero : ktIntegrand a b c 0 p = 1 := by simp [ktIntegrand]

@[simp, grind =] lemma ktIntegrand_succ : ktIntegrand a b c (t + 1) p =
    ktIntegrand a b c t p * (p * (1 + c t / a) + (1 - p) * (1 - c t / b)) := by
  simp [ktIntegrand, prod_range_succ]

lemma continuous_ktIntegrand : Continuous (ktIntegrand a b c t) := by unfold ktIntegrand; fun_prop

lemma ktDenominator_def :
    ktDenominator a b c t = ∫ p in Ioo (0 : ℝ) 1, ktIntegrand a b c t p * ktDensity p := rfl

lemma ktNumerator_def :
    ktNumerator a b c t = ∫ p in Ioo (0 : ℝ) 1, p * ktIntegrand a b c t p * ktDensity p := rfl

lemma ktMixtureProb_def :
    ktMixtureProb a b c t = ktNumerator a b c t / ktDenominator a b c t := rfl

lemma ktBetFraction_def : ktBetFraction a b c t = if a = 0 then ⊤ else if b = 0 then ⊥
    else ((-1 / b + (1 / a + 1 / b) * ktMixtureProb a b c t : ℝ) : EReal) := rfl

lemma ktWealth_def : ktWealth a b c T = coinWealth (ktBetFraction a b c) c T := rfl

lemma ktRegret_def : ktRegret a b c T = coinRegret a b (ktBetFraction a b c) c T := rfl

@[simp, grind =] lemma ktBetFraction_zero_left : ktBetFraction 0 b c t = ⊤ := by
  simp [ktBetFraction]

@[simp, grind =] lemma ktWealth_zero : ktWealth a b c 0 = 1 := coinWealth_zero _ _

@[simp, grind =] lemma ktWealth_succ :
    ktWealth a b c (T + 1) = ktWealth a b c T * coinFactor (ktBetFraction a b c T) (c T) :=
  coinWealth_succ _ _ _

@[simp, grind =] lemma ktDenominator_zero : ktDenominator a b c 0 = π := by
  simp [ktDenominator, integral_ktDensity_eq_pi]

@[simp, grind =] lemma ktNumerator_zero : ktNumerator a b c 0 = π / 2 := by
  have h1 : ktWeight 1 0 = 1 / 2 := by simpa using ktWeight_succ_left 0 0
  rw [ktWeight] at h1; simp only [pow_one, pow_zero, mul_one] at h1
  simpa [ktNumerator] using ((div_eq_iff pi_ne_zero).mp h1).trans (by ring)

@[simp, grind =] lemma ktMixtureProb_zero : ktMixtureProb a b c 0 = 1 / 2 := by
  rw [ktMixtureProb, ktNumerator_zero, ktDenominator_zero]; field_simp [pi_ne_zero]
end KTSimp
lemma ktBetFraction_zero_right {a : ℝ} (ha : a ≠ 0) (c : ℕ → ℝ) (t : ℕ) :
    ktBetFraction a 0 c t = ⊥ := by simp [ktBetFraction, ha]

lemma ktBetFraction_of_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℕ → ℝ) (t : ℕ) :
    ktBetFraction a b c t = ((-1 / b + (1 / a + 1 / b) * ktMixtureProb a b c t : ℝ) : EReal) := by
  simp [ktBetFraction, ha, hb]

/-- For `0 < a` and `0 < b`, `coinOptimalWealth a b c T` equals the supremum over `p ∈ [0, 1]` of
`ENNReal.ofReal (ktIntegrand a b c T p)`. -/
theorem coinOptimalWealth_eq_iSup_ktIntegrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {c : ℕ → ℝ} {T : ℕ} (hc : ∀ t < T, c t ∈ Icc (-a) b) :
    coinOptimalWealth a b c T = ⨆ p ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (ktIntegrand a b c T p) := by
  have heq_p : ∀ p ∈ Icc (0 : ℝ) 1,
      coinWealth (fun _ ↦ ((-1 / b + (1 / a + 1 / b) * p : ℝ) : EReal)) c T =
        ENNReal.ofReal (ktIntegrand a b c T p) := fun p hp ↦ by
    rw [coinWealth, ktIntegrand, ENNReal.ofReal_prod_of_nonneg fun t ht ↦
      add_nonneg (mul_nonneg hp.1 (one_add_div_nonneg ha (hc t (mem_range.mp ht)).1))
        (mul_nonneg (sub_nonneg.mpr hp.2) (one_sub_div_nonneg hb (hc t (mem_range.mp ht)).2))]
    exact prod_congr rfl fun t _ ↦ by rw [coinFactor_coe, affine_bet_factor_eq]
  have hsum_pos : 0 < 1 / a + 1 / b := by positivity
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_) (iSup₂_le fun p hp ↦ ?_)
  · obtain ⟨r, rfl, hr⟩ := (mem_coinBetDomain_iff_of_pos ha hb).mp hα
    let p : ℝ := (r + 1 / b) / (1 / a + 1 / b)
    have hp : p ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hr.1]) hsum_pos.le, (div_le_one hsum_pos).mpr (by linarith [hr.2])⟩
    exact le_iSup₂_of_le p hp (le_of_eq (by
      rw [show r = -1 / b + (1 / a + 1 / b) * p by simp only [p]; field_simp [hsum_pos.ne']; ring,
        heq_p p hp]))
  · let r : ℝ := -1 / b + (1 / a + 1 / b) * p; have : (-1 : ℝ) / b = -(1 / b) := by ring
    exact le_iSup₂_of_le (r : EReal) ((mem_coinBetDomain_iff_of_pos ha hb).mpr
      ⟨r, rfl, by dsimp [r]; nlinarith [hp.1], by dsimp [r]; nlinarith [hp.2]⟩)
      (le_of_eq (heq_p p hp).symm)

/-- Polynomial subset expansion of `ktIntegrand` over `Finset.powerset (Finset.range t)`. -/
lemma ktIntegrand_eq_sum_powerset (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) (p : ℝ) :
    ktIntegrand a b c t p = ∑ s ∈ (range t).powerset,
      ((∏ i ∈ s, (1 + c i / a)) * (∏ i ∈ range t \ s, (1 - c i / b))) *
        (p ^ s.card * (1 - p) ^ (t - s.card)) := by
  rw [ktIntegrand, prod_add]; exact sum_congr rfl fun s hs ↦ by
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      card_sdiff_of_subset (mem_powerset.mp hs), card_range]; ring

private lemma integrableOn_ktIntegrand (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    IntegrableOn (fun p ↦ ktIntegrand a b c t p * ktDensity p) (Ioo 0 1) :=
  integrableOn_mul_ktDensity_of_continuousOn (continuous_ktIntegrand a b c t).continuousOn

private lemma integrableOn_mul_ktIntegrand (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    IntegrableOn (fun p ↦ p * ktIntegrand a b c t p * ktDensity p) (Ioo 0 1) :=
  integrableOn_mul_ktDensity_of_continuousOn
    (continuous_id.mul (continuous_ktIntegrand a b c t)).continuousOn

private lemma integral_pow_mul_ktIntegrand_eq_sum (a b : ℝ) (c : ℕ → ℝ) (t d : ℕ) :
    ∫ p in Ioo (0 : ℝ) 1, p ^ d * ktIntegrand a b c t p * ktDensity p =
      π * ∑ s ∈ (range t).powerset, ((∏ i ∈ s, (1 + c i / a)) *
        (∏ i ∈ range t \ s, (1 - c i / b))) * ktWeight (s.card + d) (t - s.card) := by
  have hrew : (fun p : ℝ ↦ p ^ d * ktIntegrand a b c t p * ktDensity p) =
      fun p ↦ ∑ s ∈ (range t).powerset, ((∏ i ∈ s, (1 + c i / a)) *
        (∏ i ∈ range t \ s, (1 - c i / b))) *
          (p ^ (s.card + d) * (1 - p) ^ (t - s.card) * ktDensity p) := by
    ext p; rw [ktIntegrand_eq_sum_powerset, mul_sum, sum_mul]
    exact sum_congr rfl fun s _ ↦ by rw [pow_add]; ring
  rw [hrew, integral_finsetSum _ fun s _ ↦
    (integrableOn_mul_ktDensity_of_continuousOn (by fun_prop)).const_mul _, mul_sum]
  exact sum_congr rfl fun s _ ↦ by rw [integral_const_mul, ktWeight]; field_simp [pi_ne_zero]

/-- Explicit finite-sum polynomial expansion of `ktDenominator` in terms of `ktWeight`. -/
lemma ktDenominator_eq_sum_ktWeight (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) : ktDenominator a b c t =
    π * ∑ s ∈ (range t).powerset, ((∏ i ∈ s, (1 + c i / a)) *
      (∏ i ∈ range t \ s, (1 - c i / b))) * ktWeight s.card (t - s.card) := by
  simpa [ktDenominator] using integral_pow_mul_ktIntegrand_eq_sum a b c t 0

/-- Explicit finite-sum polynomial expansion of `ktNumerator` in terms of `ktWeight`. -/
lemma ktNumerator_eq_sum_ktWeight (a b : ℝ) (c : ℕ → ℝ) (t : ℕ) : ktNumerator a b c t =
    π * ∑ s ∈ (range t).powerset, ((∏ i ∈ s, (1 + c i / a)) *
      (∏ i ∈ range t \ s, (1 - c i / b))) * ktWeight (s.card + 1) (t - s.card) := by
  simpa [ktNumerator] using integral_pow_mul_ktIntegrand_eq_sum a b c t 1

section InteriorKT
variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℕ → ℝ} {t : ℕ} (hc : ∀ i < t, c i ∈ Icc (-a) b)
include ha hb hc
lemma ktIntegrand_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ ktIntegrand a b c t p :=
  prod_nonneg fun i hi ↦ add_nonneg
    (mul_nonneg hp.1 (one_add_div_nonneg ha (hc i (mem_range.mp hi)).1))
    (mul_nonneg (sub_nonneg.mpr hp.2) (one_sub_div_nonneg hb (hc i (mem_range.mp hi)).2))

lemma ktIntegrand_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < ktIntegrand a b c t p := by
  refine prod_pos fun i hi ↦ ?_
  have hu := one_add_div_nonneg ha (hc i (mem_range.mp hi)).1
  have hv := one_sub_div_nonneg hb (hc i (mem_range.mp hi)).2
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  by_contra hle; push Not at hle
  have hu0 := (mul_eq_zero.mp (by nlinarith [hp.1, hu, hv, h1p] :
    p * (1 + c i / a) = 0)).resolve_left hp.1.ne'
  have hv0 := (mul_eq_zero.mp (by nlinarith [hp.1, hu, hv, h1p] :
    (1 - p) * (1 - c i / b) = 0)).resolve_left h1p.ne'
  have hsum : a * (1 + c i / a) + b * (1 - c i / b) = a + b := by field_simp; ring
  rw [hu0, hv0] at hsum; linarith

/-- Strict positivity of the KT mixture denominator for `0 < a`, `0 < b`, and bounded coins. -/
theorem ktDenominator_pos : 0 < ktDenominator a b c t :=
  integral_mul_ktDensity_pos (continuous_ktIntegrand a b c t)
    (fun _ hp ↦ ktIntegrand_nonneg ha hb hc hp)
    (ktIntegrand_pos ha hb hc (p := 1 / 2) ⟨by norm_num, by norm_num⟩)

/-- For `0 < a`, `0 < b`, and bounded coins `c i ∈ [-a, b]`, `ktMixtureProb ∈ (0, 1)`. -/
theorem ktMixtureProb_mem_Ioo : ktMixtureProb a b c t ∈ Ioo (0 : ℝ) 1 := by
  have hden := ktDenominator_pos ha hb hc
  have hmid := ktIntegrand_pos ha hb hc (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hnum : 0 < ktNumerator a b c t := integral_mul_ktDensity_pos
    (continuous_id.mul (continuous_ktIntegrand a b c t))
    (fun _ hp ↦ mul_nonneg hp.1 (ktIntegrand_nonneg ha hb hc hp)) (mul_pos (by norm_num) hmid)
  have hdiff : 0 < ktDenominator a b c t - ktNumerator a b c t := by
    rw [ktDenominator, ktNumerator, ← integral_sub (integrableOn_ktIntegrand a b c t)
      (integrableOn_mul_ktIntegrand a b c t),
      show (fun p ↦ ktIntegrand a b c t p * ktDensity p - p * ktIntegrand a b c t p * ktDensity p) =
        fun p ↦ ((1 - p) * ktIntegrand a b c t p) * ktDensity p by ext p; ring]
    exact integral_mul_ktDensity_pos ((continuous_const.sub continuous_id).mul
      (continuous_ktIntegrand a b c t)) (fun _ hp ↦ mul_nonneg (sub_nonneg.mpr hp.2)
      (ktIntegrand_nonneg ha hb hc hp)) (mul_pos (by norm_num) hmid)
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `0 < a` and `0 < b`, `ktBetFraction` lies strictly in the interior `(-1 / b, 1 / a)`. -/
theorem ktBetFraction_mem_Ioo :
    ktBetFraction a b c t ∈ Ioo ((-(1 / b) : ℝ) : EReal) ((1 / a : ℝ) : EReal) := by
  have hp := ktMixtureProb_mem_Ioo ha hb hc; have : (-1 : ℝ) / b = -(1 / b) := by ring
  have : 0 < 1 / a + 1 / b := by positivity
  rw [ktBetFraction_of_ne_zero ha.ne' hb.ne']
  exact ⟨EReal.coe_lt_coe_iff.mpr (by nlinarith [hp.1]),
    EReal.coe_lt_coe_iff.mpr (by nlinarith [hp.2])⟩

private lemma ktStep_factor_eq_ratio :
    1 + (-1 / b + (1 / a + 1 / b) * ktMixtureProb a b c t) * c t =
      ktDenominator a b c (t + 1) / ktDenominator a b c t := by
  have hden : ktDenominator a b c t ≠ 0 := (ktDenominator_pos ha hb hc).ne'
  have hp : ktMixtureProb a b c t * ktDenominator a b c t = ktNumerator a b c t :=
    div_mul_cancel₀ _ hden
  rw [affine_bet_factor_eq, eq_div_iff hden,
    show (ktMixtureProb a b c t * (1 + c t / a) + (1 - ktMixtureProb a b c t) * (1 - c t / b)) *
      ktDenominator a b c t = (1 + c t / a) * ktNumerator a b c t +
      (1 - c t / b) * (ktDenominator a b c t - ktNumerator a b c t) by
      linear_combination (c t / a + c t / b) * hp]
  have hgd := integrableOn_ktIntegrand a b c t; have hgn := integrableOn_mul_ktIntegrand a b c t
  have hf2 : IntegrableOn (fun p ↦ (1 - c t / b) * (ktIntegrand a b c t p * ktDensity p -
      p * ktIntegrand a b c t p * ktDensity p)) (Ioo 0 1) := (hgd.sub hgn).const_mul _
  rw [ktDenominator, ktNumerator, ktDenominator, ← integral_sub hgd hgn, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hgn.const_mul _) hf2]
  exact setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ by rw [ktIntegrand_succ]; ring
end InteriorKT
/-- The KT betting fraction lies in `coinBetDomain a b` whenever `0 ≤ a`, `0 ≤ b`,
and `∀ i < t, c i ∈ [-a, b]`. -/
theorem ktBetFraction_mem_coinBetDomain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℕ → ℝ} {t : ℕ} (hc : ∀ i < t, c i ∈ Icc (-a) b) :
    ktBetFraction a b c t ∈ coinBetDomain a b := by
  by_cases ha0 : a = 0; · subst ha0; simp [top_mem_coinBetDomain_of_zero_left]
  by_cases hb0 : b = 0
  · subst hb0; simp [ktBetFraction_zero_right ha0, bot_mem_coinBetDomain_of_zero_right]
  simp only [coinBetDomain, ha0, hb0, ↓reduceIte]
  exact Ioo_subset_Icc_self <| ktBetFraction_mem_Ioo (lt_of_le_of_ne ha (Ne.symm ha0))
    (lt_of_le_of_ne hb (Ne.symm hb0)) hc

/-- **Telescoping wealth identity**: for `0 < a`, `0 < b`, and bounded coins `c i ∈ [-a, b]`,
`ktWealth a b c T = ENNReal.ofReal (ktDenominator a b c T / π)`. -/
theorem ktWealth_eq_ofReal_ktDenominator_div_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {c : ℕ → ℝ} {T : ℕ} (hc : ∀ i < T, c i ∈ Icc (-a) b) :
    ktWealth a b c T = ENNReal.ofReal (ktDenominator a b c T / π) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hcT : ∀ i < T, c i ∈ Icc (-a) b := fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)
    have hdenT := ktDenominator_pos ha hb hcT
    rw [ktWealth_succ, ih hcT, ktBetFraction_of_ne_zero ha.ne' hb.ne', coinFactor_coe,
      ktStep_factor_eq_ratio ha hb hcT, ← ENNReal.ofReal_mul (div_nonneg hdenT.le pi_pos.le)]
    congr 1; field_simp [hdenT.ne', pi_ne_zero]

lemma ktWealth_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℕ → ℝ} {T : ℕ}
    (hc : ∀ i < T, c i ∈ Icc (-a) b) : ktWealth a b c T ≠ 0 :=
  ktWealth_eq_ofReal_ktDenominator_div_pi ha hb hc ▸
    (ENNReal.ofReal_pos.mpr (div_pos (ktDenominator_pos ha hb hc) pi_pos)).ne'

lemma ktWealth_ne_top {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℕ → ℝ} {T : ℕ}
    (hc : ∀ i < T, c i ∈ Icc (-a) b) : ktWealth a b c T ≠ ⊤ :=
  ktWealth_eq_ofReal_ktDenominator_div_pi ha hb hc ▸ ENNReal.ofReal_ne_top

private lemma ktBoundary_eq_one_or_top {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hzero : a = 0 ∨ b = 0) {c : ℕ → ℝ} {T : ℕ} (hc : ∀ t < T, c t ∈ Icc (-a) b) :
    (coinOptimalWealth a b c T = 1 ∧ ktWealth a b c T = 1) ∨
      (coinOptimalWealth a b c T = ⊤ ∧ ktWealth a b c T = ⊤) := by
  by_cases hall : ∀ t < T, c t = 0
  · exact Or.inl ⟨coinOptimalWealth_eq_one_of_zero ha hb hall, coinWealth_eq_one_of_zero hall⟩
  push Not at hall; obtain ⟨t₀, ht₀, hne⟩ := hall
  rcases hzero with rfl | rfl
  · have hnn : ∀ t < T, 0 ≤ c t := fun t ht ↦ by linarith [(hc t ht).1]
    have hpos : ∃ t < T, 0 < c t := ⟨t₀, ht₀, lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne)⟩
    exact Or.inr ⟨coinOptimalWealth_eq_top_of_zero_left hnn hpos,
      (coinWealth_congr (fun _ _ ↦ ktBetFraction_zero_left _ _ _) fun _ _ ↦ rfl).trans
        (coinWealth_const_top_eq_top hnn hpos)⟩
  · by_cases ha0 : a = 0
    · subst ha0; exact (hne (le_antisymm (hc t₀ ht₀).2 (by linarith [(hc t₀ ht₀).1]))).elim
    have hnp : ∀ t < T, c t ≤ 0 := fun t ht ↦ (hc t ht).2
    have hneg : ∃ t < T, c t < 0 := ⟨t₀, ht₀, lt_of_le_of_ne (hnp t₀ ht₀) hne⟩
    exact Or.inr ⟨coinOptimalWealth_eq_top_of_zero_right hnp hneg,
      (coinWealth_congr (fun _ _ ↦ ktBetFraction_zero_right ha0 _ _) fun _ _ ↦ rfl).trans
        (coinWealth_const_bot_eq_top hnp hneg)⟩

private lemma one_le_ofReal_two_sqrt {T : ℕ} (hT : 1 ≤ T) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.sqrt T) := by
  have : (1 : ℝ) ≤ Real.sqrt T := sqrt_one ▸ sqrt_le_sqrt (by exact_mod_cast hT)
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 2 * Real.sqrt T by linarith)

/-- Multiplicative form of the Krichevsky–Trofimov regret bound, holding for all `0 ≤ a`, `0 ≤ b`
(including `a = 0` or `b = 0`) and all `1 ≤ T`. -/
theorem coinOptimalWealth_le_two_mul_sqrt_mul_ktWealth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hc : ∀ t < T, c t ∈ Icc (-a) b) :
    coinOptimalWealth a b c T ≤ ENNReal.ofReal (2 * Real.sqrt T) * ktWealth a b c T := by
  have hsqrt_pos : 0 < 2 * Real.sqrt T := by
    have : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT); positivity
  by_cases hz : a = 0 ∨ b = 0
  · rcases ktBoundary_eq_one_or_top ha hb hz hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, mul_one]; exact one_le_ofReal_two_sqrt hT
    · rw [h1, h2, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsqrt_pos).ne']
  push Not at hz
  have ha' := lt_of_le_of_ne ha (Ne.symm hz.1); have hb' := lt_of_le_of_ne hb (Ne.symm hz.2)
  rw [coinOptimalWealth_eq_iSup_ktIntegrand ha' hb' hc,
    ktWealth_eq_ofReal_ktDenominator_div_pi ha' hb' hc, ← ENNReal.ofReal_mul hsqrt_pos.le]
  refine iSup₂_le fun q hq ↦ ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_cancel₀ (ktIntegrand a b c T q) hsqrt_pos.ne', div_eq_mul_one_div,
    mul_comm (ktIntegrand a b c T q) (1 / _)]
  refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
  rw [ktIntegrand_eq_sum_powerset, ktDenominator_eq_sum_ktWeight,
    mul_div_cancel_left₀ _ pi_ne_zero, mul_sum]
  refine sum_le_sum fun s hs ↦ ?_
  have hsub := mem_powerset.mp hs
  set w := (∏ i ∈ s, (1 + c i / a)) * (∏ i ∈ range T \ s, (1 - c i / b))
  have hw_nn : 0 ≤ w := mul_nonneg
    (prod_nonneg fun i hi ↦ one_add_div_nonneg ha' (hc i (mem_range.mp (hsub hi))).1)
    (prod_nonneg fun i hi ↦ one_sub_div_nonneg hb' (hc i (mem_range.mp (mem_sdiff.mp hi).1)).2)
  rw [← mul_assoc, mul_comm (1 / (2 * Real.sqrt T)) w, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (one_div_two_sqrt_mul_le_ktWeight hT (by simpa using Finset.card_le_card hsub) hq) hw_nn

/-- **Main regret theorem**: for all `0 ≤ a`, `0 ≤ b`, all `1 ≤ T`, and any coin sequence
`c t ∈ [-a, b]` (`t < T`), `ktRegret a b c T ≤ ENNReal.ofReal (2 * Real.sqrt T)`. -/
theorem ktRegret_le_two_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hc : ∀ t < T, c t ∈ Icc (-a) b) :
    ktRegret a b c T ≤ ENNReal.ofReal (2 * Real.sqrt T) := by
  by_cases hz : a = 0 ∨ b = 0
  · rcases ktBoundary_eq_one_or_top ha hb hz hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ktRegret, coinRegret, h1, ← ktWealth_def, h2]; simpa using one_le_ofReal_two_sqrt hT
    · rw [ktRegret, coinRegret_eq_one_of_top h1 h2]; exact one_le_ofReal_two_sqrt hT
  push Not at hz
  have ha' := lt_of_le_of_ne ha (Ne.symm hz.1); have hb' := lt_of_le_of_ne hb (Ne.symm hz.2)
  rw [ktRegret, coinRegret_eq_div_of_ne (ktWealth_ne_zero ha' hb' hc) (ktWealth_ne_top ha' hb' hc)]
  exact ENNReal.div_le_of_le_mul (coinOptimalWealth_le_two_mul_sqrt_mul_ktWealth ha hb hT hc)

/-- The KT regret is always finite across all `0 ≤ a`, `0 ≤ b` and all `T : ℕ`. -/
theorem ktRegret_ne_top {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℕ → ℝ} {T : ℕ} (hc : ∀ t < T, c t ∈ Icc (-a) b) : ktRegret a b c T ≠ ⊤ := by
  by_cases hT : T = 0; · subst hT; rw [ktRegret, coinRegret_zero ha hb]; exact ENNReal.one_ne_top
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ktRegret_le_two_mul_sqrt ha hb (Nat.one_le_iff_ne_zero.mpr hT) hc)

/-- Symmetric specialization of the KT regret bound to coins in `[-1, 1]`. -/
theorem ktRegret_one_one_le_two_mul_sqrt {c : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hc : ∀ t < T, c t ∈ Icc (-1 : ℝ) 1) :
    ktRegret 1 1 c T ≤ ENNReal.ofReal (2 * Real.sqrt T) :=
  ktRegret_le_two_mul_sqrt zero_le_one zero_le_one hT hc

/-! ### Section 4: Joint measurability -/
section Measurability
variable {β : Type*} [MeasurableSpace β]
/-- Joint measurability of the single-round coin-betting factor `coinFactor`. -/
theorem measurable_coinFactor {α : β → EReal} {c : β → ℝ}
    (hα : Measurable α) (hc : Measurable c) : Measurable fun y ↦ coinFactor (α y) (c y) :=
  Measurable.ite (hα (measurableSet_singleton ⊤))
    (Measurable.ite (measurableSet_lt measurable_const hc) measurable_const
      (Measurable.ite (hc (measurableSet_singleton 0)) measurable_const measurable_const))
    (Measurable.ite (hα (measurableSet_singleton ⊥))
      (Measurable.ite (measurableSet_lt hc measurable_const) measurable_const
        (Measurable.ite (hc (measurableSet_singleton 0)) measurable_const measurable_const))
      (ENNReal.measurable_ofReal.comp (measurable_const.add (hα.ereal_toReal.mul hc))))

/-- Joint measurability of the cumulative wealth `coinWealth`. -/
theorem measurable_coinWealth {α : ℕ → β → EReal} {c : ℕ → β → ℝ}
    (hα : ∀ t, Measurable (α t)) (hc : ∀ t, Measurable (c t)) (T : ℕ) :
    Measurable fun y ↦ coinWealth (fun t ↦ α t y) (fun t ↦ c t y) T :=
  measurable_prod (range T) fun t _ ↦ measurable_coinFactor (hα t) (hc t)
section KTMeas
variable {a b : β → ℝ} {c : ℕ → β → ℝ}
  (ha : Measurable a) (hb : Measurable b) (hc : ∀ i, Measurable (c i))
include ha hb hc
private lemma measurable_ktPowersetSum (t d : ℕ) :
    Measurable fun y ↦ π * ∑ s ∈ (range t).powerset,
      ((∏ i ∈ s, (1 + c i y / a y)) * (∏ i ∈ range t \ s, (1 - c i y / b y))) *
        ktWeight (s.card + d) (t - s.card) :=
  measurable_const.mul <| measurable_sum _ fun s _ ↦
    ((measurable_prod s fun i _ ↦ measurable_const.add ((hc i).div ha)).mul
      (measurable_prod _ fun i _ ↦ measurable_const.sub ((hc i).div hb))).mul measurable_const

/-- Joint measurability of `ktDenominator` from its finite polynomial expansion in `ktWeight`. -/
theorem measurable_ktDenominator (t : ℕ) :
    Measurable fun y ↦ ktDenominator (a y) (b y) (fun i ↦ c i y) t := by
  simpa only [ktDenominator_eq_sum_ktWeight, add_zero] using measurable_ktPowersetSum ha hb hc t 0

/-- Joint measurability of `ktNumerator` from its finite polynomial expansion in `ktWeight`. -/
theorem measurable_ktNumerator (t : ℕ) :
    Measurable fun y ↦ ktNumerator (a y) (b y) (fun i ↦ c i y) t := by
  simpa only [ktNumerator_eq_sum_ktWeight] using measurable_ktPowersetSum ha hb hc t 1

/-- Joint measurability of the KT mixture probability `ktMixtureProb`. -/
theorem measurable_ktMixtureProb (t : ℕ) :
    Measurable fun y ↦ ktMixtureProb (a y) (b y) (fun i ↦ c i y) t :=
  (measurable_ktNumerator ha hb hc t).div (measurable_ktDenominator ha hb hc t)

/-- Joint measurability of the KT betting fraction `ktBetFraction`. -/
theorem measurable_ktBetFraction (t : ℕ) :
    Measurable fun y ↦ ktBetFraction (a y) (b y) (fun i ↦ c i y) t :=
  Measurable.ite (ha (measurableSet_singleton 0)) measurable_const
    (Measurable.ite (hb (measurableSet_singleton 0)) measurable_const
      (measurable_coe_real_ereal.comp <| (measurable_const.div hb).add
        (((measurable_const.div ha).add (measurable_const.div hb)).mul
          (measurable_ktMixtureProb ha hb hc t))))

/-- Joint measurability of the KT cumulative wealth `ktWealth`. -/
theorem measurable_ktWealth (T : ℕ) :
    Measurable fun y ↦ ktWealth (a y) (b y) (fun i ↦ c i y) T :=
  measurable_coinWealth (fun t ↦ measurable_ktBetFraction ha hb hc t) hc T
end KTMeas
end Measurability

/-! ### Section 5: Sharpness and non-vacuity witnesses -/
private lemma coinOptimalWealth_one_one_const_one :
    coinOptimalWealth 1 1 (fun _ ↦ (1 : ℝ)) 1 = 2 := by
  rw [coinOptimalWealth_eq_iSup_ktIntegrand zero_lt_one zero_lt_one fun _ _ ↦ ⟨by norm_num, le_rfl⟩]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_)
    (le_iSup₂_of_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩ (by simp [ktIntegrand]; norm_num))
  simp only [ktIntegrand, prod_range_one, div_one, sub_self, mul_zero, add_zero]
  simpa using ENNReal.ofReal_le_ofReal (show p * (1 + 1) ≤ 2 by linarith [hp.2])

/-- **Sharp positive witness**: for `a = 1`, `b = 1`, `c = fun _ ↦ 1`, `T = 1`,
`ktRegret` attains exact equality with the `2 * √T` upper bound. -/
theorem ktRegret_one_one_const_one_eq :
    ktRegret 1 1 (fun _ ↦ (1 : ℝ)) 1 = ENNReal.ofReal (2 * Real.sqrt 1) := by
  have hbet0 : ktBetFraction 1 1 (fun _ ↦ (1 : ℝ)) 0 = 0 := by
    rw [ktBetFraction_of_ne_zero one_ne_zero one_ne_zero, ktMixtureProb_zero]; norm_num
  have hw : coinWealth (ktBetFraction 1 1 (fun _ ↦ (1 : ℝ))) (fun _ ↦ (1 : ℝ)) 1 = 1 := by
    simp [coinWealth_succ, hbet0]
  rw [ktRegret, coinRegret_eq_div_of_ne (by rw [hw]; exact one_ne_zero)
    (by rw [hw]; exact ENNReal.one_ne_top), coinOptimalWealth_one_one_const_one, hw, div_one]
  norm_num

/-- **Negative witness (ruin)**: the admissible constant strategy `α = -1 ∈ coinBetDomain 1 1`
suffers total ruin `coinWealth = 0` on `c = fun _ ↦ 1`. -/
theorem coinWealth_neg_one_const_one_eq_zero :
    coinWealth (fun _ ↦ (-1 : EReal)) (fun _ ↦ (1 : ℝ)) 1 = 0 := by
  rw [coinWealth, prod_range_one, show (-1 : EReal) = ((-1 : ℝ) : EReal) by norm_num,
    coinFactor_coe]; norm_num

/-- **Negative witness (infinite regret)**: `α = -1` suffers infinite regret `coinRegret = ⊤`. -/
theorem coinRegret_neg_one_const_one_eq_top :
    coinRegret 1 1 (fun _ ↦ (-1 : EReal)) (fun _ ↦ (1 : ℝ)) 1 = ⊤ := by
  rw [coinRegret, coinOptimalWealth_one_one_const_one, coinWealth_neg_one_const_one_eq_zero]
  simp [ENNReal.div_zero two_ne_zero]

/-- **Horizon-sharpness witness (`T = 0`)**: `ktRegret = 1 > 0 = ENNReal.ofReal (2 * √0)`. -/
theorem ktRegret_zero_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℕ → ℝ) :
    ktRegret a b c 0 = 1 := coinRegret_zero ha hb _ _

end ProbabilityTheory
