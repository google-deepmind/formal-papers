module

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Factorial Gauge Scales and $(\alpha, \beta)$-Factorially Divergent Power Series

This module defines the shifted factorial gauge $\Gamma^\alpha_\beta(z) = \alpha^{z + \beta}
\Gamma(z + \beta)$, proves that $n \mapsto \Gamma^\alpha_\beta(n - k)$ is an asymptotic scale
along `Filter.atTop`, establishes log-convexity and monotonicity bounds for $\Gamma$, defines
`PowerSeries.HasFactorialExpansion`, `PowerSeries.IsFactoriallyDivergent`, and the totalized
asymptotic derivation `PowerSeries.asymptoticDeriv`, and proves rapid-decay kernel criteria,
scale dominance, $\mathbb{R}$-linearity, monomial shifts, and integer parameter-shift equivalences.

## Main declarations

- `Asymptotics.factorialScale`, `Asymptotics.factorialScale_pos`,
  `Asymptotics.factorialScale_add_one`, `Asymptotics.isAsymptoticScale_factorialScale`: the gauge
  $\Gamma^\alpha_\beta(z) = \alpha^{z + \beta} \Gamma(z + \beta)$ and asymptotic scale proof.
- `PowerSeries.HasFactorialExpansion`, `PowerSeries.IsFactoriallyDivergent`,
  `PowerSeries.HasFactorialExpansion.coeff_unique`, `PowerSeries.asymptoticDeriv`,
  `PowerSeries.hasFactorialExpansion_asymptoticDeriv`: $(\alpha, \beta)$-factorial asymptotic
  expansions, coefficient uniqueness, and the asymptotic derivation $\mathcal{A}^\alpha_\beta$.
- `PowerSeries.hasFactorialExpansion_zero_of_isBigO_all`,
  `PowerSeries.hasFactorialExpansion_of_geom_bound`,
  `PowerSeries.hasFactorialExpansion_coe_polynomial`, `PowerSeries.hasFactorialExpansion_exp`,
  `PowerSeries.IsFactoriallyDivergent.hasFactorialExpansion_of_lt`: rapid-decay kernel,
  convergent power series, polynomials, $\exp$, and scale dominance.
- `PowerSeries.isFactoriallyDivergent_sub_nat_iff`,
  `PowerSeries.X_pow_mul_asymptoticDeriv_sub_nat`, `PowerSeries.IsFactoriallyDivergent.add_nat`,
  `PowerSeries.asymptoticDeriv_add_nat`: integer parameter-shift equivalence.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators Nat

namespace Asymptotics

/-! ### Factorial Gauge Scale and Gamma Convexity Estimates -/

/-- Shifted factorial gauge $\Gamma^\alpha_\beta(z) = \alpha^{z + \beta} \Gamma(z + \beta)$. -/
noncomputable def factorialScale (α β z : ℝ) : ℝ := α ^ (z + β) * Real.Gamma (z + β)

lemma factorialScale_def :
    factorialScale = fun α β z ↦ α ^ (z + β) * Real.Gamma (z + β) := rfl

@[grind =]
lemma factorialScale_apply (α β z : ℝ) :
    factorialScale α β z = α ^ (z + β) * Real.Gamma (z + β) := rfl

lemma factorialScale_shift (α β z δ : ℝ) :
    factorialScale α β (z + δ) = factorialScale α (β + δ) z := by
  simp only [factorialScale_apply]; congr 2 <;> ring

lemma factorialScale_sub_nat_eq (α β : ℝ) (n k : ℕ) :
    factorialScale α (β - (k : ℝ)) (n : ℝ) = factorialScale α β ((n : ℝ) - (k : ℝ)) := by
  simp only [factorialScale_apply]; congr 2 <;> ring

/-- Strict positivity of `factorialScale α β z` when $\alpha > 0$ and $z + \beta > 0$. -/
theorem factorialScale_pos {α β z : ℝ} (hα : 0 < α) (hz : 0 < z + β) :
    0 < factorialScale α β z :=
  mul_pos (Real.rpow_pos_of_pos hα _) (Real.Gamma_pos_of_pos hz)

/-- Recurrence $\Gamma^\alpha_\beta(z + 1) = \alpha (z + \beta) \Gamma^\alpha_\beta(z)$. -/
theorem factorialScale_add_one {α β z : ℝ} (hα : 0 < α) (hz : 0 < z + β) :
    factorialScale α β (z + 1) = α * (z + β) * factorialScale α β z := by
  simp only [factorialScale_apply]
  rw [show z + 1 + β = (z + β) + 1 by ring, Real.rpow_add hα, Real.rpow_one,
    Real.Gamma_add_one hz.ne']
  ring

private lemma factorialScale_add_nat {α β z : ℝ} (hα : 0 < α) (hz : 0 < z + β) (k : ℕ) :
    factorialScale α β (z + k) =
      α ^ k * (∏ j ∈ range k, (z + β + j)) * factorialScale α β z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z + ((k + 1 : ℕ) : ℝ) = (z + k) + 1 by push_cast; ring,
      factorialScale_add_one hα (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
      ih, pow_succ, prod_range_succ]
    ring

lemma eventually_factorialScale_pos {α : ℝ} (hα : 0 < α) (β : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < factorialScale α β ((n : ℝ) - (k : ℝ)) :=
  (eventually_gt_atTop ⌈(k : ℝ) - β⌉₊).mono fun _ hn ↦ factorialScale_pos hα <| by
    linarith [Nat.le_ceil ((k : ℝ) - β), (Nat.cast_lt.mpr hn : (⌈(k : ℝ) - β⌉₊ : ℝ) < _)]

/-- For $\alpha > 0$ and $\beta \in \mathbb{R}$, $\varphi_k(n) = \Gamma^\alpha_\beta(n - k)$ forms
an asymptotic scale along `Filter.atTop`. -/
theorem isAsymptoticScale_factorialScale {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsAsymptoticScale atTop (fun k (n : ℕ) ↦ factorialScale α β ((n : ℝ) - (k : ℝ))) := by
  refine isAsymptoticScale_iff.mpr fun k ↦ isLittleO_of_tendsto'
    ((eventually_factorialScale_pos hα β k).mono fun _ hn h0 ↦ absurd h0 hn.ne') ?_
  have hlim : Tendsto (fun n : ℕ ↦ (α * ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + β))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| (Tendsto.atTop_mul_const hα <|
      tendsto_atTop_add_const_right atTop (-(↑(k + 1) : ℝ) + β)
        tendsto_natCast_atTop_atTop).congr fun _ ↦ by ring
  refine hlim.congr' <| (eventually_gt_atTop ⌈((k + 1 : ℕ) : ℝ) - β⌉₊).mono fun n hn ↦ ?_
  have hz : 0 < (n : ℝ) - ((k + 1 : ℕ) : ℝ) + β := by
    linarith [Nat.le_ceil (((k + 1 : ℕ) : ℝ) - β), (Nat.cast_lt.mpr hn : (⌈_⌉₊ : ℝ) < _)]
  dsimp only
  have hstep : (n : ℝ) - (k : ℝ) = ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
  rw [hstep, factorialScale_add_one hα hz]
  have hpos := factorialScale_pos hα hz
  field_simp [hpos.ne', hα.ne', hz.ne']

lemma gamma_mono_of_two_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ Real.Gamma y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hg1 : Real.log (Real.Gamma 1) = 0 := by simp
    have hg2 : Real.log (Real.Gamma 2) = 0 := by
      have h2 : Real.Gamma 2 = 1 := by simp
      rw [h2, Real.log_one]
    have hx1 : 0 < x - 1 := by linarith
    have hgx_nonneg : 0 ≤ Real.log (Real.Gamma x) := by
      rcases eq_or_lt_of_le hx with rfl | hx2
      · simp
      · have hs := (convexOn_iff_slope_mono_adjacent.mp Real.convexOn_log_Gamma).2
          (by simp : (1 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : x ∈ Set.Ioi 0)
          (by norm_num : (1 : ℝ) < 2) hx2
        simp only [Function.comp_apply, hg1, hg2, sub_zero] at hs
        have h0 : 0 ≤ Real.log (Real.Gamma x) / (x - 2) := by linarith
        exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) fun h ↦ False.elim (by linarith)
    have hslope := (convexOn_iff_slope_mono_adjacent.mp Real.convexOn_log_Gamma).2
      (by simp : (1 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : y ∈ Set.Ioi 0)
      (by linarith : (1 : ℝ) < x) hlt
    simp only [Function.comp_apply, hg1, sub_zero] at hslope
    have hdiv : 0 ≤ (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) :=
      le_trans (div_nonneg hgx_nonneg hx1.le) hslope
    have hlog : Real.log (Real.Gamma x) ≤ Real.log (Real.Gamma y) := by
      have hm := mul_nonneg hdiv (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm; linarith
    exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))).mp hlog

/-- Log-convexity symmetry bound: $\Gamma(x) \Gamma(a + b - x) \le \Gamma(a) \Gamma(b)$ for
$0 < a \le x \le b$. -/
theorem gamma_mul_gamma_le_of_le {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.Gamma x * Real.Gamma (a + b - x) ≤ Real.Gamma a * Real.Gamma b := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · obtain rfl : x = a := le_antisymm hxb hax; ring_nf; exact le_rfl
  · have hb : 0 < b := ha.trans hab; have hx : 0 < x := ha.trans_le hax
    have hy : 0 < a + b - x := by linarith
    have hba : 0 < b - a := sub_pos.mpr hab
    let t : ℝ := (b - x) / (b - a); let s : ℝ := (x - a) / (b - a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb) hba.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hax) hba.le
    have hts : t + s = 1 := by dsimp [t, s]; field_simp [hba.ne']; ring
    have h1 := Real.convexOn_log_Gamma.2 ha hb ht hs hts
    have h2 := Real.convexOn_log_Gamma.2 ha hb hs ht (by linarith)
    simp only [Function.comp_apply, smul_eq_mul] at h1 h2
    rw [show t * a + s * b = x by dsimp [t, s]; field_simp [hba.ne']; ring] at h1
    rw [show s * a + t * b = a + b - x by dsimp [t, s]; field_simp [hba.ne']; ring] at h2
    have hsum : Real.log (Real.Gamma x) + Real.log (Real.Gamma (a + b - x)) ≤
        Real.log (Real.Gamma a) + Real.log (Real.Gamma b) := by
      calc Real.log (Real.Gamma x) + Real.log (Real.Gamma (a + b - x))
          ≤ (t * Real.log (Real.Gamma a) + s * Real.log (Real.Gamma b)) +
              (s * Real.log (Real.Gamma a) + t * Real.log (Real.Gamma b)) := add_le_add h1 h2
        _ = (t + s) * (Real.log (Real.Gamma a) + Real.log (Real.Gamma b)) := by ring
        _ = Real.log (Real.Gamma a) + Real.log (Real.Gamma b) := by rw [hts, one_mul]
    rw [← Real.log_mul (Real.Gamma_pos_of_pos hx).ne' (Real.Gamma_pos_of_pos hy).ne',
      ← Real.log_mul (Real.Gamma_pos_of_pos ha).ne' (Real.Gamma_pos_of_pos hb).ne'] at hsum
    exact (Real.log_le_log_iff (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hy))
      (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))).mp hsum

lemma geom_isLittleO_factorialScale {α B : ℝ} (hα : 0 < α) (hB : 0 < B) (γ : ℝ) :
    (fun n : ℕ ↦ B ^ n) =o[atTop] (fun n : ℕ ↦ factorialScale α γ n) := by
  let m : ℕ := ⌈1 - γ⌉₊
  have hm1 : 1 ≤ (m : ℝ) + γ := by linarith [Nat.le_ceil (1 - γ)]
  have hx₀ : 0 < (m : ℝ) + γ := by linarith
  have hfx₀ : 0 < factorialScale α γ m := factorialScale_pos hα hx₀
  refine isLittleO_of_tendsto'
    ((eventually_factorialScale_pos hα γ 0).mono fun _ hn h0 ↦ absurd (by simpa using h0) hn.ne')
    (squeeze_zero'
      ((eventually_factorialScale_pos hα γ 0).mono fun n hn ↦
        div_nonneg (pow_nonneg hB.le n) (by simpa using hn.le))
      ?_ (by simpa [mul_zero] using
        (((Real.summable_pow_div_factorial (B / α)).tendsto_atTop_zero.comp
          (tendsto_sub_atTop_nat m)).const_mul (B ^ m / factorialScale α γ m))))
  filter_upwards [eventually_ge_atTop m] with n hn
  let d : ℕ := n - m; have hnm : n = m + d := (Nat.add_sub_of_le hn).symm
  have hprod : (d.factorial : ℝ) ≤ ∏ j ∈ range d, ((m : ℝ) + γ + j) := by
    rw [← Finset.prod_Ico_id_eq_factorial, prod_Ico_eq_prod_range]; push_cast
    exact Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
      fun j _ ↦ by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hscale : α ^ d * (d.factorial : ℝ) * factorialScale α γ m ≤ factorialScale α γ n := by
    rw [show (n : ℝ) = (m : ℝ) + (d : ℝ) by rw [hnm]; push_cast; rfl,
      factorialScale_add_nat hα hx₀ d]
    gcongr
  calc B ^ n / factorialScale α γ n
      ≤ B ^ n / (α ^ d * (d.factorial : ℝ) * factorialScale α γ m) :=
        div_le_div_of_nonneg_left (pow_nonneg hB.le n) (by positivity) hscale
    _ = (B ^ m / factorialScale α γ m) * ((B / α) ^ d / (d.factorial : ℝ)) := by
        rw [hnm, pow_add, div_pow]
        field_simp [hα.ne', hfx₀.ne', (Nat.cast_pos.mpr d.factorial_pos).ne']

private lemma factorialScale_isLittleO_of_lt {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    (β₁ β₂ : ℝ) :
    (fun n : ℕ ↦ factorialScale α₁ β₁ n) =o[atTop] (fun n : ℕ ↦ factorialScale α₂ β₂ n) := by
  have hα₂ : 0 < α₂ := hα₁.trans hα
  let m : ℕ := ⌈|β₁ - β₂|⌉₊ + 1
  have hm_ge : β₁ ≤ β₂ + (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil |β₁ - β₂|, le_abs_self (β₁ - β₂)]
  let r : ℝ := α₁ / α₂; have hr0 : 0 < r := div_pos hα₁ hα₂
  let K : ℝ := (α₁ ^ β₁ / α₂ ^ β₂) * (2 : ℝ) ^ m
  refine isLittleO_of_tendsto'
    ((eventually_factorialScale_pos hα₂ β₂ 0).mono fun _ hn h0 ↦ absurd (by simpa using h0) hn.ne')
    (squeeze_zero'
      ((eventually_factorialScale_pos hα₁ β₁ 0).mp <|
        (eventually_factorialScale_pos hα₂ β₂ 0).mono fun _ hn₂ hn₁ ↦
          div_nonneg (by simpa using hn₁.le) (by simpa using hn₂.le))
      ?_ (by simpa [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_lt_one m hr0.le
          ((div_lt_one hα₂).mpr hα)).const_mul K))
  filter_upwards [eventually_ge_atTop (max (max ⌈2 - β₁⌉₊ ⌈1 - β₂⌉₊) (⌈|β₂| + m⌉₊ + 1))]
    with n hn
  have hn_l := le_of_max_le_left hn
  have hn₁ : 2 ≤ (n : ℝ) + β₁ := by
    linarith [(Nat.le_ceil (2 - β₁)).trans (Nat.cast_le.mpr (le_of_max_le_left hn_l))]
  have hn₂ : 1 ≤ (n : ℝ) + β₂ := by
    linarith [(Nat.le_ceil (1 - β₂)).trans (Nat.cast_le.mpr (le_of_max_le_right hn_l))]
  have hn_big : |β₂| + m ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le (le_of_max_le_right hn)))
  have hgamma_step : Real.Gamma ((n : ℝ) + m + β₂) ≤
      (2 * (n : ℝ)) ^ m * Real.Gamma ((n : ℝ) + β₂) := by
    have hadd := factorialScale_add_nat (α := 1) (β := β₂) (z := n) zero_lt_one (by linarith) m
    simp only [factorialScale_apply, Real.one_rpow, one_pow, one_mul] at hadd; rw [hadd]
    refine mul_le_mul_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by linarith)).le
    calc ∏ j ∈ range m, ((n : ℝ) + β₂ + j)
        ≤ ∏ _j ∈ range m, (2 * (n : ℝ)) := Finset.prod_le_prod₀
            (fun j _ ↦ by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), neg_abs_le β₂])
            fun j hj ↦ by
              have hjm : (j : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hj))
              linarith [le_abs_self β₂]
      _ = (2 * (n : ℝ)) ^ m := by simp
  have hpow_eq : α₁ ^ ((n : ℝ) + β₁) / α₂ ^ ((n : ℝ) + β₂) = (α₁ ^ β₁ / α₂ ^ β₂) * r ^ n := by
    dsimp [r]; rw [add_comm (n : ℝ) β₁, Real.rpow_add hα₁, Real.rpow_natCast,
      add_comm (n : ℝ) β₂, Real.rpow_add hα₂, Real.rpow_natCast, div_pow]
    field_simp [(Real.rpow_pos_of_pos hα₂ β₂).ne', (pow_pos hα₂ n).ne']
  have hg₂_pos : 0 < Real.Gamma ((n : ℝ) + β₂) := Real.Gamma_pos_of_pos (by linarith)
  calc factorialScale α₁ β₁ n / factorialScale α₂ β₂ n
      = (α₁ ^ ((n : ℝ) + β₁) / α₂ ^ ((n : ℝ) + β₂)) *
          (Real.Gamma ((n : ℝ) + β₁) / Real.Gamma ((n : ℝ) + β₂)) := by
        simp only [factorialScale_apply]; ring
    _ ≤ ((α₁ ^ β₁ / α₂ ^ β₂) * r ^ n) * (2 * (n : ℝ)) ^ m := by
        rw [hpow_eq]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hg₂_pos).mpr
          ((gamma_mono_of_two_le hn₁ (by linarith)).trans hgamma_step)) (by positivity)
    _ = K * ((n : ℝ) ^ m * r ^ n) := by dsimp [K]; rw [mul_pow]; ring

end Asymptotics

namespace PowerSeries

/-! ### Factorially Divergent Power Series and the Asymptotic Derivation -/

/-- Formal power series $f$ admits an *$(\alpha, \beta)$-factorial asymptotic expansion* with
coefficients $c : \mathbb{N} \to \mathbb{R}$ if $\alpha > 0$ and $n \mapsto f_n$ has an all-orders
Poincaré expansion along $n \mapsto \Gamma^\alpha_\beta(n - k)$. -/
def HasFactorialExpansion (α β : ℝ) (f : PowerSeries ℝ) (c : ℕ → ℝ) : Prop :=
  0 < α ∧ Asymptotics.HasAllOrdersPoincareExpansion atTop
    (fun k (n : ℕ) ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)))
    (fun n ↦ coeff n f) c

lemma hasFactorialExpansion_def :
    HasFactorialExpansion = fun α β f c ↦
      0 < α ∧ Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun k (n : ℕ) ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)))
        (fun n ↦ coeff n f) c := rfl

@[simp, grind =]
lemma hasFactorialExpansion_iff {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ} :
    HasFactorialExpansion α β f c ↔
      0 < α ∧ Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun k (n : ℕ) ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)))
        (fun n ↦ coeff n f) c := Iff.rfl

lemma HasFactorialExpansion.alpha_pos {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ}
    (h : HasFactorialExpansion α β f c) : 0 < α := h.1

/-- Membership in Borinsky's space $\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$. -/
def IsFactoriallyDivergent (α β : ℝ) (f : PowerSeries ℝ) : Prop :=
  ∃ c : ℕ → ℝ, HasFactorialExpansion α β f c

lemma isFactoriallyDivergent_def :
    IsFactoriallyDivergent = fun α β f ↦ ∃ c : ℕ → ℝ, HasFactorialExpansion α β f c := rfl

@[simp, grind =]
lemma isFactoriallyDivergent_iff {α β : ℝ} {f : PowerSeries ℝ} :
    IsFactoriallyDivergent α β f ↔ ∃ c : ℕ → ℝ, HasFactorialExpansion α β f c := Iff.rfl

theorem IsFactoriallyDivergent.alpha_pos {α β : ℝ} {f : PowerSeries ℝ}
    (h : IsFactoriallyDivergent α β f) : 0 < α := let ⟨_, hc⟩ := h; hc.alpha_pos

/-- Uniqueness of coefficients in an $(\alpha, \beta)$-factorial asymptotic expansion. -/
theorem HasFactorialExpansion.coeff_unique {α β : ℝ} {f : PowerSeries ℝ} {c d : ℕ → ℝ}
    (hc : HasFactorialExpansion α β f c) (hd : HasFactorialExpansion α β f d) : c = d :=
  hc.2.coeff_unique (Asymptotics.isAsymptoticScale_factorialScale hc.1 β)
    (fun k ↦ (eventually_gt_atTop ⌈(k : ℝ) - β⌉₊).mono fun _ hn ↦
      (Asymptotics.factorialScale_pos hc.1 <| by
        linarith [Nat.le_ceil ((k : ℝ) - β), (Nat.cast_lt.mpr hn : (⌈(k : ℝ) - β⌉₊ : ℝ) < _)]).ne')
    hd.2

/-- Borinsky's asymptotic derivation $\mathcal{A}^\alpha_\beta : \mathbb{R}\llbracket x \rrbracket
\to \mathbb{R}\llbracket x \rrbracket$. -/
noncomputable def asymptoticDeriv (α β : ℝ) (f : PowerSeries ℝ) : PowerSeries ℝ := by
  classical exact if h : IsFactoriallyDivergent α β f then mk (Classical.choose h) else 0

lemma asymptoticDeriv_def (α β : ℝ) (f : PowerSeries ℝ) :
    asymptoticDeriv α β f =
      by classical exact if h : IsFactoriallyDivergent α β f then mk (Classical.choose h) else 0 :=
  rfl

lemma asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent {α β : ℝ} {f : PowerSeries ℝ}
    (hf : ¬ IsFactoriallyDivergent α β f) : asymptoticDeriv α β f = 0 := by
  classical rw [asymptoticDeriv, dite_eq_right hf]

/-- Canonical factorial expansion of $f \in \mathbb{R}^\alpha_\beta\llbracket x \rrbracket$. -/
theorem hasFactorialExpansion_asymptoticDeriv {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    HasFactorialExpansion α β f (fun k ↦ coeff k (asymptoticDeriv α β f)) := by
  classical
  have hspec : HasFactorialExpansion α β f (Classical.choose hf) := Classical.choose_spec hf
  rwa [show (fun k ↦ coeff k (asymptoticDeriv α β f)) = Classical.choose hf from
    funext fun k ↦ by rw [asymptoticDeriv, dite_eq_left hf, coeff_mk]]

/-- If `HasFactorialExpansion α β f c`, then `asymptoticDeriv α β f = mk c`. -/
theorem HasFactorialExpansion.asymptoticDeriv_eq {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ}
    (hc : HasFactorialExpansion α β f c) : asymptoticDeriv α β f = mk c := by
  have hu := (hasFactorialExpansion_asymptoticDeriv ⟨c, hc⟩).coeff_unique hc
  ext k; rw [coeff_mk]; exact congrFun hu k

/-- Coefficient extraction: `coeff k (asymptoticDeriv α β f) = c k`. -/
theorem HasFactorialExpansion.coeff_asymptoticDeriv {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ}
    (hc : HasFactorialExpansion α β f c) (k : ℕ) : coeff k (asymptoticDeriv α β f) = c k := by
  rw [hc.asymptoticDeriv_eq, coeff_mk]

private lemma HasFactorialExpansion.asymptoticDeriv_eq_zero {α β : ℝ} {f : PowerSeries ℝ}
    (hc : HasFactorialExpansion α β f 0) : asymptoticDeriv α β f = 0 := by
  rw [hc.asymptoticDeriv_eq]; ext k; simp

/-! ### Rapid-Decay Kernel, Convergent Series, Scale Dominance, Linearity, and Shifts -/

/-- Rapid-decay criterion for zero factorial expansion. -/
theorem hasFactorialExpansion_zero_of_isBigO_all {α β : ℝ} {f : PowerSeries ℝ} (hα : 0 < α)
    (hb : ∀ R : ℕ, (fun n : ℕ ↦ coeff n f) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)))) :
    HasFactorialExpansion α β f 0 :=
  ⟨hα, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ by
    rw [Asymptotics.hasPoincareExpansion_iff]; simpa using hb R⟩

theorem asymptoticDeriv_eq_zero_of_isBigO_all {α β : ℝ} {f : PowerSeries ℝ} (hα : 0 < α)
    (hb : ∀ R : ℕ, (fun n : ℕ ↦ coeff n f) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)))) :
    asymptoticDeriv α β f = 0 :=
  (hasFactorialExpansion_zero_of_isBigO_all hα hb).asymptoticDeriv_eq_zero

theorem hasFactorialExpansion_zero {α : ℝ} (hα : 0 < α) (β : ℝ) : HasFactorialExpansion α β 0 0 :=
  hasFactorialExpansion_zero_of_isBigO_all hα fun _ ↦ by
    simpa using Asymptotics.isBigO_zero _ atTop

theorem isFactoriallyDivergent_zero {α : ℝ} (hα : 0 < α) (β : ℝ) : IsFactoriallyDivergent α β 0 :=
  ⟨0, hasFactorialExpansion_zero hα β⟩

@[simp]
lemma asymptoticDeriv_zero (α β : ℝ) : asymptoticDeriv α β 0 = 0 := by
  by_cases hα : 0 < α
  · exact (hasFactorialExpansion_zero hα β).asymptoticDeriv_eq_zero
  · exact asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent fun h ↦ hα h.alpha_pos

/-- Geometrically bounded series $|f_n| \le M B^n$ ($B > 0$) have zero factorial expansion. -/
theorem hasFactorialExpansion_of_geom_bound {α β : ℝ} {f : PowerSeries ℝ} (hα : 0 < α)
    (hgeom : ∃ M B : ℝ, 0 < B ∧ ∀ n : ℕ, |coeff n f| ≤ M * B ^ n) :
    HasFactorialExpansion α β f 0 := by
  obtain ⟨M, B, hB, hbound⟩ := hgeom
  refine hasFactorialExpansion_zero_of_isBigO_all hα fun R ↦ ?_
  have hMB : (fun n : ℕ ↦ coeff n f) =O[atTop] (fun n : ℕ ↦ B ^ n) :=
    Asymptotics.isBigO_iff.mpr ⟨max M 0, Eventually.of_forall fun n ↦ by
      simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hB n)]
      exact (hbound n).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (pow_nonneg hB.le n))⟩
  have hdom := (Asymptotics.geom_isLittleO_factorialScale hα hB (β - (R : ℝ))).isBigO
  exact hMB.trans (hdom.congr_right fun n ↦ Asymptotics.factorialScale_sub_nat_eq α β n R)

theorem isFactoriallyDivergent_of_geom_bound {α β : ℝ} {f : PowerSeries ℝ} (hα : 0 < α)
    (hgeom : ∃ M B : ℝ, 0 < B ∧ ∀ n : ℕ, |coeff n f| ≤ M * B ^ n) :
    IsFactoriallyDivergent α β f := ⟨0, hasFactorialExpansion_of_geom_bound hα hgeom⟩

theorem asymptoticDeriv_eq_zero_of_geom_bound {α β : ℝ} {f : PowerSeries ℝ}
    (hgeom : ∃ M B : ℝ, 0 < B ∧ ∀ n : ℕ, |coeff n f| ≤ M * B ^ n) :
    asymptoticDeriv α β f = 0 := by
  by_cases hα : 0 < α
  · exact (hasFactorialExpansion_of_geom_bound hα hgeom).asymptoticDeriv_eq_zero
  · exact asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent fun h ↦ hα h.alpha_pos

/-- Polynomials coerced to `PowerSeries ℝ` admit the zero factorial expansion ($\alpha > 0$). -/
theorem hasFactorialExpansion_coe_polynomial {α : ℝ} (hα : 0 < α) (β : ℝ) (p : Polynomial ℝ) :
    HasFactorialExpansion α β (p : PowerSeries ℝ) 0 := by
  refine hasFactorialExpansion_zero_of_isBigO_all hα fun _ ↦ ?_
  have hev : (fun n : ℕ ↦ coeff n (p : PowerSeries ℝ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop p.natDegree] with n hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Pi.zero_apply]
  exact (Asymptotics.isBigO_zero _ atTop).congr' hev.symm EventuallyEq.rfl

theorem isFactoriallyDivergent_coe_polynomial {α : ℝ} (hα : 0 < α) (β : ℝ) (p : Polynomial ℝ) :
    IsFactoriallyDivergent α β (p : PowerSeries ℝ) :=
  ⟨0, hasFactorialExpansion_coe_polynomial hα β p⟩

@[simp]
lemma asymptoticDeriv_coe_polynomial (α β : ℝ) (p : Polynomial ℝ) :
    asymptoticDeriv α β (p : PowerSeries ℝ) = 0 := by
  by_cases hα : 0 < α
  · exact (hasFactorialExpansion_coe_polynomial hα β p).asymptoticDeriv_eq_zero
  · exact asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent fun h ↦ hα h.alpha_pos

theorem hasFactorialExpansion_C {α : ℝ} (hα : 0 < α) (β r : ℝ) :
    HasFactorialExpansion α β (C r) 0 := by
  simpa using hasFactorialExpansion_coe_polynomial hα β (Polynomial.C r)

theorem isFactoriallyDivergent_C {α : ℝ} (hα : 0 < α) (β r : ℝ) :
    IsFactoriallyDivergent α β (C r) := ⟨0, hasFactorialExpansion_C hα β r⟩

@[simp]
lemma asymptoticDeriv_C (α β r : ℝ) : asymptoticDeriv α β (C r) = 0 := by
  simpa using asymptoticDeriv_coe_polynomial α β (Polynomial.C r)

theorem hasFactorialExpansion_one {α : ℝ} (hα : 0 < α) (β : ℝ) :
    HasFactorialExpansion α β 1 0 := by simpa using hasFactorialExpansion_C hα β 1

theorem isFactoriallyDivergent_one {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsFactoriallyDivergent α β 1 := ⟨0, hasFactorialExpansion_one hα β⟩

@[simp]
lemma asymptoticDeriv_one (α β : ℝ) : asymptoticDeriv α β 1 = 0 := by
  simpa using asymptoticDeriv_C α β 1

theorem hasFactorialExpansion_X {α : ℝ} (hα : 0 < α) (β : ℝ) :
    HasFactorialExpansion α β X 0 := by
  simpa using hasFactorialExpansion_coe_polynomial hα β Polynomial.X

theorem isFactoriallyDivergent_X {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsFactoriallyDivergent α β X := ⟨0, hasFactorialExpansion_X hα β⟩

@[simp]
lemma asymptoticDeriv_X (α β : ℝ) : asymptoticDeriv α β X = 0 := by
  simpa using asymptoticDeriv_coe_polynomial α β Polynomial.X

/-- The formal exponential series `exp ℝ` belongs to $\mathbb{R}^\alpha_\beta\llbracket x
\rrbracket$ with zero asymptotic derivative for $\alpha > 0$. -/
theorem hasFactorialExpansion_exp {α : ℝ} (hα : 0 < α) (β : ℝ) :
    HasFactorialExpansion α β (exp ℝ) 0 :=
  hasFactorialExpansion_of_geom_bound hα ⟨1, 1, zero_lt_one, fun n ↦ by
    rw [coeff_exp, map_div₀, map_one, map_natCast, one_pow, mul_one,
      abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))]
    exact div_le_one_of_le₀ (Nat.one_le_cast.mpr n.factorial_pos) (Nat.cast_nonneg _)⟩

theorem isFactoriallyDivergent_exp {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsFactoriallyDivergent α β (exp ℝ) := ⟨0, hasFactorialExpansion_exp hα β⟩

@[simp]
lemma asymptoticDeriv_exp (α β : ℝ) : asymptoticDeriv α β (exp ℝ) = 0 :=
  asymptoticDeriv_eq_zero_of_geom_bound ⟨1, 1, zero_lt_one, fun n ↦ by
    rw [coeff_exp, map_div₀, map_one, map_natCast, one_pow, mul_one,
      abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))]
    exact div_le_one_of_le₀ (Nat.one_le_cast.mpr n.factorial_pos) (Nat.cast_nonneg _)⟩

/-- Scale dominance: $\alpha_1 < \alpha_2$ gives `HasFactorialExpansion α₂ β₂ f 0`. -/
theorem IsFactoriallyDivergent.hasFactorialExpansion_of_lt {α₁ α₂ β₁ β₂ : ℝ} {f : PowerSeries ℝ}
    (hα : α₁ < α₂) (hf : IsFactoriallyDivergent α₁ β₁ f) :
    HasFactorialExpansion α₂ β₂ f 0 := by
  obtain ⟨_, hα₁, hc⟩ := hf
  have hf0 : (fun n : ℕ ↦ coeff n f) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α₁ β₁ n) := by
    simpa using Asymptotics.hasPoincareExpansion_zero.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hc 0)
  refine hasFactorialExpansion_zero_of_isBigO_all (hα₁.trans hα) fun R ↦ hf0.trans <|
    (Asymptotics.factorialScale_isLittleO_of_lt hα₁ hα β₁ (β₂ - (R : ℝ))).isBigO.congr_right
      fun n ↦ Asymptotics.factorialScale_sub_nat_eq α₂ β₂ n R

theorem IsFactoriallyDivergent.of_lt {α₁ α₂ β₁ β₂ : ℝ} {f : PowerSeries ℝ}
    (hα : α₁ < α₂) (hf : IsFactoriallyDivergent α₁ β₁ f) :
    IsFactoriallyDivergent α₂ β₂ f := ⟨0, hf.hasFactorialExpansion_of_lt hα⟩

theorem IsFactoriallyDivergent.asymptoticDeriv_eq_zero_of_lt {α₁ α₂ β₁ β₂ : ℝ} {f : PowerSeries ℝ}
    (hα : α₁ < α₂) (hf : IsFactoriallyDivergent α₁ β₁ f) :
    asymptoticDeriv α₂ β₂ f = 0 := (hf.hasFactorialExpansion_of_lt hα).asymptoticDeriv_eq_zero

theorem HasFactorialExpansion.add {α β : ℝ} {f g : PowerSeries ℝ} {c d : ℕ → ℝ}
    (hf : HasFactorialExpansion α β f c) (hg : HasFactorialExpansion α β g d) :
    HasFactorialExpansion α β (f + g) (c + d) :=
  ⟨hf.1, (hf.2.add hg.2).congr_left (Eventually.of_forall fun n ↦ (map_add (coeff n) f g).symm)⟩

theorem HasFactorialExpansion.neg {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ}
    (hf : HasFactorialExpansion α β f c) : HasFactorialExpansion α β (-f) (-c) :=
  ⟨hf.1, hf.2.neg.congr_left (Eventually.of_forall fun n ↦ (map_neg (coeff n) f).symm)⟩

theorem HasFactorialExpansion.sub {α β : ℝ} {f g : PowerSeries ℝ} {c d : ℕ → ℝ}
    (hf : HasFactorialExpansion α β f c) (hg : HasFactorialExpansion α β g d) :
    HasFactorialExpansion α β (f - g) (c - d) :=
  ⟨hf.1, (hf.2.sub hg.2).congr_left (Eventually.of_forall fun n ↦ (map_sub (coeff n) f g).symm)⟩

theorem HasFactorialExpansion.smul {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ} (r : ℝ)
    (hf : HasFactorialExpansion α β f c) : HasFactorialExpansion α β (r • f) (r • c) :=
  ⟨hf.1, (hf.2.const_smul r).congr_left
    (Eventually.of_forall fun n ↦ (map_smul (coeff n) r f).symm)⟩

theorem IsFactoriallyDivergent.add {α β : ℝ} {f g : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hg : IsFactoriallyDivergent α β g) :
    IsFactoriallyDivergent α β (f + g) := let ⟨_, hc⟩ := hf; let ⟨_, hd⟩ := hg; ⟨_, hc.add hd⟩

theorem IsFactoriallyDivergent.neg {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) : IsFactoriallyDivergent α β (-f) :=
  let ⟨_, hc⟩ := hf; ⟨_, hc.neg⟩

theorem IsFactoriallyDivergent.sub {α β : ℝ} {f g : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hg : IsFactoriallyDivergent α β g) :
    IsFactoriallyDivergent α β (f - g) := let ⟨_, hc⟩ := hf; let ⟨_, hd⟩ := hg; ⟨_, hc.sub hd⟩

theorem IsFactoriallyDivergent.smul {α β : ℝ} {f : PowerSeries ℝ} (r : ℝ)
    (hf : IsFactoriallyDivergent α β f) : IsFactoriallyDivergent α β (r • f) :=
  let ⟨_, hc⟩ := hf; ⟨_, hc.smul r⟩

theorem asymptoticDeriv_add {α β : ℝ} {f g : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hg : IsFactoriallyDivergent α β g) :
    asymptoticDeriv α β (f + g) = asymptoticDeriv α β f + asymptoticDeriv α β g := by
  rw [((hasFactorialExpansion_asymptoticDeriv hf).add
    (hasFactorialExpansion_asymptoticDeriv hg)).asymptoticDeriv_eq]; ext k; simp

@[simp]
lemma asymptoticDeriv_neg (α β : ℝ) (f : PowerSeries ℝ) :
    asymptoticDeriv α β (-f) = -asymptoticDeriv α β f := by
  by_cases hf : IsFactoriallyDivergent α β f
  · rw [(hasFactorialExpansion_asymptoticDeriv hf).neg.asymptoticDeriv_eq]; ext k; simp
  · have hnf : ¬ IsFactoriallyDivergent α β (-f) := fun h ↦ hf (by simpa using h.neg)
    rw [asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent hf,
      asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent hnf, neg_zero]

theorem asymptoticDeriv_sub {α β : ℝ} {f g : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hg : IsFactoriallyDivergent α β g) :
    asymptoticDeriv α β (f - g) = asymptoticDeriv α β f - asymptoticDeriv α β g := by
  rw [sub_eq_add_neg, asymptoticDeriv_add hf hg.neg, asymptoticDeriv_neg, sub_eq_add_neg]

@[simp]
lemma asymptoticDeriv_smul (α β r : ℝ) (f : PowerSeries ℝ) :
    asymptoticDeriv α β (r • f) = r • asymptoticDeriv α β f := by
  by_cases hr : r = 0
  · subst hr; simp
  · by_cases hf : IsFactoriallyDivergent α β f
    · rw [((hasFactorialExpansion_asymptoticDeriv hf).smul r).asymptoticDeriv_eq]; ext k; simp
    · have hrf : ¬ IsFactoriallyDivergent α β (r • f) := fun h ↦
        hf (by simpa [smul_smul, inv_mul_cancel₀ hr] using h.smul r⁻¹)
      rw [asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent hf,
        asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent hrf, smul_zero]

lemma hasFactorialExpansion_X_mul_sub_one {α γ : ℝ} {h : PowerSeries ℝ} {b : ℕ → ℝ}
    (hh : HasFactorialExpansion α (γ + 1) h b) : HasFactorialExpansion α γ (X * h) b := by
  refine ⟨hh.1, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  have hpull := (Asymptotics.hasPoincareExpansion_iff.mp
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hh.2 R)).comp_tendsto
    (tendsto_sub_atTop_nat 1)
  refine Asymptotics.hasPoincareExpansion_iff.mpr <| hpull.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    simp only [Function.comp_apply, coeff_succ_X_mul, show m + 1 - 1 = m by omega]
    refine congrArg (coeff m h - ·) (sum_congr rfl fun k _ ↦ ?_)
    rw [smul_eq_mul, smul_eq_mul, ← Asymptotics.factorialScale_shift]; congr 2; push_cast; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    simp only [Function.comp_apply, show m + 1 - 1 = m by omega]
    rw [← Asymptotics.factorialScale_shift]; congr 1; push_cast; ring

/-- Multiplying $f$ by `X` shifts its $(\alpha, \beta)$-factorial expansion right by one index. -/
theorem HasFactorialExpansion.X_mul {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ}
    (hf : HasFactorialExpansion α β f c) :
    HasFactorialExpansion α β (X * f) (fun | 0 => 0 | j + 1 => c j) := by
  refine ⟨hf.1, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  rcases R with _ | M
  · rw [Asymptotics.hasPoincareExpansion_zero]
    have h0 := (Asymptotics.hasPoincareExpansion_zero.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hf.2 0)).comp_tendsto
      (tendsto_sub_atTop_nat 1)
    have h1 : (fun n : ℕ ↦ coeff n (X * f)) =O[atTop]
        (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - ((1 : ℕ) : ℝ))) :=
      h0.congr'
        ((eventually_ge_atTop 1).mono fun n hn ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
          simp only [Function.comp_apply, coeff_succ_X_mul, show m + 1 - 1 = m by omega])
        ((eventually_ge_atTop 1).mono fun n hn ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
          simp only [Function.comp_apply, show m + 1 - 1 = m by omega]; congr 1; push_cast; ring)
    exact (h1.trans ((Asymptotics.isAsymptoticScale_factorialScale hf.1 β).isBigO_of_le
      (Nat.zero_le 1))).congr_right fun _ ↦ by simp
  · have hM := (Asymptotics.hasPoincareExpansion_iff.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hf.2 M)).comp_tendsto
      (tendsto_sub_atTop_nat 1)
    refine Asymptotics.hasPoincareExpansion_iff.mpr <| hM.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      simp only [Function.comp_apply, coeff_succ_X_mul, show m + 1 - 1 = m by omega]
      rw [sum_range_succ', smul_zero, add_zero]
      refine congrArg (coeff m f - ·) (sum_congr rfl fun j _ ↦ ?_)
      dsimp only; rw [smul_eq_mul, smul_eq_mul]; congr 2; push_cast; ring
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      simp only [Function.comp_apply, show m + 1 - 1 = m by omega]; congr 1; push_cast; ring

theorem IsFactoriallyDivergent.X_mul {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) : IsFactoriallyDivergent α β (X * f) :=
  let ⟨_, hc⟩ := hf; ⟨_, hc.X_mul⟩

/-- Monomial multiplication rule
$\mathcal{A}^\alpha_\beta(X f) = X \, \mathcal{A}^\alpha_\beta f$. -/
theorem asymptoticDeriv_X_mul {α β : ℝ} {f : PowerSeries ℝ} (hf : IsFactoriallyDivergent α β f) :
    asymptoticDeriv α β (X * f) = X * asymptoticDeriv α β f := by
  rw [(hasFactorialExpansion_asymptoticDeriv hf).X_mul.asymptoticDeriv_eq]
  ext k; cases k <;> simp [coeff_succ_X_mul]

theorem IsFactoriallyDivergent.X_pow_mul {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (k : ℕ) : IsFactoriallyDivergent α β (X ^ k * f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa [pow_succ', mul_assoc] using ih.X_mul

theorem asymptoticDeriv_X_pow_mul {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (k : ℕ) :
    asymptoticDeriv α β (X ^ k * f) = X ^ k * asymptoticDeriv α β f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, asymptoticDeriv_X_mul (hf.X_pow_mul k), ih, mul_assoc]

/-! ### Parameter-Shift Equivalence -/

private lemma hasFactorialExpansion_of_sub_nat {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ} (k : ℕ)
    (hc : HasFactorialExpansion α (β - (k : ℝ)) f c) :
    HasFactorialExpansion α β f (fun m ↦ if m < k then 0 else c (m - k)) := by
  refine ⟨hc.1, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  by_cases hRk : R ≤ k
  · rw [Asymptotics.hasPoincareExpansion_iff]
    have hsum : ∀ n : ℕ, ∑ m ∈ range R,
        Asymptotics.factorialScale α β ((n : ℝ) - (m : ℝ)) •
          (if m < k then (0 : ℝ) else c (m - k)) = 0 := fun n ↦
      sum_eq_zero fun m hm ↦ by simp [lt_of_lt_of_le (mem_range.mp hm) hRk]
    have h1 : (fun n : ℕ ↦ coeff n f) =O[atTop]
        (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ))) :=
      (Asymptotics.hasPoincareExpansion_zero.mp
        (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hc.2 0)).congr_right fun n ↦ by
          simp only [Nat.cast_zero, sub_zero]; exact Asymptotics.factorialScale_sub_nat_eq α β n k
    exact (h1.trans ((Asymptotics.isAsymptoticScale_factorialScale hc.1 β).isBigO_of_le
      hRk)).congr_left fun n ↦ by rw [hsum n, sub_zero]
  · push Not at hRk
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hRk.le
    refine Asymptotics.hasPoincareExpansion_iff.mpr <|
      (Asymptotics.hasPoincareExpansion_iff.mp
        (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hc.2 M)).congr'
        (Eventually.of_forall fun n ↦ congrArg (coeff n f - ·) ?_)
        (Eventually.of_forall fun n ↦ by
          dsimp only; simp only [Asymptotics.factorialScale_apply]
          congr 2 <;> [push_cast; push_cast] <;> ring)
    rw [sum_range_add]
    have hhead : ∑ m ∈ range k, Asymptotics.factorialScale α β ((n : ℝ) - (m : ℝ)) •
        (if m < k then (0 : ℝ) else c (m - k)) = 0 :=
      sum_eq_zero fun m hm ↦ by rw [ite_eq_left (mem_range.mp hm), smul_zero]
    rw [hhead, zero_add]
    refine (sum_congr rfl fun j _ ↦ ?_).symm
    have hnk : ¬ (k + j < k) := by omega
    simp only [hnk, ↓reduceIte, Nat.add_sub_cancel_left, smul_eq_mul]
    exact congrArg (· * c j) (congrArg₂ (· * ·) (congrArg (α ^ ·) (by push_cast; ring))
      (congrArg Real.Gamma (by push_cast; ring)))

/-- Integer downward shift equivalence: $f \in \mathbb{R}^\alpha_{\beta - k}\llbracket x
\rrbracket$ iff $f \in \mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ and the first $k$
coefficients of $\mathcal{A}^\alpha_\beta f$ vanish. -/
theorem isFactoriallyDivergent_sub_nat_iff {α β : ℝ} {f : PowerSeries ℝ} (k : ℕ) :
    IsFactoriallyDivergent α (β - (k : ℝ)) f ↔
      IsFactoriallyDivergent α β f ∧ ∀ j < k, coeff j (asymptoticDeriv α β f) = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hd := hasFactorialExpansion_of_sub_nat k hc
    exact ⟨⟨_, hd⟩, fun j hj ↦ by rw [hd.coeff_asymptoticDeriv j]; simp [hj]⟩
  · rintro ⟨hf, hzero⟩
    let d : ℕ → ℝ := fun m ↦ coeff m (asymptoticDeriv α β f)
    have hd : HasFactorialExpansion α β f d := hasFactorialExpansion_asymptoticDeriv hf
    refine ⟨fun j ↦ d (k + j), hd.1, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun M ↦ ?_⟩
    refine Asymptotics.hasPoincareExpansion_iff.mpr <|
      (Asymptotics.hasPoincareExpansion_iff.mp
        (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hd.2 (k + M))).congr'
        (Eventually.of_forall fun n ↦ congrArg (coeff n f - ·) ?_)
        (Eventually.of_forall fun n ↦ by
          dsimp only; simp only [Asymptotics.factorialScale_apply]
          congr 2 <;> [push_cast; push_cast] <;> ring)
    rw [sum_range_add, sum_eq_zero fun j hj ↦ by
      rw [show d j = 0 from hzero j (mem_range.mp hj), smul_zero], zero_add]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul]
    simp only [Asymptotics.factorialScale_apply]
    exact congrArg (· * d (k + j)) (congrArg₂ (· * ·) (congrArg (α ^ ·) (by push_cast; ring))
      (congrArg Real.Gamma (by push_cast; ring)))

/-- For $f \in \mathbb{R}^\alpha_{\beta - k}\llbracket x \rrbracket$,
$X^k \mathcal{A}^\alpha_{\beta - k} f = \mathcal{A}^\alpha_\beta f$. -/
theorem X_pow_mul_asymptoticDeriv_sub_nat {α β : ℝ} {f : PowerSeries ℝ} {k : ℕ}
    (hf : IsFactoriallyDivergent α (β - (k : ℝ)) f) :
    X ^ k * asymptoticDeriv α (β - (k : ℝ)) f = asymptoticDeriv α β f := by
  rw [(hasFactorialExpansion_of_sub_nat k
    (hasFactorialExpansion_asymptoticDeriv hf)).asymptoticDeriv_eq]
  ext m; rw [coeff_mk, coeff_X_pow_mul']
  by_cases hkm : k ≤ m
  · simp [hkm]
  · simp [hkm]

theorem IsFactoriallyDivergent.add_nat {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (k : ℕ) :
    IsFactoriallyDivergent α (β + (k : ℝ)) f :=
  ((isFactoriallyDivergent_sub_nat_iff k).mp (by simpa [add_sub_cancel_right] using hf)).1

theorem asymptoticDeriv_add_nat {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (k : ℕ) :
    asymptoticDeriv α (β + (k : ℝ)) f = X ^ k * asymptoticDeriv α β f := by
  have hf' : IsFactoriallyDivergent α ((β + (k : ℝ)) - (k : ℝ)) f := by
    simpa [add_sub_cancel_right] using hf
  simpa [add_sub_cancel_right] using (X_pow_mul_asymptoticDeriv_sub_nat hf').symm

end PowerSeries
