module

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convex Secant Envelopes for `Real.exp` and Lambert $W$ Gap Thresholds

This module develops the affine upper secant envelope `Real.expSecant` of the exponential
function on a compact interval $[l, u]$, characterizes the convex hull of the exponential
subgraph on $[l, u]$, quantifies the exact worst-case logarithmic secant gap
`Real.expLogSecantMaxGap`, inverts the gap bound via the two real Lambert $W$ branches
`Real.lambertExpWidth`, proves the first-order Taylor tangent lower bound for `Real.exp`, and
supplies concrete numerical gap and width bounds.

## Main declarations

* `Real.expSecant`, `Real.expSecant_def`, `Real.expSecant_left`, `Real.expSecant_self`,
  `Real.expSecant_right`, `Real.expSecant_eq_exp_mul`: affine secant envelope of `Real.exp`
  on $[l, u]$, endpoint evaluations, degenerate interval value, and multiplicative factorization.
* `Real.exp_le_expSecant`, `Real.exp_lt_expSecant`, `Real.expSecant_pos`,
  `Real.expSecant_mono_endpoints`: majorization on $[l, u]$, strict majorization on $(l, u)$,
  positivity, and monotonicity under interval enlargement.
* `Real.convex_expSecantSubgraph`, `Real.convexHull_expSubgraph_eq`: convexity of the secant
  subgraph and exact identification with the convex hull of the exponential subgraph on $[l, u]$.
* `Real.expLogSecantMaxGap`, `Real.expLogSecantMaxGap_def`, `Real.expLogSecantMaxGap_zero`,
  `Real.log_expSecant_sub_le`, `Real.exists_log_expSecant_sub_eq`,
  `Real.expLogSecantMaxGap_nonneg`, `Real.monotoneOn_expLogSecantMaxGap`: worst-case
  logarithmic gap $\ln(\mathrm{expSecant}(l, u, x)) - x$ on $[l, u]$, attainability,
  nonnegativity, and monotonicity on $[0, \infty)$.
* `Real.lambertExpWidth`, `Real.lambertExpWidth_def`, `Real.lambertExpWidth_pos`,
  `Real.expLogSecantMaxGap_lambertExpWidth`,
  `Real.log_expSecant_sub_le_of_sub_le_lambertExpWidth`: exact Lambert $W$ width threshold
  $W_0(-e^{-(1+\delta)}) - W_{-1}(-e^{-(1+\delta)})$ and logarithmic tolerance bound.
* `Real.exp_taylor_one_le`, `Real.exp_taylor_one_eq_iff`: first-order Taylor tangent lower
  bound $e^{\bar{x}}(x - \bar{x} + 1) \le e^x$ and equality characterization.
* `Real.exp_zero_lt_expSecant_neg_one_one`, `Real.expLogSecantMaxGap_two_lt_half`,
  `Real.two_lt_lambertExpWidth_half`: concrete majorization and numerical gap/width bounds.

## References

* Thanh-Nha To, Trung Quang Pham, Dang Y Hoang, Hoang-Lai Pham, Tuan Anh Pham, *Max-Min Secrecy
  Rate Optimization for Secure ISAC Networks: Global Optimization and Low-Complexity Algorithm*,
  arXiv:2606.13582 (2026) (source licensed under CC BY 4.0).
-/

namespace Real

/-! ### 1. Affine secant envelope and convex hull of the exponential subgraph -/

/-- Affine secant envelope of `Real.exp` over `[l, u]`, evaluating to `exp l` at `l = u`. -/
@[expose] public noncomputable def expSecant (l u x : ℝ) : ℝ :=
  (exp u - exp l) / (u - l) * (x - l) + exp l

/-- Definitional unfolding of `Real.expSecant`. -/
public theorem expSecant_def (l u x : ℝ) :
    expSecant l u x = (exp u - exp l) / (u - l) * (x - l) + exp l := rfl

/-- Evaluation of `Real.expSecant` at the left endpoint `l`. -/
@[simp, grind =]
public theorem expSecant_left (l u : ℝ) : expSecant l u l = exp l := by
  simp [expSecant]

/-- Evaluation of `Real.expSecant` on a degenerate interval `[l, l]`. -/
@[simp, grind =]
public theorem expSecant_self (l x : ℝ) : expSecant l l x = exp l := by
  simp [expSecant]

/-- Evaluation of `Real.expSecant` at the right endpoint `u`. -/
@[simp, grind =]
public theorem expSecant_right (l u : ℝ) : expSecant l u u = exp u := by
  by_cases h : u = l
  · subst h
    simp [expSecant]
  · rw [expSecant, div_mul_cancel₀ _ (sub_ne_zero.mpr h), sub_add_cancel]

/-- Factorization of `Real.expSecant` extracting the left-endpoint exponential factor `exp l`. -/
public theorem expSecant_eq_exp_mul (l u x : ℝ) :
    expSecant l u x = exp l * ((exp (u - l) - 1) / (u - l) * (x - l) + 1) := by
  have hexp : exp u = exp l * exp (u - l) := by
    rw [← exp_add, add_sub_cancel]
  rw [expSecant, hexp]
  ring

private lemma expSecant_combo {l u x y a b : ℝ} (hab : a + b = 1) :
    a * expSecant l u x + b * expSecant l u y = expSecant l u (a * x + b * y) := by
  simp only [expSecant]
  linear_combination (exp l - (exp u - exp l) / (u - l) * l) * hab

private lemma exists_convex_combo_Icc {l u x : ℝ} (hlu : l ≤ u) (hx : x ∈ Set.Icc l u) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * l + b * u = x := by
  rcases hlu.eq_or_lt with rfl | hlt
  · exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by linarith [hx.1, hx.2]⟩
  · have hden : 0 < u - l := sub_pos.mpr hlt
    refine ⟨(u - x) / (u - l), (x - l) / (u - l),
      div_nonneg (sub_nonneg.mpr hx.2) hden.le,
      div_nonneg (sub_nonneg.mpr hx.1) hden.le, ?_, ?_⟩
    · field_simp [hden.ne']
      ring
    · field_simp [hden.ne']
      ring

/-- The affine secant envelope majorizes `Real.exp` on `[l, u]`. -/
theorem exp_le_expSecant {l u x : ℝ} (hlu : l ≤ u) (hx : x ∈ Set.Icc l u) :
    exp x ≤ expSecant l u x := by
  obtain ⟨a, b, ha, hb, hab, hx_comb⟩ := exists_convex_combo_Icc hlu hx
  have hconv := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ u) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hx_comb] at hconv
  refine hconv.trans_eq ?_
  calc
    a * exp l + b * exp u
        = a * expSecant l u l + b * expSecant l u u := by simp
    _ = expSecant l u (a * l + b * u) := expSecant_combo hab
    _ = expSecant l u x := by rw [hx_comb]

/-- Strict positivity of `Real.expSecant` on `[l, u]`. -/
theorem expSecant_pos {l u x : ℝ} (hlu : l ≤ u) (hx : x ∈ Set.Icc l u) :
    0 < expSecant l u x :=
  (exp_pos x).trans_le (exp_le_expSecant hlu hx)

/-- Monotonicity of `Real.expSecant` under enlarging the interval `[l₁, u₁] ⊆ [l₂, u₂]`. -/
theorem expSecant_mono_endpoints {l₁ l₂ u₁ u₂ x : ℝ} (hl : l₂ ≤ l₁) (hlu : l₁ ≤ u₁)
    (hu : u₁ ≤ u₂) (hx : x ∈ Set.Icc l₁ u₁) :
    expSecant l₁ u₁ x ≤ expSecant l₂ u₂ x := by
  have hl₂u₂ : l₂ ≤ u₂ := hl.trans (hlu.trans hu)
  have hl₁_le : exp l₁ ≤ expSecant l₂ u₂ l₁ := exp_le_expSecant hl₂u₂ ⟨hl, hlu.trans hu⟩
  have hu₁_le : exp u₁ ≤ expSecant l₂ u₂ u₁ := exp_le_expSecant hl₂u₂ ⟨hl.trans hlu, hu⟩
  obtain ⟨a, b, ha, hb, hab, hx_comb⟩ := exists_convex_combo_Icc hlu hx
  calc
    expSecant l₁ u₁ x
        = expSecant l₁ u₁ (a * l₁ + b * u₁) := by rw [hx_comb]
    _ = a * exp l₁ + b * exp u₁ := by
        simpa using (expSecant_combo (l := l₁) (u := u₁) (x := l₁) (y := u₁) hab).symm
    _ ≤ a * expSecant l₂ u₂ l₁ + b * expSecant l₂ u₂ u₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hl₁_le ha)
          (mul_le_mul_of_nonneg_left hu₁_le hb)
    _ = expSecant l₂ u₂ (a * l₁ + b * u₁) := expSecant_combo hab
    _ = expSecant l₂ u₂ x := by rw [hx_comb]

/-- The subgraph bounded below by `0` and above by `expSecant l u` on `[l, u]` is convex. -/
theorem convex_expSecantSubgraph (l u : ℝ) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ 0 ≤ p.2 ∧ p.2 ≤ expSecant l u p.1} := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  refine ⟨⟨?_, ?_⟩, add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  · calc
      l = a * l + b * l := by linear_combination -l * hab
      _ ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.1.1 ha)
            (mul_le_mul_of_nonneg_left hq.1.1 hb)
  · calc
      a * p.1 + b * q.1 ≤ a * u + b * u :=
          add_le_add (mul_le_mul_of_nonneg_left hp.1.2 ha)
            (mul_le_mul_of_nonneg_left hq.1.2 hb)
      _ = u := by linear_combination u * hab
  · calc
      a * p.2 + b * q.2 ≤ a * expSecant l u p.1 + b * expSecant l u q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha)
            (mul_le_mul_of_nonneg_left hq.2.2 hb)
      _ = expSecant l u (a * p.1 + b * q.1) := expSecant_combo hab

/-- For `l ≤ u`, the convex hull of the nonnegative exponential subgraph on `[l, u]` is the
secant subgraph `{p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ 0 ≤ p.2 ∧ p.2 ≤ expSecant l u p.1}`. -/
theorem convexHull_expSubgraph_eq {l u : ℝ} (hlu : l ≤ u) :
    convexHull ℝ {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ 0 ≤ p.2 ∧ p.2 ≤ exp p.1} =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc l u ∧ 0 ≤ p.2 ∧ p.2 ≤ expSecant l u p.1} := by
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc l u ∧ 0 ≤ p.2 ∧ p.2 ≤ exp p.1}
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_expSecantSubgraph l u)) ?_
  · intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans (exp_le_expSecant hlu hp.1)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy0, hy_le⟩
    have hx0_mem : (x, 0) ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨hx, le_rfl, (exp_pos x).le⟩
    have hxs_mem : (x, expSecant l u x) ∈ convexHull ℝ S := by
      obtain ⟨a, b, ha, hb, hab, hx_comb⟩ := exists_convex_combo_Icc hlu hx
      have hl_mem : (l, exp l) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S ⟨⟨le_rfl, hlu⟩, (exp_pos l).le, le_rfl⟩
      have hu_mem : (u, exp u) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S ⟨⟨hlu, le_rfl⟩, (exp_pos u).le, le_rfl⟩
      have hcomb : a • (l, exp l) + b • (u, exp u) = (x, expSecant l u x) := by
        ext
        · exact hx_comb
        · calc
            a * exp l + b * exp u
                = a * expSecant l u l + b * expSecant l u u := by simp
            _ = expSecant l u (a * l + b * u) := expSecant_combo hab
            _ = expSecant l u x := by rw [hx_comb]
      rw [← hcomb]
      exact (convex_convexHull ℝ S) hl_mem hu_mem ha hb hab
    let s : ℝ := expSecant l u x
    have hs_pos : 0 < s := expSecant_pos hlu hx
    obtain ⟨α, β, hα, hβ, hαβ, hy_comb⟩ := exists_convex_combo_Icc hs_pos.le ⟨hy0, hy_le⟩
    have hvcomb : α • (x, 0) + β • (x, s) = (x, y) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination x * hαβ
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact hy_comb
    rw [← hvcomb]
    exact (convex_convexHull ℝ S) hx0_mem hxs_mem hα hβ hαβ

/-! ### 2. Logarithmic secant gap and Lambert $W$ width threshold -/

/-- Worst-case logarithmic gap `sup_{x ∈ [l, u]} (log (expSecant l u x) - x)` as a function
of interval width `ω = u - l ≥ 0`, extended by `0` at `ω = 0`. -/
noncomputable def expLogSecantMaxGap (ω : ℝ) : ℝ :=
  if ω = 0 then 0 else log ((exp ω - 1) / ω) + ω / (exp ω - 1) - 1

/-- Definitional unfolding of `Real.expLogSecantMaxGap`. -/
theorem expLogSecantMaxGap_def (ω : ℝ) :
    expLogSecantMaxGap ω =
      if ω = 0 then 0 else log ((exp ω - 1) / ω) + ω / (exp ω - 1) - 1 := rfl

/-- Value of `Real.expLogSecantMaxGap` at zero width. -/
@[simp, grind =]
theorem expLogSecantMaxGap_zero : expLogSecantMaxGap 0 = 0 := by
  simp [expLogSecantMaxGap]

private lemma expLogSecantMaxGap_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    expLogSecantMaxGap ω = log ((exp ω - 1) / ω) + ω / (exp ω - 1) - 1 := by
  simp [expLogSecantMaxGap, hω]

/-- Sharp upper bound on the logarithmic secant error `log (expSecant l u x) - x` over
`x ∈ [l, u]`. -/
theorem log_expSecant_sub_le {l u x : ℝ} (hlu : l ≤ u) (hx : x ∈ Set.Icc l u) :
    log (expSecant l u x) - x ≤ expLogSecantMaxGap (u - l) := by
  rcases hlu.eq_or_lt with rfl | hlt
  · have hxl : x = l := le_antisymm hx.2 hx.1
    subst hxl
    simp
  · let ω : ℝ := u - l
    have hω_pos : 0 < ω := sub_pos.mpr hlt
    have hexp_gt : ω + 1 < exp ω := add_one_lt_exp hω_pos.ne'
    have hexp_sub_pos : 0 < exp ω - 1 := by linarith
    let m : ℝ := (exp ω - 1) / ω
    have hm_pos : 0 < m := div_pos hexp_sub_pos hω_pos
    let t : ℝ := x - l
    have ht_nonneg : 0 ≤ t := sub_nonneg.mpr hx.1
    have hmt1_pos : 0 < m * t + 1 := by positivity
    have htm_pos : 0 < t + m⁻¹ := by positivity
    have hsec_eq : expSecant l u x = exp l * (m * t + 1) := by
      simpa [ω, m, t] using expSecant_eq_exp_mul l u x
    have hlog_sec : log (expSecant l u x) = l + log (m * t + 1) := by
      rw [hsec_eq, log_mul (exp_ne_zero l) hmt1_pos.ne', log_exp]
    have hm_prod : m * t + 1 = m * (t + m⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ hm_pos.ne']
    have hlog_prod : log (m * t + 1) = log m + log (t + m⁻¹) := by
      rw [hm_prod, log_mul hm_pos.ne' htm_pos.ne']
    have hlog_le : log (t + m⁻¹) ≤ t + m⁻¹ - 1 := log_le_sub_one_of_pos htm_pos
    have hm_inv : m⁻¹ = ω / (exp ω - 1) := by
      dsimp [m]
      rw [inv_div]
    have hgap : expLogSecantMaxGap ω = log m + m⁻¹ - 1 := by
      rw [expLogSecantMaxGap_of_ne_zero hω_pos.ne', hm_inv]
    have hx_eq : x = l + t := by dsimp [t]; ring
    rw [show u - l = ω from rfl, hgap, hlog_sec, hlog_prod, hx_eq]
    linarith

/-- Attainability of `Real.expLogSecantMaxGap (u - l)` at an explicit point `x ∈ [l, u]`. -/
theorem exists_log_expSecant_sub_eq {l u : ℝ} (hlu : l ≤ u) :
    ∃ x ∈ Set.Icc l u, log (expSecant l u x) - x = expLogSecantMaxGap (u - l) := by
  rcases hlu.eq_or_lt with rfl | hlt
  · refine ⟨l, ⟨le_rfl, le_rfl⟩, ?_⟩
    simp
  · let ω : ℝ := u - l
    have hω_pos : 0 < ω := sub_pos.mpr hlt
    have hexp_gt : ω + 1 < exp ω := add_one_lt_exp hω_pos.ne'
    have hexp_sub_pos : 0 < exp ω - 1 := by linarith
    let m : ℝ := (exp ω - 1) / ω
    have hm_pos : 0 < m := div_pos hexp_sub_pos hω_pos
    have hm_inv : m⁻¹ = ω / (exp ω - 1) := by
      dsimp [m]
      rw [inv_div]
    let t : ℝ := 1 - m⁻¹
    have ht_nonneg : 0 ≤ t := by
      dsimp [t]
      rw [sub_nonneg, hm_inv, div_le_one hexp_sub_pos]
      linarith [add_one_le_exp ω]
    have ht_le : t ≤ ω := by
      dsimp [t]
      rw [hm_inv, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hexp_sub_pos]
      have hneg := mul_le_mul_of_nonneg_right (add_one_le_exp (-ω)) (exp_pos ω).le
      have hexp_cancel : exp (-ω) * exp ω = 1 := by
        rw [← exp_add, neg_add_cancel, exp_zero]
      rw [hexp_cancel] at hneg
      linarith
    refine ⟨l + t, ⟨by linarith, by linarith⟩, ?_⟩
    have hsec_eq : expSecant l u (l + t) = exp l * m := by
      calc
        expSecant l u (l + t)
            = exp l * (m * (l + t - l) + 1) := by
              simpa [ω, m] using expSecant_eq_exp_mul l u (l + t)
        _ = exp l * (m * (1 - m⁻¹) + 1) := by simp [t]
        _ = exp l * m := by
            rw [mul_sub, mul_one, mul_inv_cancel₀ hm_pos.ne', sub_add_cancel]
    have hlog_sec : log (expSecant l u (l + t)) = l + log m := by
      rw [hsec_eq, log_mul (exp_ne_zero l) hm_pos.ne', log_exp]
    have hgap : expLogSecantMaxGap (u - l) = log m + m⁻¹ - 1 := by
      change expLogSecantMaxGap ω = log m + m⁻¹ - 1
      rw [expLogSecantMaxGap_of_ne_zero hω_pos.ne', hm_inv]
    rw [hlog_sec, hgap]
    dsimp [t]
    ring

/-- Nonnegativity of `Real.expLogSecantMaxGap` on `[0, ∞)`. -/
theorem expLogSecantMaxGap_nonneg {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ expLogSecantMaxGap ω := by
  obtain ⟨x, hx, hxeq⟩ := exists_log_expSecant_sub_eq hω
  rw [sub_zero] at hxeq
  have hexp_le : exp x ≤ expSecant 0 ω x := exp_le_expSecant hω hx
  have hlog_le : x ≤ log (expSecant 0 ω x) := by
    simpa [log_exp] using log_le_log (exp_pos x) hexp_le
  linarith

/-- Monotonicity of `Real.expLogSecantMaxGap` on `[0, ∞)`. -/
theorem monotoneOn_expLogSecantMaxGap : MonotoneOn expLogSecantMaxGap (Set.Ici 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hle
  obtain ⟨x, hx₁, hx₁_eq⟩ := exists_log_expSecant_sub_eq hω₁
  rw [sub_zero] at hx₁_eq
  have hx₂ : x ∈ Set.Icc 0 ω₂ := ⟨hx₁.1, hx₁.2.trans hle⟩
  have hsec_le : expSecant 0 ω₁ x ≤ expSecant 0 ω₂ x :=
    expSecant_mono_endpoints le_rfl hω₁ hle hx₁
  have hlog_le : log (expSecant 0 ω₁ x) ≤ log (expSecant 0 ω₂ x) :=
    log_le_log (expSecant_pos hω₁ hx₁) hsec_le
  have hgap₂ : log (expSecant 0 ω₂ x) - x ≤ expLogSecantMaxGap ω₂ := by
    simpa [sub_zero] using log_expSecant_sub_le hω₂ hx₂
  linarith

/-- Maximum interval width `W₀(-exp (-(1 + δ))) - W_{-1}(-exp (-(1 + δ)))` whose logarithmic
secant gap `Real.expLogSecantMaxGap` equals `δ > 0`. -/
noncomputable def lambertExpWidth (δ : ℝ) : ℝ :=
  lambertW (-exp (-(1 + δ))) - lambertWNeg (-exp (-(1 + δ)))

/-- Definitional unfolding of `Real.lambertExpWidth`. -/
theorem lambertExpWidth_def (δ : ℝ) :
    lambertExpWidth δ = lambertW (-exp (-(1 + δ))) - lambertWNeg (-exp (-(1 + δ))) := rfl

/-- Strict positivity of `Real.lambertExpWidth δ` for every `δ > 0`. -/
theorem lambertExpWidth_pos {δ : ℝ} (hδ : 0 < δ) : 0 < lambertExpWidth δ := by
  have hc₁ : -exp (-1) < -exp (-(1 + δ)) :=
    neg_lt_neg (exp_lt_exp.mpr (by linarith))
  have hc₂ : -exp (-(1 + δ)) < 0 := neg_lt_zero.mpr (exp_pos _)
  exact sub_pos.mpr (lambertWNeg_lt_lambertW hc₁ hc₂)

/-- Exact inversion identity: for every `δ > 0`, `expLogSecantMaxGap (lambertExpWidth δ) = δ`. -/
theorem expLogSecantMaxGap_lambertExpWidth {δ : ℝ} (hδ : 0 < δ) :
    expLogSecantMaxGap (lambertExpWidth δ) = δ := by
  let c : ℝ := -exp (-(1 + δ))
  have hc₁ : -exp (-1) < c := neg_lt_neg (exp_lt_exp.mpr (by linarith))
  have hc₂ : c < 0 := neg_lt_zero.mpr (exp_pos _)
  let w₀ : ℝ := lambertW c
  let w₁ : ℝ := lambertWNeg c
  have hw₀_neg : w₀ < 0 := by
    by_contra hw₀_nonneg
    push Not at hw₀_nonneg
    have hc_nonneg : 0 ≤ c := (lambertW_nonneg_iff hc₁.le).mp hw₀_nonneg
    linarith
  have hw₀_pos_neg : 0 < -w₀ := neg_pos.mpr hw₀_neg
  have hω_pos : 0 < w₀ - w₁ := lambertExpWidth_pos hδ
  have hw₀_eq : w₀ * exp w₀ = c := lambertW_mul_exp hc₁.le
  have hw₁_eq : w₁ * exp w₁ = c := lambertWNeg_mul_exp hc₁.le hc₂
  have hexp_ratio : exp (w₀ - w₁) = w₁ / w₀ := by
    rw [exp_sub]
    field_simp [hw₀_neg.ne, (exp_pos w₁).ne']
    linarith
  have hexp_sub_ne : exp (w₀ - w₁) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_exp_iff.mpr hω_pos)).ne'
  have hslope : (exp (w₀ - w₁) - 1) / (w₀ - w₁) = (-w₀)⁻¹ := by
    rw [hexp_ratio]
    field_simp [hw₀_neg.ne, hω_pos.ne']
    ring
  have hinv_slope : (w₀ - w₁) / (exp (w₀ - w₁) - 1) = -w₀ := by
    have hmul : (w₀ - w₁) / (exp (w₀ - w₁) - 1) * ((exp (w₀ - w₁) - 1) / (w₀ - w₁)) = 1 := by
      field_simp [hexp_sub_ne, hω_pos.ne']
    rw [hslope] at hmul
    calc
      (w₀ - w₁) / (exp (w₀ - w₁) - 1)
          = (w₀ - w₁) / (exp (w₀ - w₁) - 1) * ((-w₀)⁻¹ * (-w₀)) := by
            rw [inv_mul_cancel₀ hw₀_pos_neg.ne', mul_one]
      _ = ((w₀ - w₁) / (exp (w₀ - w₁) - 1) * (-w₀)⁻¹) * (-w₀) := by ring
      _ = -w₀ := by rw [hmul, one_mul]
  have hneg_w₀_mul : (-w₀) * exp w₀ = exp (-(1 + δ)) := by
    dsimp [w₀, c] at hw₀_eq
    linarith
  have hlog_w₀ : log (-w₀) + w₀ = -(1 + δ) := by
    have hlog := congrArg log hneg_w₀_mul
    rw [log_mul hw₀_pos_neg.ne' (exp_ne_zero w₀), log_exp, log_exp] at hlog
    exact hlog
  change expLogSecantMaxGap (w₀ - w₁) = δ
  rw [expLogSecantMaxGap_of_ne_zero hω_pos.ne', hslope, hinv_slope, log_inv]
  linarith

/-- Tolerance criterion: if `0 < δ` and `u - l ≤ lambertExpWidth δ`, then the logarithmic
secant error on `[l, u]` is bounded by `δ`. -/
theorem log_expSecant_sub_le_of_sub_le_lambertExpWidth {δ l u x : ℝ} (hδ : 0 < δ)
    (hlu : l ≤ u) (hsub : u - l ≤ lambertExpWidth δ) (hx : x ∈ Set.Icc l u) :
    log (expSecant l u x) - x ≤ δ := by
  calc
    log (expSecant l u x) - x ≤ expLogSecantMaxGap (u - l) :=
        log_expSecant_sub_le hlu hx
    _ ≤ expLogSecantMaxGap (lambertExpWidth δ) :=
        monotoneOn_expLogSecantMaxGap (sub_nonneg.mpr hlu)
          (lambertExpWidth_pos hδ).le hsub
    _ = δ := expLogSecantMaxGap_lambertExpWidth hδ

/-! ### 3. First-order Taylor tangent lower bound for `Real.exp` -/

/-- First-order Taylor tangent lower bound for `Real.exp`:
`exp xBar * (x - xBar + 1) ≤ exp x`. -/
theorem exp_taylor_one_le (xBar x : ℝ) : exp xBar * (x - xBar + 1) ≤ exp x := by
  have hexp : exp x = exp xBar * exp (x - xBar) := by
    rw [← exp_add, add_sub_cancel]
  rw [hexp]
  exact mul_le_mul_of_nonneg_left (add_one_le_exp (x - xBar)) (exp_pos xBar).le

/-- Equality characterization for the first-order Taylor tangent lower bound on `Real.exp`. -/
theorem exp_taylor_one_eq_iff (xBar x : ℝ) :
    exp xBar * (x - xBar + 1) = exp x ↔ x = xBar := by
  have hexp : exp x = exp xBar * exp (x - xBar) := by
    rw [← exp_add, add_sub_cancel]
  rw [hexp, mul_right_inj' (exp_pos xBar).ne']
  constructor
  · intro h
    by_contra hne
    have hlt := add_one_lt_exp (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl
    simp

/-! ### 4. Concrete witnesses -/

/-- Concrete strict majorization witness: `exp 0 < expSecant (-1) 1 0`. -/
theorem exp_zero_lt_expSecant_neg_one_one : exp 0 < expSecant (-1) 1 0 := by
  have hexp1 : 2 < exp 1 := by linarith [add_one_lt_exp one_ne_zero]
  have hexp_neg1 : 0 < exp (-1) := exp_pos (-1)
  have hsec : expSecant (-1) 1 0 = (exp 1 + exp (-1)) / 2 := by
    rw [expSecant]
    ring
  rw [exp_zero, hsec]
  linarith

/-- Concrete logarithmic secant gap bound at width `ω = 2`: `expLogSecantMaxGap 2 < 1 / 2`. -/
theorem expLogSecantMaxGap_two_lt_half : expLogSecantMaxGap 2 < 1 / 2 := by
  have hexp1_lo : (65 : ℝ) / 24 ≤ exp 1 := by
    have hsum := sum_le_exp_of_nonneg zero_le_one 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hexp1_hi : exp 1 ≤ 87 / 32 := by
    have hbd := exp_bound' zero_le_one le_rfl (n := 4) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
    exact hbd
  have hexp2_eq : exp 2 = exp 1 ^ 2 := by
    rw [sq, ← exp_add, one_add_one_eq_two]
  have hexp2_lo : (4225 : ℝ) / 576 ≤ exp 2 := by
    rw [hexp2_eq]
    nlinarith
  have hexp2_hi : exp 2 ≤ 7569 / 1024 := by
    rw [hexp2_eq]
    nlinarith [exp_pos (1 : ℝ)]
  have hexp2_sub_pos : 0 < exp 2 - 1 := by linarith
  have hy_pos : 0 < (exp 2 - 1) / 2 / exp 1 := by positivity
  have hlog_le : log ((exp 2 - 1) / 2) ≤ (exp 2 - 1) / 2 / exp 1 := by
    have h1 := log_le_sub_one_of_pos hy_pos
    rw [log_div (by positivity) (exp_ne_zero 1), log_exp] at h1
    linarith
  have hterm1 : (exp 2 - 1) / 2 / exp 1 ≤ (7569 / 1024 - 1) / 2 / (65 / 24) := by
    have hnum : (exp 2 - 1) / 2 ≤ (7569 / 1024 - 1) / 2 := by linarith
    have hdiv₁ : (exp 2 - 1) / 2 / exp 1 ≤ (7569 / 1024 - 1) / 2 / exp 1 :=
      div_le_div_of_nonneg_right hnum (exp_pos 1).le
    have hdiv₂ : (7569 / 1024 - 1) / 2 / exp 1 ≤ (7569 / 1024 - 1) / 2 / (65 / 24) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp1_lo
    exact hdiv₁.trans hdiv₂
  have hterm2 : 2 / (exp 2 - 1) ≤ 2 / (4225 / 576 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [expLogSecantMaxGap_of_ne_zero (by norm_num)]
  linarith

/-- Concrete width threshold witness at `δ = 1 / 2`: `2 < lambertExpWidth (1 / 2)`. -/
theorem two_lt_lambertExpWidth_half : 2 < lambertExpWidth (1 / 2) := by
  by_contra hle
  push Not at hle
  have hmono := monotoneOn_expLogSecantMaxGap (lambertExpWidth_pos (by norm_num)).le
    (by norm_num) hle
  rw [expLogSecantMaxGap_lambertExpWidth (by norm_num)] at hmono
  linarith [expLogSecantMaxGap_two_lt_half]

end Real
