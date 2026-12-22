module

public import PaperLib.NumberTheory.Analytic.NormalNumber
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concatenated Function Constants and Logarithmic Growth Exponents

This module defines the concatenated expansion $\alpha_g(f) = 0.\lfloor f(1)\rfloor
\lfloor f(2)\rfloor \ldots$ in base $g \ge 2$, Champernowne functions, and the asymptotic
logarithmic growth exponent $\eta(f) = \lim_{x \to \infty} \frac{\log f(x)}{\log x}$, and
proves basic order, sandwich, and derivative properties including $\eta(f') = \eta(f) - 1$.

## Main declarations

- `Real.alphaBase`, `Real.alphaBase_def`, `Real.alphaBase_mem_Icc`: the real number $\alpha_g(f)$
  obtained by concatenating the base-$g$ expansions of $\lfloor f(1) \rfloor, \lfloor f(2)
  \rfloor, \dots$.
- `Real.IsChampernowneFunction`, `Real.isChampernowneFunction_def`,
  `Real.isChampernowneFunction_iff`: a function $f : \mathbb{R} \to \mathbb{R}$ with
  $\lim_{x \to \infty} f(x) = \infty$ such that $\alpha_g(f)$ is normal in every base $g \ge 2$.
- `Real.HasGrowthExponent`, `Real.hasGrowthExponent_def`, `Real.hasGrowthExponent_iff`,
  `Real.ExistsGrowthExponent`, `Real.existsGrowthExponent_def`: asymptotic logarithmic growth
  exponent $\eta(f) = c$ and its existence predicate.
- `Real.HasGrowthExponent.unique`, `Real.HasGrowthExponent.eventually_rpow_le`,
  `Real.HasGrowthExponent.eventually_le_rpow`, `Real.HasGrowthExponent.tendsto_atTop`,
  `Real.HasGrowthExponent.of_sandwich`, `Real.HasGrowthExponent.deriv_eq_sub_one`: uniqueness,
  power sandwich estimates, divergence for positive exponent, squeeze property, and the identity
  $\eta(f') = \eta(f) - 1$.

## References

* John M. Campbell, *The prime-counting Copeland-Erdős constant*, arXiv:2309.13520 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Real

/-! ### 1. Concatenated Function Constants and Champernowne Functions -/

/-- The real number `α_g(f) = 0.⌊f(1)⌋⌊f(2)⌋...` obtained by concatenating the base-`g` digit
expansions of `⌊f(n)⌋₊` for `n ≥ 1`. -/
noncomputable def alphaBase (g : ℕ) [NeZero g] (f : ℝ → ℝ) : ℝ :=
  Real.concatSeq g (fun n ↦ Nat.floor (f n))

/-- Definitional equation for `Real.alphaBase`. -/
lemma alphaBase_def (g : ℕ) [NeZero g] (f : ℝ → ℝ) :
    alphaBase g f = Real.concatSeq g (fun n ↦ Nat.floor (f n)) :=
  rfl

/-- `Real.alphaBase g f` lies in `[0, 1]`. -/
theorem alphaBase_mem_Icc (g : ℕ) [NeZero g] (f : ℝ → ℝ) :
    alphaBase g f ∈ Set.Icc (0 : ℝ) 1 :=
  Real.concatSeq_mem_Icc g _

/-- A function `f : ℝ → ℝ` diverging to `+∞` is a **Champernowne function** if `α_g(f)` is normal
in base `g` for every integer base `g ≥ 2`. -/
def IsChampernowneFunction (f : ℝ → ℝ) : Prop :=
  Tendsto f atTop atTop ∧
    ∀ (g : ℕ) [NeZero g], 2 ≤ g → Real.IsNormalBase g (alphaBase g f)

/-- Definitional equation for `Real.IsChampernowneFunction`. -/
lemma isChampernowneFunction_def (f : ℝ → ℝ) :
    IsChampernowneFunction f =
      (Tendsto f atTop atTop ∧
        ∀ (g : ℕ) [NeZero g], 2 ≤ g → Real.IsNormalBase g (alphaBase g f)) :=
  rfl

/-- Unfolding characterization of `Real.IsChampernowneFunction`. -/
@[simp, grind =]
theorem isChampernowneFunction_iff {f : ℝ → ℝ} :
    IsChampernowneFunction f ↔
      Tendsto f atTop atTop ∧
        ∀ (g : ℕ) [NeZero g], 2 ≤ g → Real.IsNormalBase g (alphaBase g f) :=
  Iff.rfl

/-! ### 2. Asymptotic Logarithmic Growth Exponents -/

/-- Predicate stating that `f : ℝ → ℝ` has logarithmic growth exponent `η(f) = c`, i.e.,
`lim_{x → ∞} log (f x) / log x = c`. -/
def HasGrowthExponent (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ Real.log (f x) / Real.log x) atTop (𝓝 c)

/-- Definitional equation for `Real.HasGrowthExponent`. -/
lemma hasGrowthExponent_def (f : ℝ → ℝ) (c : ℝ) :
    HasGrowthExponent f c = Tendsto (fun x : ℝ ↦ Real.log (f x) / Real.log x) atTop (𝓝 c) :=
  rfl

/-- Unfolding characterization of `Real.HasGrowthExponent`. -/
@[simp, grind =]
theorem hasGrowthExponent_iff {f : ℝ → ℝ} {c : ℝ} :
    HasGrowthExponent f c ↔ Tendsto (fun x : ℝ ↦ Real.log (f x) / Real.log x) atTop (𝓝 c) :=
  Iff.rfl

/-- Predicate stating that the limit `η(f) = lim_{x → ∞} log (f x) / log x` exists in `ℝ`. -/
def ExistsGrowthExponent (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, HasGrowthExponent f c

/-- Definitional equation for `Real.ExistsGrowthExponent`. -/
lemma existsGrowthExponent_def (f : ℝ → ℝ) :
    ExistsGrowthExponent f = ∃ c : ℝ, HasGrowthExponent f c :=
  rfl

/-- Uniqueness of the logarithmic growth exponent `η(f)`. -/
theorem HasGrowthExponent.unique {f : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : HasGrowthExponent f c₁) (h₂ : HasGrowthExponent f c₂) :
    c₁ = c₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `η(f) = c` and `f x > 0` eventually, then for every `ε > 0`, `f x ≤ x ^ (c + ε)`
eventually as `x → ∞`. -/
theorem HasGrowthExponent.eventually_rpow_le {f : ℝ → ℝ} {c : ℝ}
    (hf : HasGrowthExponent f c) (hpos : ∀ᶠ x : ℝ in atTop, 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, f x ≤ x ^ (c + ε) := by
  have hlt : ∀ᶠ x : ℝ in atTop, Real.log (f x) / Real.log x < c + ε :=
    (tendsto_order.mp hf).2 (c + ε) (by linarith)
  filter_upwards [hlt, hpos, eventually_gt_atTop (1 : ℝ)] with x hx hfx hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hxpos : 0 < x := by linarith
  have hlog_le : Real.log (f x) ≤ Real.log (x ^ (c + ε)) := by
    rw [Real.log_rpow hxpos]
    have hmul : Real.log (f x) < (c + ε) * Real.log x := (div_lt_iff₀ hlogx).mp hx
    linarith
  exact (Real.log_le_log_iff hfx (Real.rpow_pos_of_pos hxpos _)).mp hlog_le

/-- If `η(f) = c` and `f x > 0` eventually, then for every `ε > 0`, `x ^ (c - ε) ≤ f x`
eventually as `x → ∞`. -/
theorem HasGrowthExponent.eventually_le_rpow {f : ℝ → ℝ} {c : ℝ}
    (hf : HasGrowthExponent f c) (hpos : ∀ᶠ x : ℝ in atTop, 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (c - ε) ≤ f x := by
  have hgt : ∀ᶠ x : ℝ in atTop, c - ε < Real.log (f x) / Real.log x :=
    (tendsto_order.mp hf).1 (c - ε) (by linarith)
  filter_upwards [hgt, hpos, eventually_gt_atTop (1 : ℝ)] with x hx hfx hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hxpos : 0 < x := by linarith
  have hlog_le : Real.log (x ^ (c - ε)) ≤ Real.log (f x) := by
    rw [Real.log_rpow hxpos]
    have hmul : (c - ε) * Real.log x < Real.log (f x) := (lt_div_iff₀ hlogx).mp hx
    linarith
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _) hfx).mp hlog_le

/-- If `η(f) = c > 0` and `f x > 0` eventually, then `f x → +∞` as `x → ∞`. -/
theorem HasGrowthExponent.tendsto_atTop {f : ℝ → ℝ} {c : ℝ}
    (hf : HasGrowthExponent f c) (hpos : ∀ᶠ x : ℝ in atTop, 0 < f x) (hc : 0 < c) :
    Tendsto f atTop atTop := by
  have hpow := hf.eventually_le_rpow hpos (half_pos hc)
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (c - c / 2)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  exact tendsto_atTop_mono' atTop hpow hlim

/-- Squeeze theorem for logarithmic growth exponents: if `0 < g₁ x ≤ f x ≤ g₂ x` eventually and
both `g₁` and `g₂` have growth exponent `c`, then `HasGrowthExponent f c`. -/
theorem HasGrowthExponent.of_sandwich {g₁ f g₂ : ℝ → ℝ} {c : ℝ}
    (hg₁ : HasGrowthExponent g₁ c) (hg₂ : HasGrowthExponent g₂ c)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < g₁ x)
    (hlo : ∀ᶠ x : ℝ in atTop, g₁ x ≤ f x)
    (hhi : ∀ᶠ x : ℝ in atTop, f x ≤ g₂ x) :
    HasGrowthExponent f c := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg₁ hg₂ ?_ ?_
  · filter_upwards [hpos, hlo, eventually_gt_atTop (1 : ℝ)] with x hxg₁ hxf hx1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    exact div_le_div_of_nonneg_right (Real.log_le_log hxg₁ hxf) hlogx.le
  · filter_upwards [hpos, hlo, hhi, eventually_gt_atTop (1 : ℝ)] with x hxg₁ hxf hfg₂ hx1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hfx : 0 < f x := lt_of_lt_of_le hxg₁ hxf
    exact div_le_div_of_nonneg_right (Real.log_le_log hfx hfg₂) hlogx.le

private lemma rpow_le_max_endpoints {a t b p : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    t ^ p ≤ max (a ^ p) (b ^ p) := by
  by_cases hp : 0 ≤ p
  · exact le_trans (Real.rpow_le_rpow (by linarith) htb hp) (le_max_right _ _)
  · push Not at hp
    exact le_trans (Real.rpow_le_rpow_of_nonpos ha hat hp.le) (le_max_left _ _)

private lemma min_endpoints_le_rpow {a t b p : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    min (a ^ p) (b ^ p) ≤ t ^ p := by
  by_cases hp : 0 ≤ p
  · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow ha.le hat hp)
  · push Not at hp
    exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos (by linarith) htb hp.le)

/-- If `f` is eventually differentiable and positive, `HasGrowthExponent f α` with `0 < α`, and
`HasGrowthExponent (deriv f) β` with `deriv f` eventually positive, then `β = α - 1`. -/
theorem HasGrowthExponent.deriv_eq_sub_one {f : ℝ → ℝ} {α β : ℝ}
    (hdiff : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ f x)
    (hf_pos : ∀ᶠ x : ℝ in atTop, 0 < f x)
    (hd_pos : ∀ᶠ x : ℝ in atTop, 0 < deriv f x)
    (hα_pos : 0 < α)
    (hf : HasGrowthExponent f α)
    (hd : HasGrowthExponent (deriv f) β) :
    β = α - 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set ε : ℝ := min (α / 4) (((α - 1) - β) / 3)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hf_up := hf.eventually_rpow_le hf_pos (half_pos hε)
    have hf_lo := hf.eventually_le_rpow hf_pos (half_pos hε)
    have hd_up := hd.eventually_rpow_le hd_pos (half_pos hε)
    rw [eventually_atTop] at hdiff hf_pos hd_pos hf_up hf_lo hd_up
    obtain ⟨X₁, hX₁⟩ := hdiff
    obtain ⟨X₂, hX₂⟩ := hf_pos
    obtain ⟨X₃, hX₃⟩ := hd_pos
    obtain ⟨X₄, hX₄⟩ := hf_up
    obtain ⟨X₅, hX₅⟩ := hf_lo
    obtain ⟨X₆, hX₆⟩ := hd_up
    let C₁ : ℝ := max 1 ((2 : ℝ) ^ (β + ε / 2))
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hbase : ∀ x : ℝ, max 2 (max X₁ (max X₂ (max X₃ (max X₄ (max X₅ X₆))))) ≤ x →
        f (2 * x) ≤ (1 + C₁ * x ^ (-ε)) * f x := by
      intro x hx
      have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
      have hx_pos : 0 < x := by linarith
      have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
      have hx2' : X₂ ≤ x := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
      have hx5 : X₅ ≤ x := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
        |>.trans hx
      have hx6 : X₆ ≤ x := le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
        |>.trans hx
      have hcont : ContinuousOn f (Set.Icc x (2 * x)) := fun t ht ↦
        (hX₁ t (by linarith [ht.1])).continuousAt.continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo x (2 * x), HasDerivAt f (deriv f t) t := fun t ht ↦
        (hX₁ t (by linarith [ht.1])).hasDerivAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith) hcont hderiv
      have hd_le := hX₆ ξ (by linarith [hξ_mem.1])
      have hmax_le : max (x ^ (β + ε / 2)) ((2 * x) ^ (β + ε / 2)) ≤
          C₁ * x ^ (β + ε / 2) := by
        rw [Real.mul_rpow (by norm_num) hx_pos.le]
        have hpos_xp : 0 < x ^ (β + ε / 2) := Real.rpow_pos_of_pos hx_pos _
        refine max_le ?_ ?_
        · calc
            x ^ (β + ε / 2) = 1 * x ^ (β + ε / 2) := (one_mul _).symm
            _ ≤ C₁ * x ^ (β + ε / 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos_xp.le
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos_xp.le
      have hdiff_le : f (2 * x) - f x ≤ C₁ * x ^ (β + ε / 2 + 1) := by
        have hslope : f (2 * x) - f x = deriv f ξ * x := by
          have h2x_sub : 2 * x - x = x := by ring
          rw [h2x_sub] at hξ_eq
          exact (div_eq_iff hx_pos.ne').mp hξ_eq.symm
        calc
          f (2 * x) - f x = x * deriv f ξ := by linarith
          _ ≤ x * (C₁ * x ^ (β + ε / 2)) :=
            mul_le_mul_of_nonneg_left (hd_le.trans (le_trans (rpow_le_max_endpoints hx_pos
              hξ_mem.1.le hξ_mem.2.le) hmax_le)) hx_pos.le
          _ = C₁ * (x ^ (1 : ℝ) * x ^ (β + ε / 2)) := by
            rw [Real.rpow_one]
            ring
          _ = C₁ * x ^ (β + ε / 2 + 1) := by
            rw [← Real.rpow_add hx_pos, add_comm (1 : ℝ)]
      have hfx_pos : 0 < f x := hX₂ x hx2'
      have hfx_lo : x ^ (α - ε / 2) ≤ f x := hX₅ x hx5
      have hexp_le : β + ε / 2 + 1 ≤ (α - ε / 2) - ε := by
        have hε_bound : ε ≤ ((α - 1) - β) / 3 := min_le_right _ _
        linarith
      have hpow_le : x ^ (β + ε / 2 + 1) ≤ x ^ (-ε) * f x := by
        calc
          x ^ (β + ε / 2 + 1) ≤ x ^ ((α - ε / 2) - ε) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
          _ = x ^ (-ε) * x ^ (α - ε / 2) := by
            rw [← Real.rpow_add hx_pos, add_comm (-ε)]
            ring_nf
          _ ≤ x ^ (-ε) * f x := mul_le_mul_of_nonneg_left hfx_lo (Real.rpow_nonneg hx_pos.le _)
      nlinarith
    have htend : Tendsto (fun x : ℝ ↦ C₁ * x ^ (-ε)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hε)
    have hev_small : ∀ᶠ x : ℝ in atTop, C₁ * x ^ (-ε) < (2 : ℝ) ^ (α / 2) - 1 := by
      have h2pow : (1 : ℝ) < (2 : ℝ) ^ (α / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
      exact (tendsto_order.mp htend).2 ((2 : ℝ) ^ (α / 2) - 1) (by linarith)
    rw [eventually_atTop] at hev_small
    obtain ⟨X₇, hX₇⟩ := hev_small
    let X₀ : ℝ := max (max 2 (max X₁ (max X₂ (max X₃ (max X₄ (max X₅ X₆)))))) X₇
    have hX₀_ge2 : (2 : ℝ) ≤ X₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hX₀_pos : 0 < X₀ := by linarith
    have hiter : ∀ n : ℕ, f ((2 : ℝ) ^ n * X₀) ≤ ((2 : ℝ) ^ (α / 2)) ^ n * f X₀ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hxn_ge : X₀ ≤ (2 : ℝ) ^ n * X₀ := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          nlinarith
        have hfxn_pos : 0 < f ((2 : ℝ) ^ n * X₀) := hX₂ _ (le_trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hxn_ge)
        have hb1 := hbase ((2 : ℝ) ^ n * X₀) (le_trans (le_max_left _ _) hxn_ge)
        have hb2 := hX₇ ((2 : ℝ) ^ n * X₀) (le_trans (le_max_right _ _) hxn_ge)
        have hmul : (2 : ℝ) ^ (n + 1) * X₀ = 2 * ((2 : ℝ) ^ n * X₀) := by ring
        rw [hmul, pow_succ']
        calc
          f (2 * ((2 : ℝ) ^ n * X₀))
              ≤ (1 + C₁ * ((2 : ℝ) ^ n * X₀) ^ (-ε)) * f ((2 : ℝ) ^ n * X₀) := hb1
          _ ≤ (2 : ℝ) ^ (α / 2) * f ((2 : ℝ) ^ n * X₀) :=
              mul_le_mul_of_nonneg_right (by linarith) hfxn_pos.le
          _ ≤ (2 : ℝ) ^ (α / 2) * (((2 : ℝ) ^ (α / 2)) ^ n * f X₀) :=
              mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (α / 2) * ((2 : ℝ) ^ (α / 2)) ^ n * f X₀ := by ring
    have hfX₀_pos : 0 < f X₀ := hX₂ X₀ (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) le_rfl)
    have hsubseq : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * X₀) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact Tendsto.atTop_mul_const hX₀_pos h1
    have hlim_α : Tendsto (fun n : ℕ ↦ Real.log (f ((2 : ℝ) ^ n * X₀)) /
        Real.log ((2 : ℝ) ^ n * X₀)) atTop (𝓝 α) :=
      hf.comp hsubseq
    have hbound_n : ∀ᶠ n : ℕ in atTop,
        Real.log (f ((2 : ℝ) ^ n * X₀)) / Real.log ((2 : ℝ) ^ n * X₀) ≤
          (n * (α / 2) * Real.log 2 + Real.log (f X₀)) / (n * Real.log 2 + Real.log X₀) := by
      rw [eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      have hxn_gt1 : (1 : ℝ) < (2 : ℝ) ^ n * X₀ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have hlog_xn_pos : 0 < Real.log ((2 : ℝ) ^ n * X₀) := Real.log_pos hxn_gt1
      have hlog_eq : Real.log ((2 : ℝ) ^ n * X₀) = n * Real.log 2 + Real.log X₀ := by
        rw [Real.log_mul (by positivity) hX₀_pos.ne', Real.log_pow]
      have hfxn_pos : 0 < f ((2 : ℝ) ^ n * X₀) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        exact hX₂ _ (le_trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
          (by nlinarith))
      have hlog_f_le : Real.log (f ((2 : ℝ) ^ n * X₀)) ≤
          n * (α / 2) * Real.log 2 + Real.log (f X₀) := by
        calc
          Real.log (f ((2 : ℝ) ^ n * X₀))
              ≤ Real.log (((2 : ℝ) ^ (α / 2)) ^ n * f X₀) :=
                Real.log_le_log hfxn_pos (hiter n)
          _ = n * Real.log ((2 : ℝ) ^ (α / 2)) + Real.log (f X₀) := by
                rw [Real.log_mul (by positivity) hfX₀_pos.ne', Real.log_pow]
          _ = n * (α / 2) * Real.log 2 + Real.log (f X₀) := by
                rw [Real.log_rpow (by norm_num)]
                ring
      rw [hlog_eq]
      rw [hlog_eq] at hlog_xn_pos
      exact div_le_div_of_nonneg_right hlog_f_le hlog_xn_pos.le
    have hlim_half : Tendsto (fun n : ℕ ↦
        (n * (α / 2) * Real.log 2 + Real.log (f X₀)) / (n * Real.log 2 + Real.log X₀))
        atTop (𝓝 (α / 2)) := by
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hrewrite : ∀ᶠ n : ℕ in atTop,
          (n * (α / 2) * Real.log 2 + Real.log (f X₀)) / (n * Real.log 2 + Real.log X₀) =
            ((α / 2) * Real.log 2 + Real.log (f X₀) / (n : ℝ)) /
              (Real.log 2 + Real.log X₀ / (n : ℝ)) := by
        rw [eventually_atTop]
        refine ⟨1, fun n hn ↦ ?_⟩
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      refine tendsto_congr' hrewrite |>.mpr ?_
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun n : ℕ ↦ (α / 2) * Real.log 2 + Real.log (f X₀) / (n : ℝ))
          atTop (𝓝 ((α / 2) * Real.log 2)) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (α / 2) * Real.log 2)).add (tendsto_const_nhds.mul hinv)
      have hden : Tendsto (fun n : ℕ ↦ Real.log 2 + Real.log X₀ / (n : ℝ))
          atTop (𝓝 (Real.log 2)) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := Real.log 2)).add (tendsto_const_nhds.mul hinv)
      have hdiv : Tendsto (fun n : ℕ ↦
          ((α / 2) * Real.log 2 + Real.log (f X₀) / (n : ℝ)) /
            (Real.log 2 + Real.log X₀ / (n : ℝ)))
          atTop (𝓝 (((α / 2) * Real.log 2) / Real.log 2)) :=
        hnum.div hden hlog2
      rw [mul_div_cancel_right₀ _ hlog2] at hdiv
      exact hdiv
    have hle_α : α ≤ α / 2 := le_of_tendsto_of_tendsto hlim_α hlim_half hbound_n
    linarith
  · set ε : ℝ := (β - (α - 1)) / 3
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    have hf_up := hf.eventually_rpow_le hf_pos (half_pos hε)
    have hd_lo := hd.eventually_le_rpow hd_pos (half_pos hε)
    rw [eventually_atTop] at hdiff hf_pos hd_pos hf_up hd_lo
    obtain ⟨X₁, hX₁⟩ := hdiff
    obtain ⟨X₂, hX₂⟩ := hf_pos
    obtain ⟨X₃, hX₃⟩ := hd_pos
    obtain ⟨X₄, hX₄⟩ := hf_up
    obtain ⟨X₅, hX₅⟩ := hd_lo
    let c₁ : ℝ := min 1 ((2 : ℝ) ^ (β - ε / 2))
    have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
    let C₂ : ℝ := (2 : ℝ) ^ (α + ε / 2) / c₁
    have htend0 : Tendsto (fun x : ℝ ↦ x ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hε
    have hev_lt : ∀ᶠ x : ℝ in atTop, x ^ (-ε) < 1 / (C₂ + 1) :=
      (tendsto_order.mp htend0).2 (1 / (C₂ + 1)) (by positivity)
    rw [eventually_atTop] at hev_lt
    obtain ⟨X₆, hX₆⟩ := hev_lt
    let x : ℝ := max 2 (max X₁ (max X₂ (max X₃ (max X₄ (max X₅ X₆)))))
    have hx2 : (2 : ℝ) ≤ x := le_max_left _ _
    have hx_pos : 0 < x := by linarith
    have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
    have hx2' : X₂ ≤ x := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have hx4 : X₄ ≤ x := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hx5 : X₅ ≤ x := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hx6 : X₆ ≤ x := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hcont : ContinuousOn f (Set.Icc x (2 * x)) := fun t ht ↦
      (hX₁ t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x (2 * x), HasDerivAt f (deriv f t) t := fun t ht ↦
      (hX₁ t (by linarith [ht.1])).hasDerivAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith) hcont hderiv
    have hd_ge := hX₅ ξ (by linarith [hξ_mem.1])
    have hmin_ge : c₁ * x ^ (β - ε / 2) ≤ min (x ^ (β - ε / 2)) ((2 * x) ^ (β - ε / 2)) := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      have hpos_xp : 0 < x ^ (β - ε / 2) := Real.rpow_pos_of_pos hx_pos _
      refine le_min ?_ ?_
      · calc
          c₁ * x ^ (β - ε / 2) ≤ 1 * x ^ (β - ε / 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hpos_xp.le
          _ = x ^ (β - ε / 2) := one_mul _
      · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hpos_xp.le
    have hslope : f (2 * x) - f x = x * deriv f ξ := by
      have h2x_sub : 2 * x - x = x := by ring
      rw [h2x_sub] at hξ_eq
      have h1 := (div_eq_iff hx_pos.ne').mp hξ_eq.symm
      linarith
    have hlower : c₁ * x ^ (β - ε / 2 + 1) ≤ f (2 * x) := by
      have hfx_pos : 0 < f x := hX₂ x hx2'
      calc
        c₁ * x ^ (β - ε / 2 + 1)
            = x * (c₁ * x ^ (β - ε / 2)) := by
                rw [Real.rpow_add_one hx_pos.ne']
                ring
        _ ≤ x * deriv f ξ :=
            mul_le_mul_of_nonneg_left (hmin_ge.trans ((min_endpoints_le_rpow hx_pos
              hξ_mem.1.le hξ_mem.2.le).trans hd_ge)) hx_pos.le
        _ = f (2 * x) - f x := hslope.symm
        _ ≤ f (2 * x) := by linarith
    have hupper : f (2 * x) ≤ (2 * x) ^ (α + ε / 2) := hX₄ (2 * x) (by linarith)
    have hupper' : (2 * x) ^ (α + ε / 2) = (2 : ℝ) ^ (α + ε / 2) * x ^ (α + ε / 2) :=
      Real.mul_rpow (by norm_num) hx_pos.le
    have hexp_ge : (α + ε / 2) + ε ≤ β - ε / 2 + 1 := by
      dsimp [ε]
      linarith
    have hpow_cmp : x ^ (α + ε / 2) * x ^ ε ≤ x ^ (β - ε / 2 + 1) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
    have hx_eps_gt : C₂ + 1 < x ^ ε := by
      have h1 := hX₆ x hx6
      rw [Real.rpow_neg hx_pos.le] at h1
      have hinv : (x ^ ε)⁻¹ < (C₂ + 1)⁻¹ := by simpa using h1
      exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hx_pos _) (by positivity)).mp hinv
    have hpos_xα : 0 < x ^ (α + ε / 2) := Real.rpow_pos_of_pos hx_pos _
    have hcontra : (2 : ℝ) ^ (α + ε / 2) * x ^ (α + ε / 2) < c₁ * x ^ (β - ε / 2 + 1) := by
      calc
        (2 : ℝ) ^ (α + ε / 2) * x ^ (α + ε / 2)
            = c₁ * (C₂ * x ^ (α + ε / 2)) := by
                dsimp [C₂]
                field_simp
        _ < c₁ * ((C₂ + 1) * x ^ (α + ε / 2)) := by
                gcongr
                linarith
        _ < c₁ * (x ^ ε * x ^ (α + ε / 2)) := by
                gcongr
        _ = c₁ * (x ^ (α + ε / 2) * x ^ ε) := by ring
        _ ≤ c₁ * x ^ (β - ε / 2 + 1) := mul_le_mul_of_nonneg_left hpow_cmp hc₁_pos.le
    linarith

/-- The square-root function `x ↦ √x` has asymptotic logarithmic growth exponent `η(√·) = 1/2`. -/
theorem hasGrowthExponent_sqrt : HasGrowthExponent Real.sqrt (1 / 2) := by
  rw [hasGrowthExponent_iff]
  refine tendsto_congr' ?_ |>.mpr tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.log_sqrt (by linarith)]
  field_simp

end Real
