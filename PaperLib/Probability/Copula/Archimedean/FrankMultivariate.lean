module

public import PaperLib.Probability.Copula.Archimedean.Frank
public import PaperLib.Probability.Copula.Archimedean.Multivariate

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.CompletelyMonotone.Limits

/-!
# The Multivariate Frank Archimedean Generator Family

This module develops the multivariate Frank Archimedean copula generator family built on the
canonical `ProbabilityTheory.frankGen` (`PaperLib.Probability.Copula.Archimedean.Frank`),
`frankGen γ t = -(1 / γ) * log (1 - (1 - exp (-γ)) * exp (-t))` for `γ ≠ 0`: boundary values,
continuity on `[0, ∞)`, decay at infinity, complete monotonicity on `(0, ∞)` for `γ > 0` via the
Mercator series representation and pointwise closure of complete monotonicity, finite-order
`2`-monotonicity for all `γ < 0` and `3`-monotonicity for `-log 2 ≤ γ < 0`, closed-form generalized
inverse and first derivatives for all `γ ≠ 0`, and convexity-driven super-additivity of composite
generators yielding multivariate concordance ordering across the entire family.

## Main declarations

* `ProbabilityTheory.frankGen_zero`, `ProbabilityTheory.continuousOn_frankGen`,
  `ProbabilityTheory.tendsto_frankGen_atTop`: boundary and regularity properties of `frankGen` for
  all `γ ≠ 0`.
* `ProbabilityTheory.isContinuousCompletelyMonotoneOnIoi_frankGen`,
  `ProbabilityTheory.isDMonotoneOn_frankGen`,
  `ProbabilityTheory.isArchimedeanGenerator_frankGen`: complete monotonicity and arbitrary-order
  `d`-dimensional Archimedean generation for `0 < γ`.
* `ProbabilityTheory.isDMonotoneOn_two_frankGen`,
  `ProbabilityTheory.isArchimedeanGenerator_two_frankGen`,
  `ProbabilityTheory.isDMonotoneOn_three_frankGen`,
  `ProbabilityTheory.isArchimedeanGenerator_three_frankGen`: finite-order `2`- and `3`-monotone
  generation for negative parameters `γ < 0` and `-log 2 ≤ γ < 0`.
* `ProbabilityTheory.archimedeanInv_frankGen`, `ProbabilityTheory.hasDerivAt_frankGen_Ioi`,
  `ProbabilityTheory.deriv_frankGen_Ioi`, `ProbabilityTheory.deriv_frankGen_archimedeanInv`,
  `ProbabilityTheory.neg_frankGen_div_deriv`: explicit inverse, first derivative, derivative at the
  inverse, and negative log-derivative ratio for all `γ ≠ 0`.
* `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_frankGen_comp_expLaplaceGen`,
  `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_frankGen_comp_frankGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_expLaplaceGen_le_frankGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_frankGen_le_of_le`: super-additivity of
  composite generators and multivariate concordance ordering.

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Continuity and Boundary Behavior -/

private lemma frankGen_eq_log_add_one (γ t : ℝ) :
    frankGen γ t = -(1 / γ) * Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) := by
  rw [frankGen_apply]; congr 2; ring

private lemma frankGen_eq_fun (γ : ℝ) :
    frankGen γ = fun t ↦ -(1 / γ) * Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) := by
  funext t; exact frankGen_eq_log_add_one γ t

private lemma frankInner_pos {γ t : ℝ} (ht : 0 ≤ t) :
    0 < Real.exp (-t) * (Real.exp (-γ) - 1) + 1 := by
  have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hg_pos : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  nlinarith

private lemma frankGen_pos {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 ≤ t) : 0 < frankGen γ t := by
  rw [frankGen_eq_log_add_one]
  have hinner := frankInner_pos (γ := γ) ht
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  rcases hγ.lt_or_gt with hγ_neg | hγ_pos
  · have hg : 1 < Real.exp (-γ) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hγ_neg)
    have h1 : 1 < Real.exp (-t) * (Real.exp (-γ) - 1) + 1 := by nlinarith
    have hlog : 0 < Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) := Real.log_pos h1
    have hfac : 0 < -(1 / γ) := by rw [neg_pos]; exact one_div_neg.mpr hγ_neg
    exact mul_pos hfac hlog
  · have hg : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ_pos)
    have h1 : Real.exp (-t) * (Real.exp (-γ) - 1) + 1 < 1 := by nlinarith
    have hlog : Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) < 0 := Real.log_neg hinner h1
    have hfac : -(1 / γ) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hγ_pos)
    exact mul_pos_of_neg_of_neg hfac hlog

/-- Boundary normalization `frankGen γ 0 = 1` for every `γ ≠ 0`. -/
theorem frankGen_zero {γ : ℝ} (hγ : γ ≠ 0) : frankGen γ 0 = 1 := by
  rw [frankGen_eq_log_add_one]
  simp only [neg_zero, Real.exp_zero, one_mul, sub_add_cancel, Real.log_exp]
  field_simp [hγ]

/-- Continuity of `frankGen γ` on `[0, ∞)` for every `γ : ℝ`. -/
theorem continuousOn_frankGen (γ : ℝ) : ContinuousOn (frankGen γ) (Set.Ici 0) := by
  rw [frankGen_eq_fun]
  refine continuousOn_const.mul (ContinuousOn.log ?_ fun t ht ↦ (frankInner_pos ht).ne')
  exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul continuousOn_const).add
    continuousOn_const

/-- Decay `frankGen γ t → 0` as `t → ∞` for every `γ : ℝ`. -/
theorem tendsto_frankGen_atTop (γ : ℝ) : Tendsto (frankGen γ) atTop (𝓝 0) := by
  rw [frankGen_eq_fun]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hinner : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (Real.exp (-γ) - 1) + 1) atTop (𝓝 1) := by
    simpa using (hexp.mul_const (Real.exp (-γ) - 1)).add_const (1 : ℝ)
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1))
      atTop (𝓝 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
    simpa only [Function.comp_def, Real.log_one] using hcomp
  simpa using hlog.const_mul (-(1 / γ))

/-! ### 2. Complete Monotonicity for Positive Parameters `γ > 0` -/

/-- For every `γ > 0`, `frankGen γ` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`
via its Mercator series expansion in exponentials `exp (-(k + 1) t)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_frankGen {γ : ℝ} (hγ : 0 < γ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (frankGen γ) := by
  set p : ℝ := 1 - Real.exp (-γ) with hp_def
  have hp_pos : 0 < p := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hp_lt : p < 1 := by linarith [Real.exp_pos (-γ)]
  let F : ℕ → ℝ → ℝ := fun N t ↦
    (1 / γ) * ∑ k ∈ Finset.range N,
      (p ^ (k + 1) / ((k : ℝ) + 1)) * Real.exp (-(((k : ℝ) + 1) * t))
  have hF_cm : ∀ N : ℕ, TauCeti.IsCompletelyMonotoneOnIoi (F N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range N,
        TauCeti.IsCompletelyMonotone
          (fun t : ℝ ↦ (p ^ (k + 1) / ((k : ℝ) + 1)) * Real.exp (-(((k : ℝ) + 1) * t))) :=
      fun k _ ↦ by
        have hc : 0 ≤ p ^ (k + 1) / ((k : ℝ) + 1) := by positivity
        have hbase : TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ Real.exp (-((k : ℝ) + 1) * t)) :=
          TauCeti.isCompletelyMonotone_exp_neg_mul (by positivity)
        exact (hbase.smul hc).congr fun t _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          congr 2; ring
    have hsum : TauCeti.IsCompletelyMonotone
        (fun t : ℝ ↦ ∑ k ∈ Finset.range N,
          (p ^ (k + 1) / ((k : ℝ) + 1)) * Real.exp (-(((k : ℝ) + 1) * t))) :=
      TauCeti.IsCompletelyMonotone.sum hterm
    exact ((hsum.smul (one_div_nonneg.mpr hγ.le)).congr fun t _ ↦ by
      simp [F, Pi.smul_apply, smul_eq_mul]).isCompletelyMonotoneOnIoi
  refine TauCeti.isContinuousCompletelyMonotoneOnIoi_of_tendsto (L := atTop) (F := F)
    (Eventually.of_forall hF_cm) (fun t ht ↦ ?_)
    ((continuousOn_frankGen γ).continuousWithinAt (Set.mem_Ici.mpr le_rfl))
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have he_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hpe_pos : 0 < p * Real.exp (-t) := mul_pos hp_pos he_pos
  have hpe_lt : p * Real.exp (-t) < 1 := by nlinarith
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := p * Real.exp (-t))
    (by rw [abs_of_pos hpe_pos]; exact hpe_lt)
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (p * Real.exp (-t)) ^ (k + 1) / ((k : ℝ) + 1)) atTop
      (𝓝 (-Real.log (1 - p * Real.exp (-t)))) := hsum.tendsto_sum_nat
  have hterm_eq : ∀ k : ℕ,
      (p * Real.exp (-t)) ^ (k + 1) / ((k : ℝ) + 1) =
        (p ^ (k + 1) / ((k : ℝ) + 1)) * Real.exp (-(((k : ℝ) + 1) * t)) := fun k ↦ by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have hexp_eq : ((k + 1 : ℕ) : ℝ) * (-t) = -(((k : ℝ) + 1) * t) := by push_cast; ring
    rw [hexp_eq]; ring
  have hlim_eq : (1 / γ) * (-Real.log (1 - p * Real.exp (-t))) = frankGen γ t := by
    rw [frankGen_eq_log_add_one, hp_def]
    have harg : 1 - (1 - Real.exp (-γ)) * Real.exp (-t) =
        Real.exp (-t) * (Real.exp (-γ) - 1) + 1 := by ring
    rw [harg]; ring
  simpa only [F, hterm_eq, hlim_eq] using htend.const_mul (1 / γ)

/-- For every `d ≥ 2` and `γ > 0`, `frankGen γ` is `d`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_frankGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    IsDMonotoneOn d (Set.Ioi 0) (frankGen γ) :=
  isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi hd
    (isContinuousCompletelyMonotoneOnIoi_frankGen hγ).isCompletelyMonotoneOnIoi

/-- For every `d ≥ 2` and `γ > 0`, `frankGen γ` is a `d`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_frankGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    IsArchimedeanGenerator d (frankGen γ) :=
  isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi hd (frankGen_zero hγ.ne')
    (tendsto_frankGen_atTop γ) (isContinuousCompletelyMonotoneOnIoi_frankGen hγ)

/-! ### 3. Explicit Derivatives and Generalized Inverse for All `γ ≠ 0` -/

private lemma exp_sub_one_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.exp x - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp x = 1 := sub_eq_zero.mp h
  rw [Real.exp_eq_one_iff] at h1
  exact hx h1

private lemma one_sub_exp_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 - Real.exp x ≠ 0 := by
  intro h
  have h1 : Real.exp x = 1 := (sub_eq_zero.mp h).symm
  rw [Real.exp_eq_one_iff] at h1
  exact hx h1

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  have h := (hasDerivAt_neg t).exp
  simpa using h

/-- First derivative of `frankGen γ` at `t > 0`:
`ψ_{Fr,γ}'(t) = (1 / γ) * (exp (-t) * (exp (-γ) - 1)) / (exp (-t) * (exp (-γ) - 1) + 1)`. -/
theorem hasDerivAt_frankGen_Ioi (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frankGen γ)
      ((1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
        (Real.exp (-t) * (Real.exp (-γ) - 1) + 1)) t := by
  have hinner_pos : Real.exp (-t) * (Real.exp (-γ) - 1) + 1 ≠ 0 :=
    (frankInner_pos ht.le).ne'
  have hexp := hasDerivAt_exp_neg t
  have harg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * (Real.exp (-γ) - 1) + 1)
      (-Real.exp (-t) * (Real.exp (-γ) - 1)) t := by
    simpa using (hexp.mul_const (Real.exp (-γ) - 1)).add_const (1 : ℝ)
  have hlog := harg.log hinner_pos
  rw [frankGen_eq_fun]
  convert hlog.const_mul (-(1 / γ)) using 1
  ring

/-- Explicit `deriv` formula for `frankGen γ` at `t > 0`. -/
theorem deriv_frankGen_Ioi (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (frankGen γ) t =
      (1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
        (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) :=
  (hasDerivAt_frankGen_Ioi γ ht).deriv

private lemma hasDerivAt_deriv_frankGen_ne {γ t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (frankGen γ))
      (-(1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
        (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) ^ 2) t := by
  set c : ℝ := Real.exp (-γ) - 1
  have hpos : Real.exp (-t) * c + 1 ≠ 0 := (frankInner_pos ht.le).ne'
  have hexp := hasDerivAt_exp_neg t
  have hnum : HasDerivAt (fun s : ℝ ↦ (1 / γ) * (Real.exp (-s) * c))
      ((1 / γ) * (-Real.exp (-t) * c)) t :=
    (hexp.mul_const c).const_mul (1 / γ)
  have hden : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * c + 1) (-Real.exp (-t) * c) t := by
    simpa using (hexp.mul_const c).add_const (1 : ℝ)
  have hquot : HasDerivAt (fun s : ℝ ↦ (1 / γ) * (Real.exp (-s) * c) / (Real.exp (-s) * c + 1))
      (-(1 / γ) * (Real.exp (-t) * c) / (Real.exp (-t) * c + 1) ^ 2) t := by
    convert hnum.div hden hpos using 1
    field_simp [hpos]
    ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact deriv_frankGen_Ioi γ hs

private lemma deriv_deriv_frankGen_ne {γ t : ℝ} (ht : 0 < t) :
    deriv (deriv (frankGen γ)) t =
      -(1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
        (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) ^ 2 :=
  (hasDerivAt_deriv_frankGen_ne ht).deriv

private lemma hasDerivAt_deriv2_frankGen {γ t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (deriv (frankGen γ)))
      ((1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) *
        (1 - Real.exp (-t) * (Real.exp (-γ) - 1)) /
        (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) ^ 3) t := by
  set c : ℝ := Real.exp (-γ) - 1
  have hpos : Real.exp (-t) * c + 1 ≠ 0 := (frankInner_pos ht.le).ne'
  have hexp := hasDerivAt_exp_neg t
  have hnum : HasDerivAt (fun s : ℝ ↦ -(1 / γ) * (Real.exp (-s) * c))
      (-(1 / γ) * (-Real.exp (-t) * c)) t :=
    (hexp.mul_const c).const_mul (-(1 / γ))
  have hden1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * c + 1) (-Real.exp (-t) * c) t := by
    simpa using (hexp.mul_const c).add_const (1 : ℝ)
  have hden : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) * c + 1) ^ 2)
      (2 * (Real.exp (-t) * c + 1) * (-Real.exp (-t) * c)) t := by
    convert hden1.fun_pow 2 using 1
    ring
  have hquot : HasDerivAt
      (fun s : ℝ ↦ -(1 / γ) * (Real.exp (-s) * c) / (Real.exp (-s) * c + 1) ^ 2)
      ((1 / γ) * (Real.exp (-t) * c) * (1 - Real.exp (-t) * c) /
        (Real.exp (-t) * c + 1) ^ 3) t := by
    convert hnum.div hden (pow_ne_zero 2 hpos) using 1
    field_simp [hpos]
    ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact deriv_deriv_frankGen_ne hs

private lemma frankRatio_pos {γ u : ℝ} (hγ : γ ≠ 0) (hu : 0 < u) :
    0 < (Real.exp (-γ * u) - 1) / (Real.exp (-γ) - 1) := by
  rcases hγ.lt_or_gt with hγ_neg | hγ_pos
  · exact div_pos
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hγ_neg)))
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ_pos)))

/-- Closed-form generalized inverse of `frankGen γ` on `(0, 1]` for every `γ ≠ 0` such that
`frankGen γ` is a `d`-dimensional Archimedean generator. -/
theorem archimedeanInv_frankGen {d : ℕ} {γ u : ℝ} (hγ : γ ≠ 0)
    (hgen : IsArchimedeanGenerator d (frankGen γ)) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    archimedeanInv (frankGen γ) u =
      -Real.log ((Real.exp (-γ * u) - 1) / (Real.exp (-γ) - 1)) := by
  set r : ℝ := (Real.exp (-γ * u) - 1) / (Real.exp (-γ) - 1)
  have hr_pos : 0 < r := frankRatio_pos hγ hu.1
  have hr_le : r ≤ 1 := by
    rcases hγ.lt_or_gt with hγ_neg | hγ_pos
    · rw [div_le_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hγ_neg)))]
      linarith [Real.exp_le_exp.mpr (show -γ * u ≤ -γ by nlinarith [hu.2])]
    · rw [div_le_one_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ_pos)))]
      linarith [Real.exp_le_exp.mpr (show -γ ≤ -γ * u by nlinarith [hu.2])]
  have ht_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_le)
  have hden_ne : Real.exp (-γ) - 1 ≠ 0 := exp_sub_one_ne_zero (neg_ne_zero.mpr hγ)
  have heval : frankGen γ (-Real.log r) = u := by
    rw [frankGen_eq_log_add_one, neg_neg, Real.exp_log hr_pos]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hden_ne, sub_add_cancel, Real.log_exp]
    field_simp [hγ]
  conv_lhs => rw [← heval]
  exact archimedeanInv_apply_self hgen ht_nn (heval.symm ▸ hu.1)

/-- Derivative of `frankGen γ` evaluated at its generalized inverse `archimedeanInv (frankGen γ) u`
for `u ∈ (0, 1)` and `γ ≠ 0`: `ψ_{Fr,γ}'(ψ_{Fr,γ}^{-1}(u)) = (1 / γ) * (1 - exp (γ u))`. -/
theorem deriv_frankGen_archimedeanInv {d : ℕ} {γ u : ℝ} (hγ : γ ≠ 0)
    (hgen : IsArchimedeanGenerator d (frankGen γ)) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (frankGen γ) (archimedeanInv (frankGen γ) u) = (1 / γ) * (1 - Real.exp (γ * u)) := by
  have ht_pos : 0 < archimedeanInv (frankGen γ) u := archimedeanInv_pos hgen hu
  rw [deriv_frankGen_Ioi γ ht_pos, archimedeanInv_frankGen hγ hgen ⟨hu.1, hu.2.le⟩, neg_neg,
    Real.exp_log (frankRatio_pos hγ hu.1),
    div_mul_cancel₀ _ (exp_sub_one_ne_zero (neg_ne_zero.mpr hγ)), sub_add_cancel]
  have hmul : Real.exp (-(γ * u)) * Real.exp (γ * u) = 1 := by rw [← Real.exp_add]; simp
  have hexp_ne : Real.exp (-(γ * u)) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -γ * u = -(γ * u) by ring]
  field_simp [hγ, hexp_ne]
  linear_combination hmul

/-- Explicit ratio `-frankGen γ t / deriv (frankGen γ) t` at `t > 0` for every `γ ≠ 0`. -/
theorem neg_frankGen_div_deriv {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    -frankGen γ t / deriv (frankGen γ) t =
      (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) / (Real.exp (-t) * (Real.exp (-γ) - 1)) *
        Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) := by
  rw [frankGen_eq_log_add_one, deriv_frankGen_Ioi γ ht]
  have hpos : Real.exp (-t) * (Real.exp (-γ) - 1) + 1 ≠ 0 := (frankInner_pos ht.le).ne'
  have hmul_ne : Real.exp (-t) * (Real.exp (-γ) - 1) ≠ 0 :=
    mul_ne_zero (Real.exp_pos (-t)).ne' (exp_sub_one_ne_zero (neg_ne_zero.mpr hγ))
  field_simp [hγ, hpos, hmul_ne]

/-! ### 4. Negative Parameters: `2`- and `3`-Monotonicity -/

/-- For every `γ < 0`, `frankGen γ` is `2`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_two_frankGen {γ : ℝ} (hγ : γ < 0) :
    IsDMonotoneOn 2 (Set.Ioi 0) (frankGen γ) := by
  have hc_pos : 0 < Real.exp (-γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hγ))
  have hdiff : DifferentiableOn ℝ (frankGen γ) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_frankGen_Ioi γ ht).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (frankGen γ)) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_deriv_frankGen_ne ht).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (frankGen γ) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff.continuousOn
      (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [deriv_frankGen_Ioi γ ht]
    exact (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (one_div_neg.mpr hγ) (mul_pos (Real.exp_pos (-t)) hc_pos))
      (frankInner_pos ht.le)).le
  have hconv : ConvexOn ℝ (Set.Ioi 0) (frankGen γ) := by
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hdiff.continuousOn
      (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; change 0 ≤ deriv (deriv (frankGen γ)) t
    rw [deriv_deriv_frankGen_ne ht]
    exact div_nonneg (mul_nonneg (neg_pos.mpr (one_div_neg.mpr hγ)).le
      (mul_nonneg (Real.exp_pos (-t)).le hc_pos.le)) (sq_nonneg _)
  rw [isDMonotoneOn_iff]
  refine ⟨le_rfl, fun _ hi ↦ by omega, fun i hi t ht ↦ ?_, ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    simpa only [pow_zero, one_mul, iteratedDeriv_zero] using (frankGen_pos hγ.ne ht.le).le
  · simpa only [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero] using hanti
  · simpa only [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero] using hconv

/-- For every `γ < 0`, `frankGen γ` is a `2`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_two_frankGen {γ : ℝ} (hγ : γ < 0) :
    IsArchimedeanGenerator 2 (frankGen γ) :=
  isArchimedeanGenerator_iff.mpr ⟨continuousOn_frankGen γ, frankGen_zero hγ.ne,
    tendsto_frankGen_atTop γ, isDMonotoneOn_two_frankGen hγ⟩

/-- For every `-log 2 ≤ γ < 0`, `frankGen γ` is `3`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_three_frankGen {γ : ℝ} (hγ : γ < 0) (hγ_ge : -Real.log 2 ≤ γ) :
    IsDMonotoneOn 3 (Set.Ioi 0) (frankGen γ) := by
  have hc_pos : 0 < Real.exp (-γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hγ))
  have hc_le : Real.exp (-γ) - 1 ≤ 1 := by
    have h1 := Real.exp_le_exp.mpr (show -γ ≤ Real.log 2 by linarith)
    rw [Real.exp_log two_pos] at h1; linarith
  have hpos_fac : 0 < -(1 / γ) := neg_pos.mpr (one_div_neg.mpr hγ)
  have hdiff : DifferentiableOn ℝ (frankGen γ) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_frankGen_Ioi γ ht).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (frankGen γ)) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_deriv_frankGen_ne ht).differentiableAt.differentiableWithinAt
  have hdiff3 : DifferentiableOn ℝ (deriv (deriv (frankGen γ))) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_deriv2_frankGen ht).differentiableAt.differentiableWithinAt
  have hneg_diff : DifferentiableOn ℝ (fun t ↦ -deriv (frankGen γ) t) (Set.Ioi 0) := hdiff2.neg
  have hneg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ -deriv (frankGen γ) s) t = -deriv (deriv (frankGen γ)) t := fun t ht ↦
    ((hasDerivAt_deriv_frankGen_ne ht).fun_neg).deriv.trans
      (by rw [(hasDerivAt_deriv_frankGen_ne ht).deriv])
  have hneg_anti : AntitoneOn (fun t ↦ -deriv (frankGen γ) t) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hneg_diff.continuousOn
      (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [hneg_deriv t ht, deriv_deriv_frankGen_ne ht]
    have hnn : 0 ≤ -(1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
        (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) ^ 2 :=
      div_nonneg (mul_nonneg hpos_fac.le (mul_nonneg (Real.exp_pos (-t)).le hc_pos.le))
        (sq_nonneg _)
    linarith
  have hneg_conv : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (frankGen γ) t) := by
    have hdiff_neg2 : DifferentiableOn ℝ (deriv (fun s ↦ -deriv (frankGen γ) s)) (Set.Ioi 0) :=
      (hdiff3.neg).congr fun s hs ↦ hneg_deriv s hs
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hneg_diff.continuousOn
      (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; change 0 ≤ deriv (deriv (fun s ↦ -deriv (frankGen γ) s)) t
    have hev : deriv (fun s ↦ -deriv (frankGen γ) s) =ᶠ[𝓝 t]
        fun s ↦ -deriv (deriv (frankGen γ)) s :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hneg_deriv s hs
    rw [hev.deriv_eq, ((hasDerivAt_deriv2_frankGen ht).fun_neg).deriv]
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    have hprod_le : Real.exp (-t) * (Real.exp (-γ) - 1) ≤ 1 := by nlinarith [Real.exp_pos (-t)]
    have hrew : -((1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) *
          (1 - Real.exp (-t) * (Real.exp (-γ) - 1)) /
          (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) ^ 3) =
        (-(1 / γ)) * (Real.exp (-t) * (Real.exp (-γ) - 1)) *
          (1 - Real.exp (-t) * (Real.exp (-γ) - 1)) /
          (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) ^ 3 := by ring
    rw [hrew]
    exact div_nonneg (mul_nonneg (mul_nonneg hpos_fac.le
      (mul_nonneg (Real.exp_pos (-t)).le hc_pos.le)) (sub_nonneg.mpr hprod_le))
      (pow_nonneg (frankInner_pos ht.le).le 3)
  rw [isDMonotoneOn_iff]
  refine ⟨by norm_num, fun i hi ↦ ?_, fun i hi t ht ↦ ?_, ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; simpa only [iteratedDeriv_zero] using hdiff
  · have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · simpa only [pow_zero, one_mul, iteratedDeriv_zero] using (frankGen_pos hγ.ne ht.le).le
    · rw [pow_one, iteratedDeriv_one, deriv_frankGen_Ioi γ ht]
      have hrew : (-1 : ℝ) * ((1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
            (Real.exp (-t) * (Real.exp (-γ) - 1) + 1)) =
          (-(1 / γ)) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
            (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) := by ring
      rw [hrew]
      exact div_nonneg (mul_nonneg hpos_fac.le (mul_nonneg (Real.exp_pos (-t)).le hc_pos.le))
        (frankInner_pos ht.le).le
  · simpa only [show 3 - 2 = 1 by rfl, pow_one, neg_one_mul, iteratedDeriv_one] using hneg_anti
  · simpa only [show 3 - 2 = 1 by rfl, pow_one, neg_one_mul, iteratedDeriv_one] using hneg_conv

/-- For every `-log 2 ≤ γ < 0`, `frankGen γ` is a `3`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_three_frankGen {γ : ℝ} (hγ : γ < 0) (hγ_ge : -Real.log 2 ≤ γ) :
    IsArchimedeanGenerator 3 (frankGen γ) :=
  isArchimedeanGenerator_iff.mpr ⟨continuousOn_frankGen γ, frankGen_zero hγ.ne,
    tendsto_frankGen_atTop γ, isDMonotoneOn_three_frankGen hγ hγ_ge⟩

/-! ### 5. Super-Additivity and Multivariate Concordance Ordering -/

private lemma hasDerivAt_frankBernoulli {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ z / (1 - Real.exp (-z)))
      (Real.exp (-x) * (Real.exp x - 1 - x) / (1 - Real.exp (-x)) ^ 2) x := by
  have hden_ne : 1 - Real.exp (-x) ≠ 0 := one_sub_exp_ne_zero (neg_ne_zero.mpr hx)
  have hexp : HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (-z)) (Real.exp (-x)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_exp_neg x) using 1
    ring
  have hdiv : HasDerivAt (fun z : ℝ ↦ z / (1 - Real.exp (-z)))
      ((1 * (1 - Real.exp (-x)) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x :=
    (hasDerivAt_id x).div hexp hden_ne
  convert hdiv using 1
  have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  congr 1
  linear_combination hmul

private lemma frankBernoulli_mono_on_sign {S : Set ℝ} (hconv : Convex ℝ S)
    (hopen : IsOpen S) (hne : ∀ z ∈ S, z ≠ 0) :
    MonotoneOn (fun z : ℝ ↦ z / (1 - Real.exp (-z))) S := by
  refine monotoneOn_of_deriv_nonneg hconv
    (fun z hz ↦ (hasDerivAt_frankBernoulli (hne z hz)).continuousAt.continuousWithinAt)
    (by
      rw [hopen.interior_eq]
      exact fun z hz ↦ (hasDerivAt_frankBernoulli (hne z hz)).differentiableAt
        |>.differentiableWithinAt) ?_
  rw [hopen.interior_eq]
  intro z hz
  rw [(hasDerivAt_frankBernoulli (hne z hz)).deriv]
  exact div_nonneg (mul_nonneg (Real.exp_pos (-z)).le (by linarith [Real.add_one_le_exp z]))
    (sq_nonneg _)

private lemma frankBernoulli_mono_of_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    x / (1 - Real.exp (-x)) ≤ y / (1 - Real.exp (-y)) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · rcases hy.lt_or_gt with hy_neg | hy_pos
    · exact frankBernoulli_mono_on_sign (convex_Iio 0) isOpen_Iio
        (fun _ hz ↦ (Set.mem_Iio.mp hz).ne) hx_neg hy_neg hlt.le
    · have h1 : x / (1 - Real.exp (-x)) < 1 := by
        rw [div_lt_one_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hx_neg)))]
        linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx)]
      have h2 : 1 < y / (1 - Real.exp (-y)) := by
        rw [one_lt_div (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy_pos)))]
        linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hy)]
      exact (h1.trans h2).le
  · exact frankBernoulli_mono_on_sign (convex_Ioi 0) isOpen_Ioi
      (fun _ hz ↦ (Set.mem_Ioi.mp hz).ne') hx_pos (hx_pos.trans hlt) hlt.le

private lemma hasDerivAt_frankInvExpr {γ u : ℝ} (hγ : γ ≠ 0) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦ -Real.log ((Real.exp (-γ * v) - 1) / (Real.exp (-γ) - 1)))
      (γ / (1 - Real.exp (γ * u))) u := by
  have hden_ne : Real.exp (-γ) - 1 ≠ 0 := exp_sub_one_ne_zero (neg_ne_zero.mpr hγ)
  have hnum_ne : Real.exp (-γ * u) - 1 ≠ 0 :=
    exp_sub_one_ne_zero (mul_ne_zero (neg_ne_zero.mpr hγ) hu.ne')
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-γ * v)) (-γ * Real.exp (-γ * u)) u := by
    have hlin : HasDerivAt (fun v : ℝ ↦ -γ * v) (-γ) u := by
      simpa using (hasDerivAt_id u).const_mul (-γ)
    convert hlin.exp using 1; ring
  have hq : HasDerivAt (fun v : ℝ ↦ (Real.exp (-γ * v) - 1) / (Real.exp (-γ) - 1))
      ((-γ * Real.exp (-γ * u)) / (Real.exp (-γ) - 1)) u :=
    (hexp.sub_const 1).div_const (Real.exp (-γ) - 1)
  have hlog := (hq.log (div_ne_zero hnum_ne hden_ne)).fun_neg
  have hmul : Real.exp (-(γ * u)) * Real.exp (γ * u) = 1 := by rw [← Real.exp_add]; simp
  have hden2 : 1 - Real.exp (γ * u) ≠ 0 := one_sub_exp_ne_zero (mul_ne_zero hγ hu.ne')
  convert hlog using 1
  rw [show -γ * u = -(γ * u) by ring] at hnum_ne ⊢
  rw [div_div_div_cancel_right₀ hden_ne, ← neg_div, neg_mul, neg_neg,
    div_eq_div_iff hden2 hnum_ne]
  linear_combination γ * hmul

/-- For every `γ > 0`, `archimedeanInv (frankGen γ) ∘ expLaplaceGen` is super-additive on
`[0, ∞)`. -/
theorem isSuperadditiveOnIci_archimedeanInv_frankGen_comp_expLaplaceGen {γ : ℝ} (hγ : 0 < γ) :
    IsSuperadditiveOnIci (archimedeanInv (frankGen γ) ∘ expLaplaceGen) := by
  have hgen := isArchimedeanGenerator_frankGen (d := 2) le_rfl hγ
  let g : ℝ → ℝ := archimedeanInv (frankGen γ) ∘ expLaplaceGen
  have hg0 : g 0 = 0 := by simp [g, expLaplaceGen_apply, archimedeanInv_one hgen]
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hmaps : MapsTo expLaplaceGen (Set.Ici 0) (Set.Ioc 0 1) := fun t ht ↦ by
      rw [Set.mem_Ioc, expLaplaceGen_apply]
      exact ⟨Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ici.mp ht))⟩
    exact (continuousOn_archimedeanInv hgen).comp
      (isStrictLaplaceGenerator_expLaplaceGen.continuousOn) hmaps
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (γ * Real.exp (-t) / (Real.exp (γ * Real.exp (-t)) - 1)) t := fun t ht ↦ by
    have hu_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hinv_d : HasDerivAt
        (fun v : ℝ ↦ -Real.log ((Real.exp (-γ * v) - 1) / (Real.exp (-γ) - 1)))
        (γ / (1 - Real.exp (γ * Real.exp (-t)))) (expLaplaceGen t) := by
      simpa [expLaplaceGen_apply] using hasDerivAt_frankInvExpr hγ.ne' hu_pos
    have hexp_d : HasDerivAt expLaplaceGen (-Real.exp (-t)) t :=
      (hasDerivAt_exp_neg t).congr_of_eventuallyEq (Eventually.of_forall expLaplaceGen_apply)
    have hcomp0 := hinv_d.comp t hexp_d
    change HasDerivAt
      (fun s : ℝ ↦ -Real.log ((Real.exp (-γ * expLaplaceGen s) - 1) / (Real.exp (-γ) - 1)))
      ((γ / (1 - Real.exp (γ * Real.exp (-t)))) * (-Real.exp (-t))) t at hcomp0
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ -Real.log ((Real.exp (-γ * expLaplaceGen s) - 1) / (Real.exp (-γ) - 1)))
        (γ * Real.exp (-t) / (Real.exp (γ * Real.exp (-t)) - 1)) t := by
      convert hcomp0 using 1
      have hne := one_sub_exp_ne_zero (mul_ne_zero hγ.ne' hu_pos.ne')
      have hne' := exp_sub_one_ne_zero (mul_ne_zero hγ.ne' hu_pos.ne')
      field_simp [hne, hne']; ring
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hs_mem : expLaplaceGen s ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [Set.mem_Ioc, expLaplaceGen_apply]
      exact ⟨Real.exp_pos (-s), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)⟩
    exact archimedeanInv_frankGen hγ.ne' hgen hs_mem
  have hconv : ConvexOn ℝ (Set.Ici 0) g := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hg_cont
      (by
        rw [interior_Ici]
        exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro s hs t ht hst
    rw [(hg_deriv s hs).deriv, (hg_deriv t ht).deriv]
    set a : ℝ := γ * Real.exp (-t)
    set b : ℝ := γ * Real.exp (-s)
    have ha_pos : 0 < a := mul_pos hγ (Real.exp_pos (-t))
    have hb_pos : 0 < b := mul_pos hγ (Real.exp_pos (-s))
    have hab : a ≤ b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hst)) hγ.le
    have hber := frankBernoulli_mono_of_ne_zero (neg_ne_zero.mpr hb_pos.ne')
      (neg_ne_zero.mpr ha_pos.ne') (neg_le_neg hab)
    have hrew (x : ℝ) (hx : 0 < x) : -x / (1 - Real.exp (- -x)) = x / (Real.exp x - 1) := by
      rw [neg_neg]
      have h1 := one_sub_exp_ne_zero hx.ne'
      have h2 := exp_sub_one_ne_zero hx.ne'
      field_simp [h1, h2]; ring
    rwa [hrew b hb_pos, hrew a ha_pos] at hber
  exact isSuperadditiveOnIci_of_convexOn hconv hg0.le

/-- For nonzero parameters `γ₁ ≤ γ₂` such that `frankGen γ₁` and `frankGen γ₂` are Archimedean
generators of orders `d₁` and `d₂`, the composite `archimedeanInv (frankGen γ₂) ∘ frankGen γ₁` is
super-additive on `[0, ∞)`. -/
theorem isSuperadditiveOnIci_archimedeanInv_frankGen_comp_frankGen {d₁ d₂ : ℕ} {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₁₂ : γ₁ ≤ γ₂)
    (hgen₁ : IsArchimedeanGenerator d₁ (frankGen γ₁))
    (hgen₂ : IsArchimedeanGenerator d₂ (frankGen γ₂)) :
    IsSuperadditiveOnIci (archimedeanInv (frankGen γ₂) ∘ frankGen γ₁) := by
  let g : ℝ → ℝ := archimedeanInv (frankGen γ₂) ∘ frankGen γ₁
  have hg0 : g 0 = 0 := by
    change archimedeanInv (frankGen γ₂) (frankGen γ₁ 0) = 0
    rw [frankGen_zero hγ₁, archimedeanInv_one hgen₂]
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hmaps : MapsTo (frankGen γ₁) (Set.Ici 0) (Set.Ioc 0 1) := fun t ht ↦
      ⟨frankGen_pos hγ₁ (Set.mem_Ici.mp ht), hgen₁.apply_le_one (Set.mem_Ici.mp ht)⟩
    exact (continuousOn_archimedeanInv hgen₂).comp hgen₁.continuousOn hmaps
  let f : ℝ → ℝ := fun u ↦ (γ₂ / γ₁) * ((1 - Real.exp (γ₁ * u)) / (1 - Real.exp (γ₂ * u)))
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f (frankGen γ₁ t)) t := fun t ht ↦ by
    have hu_pos : 0 < frankGen γ₁ t := frankGen_pos hγ₁ ht.le
    have hu_lt : frankGen γ₁ t < 1 := by
      have h := hgen₁.lt_of_lt_of_pos le_rfl ht (by rw [hgen₁.map_zero]; exact zero_lt_one)
      rwa [hgen₁.map_zero] at h
    have hinv_d := hasDerivAt_frankInvExpr hγ₂ hu_pos
    have hgen_d := hasDerivAt_frankGen_Ioi γ₁ ht
    have hderiv_val : deriv (frankGen γ₁) t = (1 / γ₁) * (1 - Real.exp (γ₁ * frankGen γ₁ t)) := by
      have ht_eq := archimedeanInv_apply_self hgen₁ ht.le hu_pos
      have h := deriv_frankGen_archimedeanInv hγ₁ hgen₁ ⟨hu_pos, hu_lt⟩
      rwa [ht_eq] at h
    have hgen_d' : HasDerivAt (frankGen γ₁)
        ((1 / γ₁) * (1 - Real.exp (γ₁ * frankGen γ₁ t))) t := by
      rw [← hderiv_val]; exact hgen_d.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ -Real.log ((Real.exp (-γ₂ * frankGen γ₁ s) - 1) / (Real.exp (-γ₂) - 1)))
        (f (frankGen γ₁ t)) t := by
      change HasDerivAt
        ((fun v : ℝ ↦ -Real.log ((Real.exp (-γ₂ * v) - 1) / (Real.exp (-γ₂) - 1))) ∘ frankGen γ₁)
        ((γ₂ / γ₁) * ((1 - Real.exp (γ₁ * frankGen γ₁ t)) /
          (1 - Real.exp (γ₂ * frankGen γ₁ t)))) t
      convert hinv_d.comp t hgen_d' using 1; ring
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact archimedeanInv_frankGen hγ₂ hgen₂ ⟨frankGen_pos hγ₁ hs.le, hgen₁.apply_le_one hs.le⟩
  have hf_anti : AntitoneOn f (Set.Ioi 0) := by
    have hden_ne : ∀ u ∈ Set.Ioi (0 : ℝ), 1 - Real.exp (γ₂ * u) ≠ 0 := fun u hu ↦
      one_sub_exp_ne_zero (mul_ne_zero hγ₂ (Set.mem_Ioi.mp hu).ne')
    have hlin_sub (c u : ℝ) :
        HasDerivAt (fun v : ℝ ↦ 1 - Real.exp (c * v)) (-c * Real.exp (c * u)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ c * v) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      convert (hasDerivAt_const u (1 : ℝ)).fun_sub hlin.exp using 1; ring
    have hf_hasDeriv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivAt f
          ((γ₂ / γ₁) *
            ((-γ₁ * Real.exp (γ₁ * u) * (1 - Real.exp (γ₂ * u)) +
              (1 - Real.exp (γ₁ * u)) * (γ₂ * Real.exp (γ₂ * u))) /
              (1 - Real.exp (γ₂ * u)) ^ 2)) u := fun u hu ↦ by
      convert ((hlin_sub γ₁ u).div (hlin_sub γ₂ u) (hden_ne u hu)).const_mul (γ₂ / γ₁) using 1
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun u hu ↦ (hf_hasDeriv u hu).continuousAt.continuousWithinAt)
      (by
        rw [interior_Ioi]
        exact fun u hu ↦ (hf_hasDeriv u hu).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioi]; intro u hu
    rw [(hf_hasDeriv u hu).deriv]
    have hu_pos : 0 < u := hu
    have hdiv_pos (c : ℝ) (hc : c ≠ 0) : 0 < (1 - Real.exp (c * u)) / (-c) := by
      rcases hc.lt_or_gt with h | h
      · exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) (neg_pos.mpr h)
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
          (neg_lt_zero.mpr h)
    have hf_pos : 0 < f u := by
      dsimp only [f]
      have heq : (γ₂ / γ₁) * ((1 - Real.exp (γ₁ * u)) / (1 - Real.exp (γ₂ * u))) =
          ((1 - Real.exp (γ₁ * u)) / (-γ₁)) / ((1 - Real.exp (γ₂ * u)) / (-γ₂)) := by
        field_simp [hγ₁, hγ₂, hden_ne u hu]
      rw [heq]; exact div_pos (hdiv_pos γ₁ hγ₁) (hdiv_pos γ₂ hγ₂)
    have hber : γ₁ * u / (1 - Real.exp (-(γ₁ * u))) ≤ γ₂ * u / (1 - Real.exp (-(γ₂ * u))) :=
      frankBernoulli_mono_of_ne_zero (mul_ne_zero hγ₁ hu_pos.ne') (mul_ne_zero hγ₂ hu_pos.ne')
        (mul_le_mul_of_nonneg_right hγ₁₂ hu_pos.le)
    have hber_rew (x : ℝ) (hx : x ≠ 0) :
        x / (1 - Real.exp (-x)) = -(x * Real.exp x) / (1 - Real.exp x) := by
      have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      rw [div_eq_div_iff (one_sub_exp_ne_zero (neg_ne_zero.mpr hx)) (one_sub_exp_ne_zero hx)]
      linear_combination -x * hmul
    have hnum_ne1 := one_sub_exp_ne_zero (mul_ne_zero hγ₁ hu_pos.ne')
    have hlogderiv :
        (γ₂ / γ₁) *
          ((-γ₁ * Real.exp (γ₁ * u) * (1 - Real.exp (γ₂ * u)) +
            (1 - Real.exp (γ₁ * u)) * (γ₂ * Real.exp (γ₂ * u))) /
            (1 - Real.exp (γ₂ * u)) ^ 2) =
        (f u / u) * (γ₁ * u / (1 - Real.exp (-(γ₁ * u))) -
          γ₂ * u / (1 - Real.exp (-(γ₂ * u)))) := by
      rw [hber_rew (γ₁ * u) (mul_ne_zero hγ₁ hu_pos.ne'),
        hber_rew (γ₂ * u) (mul_ne_zero hγ₂ hu_pos.ne')]
      dsimp only [f]
      field_simp [hγ₁, hγ₂, hu_pos.ne', hden_ne u hu, hnum_ne1]; ring
    rw [hlogderiv]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hf_pos.le hu_pos.le) (sub_nonpos.mpr hber)
  have hconv : ConvexOn ℝ (Set.Ici 0) g := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hg_cont
      (by
        rw [interior_Ici]
        exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro s hs t ht hst
    rw [(hg_deriv s hs).deriv, (hg_deriv t ht).deriv]
    exact hf_anti (frankGen_pos hγ₁ ht.le) (frankGen_pos hγ₁ hs.le)
      (hgen₁.antitoneOn_Ici hs.le ht.le hst)
  exact isSuperadditiveOnIci_of_convexOn hconv hg0.le

/-- For every `d ≥ 2` and `γ > 0`, the `d`-dimensional independence copula lies below the
`d`-dimensional Frank copula in the concordance order. -/
theorem MultivariateCopula.ofArchimedean_expLaplaceGen_le_frankGen {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ : 0 < γ) :
    MultivariateCopula.ofArchimedean d expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hd) ≤
      MultivariateCopula.ofArchimedean d (frankGen γ) (isArchimedeanGenerator_frankGen hd hγ) :=
  MultivariateCopula.ofArchimedean_le_of_superadditive
    (isArchimedeanGenerator_expLaplaceGen hd) (isArchimedeanGenerator_frankGen hd hγ)
    (isSuperadditiveOnIci_archimedeanInv_frankGen_comp_expLaplaceGen hγ)

/-- Parameter monotonicity in the concordance order for `d`-dimensional Frank copulas:
for all nonzero `γ₁ ≤ γ₂` generating `d`-dimensional Frank copulas,
`ofArchimedean d (frankGen γ₁) hgen₁ ≤ ofArchimedean d (frankGen γ₂) hgen₂`. -/
theorem MultivariateCopula.ofArchimedean_frankGen_le_of_le {d : ℕ} {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₁₂ : γ₁ ≤ γ₂)
    (hgen₁ : IsArchimedeanGenerator d (frankGen γ₁))
    (hgen₂ : IsArchimedeanGenerator d (frankGen γ₂)) :
    MultivariateCopula.ofArchimedean d (frankGen γ₁) hgen₁ ≤
      MultivariateCopula.ofArchimedean d (frankGen γ₂) hgen₂ :=
  MultivariateCopula.ofArchimedean_le_of_superadditive hgen₁ hgen₂
    (isSuperadditiveOnIci_archimedeanInv_frankGen_comp_frankGen hγ₁ hγ₂ hγ₁₂ hgen₁ hgen₂)

end ProbabilityTheory
