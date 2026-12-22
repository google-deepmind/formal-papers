module

public import PaperLib.Probability.Copula.Archimedean.Multivariate

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CompletelyMonotone.Limits

/-!
# The Multivariate Ali–Mikhail–Haq Archimedean Generator Family

This module develops the multivariate Ali–Mikhail–Haq (AMH) Archimedean copula generator family
`amhGen γ t = (1 - γ) / (exp t - γ)` for `γ < 1`: boundary values, continuity on `[0, ∞)`, decay at
infinity, complete monotonicity on `(0, ∞)` for `0 ≤ γ < 1` via geometric-series expansion in
exponentials `exp (-(k + 1) t)` and pointwise closure of complete monotonicity, finite-order
`2`-monotonicity for all `γ ∈ (-1, 1)` and `3`-monotonicity for `γ ∈ (-1, 1)` with
`0 ≤ 1 + 4 * γ + γ ^ 2`, closed-form generalized inverse and first derivatives for all
`γ ∈ (-1, 1)`, and direct algebraic super-additivity of composite generators yielding multivariate
concordance ordering.

## Main declarations

* `ProbabilityTheory.amhGen`, `ProbabilityTheory.amhGen_def`, `ProbabilityTheory.amhGen_apply`,
  `ProbabilityTheory.amhGen_zero`, `ProbabilityTheory.continuousOn_amhGen`,
  `ProbabilityTheory.tendsto_amhGen_atTop`: definition and boundary/regularity properties of the
  Ali–Mikhail–Haq generator for `γ < 1`.
* `ProbabilityTheory.isContinuousCompletelyMonotoneOnIoi_amhGen`,
  `ProbabilityTheory.isDMonotoneOn_amhGen`,
  `ProbabilityTheory.isArchimedeanGenerator_amhGen`: complete monotonicity and arbitrary-order
  `d`-dimensional Archimedean generation for `0 ≤ γ < 1`.
* `ProbabilityTheory.isDMonotoneOn_two_amhGen`,
  `ProbabilityTheory.isArchimedeanGenerator_two_amhGen`,
  `ProbabilityTheory.isDMonotoneOn_three_amhGen`,
  `ProbabilityTheory.isArchimedeanGenerator_three_amhGen`: finite-order `2`- and `3`-monotone
  generation for `γ ∈ (-1, 1)` and `0 ≤ 1 + 4 * γ + γ ^ 2`.
* `ProbabilityTheory.archimedeanInv_amhGen`, `ProbabilityTheory.hasDerivAt_amhGen`,
  `ProbabilityTheory.deriv_amhGen`, `ProbabilityTheory.deriv_amhGen_archimedeanInv`,
  `ProbabilityTheory.neg_amhGen_div_deriv`: explicit inverse, first derivative, derivative at the
  inverse, and negative log-derivative ratio.
* `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_amhGen_comp_expLaplaceGen`,
  `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_amhGen_comp_amhGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_expLaplaceGen_le_amhGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_amhGen_le_of_le`: algebraic super-additivity
  of composite generators and multivariate concordance ordering.

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Definition, Continuity, and Boundary Behavior -/

/-- The **Ali–Mikhail–Haq Archimedean generator** `ψ_{AMH,γ}(t) = (1 - γ) / (exp t - γ)` for
parameter `γ < 1`. -/
def amhGen (γ t : ℝ) : ℝ := (1 - γ) / (Real.exp t - γ)

/-- Definitional unfolding of `amhGen`. -/
theorem amhGen_def (γ : ℝ) : amhGen γ = fun t ↦ (1 - γ) / (Real.exp t - γ) := (rfl)

/-- Pointwise evaluation of `amhGen`. -/
@[simp, grind =]
theorem amhGen_apply (γ t : ℝ) : amhGen γ t = (1 - γ) / (Real.exp t - γ) := (rfl)

private lemma amhDen_pos {γ t : ℝ} (hγ : γ < 1) (ht : 0 ≤ t) : 0 < Real.exp t - γ := by
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht
  linarith

private lemma amhGen_pos {γ t : ℝ} (hγ : γ < 1) (ht : 0 ≤ t) : 0 < amhGen γ t :=
  div_pos (sub_pos.mpr hγ) (amhDen_pos hγ ht)

/-- Boundary normalization `amhGen γ 0 = 1` for every `γ < 1`. -/
theorem amhGen_zero {γ : ℝ} (hγ : γ < 1) : amhGen γ 0 = 1 := by
  rw [amhGen_apply, Real.exp_zero, div_self (sub_pos.mpr hγ).ne']

/-- Continuity of `amhGen γ` on `[0, ∞)` for every `γ < 1`. -/
theorem continuousOn_amhGen {γ : ℝ} (hγ : γ < 1) : ContinuousOn (amhGen γ) (Set.Ici 0) := by
  rw [amhGen_def]
  exact continuousOn_const.div (Real.continuous_exp.continuousOn.sub continuousOn_const)
    fun t ht ↦ (amhDen_pos hγ (Set.mem_Ici.mp ht)).ne'

/-- Decay `amhGen γ t → 0` as `t → ∞` for every `γ : ℝ`. -/
theorem tendsto_amhGen_atTop (γ : ℝ) : Tendsto (amhGen γ) atTop (𝓝 0) := by
  rw [amhGen_def]
  have hden : Tendsto (fun t : ℝ ↦ Real.exp t - γ) atTop atTop :=
    tendsto_atTop_add_const_right _ (-γ) Real.tendsto_exp_atTop
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (1 - γ)

/-! ### 2. Complete Monotonicity for `0 ≤ γ < 1` -/

/-- For every `0 ≤ γ < 1`, `amhGen γ` is continuous on `[0, ∞)` and completely monotone on
`(0, ∞)` via its geometric series expansion in exponentials `exp (-(k + 1) t)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_amhGen {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (amhGen γ) := by
  let F : ℕ → ℝ → ℝ := fun N t ↦
    (1 - γ) * ∑ k ∈ Finset.range N, γ ^ k * Real.exp (-(((k : ℝ) + 1) * t))
  have hF_cm : ∀ N : ℕ, TauCeti.IsCompletelyMonotoneOnIoi (F N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range N,
        TauCeti.IsCompletelyMonotone
          (fun t : ℝ ↦ γ ^ k * Real.exp (-(((k : ℝ) + 1) * t))) := fun k _ ↦ by
      have hc : 0 ≤ γ ^ k := pow_nonneg hγ0 k
      have hbase : TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ Real.exp (-((k : ℝ) + 1) * t)) :=
        TauCeti.isCompletelyMonotone_exp_neg_mul (by positivity)
      exact (hbase.smul hc).congr fun t _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        congr 2; ring
    have hsum : TauCeti.IsCompletelyMonotone
        (fun t : ℝ ↦ ∑ k ∈ Finset.range N, γ ^ k * Real.exp (-(((k : ℝ) + 1) * t))) :=
      TauCeti.IsCompletelyMonotone.sum hterm
    exact ((hsum.smul (sub_nonneg.mpr hγ1.le)).congr fun t _ ↦ by
      simp [F, Pi.smul_apply, smul_eq_mul]).isCompletelyMonotoneOnIoi
  refine TauCeti.isContinuousCompletelyMonotoneOnIoi_of_tendsto (L := atTop) (F := F)
    (Eventually.of_forall hF_cm) (fun t ht ↦ ?_)
    ((continuousOn_amhGen hγ1).continuousWithinAt (Set.mem_Ici.mpr le_rfl))
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have he_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hr_nn : 0 ≤ γ * Real.exp (-t) := mul_nonneg hγ0 he_pos.le
  have hr_lt : γ * Real.exp (-t) < 1 := by nlinarith
  have hgeom := hasSum_geometric_of_lt_one hr_nn hr_lt
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (γ * Real.exp (-t)) ^ k) atTop
      (𝓝 (1 - γ * Real.exp (-t))⁻¹) := hgeom.tendsto_sum_nat
  have htend' : Tendsto
      (fun N : ℕ ↦ (1 - γ) * (Real.exp (-t) * ∑ k ∈ Finset.range N, (γ * Real.exp (-t)) ^ k))
      atTop (𝓝 ((1 - γ) * (Real.exp (-t) * (1 - γ * Real.exp (-t))⁻¹))) :=
    (htend.const_mul (Real.exp (-t))).const_mul (1 - γ)
  have hsum_eq : ∀ N : ℕ,
      (1 - γ) * (Real.exp (-t) * ∑ k ∈ Finset.range N, (γ * Real.exp (-t)) ^ k) = F N t :=
    fun N ↦ by
      dsimp only [F]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← Real.exp_natCast_mul]
      have hexp : Real.exp (-t) * Real.exp ((k : ℝ) * (-t)) = Real.exp (-(((k : ℝ) + 1) * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-t) * (γ ^ k * Real.exp ((k : ℝ) * (-t)))
          = γ ^ k * (Real.exp (-t) * Real.exp ((k : ℝ) * (-t))) := by ring
        _ = γ ^ k * Real.exp (-(((k : ℝ) + 1) * t)) := by rw [hexp]
  have hlim_eq : (1 - γ) * (Real.exp (-t) * (1 - γ * Real.exp (-t))⁻¹) = amhGen γ t := by
    rw [amhGen_apply]
    have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hden1 : Real.exp t - γ ≠ 0 := (amhDen_pos hγ1 ht.le).ne'
    have hden2 : 1 - γ * Real.exp (-t) ≠ 0 := (sub_pos.mpr hr_lt).ne'
    field_simp [hden1, hden2]
    linear_combination hmul
  simpa only [hsum_eq, hlim_eq] using htend'

/-- For every `d ≥ 2` and `0 ≤ γ < 1`, `amhGen γ` is `d`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_amhGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsDMonotoneOn d (Set.Ioi 0) (amhGen γ) :=
  isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi hd
    (isContinuousCompletelyMonotoneOnIoi_amhGen hγ0 hγ1).isCompletelyMonotoneOnIoi

/-- For every `d ≥ 2` and `0 ≤ γ < 1`, `amhGen γ` is a `d`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_amhGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsArchimedeanGenerator d (amhGen γ) :=
  isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi hd (amhGen_zero hγ1)
    (tendsto_amhGen_atTop γ) (isContinuousCompletelyMonotoneOnIoi_amhGen hγ0 hγ1)

/-! ### 3. Explicit Derivatives and Generalized Inverse -/

/-- First derivative of `amhGen γ` at `t > 0` for every `γ < 1`:
`ψ_{AMH,γ}'(t) = -(1 - γ) * exp t / (exp t - γ) ^ 2`. -/
theorem hasDerivAt_amhGen {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    HasDerivAt (amhGen γ) (-(1 - γ) * Real.exp t / (Real.exp t - γ) ^ 2) t := by
  have hden : Real.exp t - γ ≠ 0 := (amhDen_pos hγ ht.le).ne'
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s - γ) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const γ
  rw [amhGen_def]
  convert (hasDerivAt_const t (1 - γ)).div hd hden using 1
  ring

/-- Explicit `deriv` formula for `amhGen γ` at `t > 0` for every `γ < 1`. -/
theorem deriv_amhGen {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    deriv (amhGen γ) t = -(1 - γ) * Real.exp t / (Real.exp t - γ) ^ 2 :=
  (hasDerivAt_amhGen hγ ht).deriv

private lemma hasDerivAt_deriv_amhGen {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    HasDerivAt (deriv (amhGen γ))
      ((1 - γ) * Real.exp t * (Real.exp t + γ) / (Real.exp t - γ) ^ 3) t := by
  have hden : Real.exp t - γ ≠ 0 := (amhDen_pos hγ ht.le).ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ -(1 - γ) * Real.exp s) (-(1 - γ) * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul (-(1 - γ))
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp s - γ) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const γ
  have hden2 : HasDerivAt (fun s : ℝ ↦ (Real.exp s - γ) ^ 2)
      (2 * (Real.exp t - γ) * Real.exp t) t := by
    convert hd1.fun_pow 2 using 1
    ring
  have hquot : HasDerivAt (fun s : ℝ ↦ -(1 - γ) * Real.exp s / (Real.exp s - γ) ^ 2)
      ((1 - γ) * Real.exp t * (Real.exp t + γ) / (Real.exp t - γ) ^ 3) t := by
    convert hnum.div hden2 (pow_ne_zero 2 hden) using 1
    field_simp [hden]
    ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact deriv_amhGen hγ hs

private lemma deriv_deriv_amhGen {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    deriv (deriv (amhGen γ)) t =
      (1 - γ) * Real.exp t * (Real.exp t + γ) / (Real.exp t - γ) ^ 3 :=
  (hasDerivAt_deriv_amhGen hγ ht).deriv

private lemma hasDerivAt_deriv2_amhGen {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    HasDerivAt (deriv (deriv (amhGen γ)))
      (-(1 - γ) * Real.exp t * (Real.exp t ^ 2 + 4 * γ * Real.exp t + γ ^ 2) /
        (Real.exp t - γ) ^ 4) t := by
  have hden : Real.exp t - γ ≠ 0 := (amhDen_pos hγ ht.le).ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ (1 - γ) * Real.exp s * (Real.exp s + γ))
      ((1 - γ) * Real.exp t * (2 * Real.exp t + γ)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 - γ) * Real.exp s) ((1 - γ) * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul (1 - γ)
    have hb : HasDerivAt (fun s : ℝ ↦ Real.exp s + γ) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).add_const γ
    convert ha.mul hb using 1
    ring
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp s - γ) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const γ
  have hden3 : HasDerivAt (fun s : ℝ ↦ (Real.exp s - γ) ^ 3)
      (3 * (Real.exp t - γ) ^ 2 * Real.exp t) t := by
    convert hd1.fun_pow 3 using 1
  have hquot : HasDerivAt
      (fun s : ℝ ↦ (1 - γ) * Real.exp s * (Real.exp s + γ) / (Real.exp s - γ) ^ 3)
      (-(1 - γ) * Real.exp t * (Real.exp t ^ 2 + 4 * γ * Real.exp t + γ ^ 2) /
        (Real.exp t - γ) ^ 4) t := by
    convert hnum.div hden3 (pow_ne_zero 3 hden) using 1
    field_simp [hden]
    ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact deriv_deriv_amhGen hγ hs

/-- Closed-form generalized inverse of `amhGen γ` on `(0, 1]` for every `γ ∈ (-1, 1)` such that
`amhGen γ` is a `d`-dimensional Archimedean generator. -/
theorem archimedeanInv_amhGen {d : ℕ} {γ u : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1)
    (hgen : IsArchimedeanGenerator d (amhGen γ)) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    archimedeanInv (amhGen γ) u = Real.log ((1 - γ * (1 - u)) / u) := by
  have hnum_ge : u ≤ 1 - γ * (1 - u) := by nlinarith [hγ.2, hu.2]
  have hratio_ge : 1 ≤ (1 - γ * (1 - u)) / u := (one_le_div hu.1).mpr hnum_ge
  have hratio_pos : 0 < (1 - γ * (1 - u)) / u := zero_lt_one.trans_le hratio_ge
  have ht_nn : 0 ≤ Real.log ((1 - γ * (1 - u)) / u) := Real.log_nonneg hratio_ge
  have heval : amhGen γ (Real.log ((1 - γ * (1 - u)) / u)) = u := by
    rw [amhGen_apply, Real.exp_log hratio_pos]
    have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
    have hsub : (1 - γ * (1 - u)) / u - γ = (1 - γ) / u := by
      field_simp [hu.1.ne']; ring
    rw [hsub]
    field_simp [hu.1.ne', h1g]
  conv_lhs => rw [← heval]
  exact archimedeanInv_apply_self hgen ht_nn (heval.symm ▸ hu.1)

/-- Derivative of `amhGen γ` evaluated at its generalized inverse `archimedeanInv (amhGen γ) u`
for `u ∈ (0, 1)` and `γ ∈ (-1, 1)`:
`ψ_{AMH,γ}'(ψ_{AMH,γ}^{-1}(u)) = -(u * (1 - γ + γ * u) / (1 - γ))`. -/
theorem deriv_amhGen_archimedeanInv {d : ℕ} {γ u : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1)
    (hgen : IsArchimedeanGenerator d (amhGen γ)) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (amhGen γ) (archimedeanInv (amhGen γ) u) = -(u * (1 - γ + γ * u) / (1 - γ)) := by
  have ht_pos : 0 < archimedeanInv (amhGen γ) u := archimedeanInv_pos hgen hu
  rw [deriv_amhGen hγ.2 ht_pos, archimedeanInv_amhGen hγ hgen ⟨hu.1, hu.2.le⟩]
  have hratio_pos : 0 < (1 - γ * (1 - u)) / u := by
    have hnum : 0 < 1 - γ * (1 - u) := by nlinarith [hγ.2, hu.1, hu.2]
    exact div_pos hnum hu.1
  rw [Real.exp_log hratio_pos]
  have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
  have hsub : (1 - γ * (1 - u)) / u - γ = (1 - γ) / u := by
    field_simp [hu.1.ne']; ring
  rw [hsub]
  field_simp [hu.1.ne', h1g]
  ring

/-- Explicit ratio `-amhGen γ t / deriv (amhGen γ) t = 1 - γ * exp (-t)` at `t > 0` for `γ < 1`. -/
theorem neg_amhGen_div_deriv {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    -amhGen γ t / deriv (amhGen γ) t = 1 - γ * Real.exp (-t) := by
  rw [amhGen_apply, deriv_amhGen hγ ht]
  have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ).ne'
  have hden : Real.exp t - γ ≠ 0 := (amhDen_pos hγ ht.le).ne'
  have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  field_simp [h1g, hden, hexp_ne]
  linear_combination γ * hmul

/-! ### 4. General and Negative Parameters `γ ∈ (-1, 1)` (`2`- and `3`-Monotonicity) -/

/-- For every `γ ∈ (-1, 1)`, `amhGen γ` is `2`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_two_amhGen {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsDMonotoneOn 2 (Set.Ioi 0) (amhGen γ) := by
  have hdiff : DifferentiableOn ℝ (amhGen γ) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_amhGen hγ.2 ht).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (amhGen γ)) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_deriv_amhGen hγ.2 ht).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (amhGen γ) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff.continuousOn
      (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [deriv_amhGen hγ.2 ht]
    have hnum : -(1 - γ) * Real.exp t ≤ 0 := by nlinarith [hγ.2, Real.exp_pos t]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  have hconv : ConvexOn ℝ (Set.Ioi 0) (amhGen γ) := by
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hdiff.continuousOn
      (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    change 0 ≤ deriv (deriv (amhGen γ)) t
    rw [deriv_deriv_amhGen hγ.2 ht]
    have he_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hnum : 0 ≤ (1 - γ) * Real.exp t * (Real.exp t + γ) := by
      have hsum : 0 < Real.exp t + γ := by linarith [hγ.1]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2.le) (Real.exp_pos t).le) hsum.le
    exact div_nonneg hnum (pow_nonneg (amhDen_pos hγ.2 ht.le).le 3)
  rw [isDMonotoneOn_iff]
  refine ⟨le_rfl, fun _ hi ↦ by omega, fun i hi t ht ↦ ?_, ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    simpa only [pow_zero, one_mul, iteratedDeriv_zero] using (amhGen_pos hγ.2 ht.le).le
  · simpa only [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero] using hanti
  · simpa only [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero] using hconv

/-- For every `γ ∈ (-1, 1)`, `amhGen γ` is a `2`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_two_amhGen {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsArchimedeanGenerator 2 (amhGen γ) :=
  isArchimedeanGenerator_iff.mpr ⟨continuousOn_amhGen hγ.2, amhGen_zero hγ.2,
    tendsto_amhGen_atTop γ, isDMonotoneOn_two_amhGen hγ⟩

/-- For every `γ ∈ (-1, 1)` with `0 ≤ 1 + 4 * γ + γ ^ 2`, `amhGen γ` is `3`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_three_amhGen {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1)
    (h3 : 0 ≤ 1 + 4 * γ + γ ^ 2) :
    IsDMonotoneOn 3 (Set.Ioi 0) (amhGen γ) := by
  have h12 : 0 < 1 + 2 * γ := by nlinarith [hγ.1]
  have hdiff : DifferentiableOn ℝ (amhGen γ) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_amhGen hγ.2 ht).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (amhGen γ)) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_deriv_amhGen hγ.2 ht).differentiableAt.differentiableWithinAt
  have hdiff3 : DifferentiableOn ℝ (deriv (deriv (amhGen γ))) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_deriv2_amhGen hγ.2 ht).differentiableAt.differentiableWithinAt
  have hneg_diff : DifferentiableOn ℝ (fun t ↦ -deriv (amhGen γ) t) (Set.Ioi 0) := hdiff2.neg
  have hneg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ -deriv (amhGen γ) s) t = -deriv (deriv (amhGen γ)) t := fun t ht ↦
    ((hasDerivAt_deriv_amhGen hγ.2 ht).fun_neg).deriv.trans
      (by rw [(hasDerivAt_deriv_amhGen hγ.2 ht).deriv])
  have hneg_anti : AntitoneOn (fun t ↦ -deriv (amhGen γ) t) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hneg_diff.continuousOn
      (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [hneg_deriv t ht, deriv_deriv_amhGen hγ.2 ht]
    have he_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hnonneg : 0 ≤ (1 - γ) * Real.exp t * (Real.exp t + γ) / (Real.exp t - γ) ^ 3 :=
      div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2.le) (Real.exp_pos t).le)
        (by linarith [hγ.1])) (pow_nonneg (amhDen_pos hγ.2 ht.le).le 3)
    linarith
  have hneg_conv : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (amhGen γ) t) := by
    have hderiv_neg_eq : Set.EqOn (deriv (fun s ↦ -deriv (amhGen γ) s))
        (fun s ↦ -deriv (deriv (amhGen γ)) s) (Set.Ioi 0) := fun s hs ↦ hneg_deriv s hs
    have hdiff_neg2 : DifferentiableOn ℝ (deriv (fun s ↦ -deriv (amhGen γ) s)) (Set.Ioi 0) :=
      (hdiff3.neg).congr hderiv_neg_eq
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hneg_diff.continuousOn
      (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    change 0 ≤ deriv (deriv (fun s ↦ -deriv (amhGen γ) s)) t
    have hderiv2_eq : deriv (deriv (fun s ↦ -deriv (amhGen γ) s)) t =
        -deriv (deriv (deriv (amhGen γ))) t := by
      have hev : deriv (fun s ↦ -deriv (amhGen γ) s) =ᶠ[𝓝 t]
          fun s ↦ -deriv (deriv (amhGen γ)) s :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hneg_deriv s hs
      rw [hev.deriv_eq, ((hasDerivAt_deriv2_amhGen hγ.2 ht).fun_neg).deriv,
        (hasDerivAt_deriv2_amhGen hγ.2 ht).deriv]
    rw [hderiv2_eq, (hasDerivAt_deriv2_amhGen hγ.2 ht).deriv]
    have he_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hpoly : 0 ≤ Real.exp t ^ 2 + 4 * γ * Real.exp t + γ ^ 2 := by
      have hdecomp : Real.exp t ^ 2 + 4 * γ * Real.exp t + γ ^ 2 =
          (Real.exp t - 1) ^ 2 + 2 * (1 + 2 * γ) * (Real.exp t - 1) + (1 + 4 * γ + γ ^ 2) := by
        ring
      rw [hdecomp]
      nlinarith
    have hrew : -(-(1 - γ) * Real.exp t * (Real.exp t ^ 2 + 4 * γ * Real.exp t + γ ^ 2) /
          (Real.exp t - γ) ^ 4) =
        (1 - γ) * Real.exp t * (Real.exp t ^ 2 + 4 * γ * Real.exp t + γ ^ 2) /
          (Real.exp t - γ) ^ 4 := by ring
    rw [hrew]
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2.le) (Real.exp_pos t).le) hpoly)
      (pow_nonneg (amhDen_pos hγ.2 ht.le).le 4)
  rw [isDMonotoneOn_iff]
  refine ⟨by norm_num, fun i hi ↦ ?_, fun i hi t ht ↦ ?_, ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    simpa [iteratedDeriv_zero] using hdiff
  · have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · simpa [iteratedDeriv_zero] using (amhGen_pos hγ.2 ht.le).le
    · rw [pow_one, iteratedDeriv_one, deriv_amhGen hγ.2 ht]
      have hrew : (-1 : ℝ) * (-(1 - γ) * Real.exp t / (Real.exp t - γ) ^ 2) =
          (1 - γ) * Real.exp t / (Real.exp t - γ) ^ 2 := by ring
      rw [hrew]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2.le) (Real.exp_pos t).le) (sq_nonneg _)
  · simpa [show 3 - 2 = 1 by rfl, iteratedDeriv_one] using hneg_anti
  · simpa [show 3 - 2 = 1 by rfl, iteratedDeriv_one] using hneg_conv

/-- For every `γ ∈ (-1, 1)` with `0 ≤ 1 + 4 * γ + γ ^ 2`, `amhGen γ` is a `3`-dimensional
Archimedean generator. -/
theorem isArchimedeanGenerator_three_amhGen {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1)
    (h3 : 0 ≤ 1 + 4 * γ + γ ^ 2) :
    IsArchimedeanGenerator 3 (amhGen γ) :=
  isArchimedeanGenerator_iff.mpr ⟨continuousOn_amhGen hγ.2, amhGen_zero hγ.2,
    tendsto_amhGen_atTop γ, isDMonotoneOn_three_amhGen hγ h3⟩

/-! ### 5. Algebraic Super-Additivity and Multivariate Concordance Ordering -/

private lemma amh_log_affine_superadditive {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (a * Real.exp x + (1 - a)) + Real.log (a * Real.exp y + (1 - a)) ≤
      Real.log (a * Real.exp (x + y) + (1 - a)) := by
  have hx_ge : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hy_ge : 1 ≤ Real.exp y := Real.one_le_exp hy
  have hpx : 0 < a * Real.exp x + (1 - a) := by nlinarith
  have hpy : 0 < a * Real.exp y + (1 - a) := by nlinarith
  rw [← Real.log_mul hpx.ne' hpy.ne']
  refine Real.log_le_log (mul_pos hpx hpy) ?_
  rw [Real.exp_add]
  have hdiff : (a * (Real.exp x * Real.exp y) + (1 - a)) -
      (a * Real.exp x + (1 - a)) * (a * Real.exp y + (1 - a)) =
      a * (1 - a) * (Real.exp x - 1) * (Real.exp y - 1) := by ring
  have hnn : 0 ≤ a * (1 - a) * (Real.exp x - 1) * (Real.exp y - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (sub_nonneg.mpr hx_ge))
      (sub_nonneg.mpr hy_ge)
  linarith

/-- For every `0 ≤ γ < 1`, `archimedeanInv (amhGen γ) ∘ expLaplaceGen` is super-additive on
`[0, ∞)`. -/
theorem isSuperadditiveOnIci_archimedeanInv_amhGen_comp_expLaplaceGen {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsSuperadditiveOnIci (archimedeanInv (amhGen γ) ∘ expLaplaceGen) := by
  have hgen := isArchimedeanGenerator_amhGen (d := 2) le_rfl hγ0 hγ1
  have hγ_mem : γ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hγ1⟩
  have heq : ∀ t : ℝ, 0 ≤ t →
      (archimedeanInv (amhGen γ) ∘ expLaplaceGen) t =
        Real.log ((1 - γ) * Real.exp t + γ) := fun t ht ↦ by
    have hu : expLaplaceGen t ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [Set.mem_Ioc, expLaplaceGen_apply]
      exact ⟨Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
    rw [Function.comp_apply, archimedeanInv_amhGen hγ_mem hgen hu, expLaplaceGen_apply]
    congr 1
    have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
    have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    field_simp [hexp_ne]
    linear_combination -(1 - γ) * hmul
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [heq x hx, heq y hy, heq (x + y) (add_nonneg hx hy)]
  have h := amh_log_affine_superadditive (a := 1 - γ) (sub_nonneg.mpr hγ1.le) (by linarith) hx hy
  simpa only [sub_sub_cancel] using h

/-- For `0 ≤ γ₁ ≤ γ₂ < 1`, the composite `archimedeanInv (amhGen γ₂) ∘ amhGen γ₁` is
super-additive on `[0, ∞)`. -/
theorem isSuperadditiveOnIci_archimedeanInv_amhGen_comp_amhGen {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) :
    IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ amhGen γ₁) := by
  have hγ₁1 : γ₁ < 1 := hγ₁₂.trans_lt hγ₂
  have hγ₂0 : 0 ≤ γ₂ := hγ₁.trans hγ₁₂
  have hgen₁ := isArchimedeanGenerator_amhGen (d := 2) le_rfl hγ₁ hγ₁1
  have hgen₂ := isArchimedeanGenerator_amhGen (d := 2) le_rfl hγ₂0 hγ₂
  have hγ₂_mem : γ₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hγ₂⟩
  set a : ℝ := (1 - γ₂) / (1 - γ₁)
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hγ₂.le) (sub_nonneg.mpr hγ₁1.le)
  have ha1 : a ≤ 1 := (div_le_one (sub_pos.mpr hγ₁1)).mpr (by linarith)
  have heq : ∀ t : ℝ, 0 ≤ t →
      (archimedeanInv (amhGen γ₂) ∘ amhGen γ₁) t =
        Real.log (a * Real.exp t + (1 - a)) := fun t ht ↦ by
    have hu : amhGen γ₁ t ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨amhGen_pos hγ₁1 ht, hgen₁.apply_le_one ht⟩
    rw [Function.comp_apply, archimedeanInv_amhGen hγ₂_mem hgen₂ hu, amhGen_apply]
    congr 1
    have h1g₁ : 1 - γ₁ ≠ 0 := (sub_pos.mpr hγ₁1).ne'
    have hden : Real.exp t - γ₁ ≠ 0 := (amhDen_pos hγ₁1 ht).ne'
    dsimp only [a]
    field_simp [h1g₁, hden]
    ring
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [heq x hx, heq y hy, heq (x + y) (add_nonneg hx hy)]
  exact amh_log_affine_superadditive ha0 ha1 hx hy

/-- For every `d ≥ 2` and `0 ≤ γ < 1`, the `d`-dimensional independence copula lies below the
`d`-dimensional Ali–Mikhail–Haq copula in the concordance order. -/
theorem MultivariateCopula.ofArchimedean_expLaplaceGen_le_amhGen {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    MultivariateCopula.ofArchimedean d expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hd) ≤
      MultivariateCopula.ofArchimedean d (amhGen γ)
        (isArchimedeanGenerator_amhGen hd hγ0 hγ1) :=
  MultivariateCopula.ofArchimedean_le_of_superadditive
    (isArchimedeanGenerator_expLaplaceGen hd) (isArchimedeanGenerator_amhGen hd hγ0 hγ1)
    (isSuperadditiveOnIci_archimedeanInv_amhGen_comp_expLaplaceGen hγ0 hγ1)

/-- Parameter monotonicity in the concordance order for `d`-dimensional Ali–Mikhail–Haq copulas:
for every `d ≥ 2` and `0 ≤ γ₁ ≤ γ₂ < 1`,
`ofArchimedean d (amhGen γ₁) _ ≤ ofArchimedean d (amhGen γ₂) _`. -/
theorem MultivariateCopula.ofArchimedean_amhGen_le_of_le {d : ℕ} (hd : 2 ≤ d) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) :
    MultivariateCopula.ofArchimedean d (amhGen γ₁)
        (isArchimedeanGenerator_amhGen hd hγ₁ (hγ₁₂.trans_lt hγ₂)) ≤
      MultivariateCopula.ofArchimedean d (amhGen γ₂)
        (isArchimedeanGenerator_amhGen hd (hγ₁.trans hγ₁₂) hγ₂) :=
  MultivariateCopula.ofArchimedean_le_of_superadditive
    (isArchimedeanGenerator_amhGen hd hγ₁ (hγ₁₂.trans_lt hγ₂))
    (isArchimedeanGenerator_amhGen hd (hγ₁.trans hγ₁₂) hγ₂)
    (isSuperadditiveOnIci_archimedeanInv_amhGen_comp_amhGen hγ₁ hγ₁₂ hγ₂)

end ProbabilityTheory
