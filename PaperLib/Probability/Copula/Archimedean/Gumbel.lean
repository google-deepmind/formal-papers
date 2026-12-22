module

public import PaperLib.Probability.Copula.Archimedean.Multivariate

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Independence Generator Calculus and the Multivariate Gumbel Archimedean Family

This module supplies explicit inverse and derivative calculus for the independence (exponential)
generator `expLaplaceGen` and develops the multivariate Gumbel–Hougaard Archimedean copula
generator family `gumbelGen γ t = exp (-(t ^ (1 / γ)))` for `γ ≥ 1`: boundary values, decay at
infinity, identification `gumbelGen 1 = expLaplaceGen`, complete monotonicity on `(0, ∞)` via the
stretched-exponential Bernstein composition, `d`-monotonicity and `d`-dimensional Archimedean
generation for all `d ≥ 2`, closed-form generalized inverse and first derivatives, and
convexity-driven super-additivity of composite generators yielding multivariate concordance
ordering across the entire Gumbel family.

## Main declarations

* `ProbabilityTheory.archimedeanInv_expLaplaceGen`,
  `ProbabilityTheory.hasDerivAt_expLaplaceGen`, `ProbabilityTheory.deriv_expLaplaceGen`,
  `ProbabilityTheory.deriv_expLaplaceGen_archimedeanInv`,
  `ProbabilityTheory.neg_expLaplaceGen_div_deriv`: explicit inverse and derivative identities for
  the exponential generator `expLaplaceGen`.
* `ProbabilityTheory.gumbelGen`, `ProbabilityTheory.gumbelGen_def`,
  `ProbabilityTheory.gumbelGen_apply`, `ProbabilityTheory.gumbelGen_one_eq_expLaplaceGen`,
  `ProbabilityTheory.gumbelGen_zero`, `ProbabilityTheory.tendsto_gumbelGen_atTop`: definition,
  special case `γ = 1`, boundary normalization, and decay at infinity of the Gumbel generator.
* `ProbabilityTheory.isContinuousCompletelyMonotoneOnIoi_gumbelGen`,
  `ProbabilityTheory.isDMonotoneOn_gumbelGen`,
  `ProbabilityTheory.isArchimedeanGenerator_gumbelGen`: complete monotonicity, `d`-monotonicity,
  and `d`-dimensional Archimedean generation for `γ ≥ 1` and all `d ≥ 2`.
* `ProbabilityTheory.archimedeanInv_gumbelGen`, `ProbabilityTheory.hasDerivAt_gumbelGen`,
  `ProbabilityTheory.deriv_gumbelGen`, `ProbabilityTheory.deriv_gumbelGen_archimedeanInv`,
  `ProbabilityTheory.neg_gumbelGen_div_deriv`: closed-form generalized inverse, first derivative,
  derivative at the inverse, and negative inverse log-derivative ratio.
* `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_expLaplaceGen`,
  `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_gumbelGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_expLaplaceGen_le_gumbelGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_gumbelGen_le_of_le`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_gumbelGen_one`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_gumbelGen_lt_of_lt`,
  `ProbabilityTheory.MultivariateCopula.indep_lt_ofArchimedean_gumbelGen`: super-additivity of
  composite generators, independence specialization at `γ = 1`, and strict multivariate concordance
  ordering for the Gumbel family.

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Independence Generator (`expLaplaceGen`) Calculus -/

/-- Closed-form generalized inverse `archimedeanInv expLaplaceGen u = -Real.log u` on `(0, 1]`. -/
theorem archimedeanInv_expLaplaceGen {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    archimedeanInv expLaplaceGen u = -Real.log u := by
  have hgen := isArchimedeanGenerator_expLaplaceGen le_rfl
  have hnn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  have heval : expLaplaceGen (-Real.log u) = u := by
    rw [expLaplaceGen_apply, neg_neg, Real.exp_log hu.1]
  conv_lhs => rw [← heval]
  exact archimedeanInv_apply_self hgen hnn (heval.symm ▸ hu.1)

/-- First derivative of `expLaplaceGen` at any `t : ℝ`. -/
theorem hasDerivAt_expLaplaceGen (t : ℝ) :
    HasDerivAt expLaplaceGen (-Real.exp (-t)) t := by
  have heq : expLaplaceGen = fun s : ℝ ↦ Real.exp (-s) := funext expLaplaceGen_apply
  rw [heq]
  simpa using (hasDerivAt_id t).neg.exp

/-- Explicit `deriv` formula `deriv expLaplaceGen t = -Real.exp (-t)`. -/
theorem deriv_expLaplaceGen (t : ℝ) : deriv expLaplaceGen t = -Real.exp (-t) :=
  (hasDerivAt_expLaplaceGen t).deriv

/-- Evaluation `deriv expLaplaceGen (archimedeanInv expLaplaceGen u) = -u` on `(0, 1)`. -/
theorem deriv_expLaplaceGen_archimedeanInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv expLaplaceGen (archimedeanInv expLaplaceGen u) = -u := by
  rw [archimedeanInv_expLaplaceGen ⟨hu.1, hu.2.le⟩, deriv_expLaplaceGen, neg_neg, Real.exp_log hu.1]

/-- Constant negative inverse log-derivative `-expLaplaceGen t / deriv expLaplaceGen t = 1`. -/
theorem neg_expLaplaceGen_div_deriv (t : ℝ) :
    -expLaplaceGen t / deriv expLaplaceGen t = 1 := by
  rw [expLaplaceGen_apply, deriv_expLaplaceGen, neg_div_neg_eq, div_self (Real.exp_pos (-t)).ne']

/-! ### 2. Gumbel–Hougaard Generator Definition and Complete Monotonicity -/

/-- The **Gumbel–Hougaard Archimedean generator** `ψ_{Gu,γ}(t) = exp (-(t ^ (1 / γ)))` for
parameter `γ ≥ 1`. -/
def gumbelGen (γ t : ℝ) : ℝ :=
  Real.exp (-(t ^ (1 / γ)))

/-- Definitional unfolding of `gumbelGen`. -/
theorem gumbelGen_def (γ : ℝ) :
    gumbelGen γ = fun t ↦ Real.exp (-(t ^ (1 / γ))) := (rfl)

/-- Pointwise evaluation of `gumbelGen`. -/
@[simp, grind =]
theorem gumbelGen_apply (γ t : ℝ) :
    gumbelGen γ t = Real.exp (-(t ^ (1 / γ))) := (rfl)

/-- At `γ = 1`, `gumbelGen 1` coincides with the independence generator `expLaplaceGen`. -/
theorem gumbelGen_one_eq_expLaplaceGen : gumbelGen 1 = expLaplaceGen := by
  ext t
  simp [gumbelGen_apply, expLaplaceGen_apply]

/-- Boundary normalization `gumbelGen γ 0 = 1` for every `γ > 0`. -/
theorem gumbelGen_zero {γ : ℝ} (hγ : 0 < γ) : gumbelGen γ 0 = 1 := by
  have hexp : 1 / γ ≠ 0 := (one_div_pos.mpr hγ).ne'
  rw [gumbelGen_apply, Real.zero_rpow hexp, neg_zero, Real.exp_zero]

/-- Decay `gumbelGen γ t → 0` as `t → ∞` for every `γ > 0`. -/
theorem tendsto_gumbelGen_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (gumbelGen γ) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ (1 / γ)) atTop atTop :=
    tendsto_rpow_atTop (one_div_pos.mpr hγ)
  have hneg : Tendsto (fun t : ℝ ↦ -(t ^ (1 / γ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hpow
  rw [gumbelGen_def]
  exact Real.tendsto_exp_atBot.comp hneg

/-- For every `γ ≥ 1`, `gumbelGen γ` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`,
realized as the stretched exponential `t ↦ exp (-1 * t ^ (1 / γ))`. -/
theorem isContinuousCompletelyMonotoneOnIoi_gumbelGen {γ : ℝ} (hγ : 1 ≤ γ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (gumbelGen γ) := by
  have hγ_pos : 0 < γ := by linarith
  have hs0 : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ_pos.le
  have hs1 : 1 / γ ≤ 1 := (div_le_one hγ_pos).mpr hγ
  have heq : gumbelGen γ = fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ (1 / γ)) := by
    ext t; simp [gumbelGen_apply]
  rw [heq]
  exact TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow zero_le_one hs0 hs1

/-- For every `d ≥ 2` and `γ ≥ 1`, `gumbelGen γ` is `d`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_gumbelGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 1 ≤ γ) :
    IsDMonotoneOn d (Ioi 0) (gumbelGen γ) :=
  isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi hd
    (isContinuousCompletelyMonotoneOnIoi_gumbelGen hγ).isCompletelyMonotoneOnIoi

/-- For every `d ≥ 2` and `γ ≥ 1`, `gumbelGen γ` is a `d`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_gumbelGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 1 ≤ γ) :
    IsArchimedeanGenerator d (gumbelGen γ) :=
  isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi hd
    (gumbelGen_zero (by linarith)) (tendsto_gumbelGen_atTop (by linarith))
    (isContinuousCompletelyMonotoneOnIoi_gumbelGen hγ)

/-! ### 3. Gumbel Inverse, Derivative Calculus, and Concordance Ordering -/

/-- Closed-form generalized inverse `archimedeanInv (gumbelGen γ) u = (-Real.log u) ^ γ` on
`(0, 1]` for `γ ≥ 1`. -/
theorem archimedeanInv_gumbelGen {γ u : ℝ} (hγ : 1 ≤ γ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    archimedeanInv (gumbelGen γ) u = (-Real.log u) ^ γ := by
  have hγ_pos : 0 < γ := by linarith
  have hgen := isArchimedeanGenerator_gumbelGen le_rfl hγ
  have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  have ht_nn : 0 ≤ (-Real.log u) ^ γ := Real.rpow_nonneg hlog_nn γ
  have heval : gumbelGen γ ((-Real.log u) ^ γ) = u := by
    rw [gumbelGen_apply, ← Real.rpow_mul hlog_nn, mul_one_div_cancel hγ_pos.ne', Real.rpow_one,
      neg_neg, Real.exp_log hu.1]
  conv_lhs => rw [← heval]
  exact archimedeanInv_apply_self hgen ht_nn (heval.symm ▸ hu.1)

/-- First derivative of `gumbelGen γ` at `t > 0` for `γ ≥ 1`. -/
theorem hasDerivAt_gumbelGen {γ t : ℝ} (hγ : 1 ≤ γ) (ht : 0 < t) :
    HasDerivAt (gumbelGen γ) (-(1 / γ) * t ^ ((1 - γ) / γ) * Real.exp (-(t ^ (1 / γ)))) t := by
  have hγ_pos : 0 < γ := by linarith
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 / γ)) ((1 / γ) * t ^ (1 / γ - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := 1 / γ) (Or.inl ht.ne')
  have hneg : HasDerivAt (fun s : ℝ ↦ -(s ^ (1 / γ))) (-((1 / γ) * t ^ (1 / γ - 1))) t :=
    hpow.neg
  have hcomp := hneg.exp
  have heq : gumbelGen γ = fun s : ℝ ↦ Real.exp (-(s ^ (1 / γ))) := funext (gumbelGen_apply γ)
  rw [heq]
  refine hcomp.congr_deriv ?_
  have hexp : 1 / γ - 1 = (1 - γ) / γ := by field_simp [hγ_pos.ne']
  rw [hexp]; ring

/-- Explicit `deriv` formula for `gumbelGen γ` at `t > 0` for `γ ≥ 1`. -/
theorem deriv_gumbelGen {γ t : ℝ} (hγ : 1 ≤ γ) (ht : 0 < t) :
    deriv (gumbelGen γ) t = -(1 / γ) * t ^ ((1 - γ) / γ) * Real.exp (-(t ^ (1 / γ))) :=
  (hasDerivAt_gumbelGen hγ ht).deriv

/-- Evaluation of `deriv (gumbelGen γ)` at `archimedeanInv (gumbelGen γ) u` for `u ∈ (0, 1)` and
`γ ≥ 1`. -/
theorem deriv_gumbelGen_archimedeanInv {γ u : ℝ} (hγ : 1 ≤ γ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (gumbelGen γ) (archimedeanInv (gumbelGen γ) u) =
      -(u / γ) * (-Real.log u) ^ (1 - γ) := by
  have hγ_pos : 0 < γ := by linarith
  have hlog_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have ht_pos : 0 < archimedeanInv (gumbelGen γ) u :=
    archimedeanInv_pos (isArchimedeanGenerator_gumbelGen le_rfl hγ) hu
  rw [deriv_gumbelGen hγ ht_pos, archimedeanInv_gumbelGen hγ ⟨hu.1, hu.2.le⟩,
    ← Real.rpow_mul hlog_pos.le, ← Real.rpow_mul hlog_pos.le,
    show γ * ((1 - γ) / γ) = 1 - γ by field_simp [hγ_pos.ne'],
    mul_one_div_cancel hγ_pos.ne', Real.rpow_one, neg_neg, Real.exp_log hu.1]
  ring

/-- Negative inverse log-derivative `-gumbelGen γ t / deriv (gumbelGen γ) t = γ * t ^ ((γ - 1) / γ)`
at `t > 0` for `γ ≥ 1`. -/
theorem neg_gumbelGen_div_deriv {γ t : ℝ} (hγ : 1 ≤ γ) (ht : 0 < t) :
    -gumbelGen γ t / deriv (gumbelGen γ) t = γ * t ^ ((γ - 1) / γ) := by
  have hγ_pos : 0 < γ := by linarith
  have hexp_ne : Real.exp (-(t ^ (1 / γ))) ≠ 0 := (Real.exp_pos _).ne'
  have hpow_ne : t ^ ((1 - γ) / γ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [gumbelGen_apply, deriv_gumbelGen hγ ht]
  have hinv : (t ^ ((1 - γ) / γ))⁻¹ = t ^ ((γ - 1) / γ) := by
    rw [← Real.rpow_neg ht.le]
    congr 1; ring
  calc -Real.exp (-(t ^ (1 / γ))) /
        (-(1 / γ) * t ^ ((1 - γ) / γ) * Real.exp (-(t ^ (1 / γ))))
      = γ * (t ^ ((1 - γ) / γ))⁻¹ := by field_simp [hγ_pos.ne', hexp_ne, hpow_ne]
    _ = γ * t ^ ((γ - 1) / γ) := by rw [hinv]

/-- Super-additivity of `archimedeanInv (gumbelGen γ) ∘ expLaplaceGen` on `[0, ∞)` for `γ ≥ 1`. -/
theorem isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_expLaplaceGen {γ : ℝ} (hγ : 1 ≤ γ) :
    IsSuperadditiveOnIci (archimedeanInv (gumbelGen γ) ∘ expLaplaceGen) := by
  have hγ_pos : 0 < γ := by linarith
  have hg_eq : ∀ s : ℝ, 0 ≤ s →
      (archimedeanInv (gumbelGen γ) ∘ expLaplaceGen) s = s ^ γ := fun s hs ↦ by
    rw [Function.comp_apply,
      archimedeanInv_gumbelGen hγ (isStrictLaplaceGenerator_expLaplaceGen.apply_mem_Ioc hs),
      expLaplaceGen_apply, Real.log_exp, neg_neg]
  have hsup := isSuperadditiveOnIci_of_convexOn (convexOn_rpow hγ)
    (by rw [Real.zero_rpow hγ_pos.ne'])
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [hg_eq x hx, hg_eq y hy, hg_eq (x + y) (add_nonneg hx hy)]
  exact isSuperadditiveOnIci_iff.mp hsup hx hy

/-- Super-additivity of `archimedeanInv (gumbelGen γ₂) ∘ gumbelGen γ₁` on `[0, ∞)` whenever
`1 ≤ γ₁ ≤ γ₂`. -/
theorem isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_gumbelGen {γ₁ γ₂ : ℝ}
    (hγ₁ : 1 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (gumbelGen γ₂) ∘ gumbelGen γ₁) := by
  have hγ₁_pos : 0 < γ₁ := by linarith
  have hγ₂ : 1 ≤ γ₂ := hγ₁.trans hγ₁₂
  let p : ℝ := γ₂ / γ₁
  have hp : 1 ≤ p := (one_le_div hγ₁_pos).mpr hγ₁₂
  have hp_pos : 0 < p := by linarith
  have hgen₁ := isArchimedeanGenerator_gumbelGen le_rfl hγ₁
  have hg_eq : ∀ s : ℝ, 0 ≤ s →
      (archimedeanInv (gumbelGen γ₂) ∘ gumbelGen γ₁) s = s ^ p := fun s hs ↦ by
    have hmem : gumbelGen γ₁ s ∈ Ioc (0 : ℝ) 1 :=
      ⟨by rw [gumbelGen_apply]; exact Real.exp_pos _, hgen₁.apply_le_one hs⟩
    rw [Function.comp_apply, archimedeanInv_gumbelGen hγ₂ hmem, gumbelGen_apply, Real.log_exp,
      neg_neg, ← Real.rpow_mul hs, show 1 / γ₁ * γ₂ = p by dsimp only [p]; ring]
  have hsup := isSuperadditiveOnIci_of_convexOn (convexOn_rpow hp)
    (by rw [Real.zero_rpow hp_pos.ne'])
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [hg_eq x hx, hg_eq y hy, hg_eq (x + y) (add_nonneg hx hy)]
  exact isSuperadditiveOnIci_iff.mp hsup hx hy

/-- For every `n ≥ 2` and `γ ≥ 1`, the `n`-dimensional independence copula lies below the
`n`-dimensional Gumbel copula in the concordance order. -/
theorem MultivariateCopula.ofArchimedean_expLaplaceGen_le_gumbelGen {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    MultivariateCopula.ofArchimedean n expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hn) ≤
      MultivariateCopula.ofArchimedean n (gumbelGen γ)
        (isArchimedeanGenerator_gumbelGen hn hγ) :=
  MultivariateCopula.ofArchimedean_le_of_superadditive
    (isArchimedeanGenerator_expLaplaceGen hn) (isArchimedeanGenerator_gumbelGen hn hγ)
    (isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_expLaplaceGen hγ)

/-- Parameter monotonicity in the concordance order for `n`-dimensional Gumbel copulas:
`1 ≤ γ₁ ≤ γ₂` implies `ofArchimedean n (gumbelGen γ₁) _ ≤ ofArchimedean n (gumbelGen γ₂) _`. -/
theorem MultivariateCopula.ofArchimedean_gumbelGen_le_of_le {n : ℕ} (hn : 2 ≤ n)
    {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    MultivariateCopula.ofArchimedean n (gumbelGen γ₁)
        (isArchimedeanGenerator_gumbelGen hn hγ₁) ≤
      MultivariateCopula.ofArchimedean n (gumbelGen γ₂)
        (isArchimedeanGenerator_gumbelGen hn (hγ₁.trans hγ₁₂)) :=
  MultivariateCopula.ofArchimedean_le_of_superadditive
    (isArchimedeanGenerator_gumbelGen hn hγ₁)
    (isArchimedeanGenerator_gumbelGen hn (hγ₁.trans hγ₁₂))
    (isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_gumbelGen hγ₁ hγ₁₂)

/-- At `γ = 1`, the `n`-dimensional Gumbel copula equals the independence copula
`MultivariateCopula.indep n`. -/
@[simp]
theorem MultivariateCopula.ofArchimedean_gumbelGen_one {n : ℕ} (hn : 2 ≤ n) :
    MultivariateCopula.ofArchimedean n (gumbelGen 1)
        (isArchimedeanGenerator_gumbelGen hn le_rfl) =
      MultivariateCopula.indep n := by
  rw [← MultivariateCopula.ofArchimedean_expLaplaceGen hn]
  ext u
  simp [MultivariateCopula.ofArchimedean_apply, archimedeanCopulaFun_def,
    gumbelGen_one_eq_expLaplaceGen]

/-- Strict parameter monotonicity in the concordance order for `n`-dimensional Gumbel copulas:
for every `n ≥ 2` and `1 ≤ γ₁ < γ₂`,
`ofArchimedean n (gumbelGen γ₁) _ < ofArchimedean n (gumbelGen γ₂) _`. -/
theorem MultivariateCopula.ofArchimedean_gumbelGen_lt_of_lt {n : ℕ} (hn : 2 ≤ n)
    {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (hγ₁₂ : γ₁ < γ₂) :
    MultivariateCopula.ofArchimedean n (gumbelGen γ₁)
        (isArchimedeanGenerator_gumbelGen hn hγ₁) <
      MultivariateCopula.ofArchimedean n (gumbelGen γ₂)
        (isArchimedeanGenerator_gumbelGen hn (hγ₁.trans hγ₁₂.le)) := by
  have hγ₁_pos : 0 < γ₁ := by linarith
  have hγ₂ : 1 ≤ γ₂ := hγ₁.trans hγ₁₂.le
  have hγ₂_pos : 0 < γ₂ := by linarith
  refine lt_of_le_of_ne (MultivariateCopula.ofArchimedean_gumbelGen_le_of_le hn hγ₁ hγ₁₂.le)
    fun heq ↦ ?_
  let u₀_val : ℝ := Real.exp (-1)
  have hu₀_pos : 0 < u₀_val := Real.exp_pos (-1)
  have hu₀_le1 : u₀_val ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  let u₀ : unitInterval := ⟨u₀_val, hu₀_pos.le, hu₀_le1⟩
  have hval := congrArg (fun C : MultivariateCopula n ↦ C (fun _ ↦ u₀)) heq
  rw [MultivariateCopula.ofArchimedean_apply_of_pos _ (fun _ ↦ hu₀_pos),
    MultivariateCopula.ofArchimedean_apply_of_pos _ (fun _ ↦ hu₀_pos)] at hval
  have hlog : -Real.log u₀_val = 1 := by simp [u₀_val]
  have hinv1 : archimedeanInv (gumbelGen γ₁) u₀_val = 1 := by
    rw [archimedeanInv_gumbelGen hγ₁ ⟨hu₀_pos, hu₀_le1⟩, hlog, Real.one_rpow]
  have hinv2 : archimedeanInv (gumbelGen γ₂) u₀_val = 1 := by
    rw [archimedeanInv_gumbelGen hγ₂ ⟨hu₀_pos, hu₀_le1⟩, hlog, Real.one_rpow]
  change gumbelGen γ₁ (∑ _i : Fin n, archimedeanInv (gumbelGen γ₁) u₀_val) =
      gumbelGen γ₂ (∑ _i : Fin n, archimedeanInv (gumbelGen γ₂) u₀_val) at hval
  simp only [hinv1, hinv2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, gumbelGen_apply] at hval
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hexp_lt : 1 / γ₂ < 1 / γ₁ := one_div_lt_one_div_of_lt hγ₁_pos hγ₁₂
  have hpow_lt : (n : ℝ) ^ (1 / γ₂) < (n : ℝ) ^ (1 / γ₁) :=
    Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hexp_lt
  have hlt : Real.exp (-((n : ℝ) ^ (1 / γ₁))) < Real.exp (-((n : ℝ) ^ (1 / γ₂))) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hpow_lt)
  exact hlt.ne hval

/-- Strict multivariate concordance separation above independence for the Gumbel family: for every
`n ≥ 2` and `1 < γ`, `indep n < ofArchimedean n (gumbelGen γ) _`. -/
theorem MultivariateCopula.indep_lt_ofArchimedean_gumbelGen {n : ℕ} (hn : 2 ≤ n) {γ : ℝ}
    (hγ : 1 < γ) :
    MultivariateCopula.indep n <
      MultivariateCopula.ofArchimedean n (gumbelGen γ)
        (isArchimedeanGenerator_gumbelGen hn hγ.le) := by
  rw [← MultivariateCopula.ofArchimedean_gumbelGen_one hn]
  exact MultivariateCopula.ofArchimedean_gumbelGen_lt_of_lt hn le_rfl hγ

end ProbabilityTheory
