module

public import PaperLib.InformationTheory.Divergence.Contraction.FAlpha
public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Reverse Pinsker Inequalities for $f_\alpha$-Divergences

This module establishes Binette's exact reverse Pinsker inequality for supercritical power-type
$f_\alpha$-divergences ($\alpha > 1$) on finite alphabets under two-sided likelihood-ratio bounds
$v Q(x) \le P(x) \le u Q(x)$, together with credal-family bounds, the Sason--Verd\'u one-sided
specialization ($v = 0$), the corresponding R\'enyi divergence upper bound, asymptotic recovery of
the max-divergence bound $D_\infty(P \Vert Q) \le \log u$ as $\alpha \to \infty$, and exact
attainment witnesses on `Bool`, all proved under standard Lean axioms.

## Main declarations

* `PaperLib.InformationTheory.reversePinskerSlope`,
  `PaperLib.InformationTheory.reversePinskerSlope_def`,
  `PaperLib.InformationTheory.reversePinskerConst`,
  `PaperLib.InformationTheory.reversePinskerConst_def`: the divided-difference slope
  $\sigma_\alpha(t)$ of $t \mapsto t^\alpha$ at $1$, its monotonicity on $[0, \infty)$, and the
  reverse-Pinsker constant $R_\alpha(u, v) = \sigma_\alpha(u) - \sigma_\alpha(v)$.
* `PaperLib.InformationTheory.probRatioSet`, `PaperLib.InformationTheory.probRatioMax`,
  `PaperLib.InformationTheory.probRatioMin`: credal likelihood-ratio extrema
  $\Gamma_{\max}(\mathcal{P})$ and $\Gamma_{\min}(\mathcal{P})$ for families of finite-alphabet
  probability mass functions.
* `PaperLib.InformationTheory.fAlphaDiv_toReal_le_tv_mul_reversePinsker`,
  `PaperLib.InformationTheory.fAlphaDiv_ne_top_of_le_mul`,
  `PaperLib.InformationTheory.fAlphaDiv_le_tv_mul_reversePinsker`,
  `PaperLib.InformationTheory.fAlphaDiv_le_tv_mul_reversePinsker_of_mem`,
  `PaperLib.InformationTheory.fAlphaDiv_le_tv_mul_sasonVerdu`: Binette's reverse Pinsker
  inequality, its credal-family version, and the Sason--Verd\'u one-sided specialization.
* `PaperLib.InformationTheory.renyiDiv_ofReal_le_reversePinsker`,
  `PaperLib.InformationTheory.tendsto_reversePinsker_renyiBound_atTop`,
  `PaperLib.InformationTheory.maxDiv_le_log_of_le_mul`: R\'enyi reverse Pinsker bound and
  $\alpha \to \infty$ recovery of the max-divergence domination bound.
* `PaperLib.InformationTheory.exists_bool_reversePinsker_attained_two`,
  `PaperLib.InformationTheory.exists_bool_reversePinsker_sasonVerdu_attained`: exact attainment
  witnesses on `Bool` with strictly positive total variation.

## References

* Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund, *Bounds on the privacy
  amplification of arbitrary channels via the contraction of $f_α$-divergence*, arXiv:2501.11473
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Divided-difference slope and reverse-Pinsker constant -/

section SlopeAndConstant

/-- Divided-difference slope $\sigma_\alpha(t)$ of $t \mapsto t^\alpha$ at $t = 1$, defined to be
$\alpha$ when $t = 1$ and $(t^\alpha - 1) / (t - 1)$ otherwise. -/
noncomputable def reversePinskerSlope (α t : ℝ) : ℝ :=
  if t = 1 then α else (t ^ α - 1) / (t - 1)

/-- Definitional unfolding of `reversePinskerSlope`. -/
theorem reversePinskerSlope_def (α t : ℝ) :
    reversePinskerSlope α t = if t = 1 then α else (t ^ α - 1) / (t - 1) := by
  rfl

/-- At `t = 1`, `reversePinskerSlope α 1 = α`. -/
@[simp, grind =]
theorem reversePinskerSlope_one (α : ℝ) : reversePinskerSlope α 1 = α := by
  rw [reversePinskerSlope_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- For `t ≠ 1`, `reversePinskerSlope α t = (t ^ α - 1) / (t - 1)`. -/
theorem reversePinskerSlope_of_ne_one (α : ℝ) {t : ℝ} (ht : t ≠ 1) :
    reversePinskerSlope α t = (t ^ α - 1) / (t - 1) := by
  rw [reversePinskerSlope_def, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]

/-- For `0 < α`, `reversePinskerSlope α 0 = 1`. -/
theorem reversePinskerSlope_zero {α : ℝ} (hα : 0 < α) : reversePinskerSlope α 0 = 1 := by
  rw [reversePinskerSlope_of_ne_one α zero_ne_one, Real.zero_rpow hα.ne']
  norm_num

/-- **Monotonicity of the divided-difference slope**: for `1 < α`, `reversePinskerSlope α` is
monotone on `[0, ∞)`. -/
theorem monotoneOn_reversePinskerSlope {α : ℝ} (hα : 1 < α) :
    MonotoneOn (reversePinskerSlope α) (Set.Ici 0) := by
  let f : ℝ → ℝ := fun t ↦ t ^ α
  have hf_cvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) f := convexOn_rpow hα.le
  have h1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
  have hf_diff : DifferentiableAt ℝ f 1 :=
    Real.differentiableAt_rpow_const_of_ne (p := α) one_ne_zero
  have hf_deriv : deriv f 1 = α := by dsimp [f]; rw [Real.deriv_rpow_const]; simp
  have hslope_eq : ∀ t : ℝ, t ≠ 1 → reversePinskerSlope α t = slope f 1 t := fun t ht ↦ by
    rw [reversePinskerSlope_of_ne_one α ht, slope_def_field]; simp [f]
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact le_rfl
  rcases eq_or_ne x 1 with rfl | hx1 <;> rcases eq_or_ne y 1 with rfl | hy1
  · exact (lt_irrefl (1 : ℝ) hxy).elim
  · rw [reversePinskerSlope_one, reversePinskerSlope_of_ne_one α hy1, ← hf_deriv]
    simpa [f, slope_def_field] using hf_cvx.deriv_le_slope h1 hy hxy hf_diff
  · have hle := hf_cvx.slope_le_deriv hx h1 hxy hf_diff
    rw [slope_def_field, hf_deriv] at hle
    have hx_sub : (x ^ α - 1) / (x - 1) = (1 - x ^ α) / (1 - x) := by
      have hx0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
      field_simp; ring
    rw [reversePinskerSlope_of_ne_one α hx1, reversePinskerSlope_one, hx_sub]
    simpa [f] using hle
  · rw [hslope_eq x hx1, hslope_eq y hy1]
    exact (hf_cvx.slope_mono h1) ⟨hx, hx1⟩ ⟨hy, hy1⟩ hxy.le

/-- For `1 < α` and `0 ≤ t`, `1 ≤ reversePinskerSlope α t`. -/
theorem one_le_reversePinskerSlope {α t : ℝ} (hα : 1 < α) (ht : 0 ≤ t) :
    1 ≤ reversePinskerSlope α t :=
  (reversePinskerSlope_zero (zero_lt_one.trans hα)).symm.trans_le
    (monotoneOn_reversePinskerSlope hα le_rfl ht ht)

/-- Reverse-Pinsker constant $R_\alpha(u, v) = \sigma_\alpha(u) - \sigma_\alpha(v)$. -/
noncomputable def reversePinskerConst (α u v : ℝ) : ℝ :=
  reversePinskerSlope α u - reversePinskerSlope α v

/-- Definitional unfolding of `reversePinskerConst`. -/
theorem reversePinskerConst_def (α u v : ℝ) :
    reversePinskerConst α u v = reversePinskerSlope α u - reversePinskerSlope α v := by
  rfl

/-- At equal likelihood-ratio bounds `u = v`, `reversePinskerConst α u u = 0`. -/
@[simp, grind =]
theorem reversePinskerConst_self (α u : ℝ) : reversePinskerConst α u u = 0 := by
  rw [reversePinskerConst_def, sub_self]

/-- Nonnegativity of `reversePinskerConst α u v` for `1 < α` and `0 ≤ v ≤ u`. -/
theorem reversePinskerConst_nonneg {α u v : ℝ} (hα : 1 < α) (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ reversePinskerConst α u v := by
  rw [reversePinskerConst_def]
  exact sub_nonneg.mpr (monotoneOn_reversePinskerSlope hα hv (hv.trans hvu) hvu)

/-- Evaluation of `reversePinskerConst α u 0` for `0 < α` and `u ≠ 1`. -/
theorem reversePinskerConst_zero {α u : ℝ} (hα : 0 < α) (hu : u ≠ 1) :
    reversePinskerConst α u 0 = (u ^ α - 1) / (u - 1) - 1 := by
  rw [reversePinskerConst_def, reversePinskerSlope_of_ne_one α hu, reversePinskerSlope_zero hα]

/-- Sason--Verd\'u algebraic form of `reversePinskerConst α u 0` for `0 < α` and `u ≠ 1`. -/
theorem reversePinskerConst_zero_eq {α u : ℝ} (hα : 0 < α) (hu : u ≠ 1) :
    reversePinskerConst α u 0 = (u ^ α - u) / (u - 1) := by
  rw [reversePinskerConst_zero hα hu]
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  field_simp; ring

/-- Monotonicity of `reversePinskerConst α · v` on `[0, ∞)` for `1 < α`. -/
theorem reversePinskerConst_mono_left {α u₁ u₂ v : ℝ} (hα : 1 < α) (hu₁ : 0 ≤ u₁)
    (hu : u₁ ≤ u₂) :
    reversePinskerConst α u₁ v ≤ reversePinskerConst α u₂ v := by
  rw [reversePinskerConst_def, reversePinskerConst_def]
  exact sub_le_sub_right (monotoneOn_reversePinskerSlope hα hu₁ (hu₁.trans hu) hu) _

/-- Antitonicity of `reversePinskerConst α u ·` on `[0, ∞)` for `1 < α`. -/
theorem reversePinskerConst_anti_right {α u v₁ v₂ : ℝ} (hα : 1 < α) (hv₁ : 0 ≤ v₁)
    (hv : v₁ ≤ v₂) :
    reversePinskerConst α u v₂ ≤ reversePinskerConst α u v₁ := by
  rw [reversePinskerConst_def, reversePinskerConst_def]
  exact sub_le_sub_left (monotoneOn_reversePinskerSlope hα hv₁ (hv₁.trans hv) hv) _

end SlopeAndConstant

/-! ### Credal likelihood-ratio extrema -/

section CredalExtrema

variable {X : Type*}

/-- Set of pairwise likelihood ratios `(P x).toReal / (Q x).toReal` across `P, Q ∈ Pset` and
`x : X`. -/
def probRatioSet (Pset : Set (PMF X)) : Set ℝ :=
  {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, ∃ x : X, r = (P x).toReal / (Q x).toReal}

/-- Definitional unfolding of `probRatioSet`. -/
theorem probRatioSet_def (Pset : Set (PMF X)) :
    probRatioSet Pset =
      {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, ∃ x : X, r = (P x).toReal / (Q x).toReal} := by
  rfl

/-- Membership characterization for `probRatioSet`. -/
@[grind =]
theorem mem_probRatioSet_iff (Pset : Set (PMF X)) (r : ℝ) :
    r ∈ probRatioSet Pset ↔
      ∃ P ∈ Pset, ∃ Q ∈ Pset, ∃ x : X, r = (P x).toReal / (Q x).toReal := by
  rw [probRatioSet_def]; rfl

/-- Maximum pairwise likelihood ratio $\Gamma_{\max}(\mathcal{P})$ of a family `Pset`. -/
noncomputable def probRatioMax (Pset : Set (PMF X)) : ℝ :=
  sSup (probRatioSet Pset)

/-- Definitional unfolding of `probRatioMax`. -/
theorem probRatioMax_def (Pset : Set (PMF X)) :
    probRatioMax Pset = sSup (probRatioSet Pset) := by
  rfl

/-- Minimum pairwise likelihood ratio $\Gamma_{\min}(\mathcal{P})$ of a family `Pset`. -/
noncomputable def probRatioMin (Pset : Set (PMF X)) : ℝ :=
  sInf (probRatioSet Pset)

/-- Definitional unfolding of `probRatioMin`. -/
theorem probRatioMin_def (Pset : Set (PMF X)) :
    probRatioMin Pset = sInf (probRatioSet Pset) := by
  rfl

/-- If `Pset` is nonempty, then `probRatioSet Pset` is nonempty. -/
theorem probRatioSet_nonempty {Pset : Set (PMF X)} (hPset : Pset.Nonempty) :
    (probRatioSet Pset).Nonempty := by
  obtain ⟨Q, hQ⟩ := hPset
  obtain ⟨x₀, _⟩ := Q.support_nonempty
  exact ⟨(Q x₀).toReal / (Q x₀).toReal,
    (mem_probRatioSet_iff Pset _).2 ⟨Q, hQ, Q, hQ, x₀, rfl⟩⟩

/-- `probRatioSet Pset` is bounded below by `0`. -/
theorem bddBelow_probRatioSet (Pset : Set (PMF X)) : BddBelow (probRatioSet Pset) := by
  refine ⟨0, fun r hr ↦ ?_⟩
  obtain ⟨P, _, Q, _, x, rfl⟩ := (mem_probRatioSet_iff Pset r).1 hr
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For a nonempty, upper-bounded credal family with positive masses, `1 ≤ probRatioMax Pset`. -/
theorem one_le_probRatioMax {Pset : Set (PMF X)} (hPset : Pset.Nonempty)
    (hbdd : BddAbove (probRatioSet Pset))
    (hpos : ∀ Q ∈ Pset, ∀ x : X, 0 < (Q x).toReal) :
    1 ≤ probRatioMax Pset := by
  obtain ⟨Q, hQ⟩ := hPset
  obtain ⟨x₀, _⟩ := Q.support_nonempty
  have h1 : (1 : ℝ) ∈ probRatioSet Pset :=
    (mem_probRatioSet_iff Pset 1).2 ⟨Q, hQ, Q, hQ, x₀, (div_self (hpos Q hQ x₀).ne').symm⟩
  rw [probRatioMax_def]
  exact le_csSup hbdd h1

/-- `probRatioMin Pset` is always nonnegative. -/
theorem probRatioMin_nonneg (Pset : Set (PMF X)) : 0 ≤ probRatioMin Pset := by
  rw [probRatioMin_def]
  rcases (probRatioSet Pset).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · refine le_csInf hne fun r hr ↦ ?_
    obtain ⟨P, _, Q, _, x, rfl⟩ := (mem_probRatioSet_iff Pset r).1 hr
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For a nonempty credal family `Pset`, `probRatioMin Pset ≤ 1`. -/
theorem probRatioMin_le_one {Pset : Set (PMF X)} (hPset : Pset.Nonempty) :
    probRatioMin Pset ≤ 1 := by
  obtain ⟨Q, hQ⟩ := hPset
  obtain ⟨x₀, hx₀⟩ := Q.support_nonempty
  have hQx₀ : 0 < (Q x₀).toReal :=
    ENNReal.toReal_pos ((Q.mem_support_iff x₀).1 hx₀) (Q.apply_ne_top x₀)
  have h1 : (1 : ℝ) ∈ probRatioSet Pset :=
    (mem_probRatioSet_iff Pset 1).2 ⟨Q, hQ, Q, hQ, x₀, (div_self hQx₀.ne').symm⟩
  rw [probRatioMin_def]
  exact csInf_le (bddBelow_probRatioSet Pset) h1

/-- Lower credal likelihood-ratio bound:
`probRatioMin Pset * (Q x).toReal ≤ (P x).toReal`. -/
theorem probRatioMin_mul_le_of_mem {Pset : Set (PMF X)} {P Q : PMF X}
    (hP : P ∈ Pset) (hQ : Q ∈ Pset) (x : X) :
    probRatioMin Pset * (Q x).toReal ≤ (P x).toReal := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q x)) with hQx0 | hQx
  · rw [← hQx0, mul_zero]; exact ENNReal.toReal_nonneg
  · have hle : probRatioMin Pset ≤ (P x).toReal / (Q x).toReal := by
      rw [probRatioMin_def]
      exact csInf_le (bddBelow_probRatioSet Pset)
        ((mem_probRatioSet_iff Pset _).2 ⟨P, hP, Q, hQ, x, rfl⟩)
    exact (le_div_iff₀ hQx).1 hle

/-- Upper credal likelihood-ratio bound:
`(P x).toReal ≤ probRatioMax Pset * (Q x).toReal`. -/
theorem le_probRatioMax_mul_of_mem {Pset : Set (PMF X)} (hbdd : BddAbove (probRatioSet Pset))
    {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset) {x : X} (hQx : 0 < (Q x).toReal) :
    (P x).toReal ≤ probRatioMax Pset * (Q x).toReal := by
  have hle : (P x).toReal / (Q x).toReal ≤ probRatioMax Pset := by
    rw [probRatioMax_def]
    exact le_csSup hbdd ((mem_probRatioSet_iff Pset _).2 ⟨P, hP, Q, hQ, x, rfl⟩)
  exact (div_le_iff₀ hQx).1 hle

/-- If `Pset` is finite and strictly positive everywhere, `probRatioSet Pset` is bounded above. -/
theorem bddAbove_probRatioSet_of_finite [Finite X] {Pset : Set (PMF X)} (hfin : Pset.Finite)
    (_hpos : ∀ Q ∈ Pset, ∀ x : X, 0 < (Q x).toReal) :
    BddAbove (probRatioSet Pset) := by
  let S : Set (PMF X × PMF X × X) := Pset ×ˢ (Pset ×ˢ (Set.univ : Set X))
  have himg : ((fun z : PMF X × PMF X × X ↦
      (z.1 z.2.2).toReal / (z.2.1 z.2.2).toReal) '' S).Finite :=
    (hfin.prod (hfin.prod Set.finite_univ)).image _
  refine himg.bddAbove.mono fun r hr ↦ ?_
  obtain ⟨P, hP, Q, hQ, x, rfl⟩ := (mem_probRatioSet_iff Pset r).1 hr
  exact ⟨(P, Q, x), ⟨hP, hQ, Set.mem_univ x⟩, rfl⟩

end CredalExtrema

/-! ### Binette reverse Pinsker inequality and credal / Sason--Verd\'u corollaries -/

section BinetteReversePinsker

private lemma ac_of_le_mul {X : Type*} (P Q : PMF X) {u : ℝ}
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    ∀ x : X, Q x = 0 → P x = 0 := by
  intro x hQx
  have hP0 : (P x).toReal = 0 := by
    have hle := hu x
    rw [hQx, ENNReal.toReal_zero, mul_zero] at hle
    exact le_antisymm hle ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (P x)).1 hP0).resolve_right (P.apply_ne_top x)

private lemma continuousOn_hs_Ici {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) :
    ContinuousOn (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure) (Set.Ici (0 : ℝ)) := by
  have : Fintype X := Fintype.ofFinite X
  have hcont : Continuous (fun γ : ℝ ↦
      (1 / 2 : ℝ) * (∑ x : X, |(P x).toReal - γ * (Q x).toReal|) - (1 / 2 : ℝ) * |1 - γ|) := by
    fun_prop
  exact hcont.continuousOn.congr fun γ hγ ↦ hockeyStickDivReal_pmf P Q hγ

private lemma intervalIntegrable_hs_mul_rpow_zero_one {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) :
    IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume 0 1 := by
  have : Fintype X := Fintype.ofFinite X
  have hpow_int : IntervalIntegrable (fun γ : ℝ ↦ γ ^ (α - 1)) volume 0 1 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.le)).intervalIntegrable 0 1
  refine hpow_int.mono_fun' ?_ ?_
  · have haes_hs : AEStronglyMeasurable
        (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure)
        (volume.restrict (Set.uIoc 0 1)) := by
      rw [aestronglyMeasurable_iff_aemeasurable]
      exact ((continuousOn_hs_Ici P Q).aemeasurable measurableSet_Ici).mono_set
        (by rw [Set.uIoc_of_le zero_le_one]
            exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
    exact haes_hs.mul (measurable_id.pow_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with γ hγ
    rw [Set.uIoc_of_le zero_le_one] at hγ
    have hhs_le : hockeyStickDivReal γ P.toMeasure Q.toMeasure ≤ γ := by
      rw [hockeyStickDivReal_pmf_eq_sum_sub_of_le_one P Q hγ.1.le hγ.2]
      calc ∑ x : X, max (γ * (Q x).toReal - (P x).toReal) 0
          ≤ ∑ x : X, γ * (Q x).toReal :=
            Finset.sum_le_sum fun x _ ↦ max_le (sub_le_self _ ENNReal.toReal_nonneg)
              (mul_nonneg hγ.1.le ENNReal.toReal_nonneg)
        _ = γ := by rw [← Finset.mul_sum, Q.sum_toReal_eq_one, mul_one]
    have hpow_nn : 0 ≤ γ ^ (α - 2) := Real.rpow_nonneg hγ.1.le _
    rw [Real.norm_of_nonneg (mul_nonneg (hockeyStickDivReal_nonneg γ P.toMeasure Q.toMeasure)
      hpow_nn)]
    calc hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)
        ≤ γ * γ ^ (α - 2) := mul_le_mul_of_nonneg_right hhs_le hpow_nn
      _ = γ ^ (α - 1) := by nth_rw 1 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ.1]; ring_nf

private lemma intervalIntegrable_hs_mul_rpow_one_u {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (α : ℝ) (P Q : PMF X) {u : ℝ} (hu1 : 1 ≤ u) :
    IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume 1 u :=
  ((continuousOn_hs_Ici P Q).mono (Set.Icc_subset_Ici_self.trans
    (Set.Ici_subset_Ici.mpr zero_le_one)) |>.mul (continuousOn_id.rpow_const fun _ hγ ↦
      Or.inl (zero_lt_one.trans_le hγ.1).ne')).intervalIntegrable_of_Icc hu1

private lemma left_piece_reversePinsker_bound {X : Type*} [MeasurableSpace X]
    {α : ℝ} (hα : 1 < α) (P Q : PMF X) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hv : ∀ x : X, v * (Q x).toReal ≤ (P x).toReal)
    (hintv1 : IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume v 1) :
    α * (α - 1) *
        ∫ γ in v..1, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) ≤
      (tvDist P.toMeasure Q.toMeasure / 2) * (α - reversePinskerSlope α v) := by
  rcases eq_or_lt_of_le hv1 with rfl | hv1_lt
  · simp [reversePinskerSlope_one]
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have h1v : 0 < 1 - v := sub_pos.mpr hv1_lt
  let c : ℝ := (tvDist P.toMeasure Q.toMeasure / 2) / (1 - v)
  have hc0 : 0 ≤ c := div_nonneg (div_nonneg tvDist_nonneg zero_le_two) h1v.le
  have hr1 : (-1 : ℝ) < α - 1 := by linarith
  have hr2 : (-1 : ℝ) < α - 2 := by linarith
  have hint_rhs :
      IntervalIntegrable (fun γ : ℝ ↦ c * (γ ^ (α - 1) - v * γ ^ (α - 2))) volume v 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' hr1).sub
      ((intervalIntegral.intervalIntegrable_rpow' hr2).const_mul v)).const_mul c
  have hmono :
      ∫ γ in v..1, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) ≤
        ∫ γ in v..1, c * (γ ^ (α - 1) - v * γ ^ (α - 2)) := by
    refine intervalIntegral.integral_mono_on hv1 hintv1 hint_rhs fun γ hγ ↦ ?_
    have hγ0 : 0 ≤ γ := hv0.trans hγ.1
    have hmul := mul_le_mul_of_nonneg_right
      (hockeyStickDivReal_pmf_le_left P Q hv0 hv1_lt hv hγ) (Real.rpow_nonneg hγ0 (α - 2))
    rw [show ((γ - v) / (1 - v)) * (tvDist P.toMeasure Q.toMeasure / 2) * γ ^ (α - 2) =
      c * ((γ - v) * γ ^ (α - 2)) by dsimp [c]; ring] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ hc0)
    rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
    · simp [le_antisymm hγ.1 hv0, Real.zero_rpow hα_sub.ne']
    · rw [sub_mul, show γ * γ ^ (α - 2) = γ ^ (α - 1) by
        nth_rw 1 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ_pos]; ring_nf]
  have hint_eval :
      ∫ γ in v..1, c * (γ ^ (α - 1) - v * γ ^ (α - 2)) =
        c * ((1 - v ^ α) / α - v * ((1 - v ^ (α - 1)) / (α - 1))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' hr1)
        ((intervalIntegral.intervalIntegrable_rpow' hr2).const_mul v),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr1),
      integral_rpow (Or.inl hr2), Real.one_rpow, Real.one_rpow,
      show α - 1 + 1 = α by ring, show α - 2 + 1 = α - 1 by ring]
  have hvv : v * v ^ (α - 1) = v ^ α := by
    rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · rw [zero_mul, Real.zero_rpow hα₀.ne']
    · nth_rw 1 [← Real.rpow_one v]; rw [← Real.rpow_add hv_pos]; ring_nf
  have halg : α * (α - 1) * (c * ((1 - v ^ α) / α - v * ((1 - v ^ (α - 1)) / (α - 1)))) =
      (tvDist P.toMeasure Q.toMeasure / 2) * (α - reversePinskerSlope α v) := by
    rw [reversePinskerSlope_of_ne_one α hv1_lt.ne]
    dsimp [c]
    rw [show v * ((1 - v ^ (α - 1)) / (α - 1)) = (v - v ^ α) / (α - 1) by
      rw [mul_div_assoc', mul_sub, mul_one, hvv]]
    have hv_ne : v - 1 ≠ 0 := sub_ne_zero.mpr hv1_lt.ne
    field_simp [hα₀.ne', hα_sub.ne', hv_ne, h1v.ne']; ring
  exact (mul_le_mul_of_nonneg_left hmono (mul_nonneg hα₀.le hα_sub.le)).trans_eq
    (by rw [hint_eval, halg])

private lemma right_piece_reversePinsker_bound {X : Type*} [MeasurableSpace X]
    {α : ℝ} (hα : 1 < α) (P Q : PMF X) {u : ℝ}
    (hu1 : 1 ≤ u) (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal)
    (hint1u : IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume 1 u) :
    α * (α - 1) *
        ∫ γ in (1 : ℝ)..u, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) ≤
      (tvDist P.toMeasure Q.toMeasure / 2) * (reversePinskerSlope α u - α) := by
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · simp [reversePinskerSlope_one]
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hu0 : 0 < u := zero_lt_one.trans hu1_lt
  have hu1_pos : 0 < u - 1 := sub_pos.mpr hu1_lt
  let c : ℝ := (tvDist P.toMeasure Q.toMeasure / 2) / (u - 1)
  have hr1 : (-1 : ℝ) < α - 1 := by linarith
  have hr2 : (-1 : ℝ) < α - 2 := by linarith
  have hint_rhs :
      IntervalIntegrable (fun γ : ℝ ↦ c * (u * γ ^ (α - 2) - γ ^ (α - 1))) volume 1 u :=
    (((intervalIntegral.intervalIntegrable_rpow' hr2).const_mul u).sub
      (intervalIntegral.intervalIntegrable_rpow' hr1)).const_mul c
  have hmono :
      ∫ γ in (1 : ℝ)..u, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) ≤
        ∫ γ in (1 : ℝ)..u, c * (u * γ ^ (α - 2) - γ ^ (α - 1)) := by
    refine intervalIntegral.integral_mono_on hu1 hint1u hint_rhs fun γ hγ ↦ ?_
    have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ.1
    have hmul := mul_le_mul_of_nonneg_right
      (hockeyStickDivReal_pmf_le_right P Q hu1_lt hu hγ)
      (Real.rpow_pos_of_pos hγ_pos (α - 2)).le
    rw [show ((u - γ) / (u - 1)) * (tvDist P.toMeasure Q.toMeasure / 2) * γ ^ (α - 2) =
      c * ((u - γ) * γ ^ (α - 2)) by dsimp [c]; ring] at hmul
    refine hmul.trans_eq (congrArg (c * ·) ?_)
    rw [sub_mul, show γ * γ ^ (α - 2) = γ ^ (α - 1) by
      nth_rw 1 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ_pos]; ring_nf]
  have hint_eval :
      ∫ γ in (1 : ℝ)..u, c * (u * γ ^ (α - 2) - γ ^ (α - 1)) =
        c * (u * ((u ^ (α - 1) - 1) / (α - 1)) - (u ^ α - 1) / α) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_rpow' hr2).const_mul u)
        (intervalIntegral.intervalIntegrable_rpow' hr1),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr2),
      integral_rpow (Or.inl hr1), Real.one_rpow, Real.one_rpow,
      show α - 2 + 1 = α - 1 by ring, show α - 1 + 1 = α by ring]
  have huu : u * u ^ (α - 1) = u ^ α := by
    nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu0]; ring_nf
  have halg : α * (α - 1) * (c * (u * ((u ^ (α - 1) - 1) / (α - 1)) - (u ^ α - 1) / α)) =
      (tvDist P.toMeasure Q.toMeasure / 2) * (reversePinskerSlope α u - α) := by
    rw [reversePinskerSlope_of_ne_one α hu1_lt.ne']
    dsimp [c]
    rw [show u * ((u ^ (α - 1) - 1) / (α - 1)) = (u ^ α - u) / (α - 1) by
      rw [mul_div_assoc', mul_sub, mul_one, huu]]
    field_simp [hα₀.ne', hα_sub.ne', hu1_pos.ne']; ring
  exact (mul_le_mul_of_nonneg_left hmono (mul_nonneg hα₀.le hα_sub.le)).trans_eq
    (by rw [hint_eval, halg])

/-- **Binette's reverse Pinsker inequality (real-valued)**: for `1 < α`, finite-alphabet
probability mass functions `P, Q : PMF X`, and `0 ≤ v ≤ 1 ≤ u` satisfying
`v * (Q x).toReal ≤ (P x).toReal ≤ u * (Q x).toReal` for all `x : X`,
`(fAlphaDiv α P.toMeasure Q.toMeasure).toReal` is at most
`(tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst α u v`. -/
theorem fAlphaDiv_toReal_le_tv_mul_reversePinsker {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) {v u : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu1 : 1 ≤ u)
    (hv : ∀ x : X, v * (Q x).toReal ≤ (P x).toReal)
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    (fAlphaDiv α P.toMeasure Q.toMeasure).toReal ≤
      (tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst α u v := by
  have : Fintype X := Fintype.ofFinite X
  have hPQ : ∀ x : X, Q x = 0 → P x = 0 := ac_of_le_mul P Q hu
  have hint01 := intervalIntegrable_hs_mul_rpow_zero_one hα P Q
  have hint1u := intervalIntegrable_hs_mul_rpow_one_u α P Q hu1
  have hint0v : IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume 0 v :=
    hint01.mono_set (by
      rw [Set.uIcc_of_le hv0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hv1)
  have hintv1 : IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume v 1 :=
    hint01.mono_set (by
      rw [Set.uIcc_of_le hv1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left hv0)
  have hzero :
      ∫ γ in (0 : ℝ)..v, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) = 0 := by
    rw [intervalIntegral.integral_of_le hv0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun γ hγ ↦ ?_
    rw [hockeyStickDivReal_pmf_eq_zero_of_nonneg_le P Q hv1 hv hγ.1.le hγ.2, zero_mul]
  have hsplit :
      ∫ γ in (0 : ℝ)..u, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) =
        (∫ γ in v..1, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) +
          ∫ γ in (1 : ℝ)..u, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1u,
      ← intervalIntegral.integral_add_adjacent_intervals hint0v hintv1, hzero, zero_add]
  have hint_nn :
      0 ≤ α * (α - 1) *
        ∫ γ in (0 : ℝ)..u, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) :=
    mul_nonneg (mul_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le)
      (intervalIntegral.integral_nonneg (zero_le_one.trans hu1) fun γ hγ ↦
        mul_nonneg (hockeyStickDivReal_nonneg γ P.toMeasure Q.toMeasure)
          (Real.rpow_nonneg hγ.1 _))
  rw [fAlphaDiv_fintype_of_one_lt_of_ac hα P Q hPQ,
    sum_rpow_sub_one_eq_intervalIntegral hα P Q hPQ hu1 hu, ENNReal.toReal_ofReal hint_nn,
    hsplit, mul_add]
  refine (add_le_add (left_piece_reversePinsker_bound hα P Q hv0 hv1 hv hintv1)
    (right_piece_reversePinsker_bound hα P Q hu1 hu hint1u)).trans_eq ?_
  rw [reversePinskerConst_def]; ring

/-- Finiteness of `fAlphaDiv α P.toMeasure Q.toMeasure` under a uniform upper likelihood-ratio
bound `(P x).toReal ≤ u * (Q x).toReal`. -/
theorem fAlphaDiv_ne_top_of_le_mul {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) {u : ℝ}
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    fAlphaDiv α P.toMeasure Q.toMeasure ≠ ⊤ := by
  have : Fintype X := Fintype.ofFinite X
  rw [fAlphaDiv_fintype_of_one_lt_of_ac hα P Q (ac_of_le_mul P Q hu)]
  exact ENNReal.ofReal_ne_top

/-- **Binette's reverse Pinsker inequality (extended-nonnegative)**: for `1 < α`, finite-alphabet
probability mass functions `P, Q : PMF X`, and `0 ≤ v ≤ 1 ≤ u` satisfying
`v * (Q x).toReal ≤ (P x).toReal ≤ u * (Q x).toReal` for all `x : X`,
`fAlphaDiv α P.toMeasure Q.toMeasure` is bounded by
`ENNReal.ofReal ((tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst α u v)`. -/
theorem fAlphaDiv_le_tv_mul_reversePinsker {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) {v u : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu1 : 1 ≤ u)
    (hv : ∀ x : X, v * (Q x).toReal ≤ (P x).toReal)
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    fAlphaDiv α P.toMeasure Q.toMeasure ≤
      ENNReal.ofReal ((tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst α u v) := by
  rw [← ENNReal.ofReal_toReal (fAlphaDiv_ne_top_of_le_mul hα P Q hu)]
  exact ENNReal.ofReal_le_ofReal
    (fAlphaDiv_toReal_le_tv_mul_reversePinsker hα P Q hv0 hv1 hu1 hv hu)

/-- **Credal-family reverse Pinsker inequality**: for `1 < α`, a family `Pset : Set (PMF X)` with
every `Q ∈ Pset` strictly positive everywhere and `BddAbove (probRatioSet Pset)`, and any
`P, Q ∈ Pset`, `fAlphaDiv α P.toMeasure Q.toMeasure` is bounded by
`ENNReal.ofReal ((tvDist P.toMeasure Q.toMeasure / 2) *
  reversePinskerConst α (probRatioMax Pset) (probRatioMin Pset))`. -/
theorem fAlphaDiv_le_tv_mul_reversePinsker_of_mem {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {Pset : Set (PMF X)}
    (hbdd : BddAbove (probRatioSet Pset))
    (hpos : ∀ Q ∈ Pset, ∀ x : X, 0 < (Q x).toReal)
    {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset) :
    fAlphaDiv α P.toMeasure Q.toMeasure ≤
      ENNReal.ofReal ((tvDist P.toMeasure Q.toMeasure / 2) *
        reversePinskerConst α (probRatioMax Pset) (probRatioMin Pset)) :=
  fAlphaDiv_le_tv_mul_reversePinsker hα P Q (probRatioMin_nonneg Pset)
    (probRatioMin_le_one ⟨P, hP⟩) (one_le_probRatioMax ⟨P, hP⟩ hbdd hpos)
    (fun x ↦ probRatioMin_mul_le_of_mem hP hQ x)
    (fun x ↦ le_probRatioMax_mul_of_mem hbdd hP hQ (hpos Q hQ x))

/-- **Sason--Verd\'u one-sided reverse Pinsker inequality**: taking `v = 0` with `1 < u` and
`(P x).toReal ≤ u * (Q x).toReal` yields
`fAlphaDiv α P.toMeasure Q.toMeasure ≤
  ENNReal.ofReal ((tvDist P.toMeasure Q.toMeasure / 2) * ((u ^ α - u) / (u - 1)))`. -/
theorem fAlphaDiv_le_tv_mul_sasonVerdu {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) {u : ℝ}
    (hu1 : 1 < u) (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    fAlphaDiv α P.toMeasure Q.toMeasure ≤
      ENNReal.ofReal ((tvDist P.toMeasure Q.toMeasure / 2) * ((u ^ α - u) / (u - 1))) := by
  have hle := fAlphaDiv_le_tv_mul_reversePinsker hα P Q le_rfl zero_le_one hu1.le
    (fun x ↦ by rw [zero_mul]; exact ENNReal.toReal_nonneg) hu
  rwa [reversePinskerConst_zero_eq (zero_lt_one.trans hα) hu1.ne'] at hle

end BinetteReversePinsker

/-! ### R\'enyi reverse Pinsker bound and asymptotic max-divergence recovery -/

section RenyiAndMaxDivLimit

/-- **R\'enyi reverse Pinsker bound**: for `1 < α`, `P, Q : PMF X`, and `0 ≤ v ≤ 1 ≤ u` with
`v * (Q x).toReal ≤ (P x).toReal ≤ u * (Q x).toReal`,
`renyiDiv (ENNReal.ofReal α) P.toMeasure Q.toMeasure` is bounded above by
`ENNReal.ofReal ((α - 1)⁻¹ * Real.log
  ((tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst α u v + 1))`. -/
theorem renyiDiv_ofReal_le_reversePinsker {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) {v u : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu1 : 1 ≤ u)
    (hv : ∀ x : X, v * (Q x).toReal ≤ (P x).toReal)
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    renyiDiv (ENNReal.ofReal α) P.toMeasure Q.toMeasure ≤
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log
        ((tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst α u v + 1)) := by
  rw [renyiDiv_ofReal_eq_of_one_lt hα P.toMeasure Q.toMeasure
    (fAlphaDiv_ne_top_of_le_mul hα P Q hu)]
  refine ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr hα).le))
  exact Real.log_le_log (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
    (by gcongr; exact fAlphaDiv_toReal_le_tv_mul_reversePinsker hα P Q hv0 hv1 hu1 hv hu)

/-- **Asymptotic limit of the R\'enyi reverse Pinsker upper bound**: for `1 < u`, `0 ≤ v ≤ 1`,
and `0 < c`, `(α - 1)⁻¹ * Real.log (c * reversePinskerConst α u v + 1)` converges to `Real.log u`
as `α → ∞`. -/
theorem tendsto_reversePinsker_renyiBound_atTop {u v c : ℝ} (hu : 1 < u) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ (α - 1)⁻¹ * Real.log (c * reversePinskerConst α u v + 1))
      atTop (𝓝 (Real.log u)) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hu1_pos : 0 < u - 1 := sub_pos.mpr hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu
  let K₁ : ℝ := c / (2 * (u - 1))
  let K₂ : ℝ := c / (u - 1) + 1
  have hK₁ : 0 < K₁ := div_pos hc (mul_pos zero_lt_two hu1_pos)
  have hK₂ : 0 < K₂ := add_pos (div_pos hc hu1_pos) zero_lt_one
  have hinv : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun α : ℝ ↦ 1 + (α - 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    field_simp [(sub_pos.mpr hα).ne']; ring
  have hlim_bound : ∀ K : ℝ,
      Tendsto (fun α : ℝ ↦ (α - 1)⁻¹ * Real.log K + (α / (α - 1)) * Real.log u)
        atTop (𝓝 (Real.log u)) := fun K ↦ by
    simpa using (hinv.mul_const (Real.log K)).add (hratio.mul_const (Real.log u))
  have hupper : ∀ᶠ α : ℝ in atTop,
      (α - 1)⁻¹ * Real.log (c * reversePinskerConst α u v + 1) ≤
        (α - 1)⁻¹ * Real.log K₂ + (α / (α - 1)) * Real.log u := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hconst_le : reversePinskerConst α u v ≤ u ^ α / (u - 1) := by
      rw [reversePinskerConst_def, reversePinskerSlope_of_ne_one α hu.ne']
      refine (sub_le_self _ (zero_le_one.trans (one_le_reversePinskerSlope hα hv0))).trans ?_
      exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hu1_pos.le
    have h1_le_uα : 1 ≤ u ^ α := Real.one_le_rpow hu.le (zero_lt_one.trans hα).le
    have harg_le : c * reversePinskerConst α u v + 1 ≤ K₂ * u ^ α := by
      calc c * reversePinskerConst α u v + 1
          ≤ c * (u ^ α / (u - 1)) + 1 := by gcongr
        _ = (c / (u - 1)) * u ^ α + 1 := by ring
        _ ≤ (c / (u - 1)) * u ^ α + u ^ α := by gcongr
        _ = K₂ * u ^ α := by dsimp [K₂]; ring
    have harg_pos : 0 < c * reversePinskerConst α u v + 1 := add_pos_of_nonneg_of_pos
      (mul_nonneg hc.le (reversePinskerConst_nonneg hα hv0 (hv1.trans hu.le))) zero_lt_one
    have hlog := Real.log_le_log harg_pos harg_le
    rw [Real.log_mul hK₂.ne' (Real.rpow_pos_of_pos hu0 α).ne', Real.log_rpow hu0] at hlog
    calc (α - 1)⁻¹ * Real.log (c * reversePinskerConst α u v + 1)
        ≤ (α - 1)⁻¹ * (Real.log K₂ + α * Real.log u) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (sub_pos.mpr hα).le)
      _ = (α - 1)⁻¹ * Real.log K₂ + (α / (α - 1)) * Real.log u := by
          rw [mul_add, div_eq_inv_mul]; ring
  have hsmall_alpha :
      Tendsto (fun α : ℝ ↦ ((u - 1)⁻¹ + α) * Real.exp (-(α * Real.log u))) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun α : ℝ ↦ α * Real.log u) atTop atTop :=
      tendsto_id.atTop_mul_const hlogu_pos
    have h0 : Tendsto (fun α : ℝ ↦ Real.exp (-(α * Real.log u))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hscaled
    have h1 : Tendsto (fun α : ℝ ↦ (α * Real.log u) * Real.exp (-(α * Real.log u)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscaled
    have hcomb := (h0.const_mul (u - 1)⁻¹).add (h1.const_mul (Real.log u)⁻¹)
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb.congr fun α ↦ by field_simp [hlogu_pos.ne']
  have hdom_alpha : ∀ᶠ α : ℝ in atTop,
      ((u - 1)⁻¹ + α) ≤ (1 / (2 * (u - 1))) * u ^ α := by
    have hlt :=
      hsmall_alpha.eventually (gt_mem_nhds (div_pos one_pos (mul_pos zero_lt_two hu1_pos)))
    filter_upwards [hlt] with α hα
    rw [Real.rpow_def_of_pos hu0, mul_comm (Real.log u) α]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hα
    linarith [hα.le]
  have hlower : ∀ᶠ α : ℝ in atTop,
      (α - 1)⁻¹ * Real.log K₁ + (α / (α - 1)) * Real.log u ≤
        (α - 1)⁻¹ * Real.log (c * reversePinskerConst α u v + 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hdom_alpha] with α hα hdom
    have hslope_v : reversePinskerSlope α v ≤ α := by
      simpa [reversePinskerSlope_one] using monotoneOn_reversePinskerSlope hα hv0 zero_le_one hv1
    have hconst_ge : (1 / (2 * (u - 1))) * u ^ α ≤ reversePinskerConst α u v := by
      rw [reversePinskerConst_def, reversePinskerSlope_of_ne_one α hu.ne']
      have hhalf : (1 / (2 * (u - 1))) * u ^ α =
          u ^ α / (u - 1) - (1 / (2 * (u - 1))) * u ^ α := by field_simp [hu1_pos.ne']; ring
      have hsplit_u : u ^ α / (u - 1) - ((u - 1)⁻¹ + α) = (u ^ α - 1) / (u - 1) - α := by
        field_simp [hu1_pos.ne']; ring
      linarith
    have harg_ge : K₁ * u ^ α ≤ c * reversePinskerConst α u v + 1 := by
      calc K₁ * u ^ α
          = c * ((1 / (2 * (u - 1))) * u ^ α) := by dsimp [K₁]; ring
        _ ≤ c * reversePinskerConst α u v := mul_le_mul_of_nonneg_left hconst_ge hc.le
        _ ≤ c * reversePinskerConst α u v + 1 := le_add_of_nonneg_right zero_le_one
    have hlog := Real.log_le_log (mul_pos hK₁ (Real.rpow_pos_of_pos hu0 α)) harg_ge
    rw [Real.log_mul hK₁.ne' (Real.rpow_pos_of_pos hu0 α).ne', Real.log_rpow hu0] at hlog
    calc (α - 1)⁻¹ * Real.log K₁ + (α / (α - 1)) * Real.log u
        = (α - 1)⁻¹ * (Real.log K₁ + α * Real.log u) := by
          rw [mul_add, div_eq_inv_mul]; ring
      _ ≤ (α - 1)⁻¹ * Real.log (c * reversePinskerConst α u v + 1) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (sub_pos.mpr hα).le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_bound K₁) (hlim_bound K₂) hlower hupper

/-- **Asymptotic recovery of the max-divergence domination bound**: for finite-alphabet
probability mass functions `P, Q : PMF X` satisfying `(P x).toReal ≤ u * (Q x).toReal` for all
`x : X`, `maxDiv P.toMeasure Q.toMeasure ≤ ENNReal.ofReal (Real.log u)`, obtained in the
nontrivial case `P ≠ Q` as the $\alpha \to \infty$ limit of
`renyiDiv_ofReal_le_reversePinsker`. -/
theorem maxDiv_le_log_of_le_mul {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) {u : ℝ}
    (hu : ∀ x : X, (P x).toReal ≤ u * (Q x).toReal) :
    maxDiv P.toMeasure Q.toMeasure ≤ ENNReal.ofReal (Real.log u) := by
  have : Fintype X := Fintype.ofFinite X
  by_cases hPQ : P = Q
  · subst hPQ; rw [maxDiv_self]; exact bot_le
  · have hu1 : 1 ≤ u := by
      have hsum : ∑ x : X, (P x).toReal ≤ ∑ x : X, u * (Q x).toReal :=
        Finset.sum_le_sum fun x _ ↦ hu x
      rwa [P.sum_toReal_eq_one, ← Finset.mul_sum, Q.sum_toReal_eq_one, mul_one] at hsum
    have hu_lt : 1 < u := by
      refine lt_of_le_of_ne hu1 ?_
      rintro rfl
      apply hPQ
      ext x
      have hle : ∀ y : X, (P y).toReal ≤ (Q y).toReal := fun y ↦ by
        simpa only [one_mul] using hu y
      have h1 : ∑ y : X, ((Q y).toReal - (P y).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, Q.sum_toReal_eq_one, P.sum_toReal_eq_one, sub_self]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (hle y)).1
        h1 x (Finset.mem_univ x)
      rw [← ENNReal.ofReal_toReal (P.apply_ne_top x), ← ENNReal.ofReal_toReal (Q.apply_ne_top x),
        show (P x).toReal = (Q x).toReal by linarith]
    have htv_pos : 0 < tvDist P.toMeasure Q.toMeasure / 2 :=
      div_pos (lt_of_le_of_ne tvDist_nonneg fun h0 ↦
        hPQ (PMF.toMeasure_injective (tvDist_eq_zero_iff.1 h0.symm))) zero_lt_two
    have hlim_rhs : Tendsto (fun α : ℝ ↦ ENNReal.ofReal ((α - 1)⁻¹ * Real.log
        ((tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst α u 0 + 1)))
        atTop (𝓝 (ENNReal.ofReal (Real.log u))) :=
      (ENNReal.continuous_ofReal.tendsto (Real.log u)).comp
        (tendsto_reversePinsker_renyiBound_atTop hu_lt le_rfl zero_le_one htv_pos)
    refine le_of_tendsto_of_tendsto tendsto_renyiDiv_ofReal_atTop hlim_rhs ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact renyiDiv_ofReal_le_reversePinsker hα P Q le_rfl zero_le_one hu_lt.le
      (fun x ↦ by rw [zero_mul]; exact ENNReal.toReal_nonneg) hu

end RenyiAndMaxDivLimit

/-! ### Exact attainment witnesses on `Bool` -/

section AttainmentWitnesses

private noncomputable def boolBernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

private lemma boolBernoulli_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal (if true then p else 1 - p)).toReal = p
  simp only [↓reduceIte, ENNReal.toReal_ofReal hp0]

private lemma boolBernoulli_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p hp0 hp1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (if false then p else 1 - p)).toReal = 1 - p
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- **Exact attainment of Binette's reverse Pinsker inequality at `α = 2`**: on `Bool`,
`P = Bernoulli(3/4)` and `Q = Bernoulli(1/2)` satisfy `0 < tvDist P.toMeasure Q.toMeasure`,
`(1/2) Q ≤ P ≤ (3/2) Q`, and equality `(fAlphaDiv 2 P.toMeasure Q.toMeasure).toReal = 1 / 4 =
(tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst 2 (3/2) (1/2)`. -/
theorem exists_bool_reversePinsker_attained_two :
    ∃ P Q : PMF Bool,
      0 < tvDist P.toMeasure Q.toMeasure ∧
      (∀ b : Bool, (1 / 2 : ℝ) * (Q b).toReal ≤ (P b).toReal ∧
        (P b).toReal ≤ (3 / 2 : ℝ) * (Q b).toReal) ∧
      (fAlphaDiv 2 P.toMeasure Q.toMeasure).toReal = 1 / 4 ∧
      (tvDist P.toMeasure Q.toMeasure / 2) * reversePinskerConst 2 (3 / 2) (1 / 2) = 1 / 4 := by
  let P := boolBernoulli (3 / 4) (by norm_num) (by norm_num)
  let Q := boolBernoulli (1 / 2) (by norm_num) (by norm_num)
  have hPt : (P true).toReal = 3 / 4 := boolBernoulli_true _ _
  have hPf : (P false).toReal = 1 / 4 := by
    rw [boolBernoulli_false (p := 3 / 4) (by norm_num) (by norm_num)]; norm_num
  have hQt : (Q true).toReal = 1 / 2 := boolBernoulli_true _ _
  have hQf : (Q false).toReal = 1 / 2 := by
    rw [boolBernoulli_false (p := 1 / 2) (by norm_num) (by norm_num)]; norm_num
  have htv : tvDist P.toMeasure Q.toMeasure = 1 / 2 := by
    have h1 := hockeyStickDivReal_one_eq_tvDist_div_two P.toMeasure Q.toMeasure
    rw [hockeyStickDivReal_pmf_eq_sum_sub_of_le_one P Q zero_le_one le_rfl,
      Fintype.sum_bool, hPt, hPf, hQt, hQf] at h1
    norm_num at h1; linarith
  have hconst : reversePinskerConst 2 (3 / 2) (1 / 2) = 1 := by
    rw [reversePinskerConst_def, reversePinskerSlope_of_ne_one 2 (by norm_num),
      reversePinskerSlope_of_ne_one 2 (by norm_num)]
    norm_num
  have hPQ : ∀ b : Bool, Q b = 0 → P b = 0 := fun b hb ↦ by
    have hb0 : (Q b).toReal = 0 := by rw [hb, ENNReal.toReal_zero]
    cases b <;> [rw [hQf] at hb0; rw [hQt] at hb0] <;> norm_num at hb0
  have hfDiv : (fAlphaDiv 2 P.toMeasure Q.toMeasure).toReal = 1 / 4 := by
    rw [fAlphaDiv_fintype_of_one_lt_of_ac (by norm_num : (1 : ℝ) < 2) P Q hPQ,
      show Finset.univ.filter (fun b : Bool ↦ (0 : ℝ) < (Q b).toReal) = Finset.univ by
        ext b; cases b <;> simp [hQt, hQf],
      Fintype.sum_bool, hPt, hPf, hQt, hQf]
    norm_num
  refine ⟨P, Q, by rw [htv]; norm_num, fun b ↦ ?_, hfDiv, by rw [htv, hconst]; norm_num⟩
  cases b <;> simp only [hPt, hPf, hQt, hQf] <;> constructor <;> norm_num

/-- **Exact attainment of the Sason--Verd\'u reverse Pinsker inequality**: for every `α > 1` and
`0 < t < 1`, taking `P = δ_true` and `Q = Bernoulli(1 - t)` on `Bool` with `v = 0` and
`u = (1 - t)⁻¹` achieves equality in `fAlphaDiv_le_tv_mul_sasonVerdu` with
`0 < tvDist P.toMeasure Q.toMeasure`. -/
theorem exists_bool_reversePinsker_sasonVerdu_attained {α t : ℝ} (hα : 1 < α)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ P Q : PMF Bool,
      0 < tvDist P.toMeasure Q.toMeasure ∧
      (∀ b : Bool, (P b).toReal ≤ (1 - t)⁻¹ * (Q b).toReal) ∧
      fAlphaDiv α P.toMeasure Q.toMeasure =
        ENNReal.ofReal ((tvDist P.toMeasure Q.toMeasure / 2) *
          (((1 - t)⁻¹ ^ α - (1 - t)⁻¹) / ((1 - t)⁻¹ - 1))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let P : PMF Bool := PMF.pure true
  let Q := boolBernoulli (1 - t) h1t.le (by linarith)
  have hPt : (P true).toReal = 1 := by simp [P]
  have hPf : (P false).toReal = 0 := by simp [P]
  have hQt : (Q true).toReal = 1 - t := boolBernoulli_true _ _
  have hQf : (Q false).toReal = t := by
    rw [boolBernoulli_false (p := 1 - t) h1t.le (by linarith)]; ring
  have htv : tvDist P.toMeasure Q.toMeasure = 2 * t := by
    have h1 := hockeyStickDivReal_one_eq_tvDist_div_two P.toMeasure Q.toMeasure
    rw [hockeyStickDivReal_pmf_eq_sum_sub_of_le_one P Q zero_le_one le_rfl,
      Fintype.sum_bool, hPt, hPf, hQt, hQf, show (1 : ℝ) * (1 - t) - 1 = -t by ring,
      show (1 : ℝ) * t - 0 = t by ring, max_eq_right (neg_nonpos.mpr ht0.le),
      max_eq_left ht0.le] at h1
    linarith
  have hPQ : ∀ b : Bool, Q b = 0 → P b = 0 := fun b hb ↦ by
    have hb0 : (Q b).toReal = 0 := by rw [hb, ENNReal.toReal_zero]
    cases b <;> [rw [hQf] at hb0; rw [hQt] at hb0] <;> linarith
  have hfDiv : fAlphaDiv α P.toMeasure Q.toMeasure =
      ENNReal.ofReal ((1 - t) * ((1 - t)⁻¹ ^ α - 1) - t) := by
    rw [fAlphaDiv_fintype_of_one_lt_of_ac hα P Q hPQ,
      show Finset.univ.filter (fun b : Bool ↦ (0 : ℝ) < (Q b).toReal) = Finset.univ by
        ext b; cases b <;> simp [hQt, hQf, h1t, ht0],
      Fintype.sum_bool, hPt, hPf, hQt, hQf, zero_div,
      Real.zero_rpow (zero_lt_one.trans hα).ne', one_div]
    congr 1; ring
  have hu1_ne : (1 - t)⁻¹ - 1 ≠ 0 :=
    (sub_pos.mpr ((one_lt_inv₀ h1t).mpr (by linarith))).ne'
  have halg : (1 - t) * ((1 - t)⁻¹ ^ α - 1) - t =
      (tvDist P.toMeasure Q.toMeasure / 2) *
        (((1 - t)⁻¹ ^ α - (1 - t)⁻¹) / ((1 - t)⁻¹ - 1)) := by
    rw [htv, show 2 * t / 2 = t by ring]
    field_simp [h1t.ne', hu1_ne, ht0.ne']; ring
  refine ⟨P, Q, by rw [htv]; positivity, fun b ↦ ?_, by rw [hfDiv, halg]⟩
  cases b
  · rw [hPf, hQf]; positivity
  · rw [hPt, hQt, inv_mul_cancel₀ h1t.ne']

end AttainmentWitnesses

end PaperLib.InformationTheory
