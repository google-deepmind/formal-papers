module

public import PaperLib.Probability.Gaussian.BivariateComparison
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Slepian's Inequality and Smooth Order-Statistic Approximation

This module establishes Slepian's comparison inequality for order statistics of Gaussian arrays
with independent columns and derives classical Slepian's lemma for centered unit-variance
multivariate Gaussian vectors, proved under standard Lean axioms by smooth Gaussian mollification
and Gaussian interpolation. It also exports the smooth order-statistic indicator approximation and
its derivative bounds and limit lemmas for downstream quantitative Gaussian comparison.

## Main declarations

* `ProbabilityTheory.smoothInd`, `ProbabilityTheory.smoothInd_def`,
  `ProbabilityTheory.smoothInd_apply`, `ProbabilityTheory.smoothInd_mem_Icc`,
  `ProbabilityTheory.contDiff_smoothInd`: smooth Gaussian step indicator `x ↦ Φ((u - x) / ε)` and
  its bounds and `C²` regularity.
* `ProbabilityTheory.smoothOrderStat`, `ProbabilityTheory.smoothOrderStat_def`,
  `ProbabilityTheory.smoothOrderStat_nonneg`, `ProbabilityTheory.smoothOrderStat_le_one`,
  `ProbabilityTheory.contDiff_smoothOrderStat`, `ProbabilityTheory.abs_partial₁_smoothOrderStat_le`,
  `ProbabilityTheory.continuous_partial₂_smoothOrderStat`,
  `ProbabilityTheory.partial₂_smoothOrderStat_ne_nonneg`,
  `ProbabilityTheory.partial₂_smoothOrderStat_le_sum`,
  `ProbabilityTheory.exists_bound_partial₂_smoothOrderStat`,
  `ProbabilityTheory.tendsto_integral_smoothOrderStat`: multilinear smooth order-statistic
  product functional, derivative bounds, and convergence in expectation as `ε → 0⁺`.
* `ProbabilityTheory.array_hasLaw_orderStat`: covariance-matrix reduction for `HasGaussianLaw`
  arrays.
* `ProbabilityTheory.orderStat_slepian_le`,
  `ProbabilityTheory.orderStat_slepian_le_of_hasGaussianLaw`: Slepian's comparison inequality for
  the `r`-th largest order statistics of Gaussian arrays with independent columns.
* `ProbabilityTheory.slepian_le`, `ProbabilityTheory.slepian_le_of_hasGaussianLaw`: classical
  Slepian's lemma for centered unit-variance multivariate Gaussian vectors.

## References

* Zhijun Ning, Zhongquan Tan, *The asymptotic relation between the first crossing point and the
  last exit time of Gaussian order statistics sequences*, arXiv:2303.01088 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Multilinear Order-Statistic Indicator Polynomial -/

section OrderStatPoly

private def orderStatPoly (d r : ℕ) (t : Fin d → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ d - r + 1 ≤ S.card),
    (∏ l ∈ S, t l) * (∏ l ∈ Sᶜ, (1 - t l))

private def orderStatPolyDeriv (d r : ℕ) (k : Fin d) (t : Fin d → ℝ) : ℝ :=
  ∑ T ∈ (Finset.univ.erase k).powersetCard (r - 1),
    (∏ l ∈ T, (1 - t l)) * (∏ l ∈ (Finset.univ.erase k) \ T, t l)

private def orderStatPolyConst (d r : ℕ) (k : Fin d) (t : Fin d → ℝ) : ℝ :=
  ∑ U ∈ (Finset.univ.erase k).powerset.filter (fun U ↦ d - r + 1 ≤ U.card),
    (∏ l ∈ U, t l) * (∏ l ∈ (Finset.univ.erase k) \ U, (1 - t l))

private lemma sum_powerset_prod_mul_sdiff {α : Type*} [DecidableEq α]
    (A : Finset α) (t : α → ℝ) :
    ∑ U ∈ A.powerset, (∏ l ∈ U, t l) * (∏ l ∈ A \ U, (1 - t l)) = 1 := by
  have h := Finset.prod_add (s := A) (f := t) (g := fun l ↦ 1 - t l)
  have h1 : ∏ l ∈ A, (t l + (1 - t l)) = 1 := by simp [add_sub_cancel]
  rw [h1] at h
  exact h.symm

private lemma orderStatPoly_nonneg (d r : ℕ) {t : Fin d → ℝ}
    (ht : ∀ l, t l ∈ Icc (0 : ℝ) 1) : 0 ≤ orderStatPoly d r t :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun l _ ↦ (ht l).1)
    (Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (ht l).2)

private lemma orderStatPoly_le_one (d r : ℕ) {t : Fin d → ℝ}
    (ht : ∀ l, t l ∈ Icc (0 : ℝ) 1) : orderStatPoly d r t ≤ 1 := by
  have h1 : ∑ S : Finset (Fin d), (∏ l ∈ S, t l) * (∏ l ∈ Sᶜ, (1 - t l)) = 1 := by
    have h := sum_powerset_prod_mul_sdiff (Finset.univ : Finset (Fin d)) t
    rw [Finset.powerset_univ] at h
    convert h using 2
  rw [← h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ ?_
  exact mul_nonneg (Finset.prod_nonneg fun l _ ↦ (ht l).1)
    (Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (ht l).2)

private lemma orderStatPoly_indicator {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (x : Fin d → ℝ) (u : ℝ) :
    orderStatPoly d r (fun l ↦ if x l ≤ u then 1 else 0) =
      if TauCeti.orderStatistic ⟨d - r, by omega⟩ x ≤ u then 1 else 0 := by
  let A : Finset (Fin d) := Finset.univ.filter (fun l ↦ x l ≤ u)
  have hterm : ∀ S : Finset (Fin d),
      (∏ l ∈ S, (if x l ≤ u then (1 : ℝ) else 0)) *
        (∏ l ∈ Sᶜ, (1 - if x l ≤ u then (1 : ℝ) else 0)) =
        if S = A then 1 else 0 := by
    intro S
    by_cases hSA : S = A
    · subst hSA
      have h1 : ∏ l ∈ A, (if x l ≤ u then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2]
      have h2 : ∏ l ∈ Aᶜ, (1 - if x l ≤ u then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun l hl ↦ by
          have hnot : ¬ x l ≤ u := fun hx ↦
            (Finset.mem_compl.mp hl) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
          simp [hnot]
      simp [h1, h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hSA h).elim]
      by_cases hsub : S ⊆ A
      · have hssub : ∃ l ∈ A, l ∉ S := by
          by_contra hall; push Not at hall
          exact hSA (Finset.Subset.antisymm hsub hall)
        obtain ⟨l, hlA, hlS⟩ := hssub
        have h2 : ∏ m ∈ Sᶜ, (1 - if x m ≤ u then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_compl.mpr hlS) (by simp [(Finset.mem_filter.mp hlA).2])
        simp [h2]
      · obtain ⟨l, hlS, hlA⟩ := Finset.not_subset.mp hsub
        have hnot : ¬ x l ≤ u := fun hx ↦ hlA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        have h1 : ∏ m ∈ S, (if x m ≤ u then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hlS (by simp [hnot])
        simp [h1]
  unfold orderStatPoly
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  have hiff : d - r + 1 ≤ A.card ↔ TauCeti.orderStatistic ⟨d - r, by omega⟩ x ≤ u := by
    rw [TauCeti.orderStatistic_le_iff]
    simp only [A]
    omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : TauCeti.orderStatistic ⟨d - r, by omega⟩ x ≤ u
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr h)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h (hiff.mp hc)).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

private lemma orderStatPoly_update_eq_affine {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (k : Fin d) (t : Fin d → ℝ) (s : ℝ) :
    orderStatPoly d r (Function.update t k s) =
      s * orderStatPolyDeriv d r k t + orderStatPolyConst d r k t := by
  let E : Finset (Fin d) := Finset.univ.erase k
  let w : Finset (Fin d) → ℝ := fun U ↦ (∏ l ∈ U, t l) * (∏ l ∈ E \ U, (1 - t l))
  let Fset : Finset (Finset (Fin d)) :=
    Finset.univ.filter (fun S : Finset (Fin d) ↦ d - r + 1 ≤ S.card)
  have hsplit : orderStatPoly d r (Function.update t k s) =
      (∑ S ∈ Fset.filter (fun S ↦ k ∈ S),
        (∏ l ∈ S, Function.update t k s l) * (∏ l ∈ Sᶜ, (1 - Function.update t k s l))) +
      (∑ S ∈ Fset.filter (fun S ↦ k ∉ S),
        (∏ l ∈ S, Function.update t k s l) * (∏ l ∈ Sᶜ, (1 - Function.update t k s l))) := by
    unfold orderStatPoly
    exact (Finset.sum_filter_add_sum_filter_not Fset (fun S ↦ k ∈ S) _).symm
  have h_in :
      ∑ S ∈ Fset.filter (fun S ↦ k ∈ S),
        (∏ l ∈ S, Function.update t k s l) * (∏ l ∈ Sᶜ, (1 - Function.update t k s l)) =
      ∑ U ∈ E.powerset.filter (fun U ↦ d - r ≤ U.card), s * w U := by
    refine Finset.sum_nbij' (fun S ↦ S.erase k) (fun U ↦ insert k U) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, Fset, E] at hS ⊢
      exact ⟨Finset.erase_subset_erase k (Finset.subset_univ S),
        by have := Finset.card_erase_of_mem hS.2; omega⟩
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset, Fset, E] at hU ⊢
      have hkU : k ∉ U := fun hk ↦ (Finset.mem_erase.mp (hU.1 hk)).1 rfl
      exact ⟨⟨Finset.mem_univ _, by rw [Finset.card_insert_of_notMem hkU]; omega⟩,
        Finset.mem_insert_self k U⟩
    · intro S hS; exact Finset.insert_erase (Finset.mem_filter.mp hS).2
    · intro U hU
      exact Finset.erase_insert fun hk ↦
        (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1) hk)).1 rfl
    · intro S hS
      have hkS : k ∈ S := (Finset.mem_filter.mp hS).2
      have h1 : ∏ l ∈ S, Function.update t k s l = s * ∏ l ∈ S.erase k, t l := by
        rw [← Finset.mul_prod_erase S _ hkS, Function.update_self]
        exact congrArg (s * ·) (Finset.prod_congr rfl fun l hl ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _)
      have hcompl : Sᶜ = E \ S.erase k := by
        ext l; by_cases hlk : l = k <;> simp [E, hlk, hkS]
      have h2 : ∏ l ∈ Sᶜ, (1 - Function.update t k s l) = ∏ l ∈ E \ S.erase k, (1 - t l) := by
        rw [hcompl]
        exact Finset.prod_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hl).1).1]
      rw [h1, h2]; dsimp only [w]; ring
  have h_not :
      ∑ S ∈ Fset.filter (fun S ↦ k ∉ S),
        (∏ l ∈ S, Function.update t k s l) * (∏ l ∈ Sᶜ, (1 - Function.update t k s l)) =
      ∑ U ∈ E.powerset.filter (fun U ↦ d - r + 1 ≤ U.card), (1 - s) * w U := by
    have hset : Fset.filter (fun S ↦ k ∉ S) = E.powerset.filter (fun U ↦ d - r + 1 ≤ U.card) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and, Fset, E]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun l hl ↦ Finset.mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hl),
        Finset.mem_univ _⟩, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, fun hk ↦ (Finset.mem_erase.mp (h1 hk)).1 rfl⟩⟩
    rw [hset]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hUsub : U ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hkU : k ∉ U := fun hk ↦ (Finset.mem_erase.mp (hUsub hk)).1 rfl
    have h1 : ∏ l ∈ U, Function.update t k s l = ∏ l ∈ U, t l :=
      Finset.prod_congr rfl fun l hl ↦ Function.update_of_ne (Finset.mem_erase.mp (hUsub hl)).1 _ _
    have hcompl : Uᶜ = insert k (E \ U) := by
      ext l; by_cases hlk : l = k <;> simp [E, hlk, hkU]
    have h2 : ∏ l ∈ Uᶜ, (1 - Function.update t k s l) = (1 - s) * ∏ l ∈ E \ U, (1 - t l) := by
      have hnk : k ∉ E \ U := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      rw [hcompl, Finset.prod_insert hnk, Function.update_self]
      exact congrArg ((1 - s) * ·) (Finset.prod_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hl).1).1])
    rw [h1, h2]; dsimp only [w]; ring
  have hpart : E.powerset.filter (fun U ↦ d - r ≤ U.card) =
      E.powersetCard (d - r) ∪ E.powerset.filter (fun U ↦ d - r + 1 ≤ U.card) := by
    ext U; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powerset,
      Finset.mem_powersetCard]
    by_cases hsub : U ⊆ E <;> simp [hsub]; omega
  have hdisj : Disjoint (E.powersetCard (d - r))
      (E.powerset.filter (fun U ↦ d - r + 1 ≤ U.card)) := by
    rw [Finset.disjoint_left]; intro U h1 h2
    simp only [Finset.mem_powersetCard, Finset.mem_filter] at h1 h2; omega
  have hbij : ∑ U ∈ E.powersetCard (d - r), w U = orderStatPolyDeriv d r k t := by
    unfold orderStatPolyDeriv
    have hEcard : E.card = d - 1 := by simp [E, Finset.card_erase_of_mem]
    refine Finset.sum_nbij' (fun U ↦ E \ U) (fun T ↦ E \ T) ?_ ?_ ?_ ?_ ?_
    · intro U hU; rw [Finset.mem_powersetCard] at hU ⊢
      exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hU.1, hEcard, hU.2]; omega⟩
    · intro T hT; rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hT.1, hEcard, hT.2]; omega⟩
    · intro U hU; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hU).1
    · intro T hT; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hT).1
    · intro U hU; dsimp only [w]
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hU).1, mul_comm]
  rw [hsplit, h_in, h_not, hpart, Finset.sum_union hdisj, add_assoc, ← Finset.sum_add_distrib,
    ← Finset.mul_sum, hbij]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_orderStatPoly_update {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (k : Fin d) (t : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ orderStatPoly d r (Function.update t k s))
      (orderStatPolyDeriv d r k t) (t k) := by
  have heq : (fun s : ℝ ↦ orderStatPoly d r (Function.update t k s)) =
      fun s : ℝ ↦ s * orderStatPolyDeriv d r k t + orderStatPolyConst d r k t :=
    funext (orderStatPoly_update_eq_affine hr₁ hrd k t)
  rw [heq]
  simpa using ((hasDerivAt_id (t k)).mul_const (orderStatPolyDeriv d r k t)).add_const
    (orderStatPolyConst d r k t)

private lemma orderStatPolyDeriv_nonneg (d r : ℕ) (k : Fin d) {t : Fin d → ℝ}
    (ht : ∀ l, t l ∈ Icc (0 : ℝ) 1) : 0 ≤ orderStatPolyDeriv d r k t :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (ht l).2)
    (Finset.prod_nonneg fun l _ ↦ (ht l).1)

private lemma orderStatPolyDeriv_le_one (d r : ℕ) (k : Fin d) {t : Fin d → ℝ}
    (ht : ∀ l, t l ∈ Icc (0 : ℝ) 1) : orderStatPolyDeriv d r k t ≤ 1 := by
  have h1 := sum_powerset_prod_mul_sdiff (Finset.univ.erase k) (fun l ↦ 1 - t l)
  have h1' : ∑ T ∈ (Finset.univ.erase k).powerset,
      (∏ l ∈ T, (1 - t l)) * (∏ l ∈ (Finset.univ.erase k) \ T, t l) = 1 := by
    convert h1 using 2 with T
    congr 1; exact Finset.prod_congr rfl fun l _ ↦ by ring
  rw [← h1']
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (fun T hT ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1)
    fun _ _ _ ↦ mul_nonneg (Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (ht l).2)
      (Finset.prod_nonneg fun l _ ↦ (ht l).1)

private lemma orderStatPolyDeriv_le_sum_prod (d r : ℕ) (k : Fin d) {t : Fin d → ℝ}
    (ht : ∀ l, t l ∈ Icc (0 : ℝ) 1) :
    orderStatPolyDeriv d r k t ≤
      ∑ T ∈ (Finset.univ.erase k).powersetCard (r - 1), ∏ l ∈ T, (1 - t l) := by
  refine Finset.sum_le_sum fun T _ ↦ ?_
  have hprod_le : ∏ l ∈ (Finset.univ.erase k) \ T, t l ≤ 1 :=
    Finset.prod_le_one₀ (fun l _ ↦ (ht l).1) (fun l _ ↦ (ht l).2)
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (ht l).2) hprod_le

end OrderStatPoly

/-! ### 2. Smooth Order-Statistic Approximation and Limit as `ε → 0⁺` -/

section SmoothOrderStat

/-- Smooth Gaussian step approximation `x ↦ Φ((u - x) / ε)` to the indicator `1_{x ≤ u}`. -/
def smoothInd (ε u x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((u - x) / ε)

/-- Function-level definitional unfolding of `smoothInd`. -/
theorem smoothInd_def (ε u : ℝ) :
    smoothInd ε u = fun x : ℝ ↦ cdf (gaussianReal 0 1) ((u - x) / ε) := by rfl

/-- Pointwise definitional unfolding of `smoothInd`. -/
theorem smoothInd_apply (ε u x : ℝ) :
    smoothInd ε u x = cdf (gaussianReal 0 1) ((u - x) / ε) := by rfl

/-- `smoothInd ε u x` takes values in `[0, 1]`. -/
theorem smoothInd_mem_Icc (ε u x : ℝ) : smoothInd ε u x ∈ Icc (0 : ℝ) 1 :=
  ⟨(cdf_gaussianReal_pos 0 one_ne_zero _).le, (cdf_gaussianReal_lt_one 0 one_ne_zero _).le⟩

private lemma hasDerivAt_smoothInd (ε u x : ℝ) :
    HasDerivAt (smoothInd ε u) (-ε⁻¹ * gaussianPDFReal 0 1 ((u - x) / ε)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ (u - t) / ε) (-ε⁻¹) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).const_sub u).div_const ε
  have hcdf := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((u - x) / ε)).comp x harg
  exact hcdf.congr_deriv (by ring)

private lemma hasDerivAt_gaussianPDFReal_zero_one (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have heq : gaussianPDFReal 0 1 = fun t ↦ (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-z) z := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact ((hsq.div_const 2).neg).congr_deriv (by ring)
  exact ((h1.exp).const_mul (√(2 * π))⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_deriv_smoothInd (ε u x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -ε⁻¹ * gaussianPDFReal 0 1 ((u - t) / ε))
      (-ε⁻¹ ^ 2 * ((u - x) / ε) * gaussianPDFReal 0 1 ((u - x) / ε)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ (u - t) / ε) (-ε⁻¹) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).const_sub u).div_const ε
  have hcomp := ((hasDerivAt_gaussianPDFReal_zero_one ((u - x) / ε)).comp x harg).const_mul (-ε⁻¹)
  exact hcomp.congr_deriv (by ring)

/-- `smoothInd ε u` is `C²` on `ℝ`. -/
theorem contDiff_smoothInd (ε u : ℝ) :
    ContDiff ℝ 2 (smoothInd ε u) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothInd ε u x).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (smoothInd ε u) =
      fun x ↦ -ε⁻¹ * gaussianPDFReal 0 1 ((u - x) / ε) :=
    funext fun x ↦ (hasDerivAt_smoothInd ε u x).deriv
  rw [hderiv, show gaussianPDFReal 0 1 = fun t ↦ (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)) from
    funext gaussianPDFReal_zero_one]
  fun_prop

private lemma abs_mul_gaussianPDFReal_le (z : ℝ) :
    |z| * gaussianPDFReal 0 1 z ≤ (√(2 * π))⁻¹ := by
  rw [gaussianPDFReal_zero_one]
  have h1 : |z| ≤ 1 + z ^ 2 / 2 := by
    have : 0 ≤ (|z| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs z]
  have h2 : 1 + z ^ 2 / 2 ≤ Real.exp (z ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (z ^ 2 / 2)]
  have hexp : |z| * Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1.trans h2
  calc |z| * ((√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)))
      = (√(2 * π))⁻¹ * (|z| * Real.exp (-(z ^ 2 / 2))) := by ring
    _ ≤ (√(2 * π))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (√(2 * π))⁻¹ := mul_one _

private lemma gaussianPDFReal_zero_one_le_const (z : ℝ) :
    gaussianPDFReal 0 1 z ≤ (√(2 * π))⁻¹ := by
  rw [gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z]
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (√(2 * π))⁻¹)

private lemma contDiff_finsetProd {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (s : Finset α) {f : α → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ m (f i)) : ContDiff ℝ m (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smooth multilinear product approximation to the indicator that all `n` row `r`-th largest
order statistics of an `n × d` array `x` lie below `u`. -/
def smoothOrderStat {n : ℕ} (d r : ℕ) (ε : ℝ) (u : Fin n → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  ∏ i : Fin n, orderStatPoly d r (fun l ↦ smoothInd ε (u i) (x (i, l)))

/-- Definitional unfolding of `smoothOrderStat`. -/
theorem smoothOrderStat_def {n : ℕ} (d r : ℕ) (ε : ℝ) (u : Fin n → ℝ)
    (x : Fin n × Fin d → ℝ) :
    smoothOrderStat d r ε u x =
      ∏ i : Fin n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ d - r + 1 ≤ S.card),
          (∏ l ∈ S, smoothInd ε (u i) (x (i, l))) *
            (∏ l ∈ Sᶜ, (1 - smoothInd ε (u i) (x (i, l)))) := by
  rfl

/-- `smoothOrderStat d r ε u x` is nonnegative. -/
theorem smoothOrderStat_nonneg {n : ℕ} (d r : ℕ) (ε : ℝ) (u : Fin n → ℝ)
    (x : Fin n × Fin d → ℝ) : 0 ≤ smoothOrderStat d r ε u x :=
  Finset.prod_nonneg fun i _ ↦ orderStatPoly_nonneg d r fun _ ↦ smoothInd_mem_Icc ε (u i) _

/-- `smoothOrderStat d r ε u x` is at most `1`. -/
theorem smoothOrderStat_le_one {n : ℕ} (d r : ℕ) (ε : ℝ) (u : Fin n → ℝ)
    (x : Fin n × Fin d → ℝ) : smoothOrderStat d r ε u x ≤ 1 :=
  Finset.prod_le_one₀
    (fun i _ ↦ orderStatPoly_nonneg d r fun _ ↦ smoothInd_mem_Icc ε (u i) _)
    (fun i _ ↦ orderStatPoly_le_one d r fun _ ↦ smoothInd_mem_Icc ε (u i) _)

/-- `smoothOrderStat d r ε u` is `C²` on `Fin n × Fin d → ℝ`. -/
theorem contDiff_smoothOrderStat {n : ℕ} (d r : ℕ) (ε : ℝ) (u : Fin n → ℝ) :
    ContDiff ℝ 2 (smoothOrderStat d r ε u) := by
  unfold smoothOrderStat orderStatPoly
  refine contDiff_finsetProd _ fun i _ ↦ ContDiff.sum fun S _ ↦
    (contDiff_finsetProd _ fun l _ ↦ ?_).mul
      (contDiff_finsetProd _ fun l _ ↦ contDiff_const.sub ?_)
  · exact (contDiff_smoothInd ε (u i)).comp (contDiff_apply ℝ (fun _ : Fin n × Fin d ↦ ℝ) (i, l))
  · exact (contDiff_smoothInd ε (u i)).comp (contDiff_apply ℝ (fun _ : Fin n × Fin d ↦ ℝ) (i, l))

private lemma smoothInd_row_update_self {n d : ℕ} (ε : ℝ) (u : Fin n → ℝ)
    (x : Fin n × Fin d → ℝ) (i : Fin n) (k : Fin d) (s : ℝ) :
    (fun l ↦ smoothInd ε (u i) (Function.update x (i, k) s (i, l))) =
      Function.update (fun l ↦ smoothInd ε (u i) (x (i, l))) k (smoothInd ε (u i) s) := by
  ext l
  by_cases hlk : l = k
  · subst hlk; simp
  · simp [Function.update_of_ne hlk, Function.update_of_ne (show (i, l) ≠ (i, k) by simp [hlk])]

private lemma partial₁_smoothOrderStat {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (ε : ℝ) (u : Fin n → ℝ) (i : Fin n) (k : Fin d) (x : Fin n × Fin d → ℝ) :
    partial₁ (smoothOrderStat d r ε u) (i, k) x =
      (∏ m ∈ Finset.univ.erase i, orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l)))) *
        orderStatPolyDeriv d r k (fun l ↦ smoothInd ε (u i) (x (i, l))) *
        (-ε⁻¹ * gaussianPDFReal 0 1 ((u i - x (i, k)) / ε)) := by
  rw [partial₁_def]
  have hfun : (fun s : ℝ ↦ smoothOrderStat d r ε u (Function.update x (i, k) s)) =
      fun s : ℝ ↦
        (∏ m ∈ Finset.univ.erase i, orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l)))) *
          orderStatPoly d r
            (Function.update (fun l ↦ smoothInd ε (u i) (x (i, l))) k (smoothInd ε (u i) s)) := by
    ext s
    unfold smoothOrderStat
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      congr 1; ext l
      rw [Function.update_of_ne (fun h ↦ (Finset.ne_of_mem_erase hm) (congrArg Prod.fst h))]
    · rw [smoothInd_row_update_self]
  rw [hfun]
  have hcomp := ((hasDerivAt_orderStatPoly_update hr₁ hrd k
    (fun l ↦ smoothInd ε (u i) (x (i, l)))).comp (x (i, k))
    (hasDerivAt_smoothInd ε (u i) (x (i, k)))).const_mul
      (∏ m ∈ Finset.univ.erase i, orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l))))
  change HasDerivAt (fun s : ℝ ↦
    (∏ m ∈ Finset.univ.erase i, orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l)))) *
      orderStatPoly d r
        (Function.update (fun l ↦ smoothInd ε (u i) (x (i, l))) k (smoothInd ε (u i) s))) _ _
    at hcomp
  rw [hcomp.deriv]
  ring

/-- Uniform bound on the first-order coordinate partial derivatives of `smoothOrderStat d r ε u`. -/
theorem abs_partial₁_smoothOrderStat_le {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) (a : Fin n × Fin d) (x : Fin n × Fin d → ℝ) :
    |partial₁ (smoothOrderStat d r ε u) a x| ≤ ε⁻¹ * (√(2 * π))⁻¹ := by
  rcases a with ⟨i, k⟩
  rw [partial₁_smoothOrderStat hr₁ hrd ε u i k x, abs_mul, abs_mul]
  have h1 : |∏ m ∈ Finset.univ.erase i,
      orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l)))| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun m _ ↦
      orderStatPoly_nonneg d r fun _ ↦ smoothInd_mem_Icc ε (u m) _)]
    exact Finset.prod_le_one₀
      (fun m _ ↦ orderStatPoly_nonneg d r fun _ ↦ smoothInd_mem_Icc ε (u m) _)
      (fun m _ ↦ orderStatPoly_le_one d r fun _ ↦ smoothInd_mem_Icc ε (u m) _)
  have h2 : |orderStatPolyDeriv d r k (fun l ↦ smoothInd ε (u i) (x (i, l)))| ≤ 1 := by
    rw [abs_of_nonneg (orderStatPolyDeriv_nonneg d r k fun _ ↦ smoothInd_mem_Icc ε (u i) _)]
    exact orderStatPolyDeriv_le_one d r k fun _ ↦ smoothInd_mem_Icc ε (u i) _
  have h3 : |-ε⁻¹ * gaussianPDFReal 0 1 ((u i - x (i, k)) / ε)| ≤ ε⁻¹ * (√(2 * π))⁻¹ := by
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hε),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    exact mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le_const _) (inv_pos.mpr hε).le
  have h12 : |∏ m ∈ Finset.univ.erase i,
      orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l)))| *
      |orderStatPolyDeriv d r k (fun l ↦ smoothInd ε (u i) (x (i, l)))| ≤ 1 := by
    nlinarith [abs_nonneg (∏ m ∈ Finset.univ.erase i,
      orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l)))),
      abs_nonneg (orderStatPolyDeriv d r k (fun l ↦ smoothInd ε (u i) (x (i, l))))]
  calc _ ≤ 1 * (ε⁻¹ * (√(2 * π))⁻¹) := mul_le_mul h12 h3 (abs_nonneg _) zero_le_one
    _ = ε⁻¹ * (√(2 * π))⁻¹ := one_mul _

private lemma partial₂_smoothOrderStat_ne {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (ε : ℝ) (u : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (k l : Fin d) (x : Fin n × Fin d → ℝ) :
    partial₂ (smoothOrderStat d r ε u) (i, k) (j, l) x =
      (ε⁻¹ * gaussianPDFReal 0 1 ((u i - x (i, k)) / ε)) *
        (ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, l)) / ε)) *
        orderStatPolyDeriv d r k (fun m ↦ smoothInd ε (u i) (x (i, m))) *
        orderStatPolyDeriv d r l (fun m ↦ smoothInd ε (u j) (x (j, m))) *
        ∏ m ∈ (Finset.univ.erase j).erase i,
          orderStatPoly d r (fun q ↦ smoothInd ε (u m) (x (m, q))) := by
  rw [partial₂_def, partial₁_def]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  have hfun : (fun s : ℝ ↦ partial₁ (smoothOrderStat d r ε u) (j, l)
      (Function.update x (i, k) s)) =
      fun s : ℝ ↦
        ((∏ m ∈ (Finset.univ.erase j).erase i,
            orderStatPoly d r (fun q ↦ smoothInd ε (u m) (x (m, q)))) *
          orderStatPolyDeriv d r l (fun m ↦ smoothInd ε (u j) (x (j, m))) *
          (-ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, l)) / ε))) *
        orderStatPoly d r
          (Function.update (fun m ↦ smoothInd ε (u i) (x (i, m))) k (smoothInd ε (u i) s)) := by
    ext s
    rw [partial₁_smoothOrderStat hr₁ hrd ε u j l]
    have hprod : ∏ m ∈ Finset.univ.erase j,
        orderStatPoly d r (fun q ↦ smoothInd ε (u m) (Function.update x (i, k) s (m, q))) =
        orderStatPoly d r
          (Function.update (fun m ↦ smoothInd ε (u i) (x (i, m))) k (smoothInd ε (u i) s)) *
        ∏ m ∈ (Finset.univ.erase j).erase i,
          orderStatPoly d r (fun q ↦ smoothInd ε (u m) (x (m, q))) := by
      rw [← Finset.mul_prod_erase _ _ hi_mem]
      congr 1
      · congr 1; exact smoothInd_row_update_self ε u x i k s
      · refine Finset.prod_congr rfl fun m hm ↦ ?_
        congr 1; ext q
        rw [Function.update_of_ne (fun h ↦ (Finset.ne_of_mem_erase hm) (congrArg Prod.fst h))]
    have hrowj : (fun m ↦ smoothInd ε (u j) (Function.update x (i, k) s (j, m))) =
        fun m ↦ smoothInd ε (u j) (x (j, m)) := by
      ext m
      rw [Function.update_of_ne (fun h ↦ hij (congrArg Prod.fst h).symm)]
    have hcoordj : Function.update x (i, k) s (j, l) = x (j, l) :=
      Function.update_of_ne (fun h ↦ hij (congrArg Prod.fst h).symm) s x
    rw [hprod, hrowj, hcoordj]; ring
  rw [hfun]
  have hcomp := ((hasDerivAt_orderStatPoly_update hr₁ hrd k
    (fun m ↦ smoothInd ε (u i) (x (i, m)))).comp (x (i, k))
    (hasDerivAt_smoothInd ε (u i) (x (i, k)))).const_mul
      ((∏ m ∈ (Finset.univ.erase j).erase i,
          orderStatPoly d r (fun q ↦ smoothInd ε (u m) (x (m, q)))) *
        orderStatPolyDeriv d r l (fun m ↦ smoothInd ε (u j) (x (j, m))) *
        (-ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, l)) / ε)))
  change HasDerivAt (fun s : ℝ ↦
    ((∏ m ∈ (Finset.univ.erase j).erase i,
        orderStatPoly d r (fun q ↦ smoothInd ε (u m) (x (m, q)))) *
      orderStatPolyDeriv d r l (fun m ↦ smoothInd ε (u j) (x (j, m))) *
      (-ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, l)) / ε))) *
    orderStatPoly d r
      (Function.update (fun m ↦ smoothInd ε (u i) (x (i, m))) k (smoothInd ε (u i) s))) _ _
    at hcomp
  rw [hcomp.deriv]
  ring

/-- Nonnegativity of mixed off-row second partial derivatives of `smoothOrderStat d r ε u` when
`ε > 0`. -/
theorem partial₂_smoothOrderStat_ne_nonneg {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (k l : Fin d) (x : Fin n × Fin d → ℝ) :
    0 ≤ partial₂ (smoothOrderStat d r ε u) (i, k) (j, l) x := by
  rw [partial₂_smoothOrderStat_ne hr₁ hrd ε u hij k l x]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · exact mul_nonneg (inv_pos.mpr hε).le (gaussianPDFReal_nonneg 0 1 _)
  · exact mul_nonneg (inv_pos.mpr hε).le (gaussianPDFReal_nonneg 0 1 _)
  · exact orderStatPolyDeriv_nonneg d r k fun _ ↦ smoothInd_mem_Icc ε (u i) _
  · exact orderStatPolyDeriv_nonneg d r l fun _ ↦ smoothInd_mem_Icc ε (u j) _
  · exact Finset.prod_nonneg fun m _ ↦
      orderStatPoly_nonneg d r fun _ ↦ smoothInd_mem_Icc ε (u m) _

/-- Pointwise upper bound on the same-column off-row second partial derivative
`partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) x` by a sum over pairs of `(r - 1)`-subsets
of columns other than `k`. -/
theorem partial₂_smoothOrderStat_le_sum {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (ε : ℝ) (u : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (k : Fin d) (x : Fin n × Fin d → ℝ) :
    partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) x ≤
      (ε⁻¹ * gaussianPDFReal 0 1 ((u i - x (i, k)) / ε)) *
        (ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, k)) / ε)) *
        (∑ T₁ ∈ (Finset.univ.erase k).powersetCard (r - 1),
          ∏ l ∈ T₁, (1 - smoothInd ε (u i) (x (i, l)))) *
        (∑ T₂ ∈ (Finset.univ.erase k).powersetCard (r - 1),
          ∏ l ∈ T₂, (1 - smoothInd ε (u j) (x (j, l)))) := by
  rw [partial₂_smoothOrderStat_ne hr₁ hrd ε u hij k k x]
  have hrem : ∏ m ∈ (Finset.univ.erase j).erase i,
      orderStatPoly d r (fun l ↦ smoothInd ε (u m) (x (m, l))) ≤ 1 :=
    Finset.prod_le_one₀ (fun m _ ↦ orderStatPoly_nonneg d r fun _ ↦ smoothInd_mem_Icc ε (u m) _)
      (fun m _ ↦ orderStatPoly_le_one d r fun _ ↦ smoothInd_mem_Icc ε (u m) _)
  have hd1 := orderStatPolyDeriv_le_sum_prod d r k (fun l ↦ smoothInd_mem_Icc ε (u i) (x (i, l)))
  have hd2 := orderStatPolyDeriv_le_sum_prod d r k (fun l ↦ smoothInd_mem_Icc ε (u j) (x (j, l)))
  have hd1_0 := orderStatPolyDeriv_nonneg d r k (fun l ↦ smoothInd_mem_Icc ε (u i) (x (i, l)))
  have hd2_0 := orderStatPolyDeriv_nonneg d r k (fun l ↦ smoothInd_mem_Icc ε (u j) (x (j, l)))
  have hφφ : 0 ≤ (ε⁻¹ * gaussianPDFReal 0 1 ((u i - x (i, k)) / ε)) *
      (ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, k)) / ε)) := by
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _)
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 1 _))
  have hs1 : 0 ≤ ∑ T₁ ∈ (Finset.univ.erase k).powersetCard (r - 1),
      ∏ l ∈ T₁, (1 - smoothInd ε (u i) (x (i, l))) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      sub_nonneg.mpr (smoothInd_mem_Icc ε (u i) _).2
  calc _ ≤ (ε⁻¹ * gaussianPDFReal 0 1 ((u i - x (i, k)) / ε)) *
          (ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, k)) / ε)) *
          orderStatPolyDeriv d r k (fun l ↦ smoothInd ε (u i) (x (i, l))) *
          orderStatPolyDeriv d r k (fun l ↦ smoothInd ε (u j) (x (j, l))) :=
        mul_le_of_le_one_right (mul_nonneg (mul_nonneg hφφ hd1_0) hd2_0) hrem
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hd1 hφφ) hd2 hd2_0 (mul_nonneg hφφ hs1)

private lemma hasDerivAt_update_coord {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i 1) (x i) := by
  let v : ι → ℝ := Pi.single i 1
  have hz : ∀ j : ι, HasDerivAt (fun s : ℝ ↦ Function.update x i s j) (v j) (x i) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [v] using hasDerivAt_id' (x j)
    · simpa [v, Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
        hasDerivAt_const (x i) (x j)
  have hpi : HasFDerivAt (fun s : ℝ ↦ Function.update x i s)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (v j)) (x i) :=
    hasFDerivAt_pi.mpr fun j ↦ (hz j).hasFDerivAt
  convert hpi.hasDerivAt using 1
  ext j; simp [v]

private lemma partial₁_eq_fderiv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : (ι → ℝ) → ℝ} (hQ : ContDiff ℝ 1 Q) (i : ι) (x : ι → ℝ) :
    partial₁ Q i x = fderiv ℝ Q x (Pi.single i 1) := by
  rw [partial₁_def]
  have hf : HasFDerivAt Q (fderiv ℝ Q x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using (hQ.differentiable (by norm_num) x).hasFDerivAt
  exact (hf.comp_hasDerivAt (x i) (hasDerivAt_update_coord x i)).deriv

private lemma hasDerivAt_update_of_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : (ι → ℝ) → ℝ} (hQ : ContDiff ℝ 1 Q) (i : ι) (x : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ Q (Function.update x i s)) (partial₁ Q i x) (x i) := by
  rw [partial₁_eq_fderiv_single hQ i x]
  have hf : HasFDerivAt Q (fderiv ℝ Q x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using (hQ.differentiable (by norm_num) x).hasFDerivAt
  exact hf.comp_hasDerivAt (x i) (hasDerivAt_update_coord x i)

private lemma contDiff_one_partial₁_of_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : (ι → ℝ) → ℝ} (hQ : ContDiff ℝ 2 Q) (i : ι) : ContDiff ℝ 1 (partial₁ Q i) := by
  rw [show partial₁ Q i = fun x ↦ fderiv ℝ Q x (Pi.single i 1) from
    funext (partial₁_eq_fderiv_single (hQ.of_le (by norm_num)) i)]
  exact (hQ.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- Continuity of the second-order coordinate partial derivatives of `smoothOrderStat d r ε u`. -/
theorem continuous_partial₂_smoothOrderStat {n : ℕ} (d r : ℕ) (ε : ℝ) (u : Fin n → ℝ)
    (a b : Fin n × Fin d) : Continuous (partial₂ (smoothOrderStat d r ε u) a b) := by
  have h1 := contDiff_one_partial₁_of_two (contDiff_smoothOrderStat d r ε u) b
  rw [show partial₂ (smoothOrderStat d r ε u) a b =
      fun y ↦ fderiv ℝ (partial₁ (smoothOrderStat d r ε u) b) y (Pi.single a 1) from
    funext fun y ↦ by rw [partial₂_def, partial₁_eq_fderiv_single h1 a y]]
  exact (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Uniform global bound on the second-order coordinate partial derivatives of
`smoothOrderStat d r ε u` when `ε > 0`. -/
theorem exists_bound_partial₂_smoothOrderStat {n d r : ℕ}
    {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    ∃ M₂ : ℝ, ∀ a b x, |partial₂ (smoothOrderStat d r ε u) a b x| ≤ M₂ := by
  let Q : (Fin n × Fin d → ℝ) → ℝ := fun y ↦ ∏ i : Fin n, orderStatPoly d r (fun l ↦ y (i, l))
  have hQ : ContDiff ℝ 2 Q := by
    unfold Q orderStatPoly
    refine contDiff_finsetProd _ fun i _ ↦ ContDiff.sum fun S _ ↦
      (contDiff_finsetProd _ fun l _ ↦ contDiff_apply ℝ (fun _ : Fin n × Fin d ↦ ℝ) (i, l)).mul
        (contDiff_finsetProd _ fun l _ ↦ contDiff_const.sub
          (contDiff_apply ℝ (fun _ : Fin n × Fin d ↦ ℝ) (i, l)))
  let g : (Fin n × Fin d → ℝ) → (Fin n × Fin d → ℝ) := fun x a ↦ smoothInd ε (u a.1) (x a)
  let g' : Fin n × Fin d → ℝ → ℝ := fun a t ↦ -ε⁻¹ * gaussianPDFReal 0 1 ((u a.1 - t) / ε)
  have hg_upd (x : Fin n × Fin d → ℝ) (a : Fin n × Fin d) (s : ℝ) :
      g (Function.update x a s) = Function.update (g x) a (smoothInd ε (u a.1) s) := by
    ext c; by_cases h : c = a
    · subst h; simp [g]
    · simp [g, Function.update_of_ne h]
  have hp1 (a : Fin n × Fin d) (x : Fin n × Fin d → ℝ) :
      partial₁ (smoothOrderStat d r ε u) a x = partial₁ Q a (g x) * g' a (x a) := by
    rw [partial₁_def]
    have hf : (fun s : ℝ ↦ smoothOrderStat d r ε u (Function.update x a s)) =
        (fun t : ℝ ↦ Q (Function.update (g x) a t)) ∘ smoothInd ε (u a.1) := by
      ext s; simp only [Function.comp_def, ← hg_upd]; rfl
    rw [hf]
    exact ((hasDerivAt_update_of_contDiff (hQ.of_le (by norm_num)) a (g x)).comp (x a)
      (hasDerivAt_smoothInd ε (u a.1) (x a))).deriv
  let K : Set (Fin n × Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbdd1 (a : Fin n × Fin d) : ∃ C : ℝ, ∀ y ∈ K, |partial₁ Q a y| ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((contDiff_one_partial₁_of_two hQ a).continuous.continuousOn)
    exact ⟨C, fun y hy ↦ by simpa [Real.norm_eq_abs] using hC y hy⟩
  have hbdd2 (a b : Fin n × Fin d) : ∃ C : ℝ, ∀ y ∈ K, |partial₂ Q a b y| ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((((contDiff_one_partial₁_of_two hQ b).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).congr (fun y ↦ (partial₁_eq_fderiv_single
        (contDiff_one_partial₁_of_two hQ b) a y).symm) |>.continuousOn)
    exact ⟨C, fun y hy ↦ by simpa [Real.norm_eq_abs, partial₂_def] using hC y hy⟩
  classical
  choose C1 hC1 using hbdd1
  choose C2 hC2 using hbdd2
  let M : ℝ := max (∑ a : Fin n × Fin d, max (C1 a) 0)
    (∑ a : Fin n × Fin d, ∑ b : Fin n × Fin d, max (C2 a b) 0)
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (le_max_left _ _)
  have hM1 (a : Fin n × Fin d) (y : Fin n × Fin d → ℝ) (hy : y ∈ K) : |partial₁ Q a y| ≤ M :=
    (hC1 a y hy).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun b _ ↦ le_max_right (C1 b) 0) (Finset.mem_univ a)).trans
        (le_max_left _ _)))
  have hM2 (a b : Fin n × Fin d) (y : Fin n × Fin d → ℝ) (hy : y ∈ K) : |partial₂ Q a b y| ≤ M :=
    (hC2 a b y hy).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun c _ ↦ le_max_right (C2 a c) 0) (Finset.mem_univ b)).trans
        ((Finset.single_le_sum (fun d _ ↦ Finset.sum_nonneg fun c _ ↦ le_max_right (C2 d c) 0)
          (Finset.mem_univ a)).trans (le_max_right _ _))))
  let B : ℝ := ε⁻¹ * (√(2 * π))⁻¹
  have hB0 : 0 ≤ B := by positivity
  have hg'_le (a : Fin n × Fin d) (t : ℝ) : |g' a t| ≤ B := by
    dsimp [g', B]
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hε),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    exact mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le_const _) (inv_pos.mpr hε).le
  refine ⟨M * B ^ 2 + M * (ε⁻¹ ^ 2 * (√(2 * π))⁻¹), fun a b x ↦ ?_⟩
  have hgx : g x ∈ K := fun c _ ↦ smoothInd_mem_Icc ε (u c.1) (x c)
  rw [partial₂_def, partial₁_def]
  have hfun : (fun s : ℝ ↦ partial₁ (smoothOrderStat d r ε u) b (Function.update x a s)) =
      fun s : ℝ ↦ partial₁ Q b (Function.update (g x) a (smoothInd ε (u a.1) s)) *
        g' b (Function.update x a s b) := by
    ext s; rw [hp1, hg_upd]
  rw [hfun]
  have hfirst : HasDerivAt
      (fun s : ℝ ↦ partial₁ Q b (Function.update (g x) a (smoothInd ε (u a.1) s)))
      (partial₂ Q a b (g x) * g' a (x a)) (x a) := by
    have hcomp := (hasDerivAt_update_of_contDiff
      (contDiff_one_partial₁_of_two hQ b) a (g x)).comp (x a)
      (hasDerivAt_smoothInd ε (u a.1) (x a))
    rw [← partial₂_def] at hcomp
    exact hcomp
  by_cases hab : a = b
  · subst hab
    simp_rw [Function.update_self]
    have hprod := hfirst.mul (hasDerivAt_deriv_smoothInd ε (u a.1) (x a))
    have hprod' : HasDerivAt
        (fun s : ℝ ↦ partial₁ Q a (Function.update (g x) a (smoothInd ε (u a.1) s)) * g' a s)
        (partial₂ Q a a (g x) * g' a (x a) * g' a (x a) +
          partial₁ Q a (g x) *
            (-ε⁻¹ ^ 2 * ((u a.1 - x a) / ε) * gaussianPDFReal 0 1 ((u a.1 - x a) / ε)))
        (x a) := by
      have hga : Function.update (g x) a (smoothInd ε (u a.1) (x a)) = g x :=
        Function.update_eq_self a (g x)
      rw [hga] at hprod
      exact hprod
    rw [hprod'.deriv]
    have h1 : |partial₂ Q a a (g x) * g' a (x a) * g' a (x a)| ≤ M * B ^ 2 := by
      rw [abs_mul, abs_mul, mul_assoc, sq]
      exact mul_le_mul (hM2 a a (g x) hgx)
        (mul_le_mul (hg'_le a (x a)) (hg'_le a (x a)) (abs_nonneg _) hB0) (by positivity) hM0
    have h2 : |partial₁ Q a (g x) *
        (-ε⁻¹ ^ 2 * ((u a.1 - x a) / ε) * gaussianPDFReal 0 1 ((u a.1 - x a) / ε))| ≤
        M * (ε⁻¹ ^ 2 * (√(2 * π))⁻¹) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (pow_pos (inv_pos.mpr hε) 2),
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), mul_assoc (ε⁻¹ ^ 2)]
      exact mul_le_mul (hM1 a (g x) hgx)
        (mul_le_mul_of_nonneg_left (abs_mul_gaussianPDFReal_le _) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 _)))
        hM0
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · simp_rw [Function.update_of_ne (Ne.symm hab)]
    rw [(hfirst.mul_const (g' b (x b))).deriv, abs_mul, abs_mul, mul_assoc, sq]
    have h1 : |partial₂ Q a b (g x)| * (|g' a (x a)| * |g' b (x b)|) ≤ M * (B * B) :=
      mul_le_mul (hM2 a b (g x) hgx)
        (mul_le_mul (hg'_le a (x a)) (hg'_le b (x b)) (abs_nonneg _) hB0) (by positivity) hM0
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg hM0 (by positivity)))

private lemma tendsto_smoothInd_nhdsGT (a x : ℝ) (hax : x ≠ a) :
    Tendsto (fun ε : ℝ ↦ smoothInd ε a x) (𝓝[>] 0) (𝓝 (if x ≤ a then 1 else 0)) := by
  unfold smoothInd
  rcases lt_or_gt_of_ne hax with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    have hdiv : Tendsto (fun ε : ℝ ↦ (a - x) / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr hlt)
    exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp hdiv
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
    have hdiv : Tendsto (fun ε : ℝ ↦ (a - x) / ε) (𝓝[>] 0) atBot := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hgt)
    exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp hdiv

private lemma measurableSet_orderStatistic_le {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (u : Fin n → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n × Fin d) |
      ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i} := by
  have hEq : {x : EuclideanSpace ℝ (Fin n × Fin d) |
      ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i} =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦
        TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l))) ⁻¹' Iic (u i) := by
    ext x; simp
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage
    ((TauCeti.measurable_orderStatistic _).comp
      (measurable_pi_iff.mpr fun l ↦ (PiLp.continuous_apply 2 _ (i, l)).measurable))

/-- As `ε → 0⁺`, the expectation of `smoothOrderStat d r ε u` under `multivariateGaussian 0 S`
converges to the joint lower-tail probability of the `r`-th largest row order statistics whenever
`S` has unit diagonal. -/
theorem tendsto_integral_smoothOrderStat {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {S : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ a, S a a = 1) (u : Fin n → ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x, smoothOrderStat d r ε u (fun a ↦ x a) ∂(multivariateGaussian 0 S))
      (𝓝[>] 0)
      (𝓝 ((multivariateGaussian 0 S).real
        {x | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i})) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n × Fin d)) := multivariateGaussian 0 S
  let E : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
    {x | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i}
  have hE_meas : MeasurableSet E := measurableSet_orderStatistic_le hr₁ hrd u
  have hlim_eq : μ.real E = ∫ x, E.indicator (1 : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) x ∂μ := by
    rw [integral_indicator_one hE_meas]
  rw [hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact ((contDiff_smoothOrderStat d r ε u).continuous.comp
      (continuous_pi fun a ↦ PiLp.continuous_apply 2 _ a)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothOrderStat_nonneg d r ε u _)]
      exact smoothOrderStat_le_one d r ε u _
  · have hae : ∀ᵐ x ∂μ, ∀ a : Fin n × Fin d, x a ≠ u a.1 := by
      rw [ae_all_iff]
      intro a
      have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := a)
      have hS1 : (S a a).toNNReal = 1 := by simp [hdiag a]
      have hzero : μ {x | x a = u a.1} = 0 := by
        have hpre : {x : EuclideanSpace ℝ (Fin n × Fin d) | x a = u a.1} =
            (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ x a) ⁻¹' {u a.1} := rfl
        rw [hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
        simp only [PiLp.zero_apply, hS1]
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ (measurableSet_singleton _)]
        simp
      exact ae_iff.mpr (by simpa using hzero)
    filter_upwards [hae] with x hx
    have hprod : Tendsto (fun ε : ℝ ↦ smoothOrderStat d r ε u (fun a ↦ x a)) (𝓝[>] 0)
        (𝓝 (∏ i : Fin n, if TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i
          then (1 : ℝ) else 0)) := by
      unfold smoothOrderStat
      refine tendsto_finsetProd _ fun i _ ↦ ?_
      rw [← orderStatPoly_indicator hr₁ hrd (fun l ↦ x (i, l)) (u i)]
      unfold orderStatPoly
      refine tendsto_finsetSum _ fun S _ ↦ (tendsto_finsetProd _ fun l _ ↦ ?_).mul
        (tendsto_finsetProd _ fun l _ ↦ tendsto_const_nhds.sub ?_)
      · exact tendsto_smoothInd_nhdsGT (u i) (x (i, l)) (hx (i, l))
      · exact tendsto_smoothInd_nhdsGT (u i) (x (i, l)) (hx (i, l))
    convert hprod using 2
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hxE i)).elim
    · rw [Set.indicator_of_notMem hxE]
      have hnot : ¬ ∀ i : Fin n,
          TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i := hxE
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hi h).elim)

end SmoothOrderStat

/-! ### 3. Slepian's Inequality for Order Statistics and Gaussian Arrays -/

section Slepian

/-- **Slepian's comparison inequality for order statistics**: if `S₁, S₀` are positive semidefinite
covariance matrices on `Fin n × Fin d` with unit diagonals, independent columns, and
`S₀ (i, k) (j, k) ≤ S₁ (i, k) (j, k)` for all `i, j, k`, then for every rank `1 ≤ r ≤ d` and every
threshold vector `u : Fin n → ℝ`, the joint probability that all `r`-th largest row order statistics
lie below `u` is larger under `multivariateGaussian 0 S₁` than under `multivariateGaussian 0 S₀`. -/
theorem orderStat_slepian_le {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {S₁ S₀ : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef)
    (hdiag₁ : ∀ a, S₁ a a = 1) (hdiag₀ : ∀ a, S₀ a a = 1)
    (hindep₁ : ∀ i j k l, k ≠ l → S₁ (i, k) (j, l) = 0)
    (hindep₀ : ∀ i j k l, k ≠ l → S₀ (i, k) (j, l) = 0)
    (hle : ∀ i j k, S₀ (i, k) (j, k) ≤ S₁ (i, k) (j, k))
    (u : Fin n → ℝ) :
    (multivariateGaussian 0 S₀).real
        {x | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i} ≤
      (multivariateGaussian 0 S₁).real
        {x | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i} := by
  have hle_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ z, smoothOrderStat d r ε u (fun a ↦ z a) ∂(multivariateGaussian 0 S₀) ≤
        ∫ y, smoothOrderStat d r ε u (fun a ↦ y a) ∂(multivariateGaussian 0 S₁) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdiff := gaussian_interpolation_sub_eq_integral hS₁ hS₀
      (contDiff_smoothOrderStat d r ε u)
      ⟨1, fun x ↦ by
        rw [abs_of_nonneg (smoothOrderStat_nonneg d r ε u x)]
        exact smoothOrderStat_le_one d r ε u x⟩
      ⟨ε⁻¹ * (√(2 * π))⁻¹, fun a x ↦ abs_partial₁_smoothOrderStat_le hr₁ hrd hε u a x⟩
      (exists_bound_partial₂_smoothOrderStat hε u)
    suffices hnonneg : 0 ≤
        (∫ y, smoothOrderStat d r ε u (fun a ↦ y a) ∂(multivariateGaussian 0 S₁)) -
          (∫ z, smoothOrderStat d r ε u (fun a ↦ z a) ∂(multivariateGaussian 0 S₀)) by
      linarith
    rw [hdiff]
    refine mul_nonneg (by norm_num) ?_
    refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun h _ ↦ ?_
    refine Finset.sum_nonneg fun ⟨i, k⟩ _ ↦ Finset.sum_nonneg fun ⟨j, l⟩ _ ↦ ?_
    by_cases hkl : k = l
    · subst hkl
      by_cases hij : i = j
      · subst hij; simp [hdiag₁, hdiag₀]
      · refine mul_nonneg (sub_nonneg.mpr (hle i j k)) ?_
        exact integral_nonneg fun p ↦ partial₂_smoothOrderStat_ne_nonneg hr₁ hrd hε u hij k k _
    · simp [hindep₁ i j k l hkl, hindep₀ i j k l hkl]
  exact le_of_tendsto_of_tendsto
    (tendsto_integral_smoothOrderStat hr₁ hrd hS₀ hdiag₀ u)
    (tendsto_integral_smoothOrderStat hr₁ hrd hS₁ hdiag₁ u)
    hle_eps

/-- **Classical Slepian's lemma**: if `S₁, S₀ : Matrix (Fin n) (Fin n) ℝ` are positive semidefinite
with unit diagonals and `S₀ i j ≤ S₁ i j` for all `i, j`, then for every threshold `u : Fin n → ℝ`,
`P(∀ i, Z_i ≤ u_i) ≤ P(∀ i, Y_i ≤ u_i)` for `Z ~ N(0, S₀)` and `Y ~ N(0, S₁)`. -/
theorem slepian_le {n : ℕ} {S₁ S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef)
    (hdiag₁ : ∀ i, S₁ i i = 1) (hdiag₀ : ∀ i, S₀ i i = 1)
    (hle : ∀ i j, S₀ i j ≤ S₁ i j) (u : Fin n → ℝ) :
    (multivariateGaussian 0 S₀).real {x | ∀ i : Fin n, x i ≤ u i} ≤
      (multivariateGaussian 0 S₁).real {x | ∀ i : Fin n, x i ≤ u i} := by
  let S₁' : Matrix (Fin n × Fin 1) (Fin n × Fin 1) ℝ := S₁.submatrix Prod.fst Prod.fst
  let S₀' : Matrix (Fin n × Fin 1) (Fin n × Fin 1) ℝ := S₀.submatrix Prod.fst Prod.fst
  have hS₁' : S₁'.PosSemidef := hS₁.submatrix Prod.fst
  have hS₀' : S₀'.PosSemidef := hS₀.submatrix Prod.fst
  have hmap (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
      (multivariateGaussian 0 (S.submatrix Prod.fst Prod.fst)).real
          {x | ∀ i : Fin n, TauCeti.orderStatistic (0 : Fin 1) (fun l ↦ x (i, l)) ≤ u i} =
        (multivariateGaussian 0 S).real {x | ∀ i : Fin n, x i ≤ u i} := by
    have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hS (Prod.fst : Fin n × Fin 1 → Fin n)
    have hzero :
        (WithLp.toLp 2 fun k : Fin n × Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n)) k.1) = 0 := by
      ext a; simp
    rw [hzero] at hcomp
    have hE_meas : MeasurableSet
        {x : EuclideanSpace ℝ (Fin n × Fin 1) |
          ∀ i : Fin n, TauCeti.orderStatistic (0 : Fin 1) (fun l ↦ x (i, l)) ≤ u i} :=
      measurableSet_orderStatistic_le (d := 1) (r := 1) le_rfl le_rfl u
    rw [← hcomp, Measure.real_def, Measure.map_apply (by fun_prop) hE_meas, ← Measure.real_def]
    congr 1; ext x
    simp [TauCeti.orderStatistic_zero]
  rw [← hmap S₀ hS₀, ← hmap S₁ hS₁]
  exact orderStat_slepian_le (n := n) (d := 1) (r := 1) le_rfl le_rfl hS₁' hS₀'
    (fun ⟨i, _⟩ ↦ hdiag₁ i) (fun ⟨i, _⟩ ↦ hdiag₀ i)
    (fun _ _ k l hkl ↦ (hkl (Subsingleton.elim k l)).elim)
    (fun _ _ k l hkl ↦ (hkl (Subsingleton.elim k l)).elim)
    (fun i j _ ↦ hle i j) u

private lemma hasLaw_toLp_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → ι → ℝ}
    (hX : HasGaussianLaw X P) (hmean : ∀ a, ∫ ω, X ω a ∂P = 0) :
    let W : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (X ω)
    let S : Matrix ι ι ℝ := TauCeti.covMatrix (P.map W)
    HasLaw W (multivariateGaussian 0 S) P ∧ S.PosSemidef ∧
      ∀ a b, S a b = cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P] := by
  intro W S
  have hW : HasGaussianLaw W P := hX.toLp_pi 2
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hzero : ∫ ω, W ω ∂P = 0 := by
    ext a
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hW.integrable
    simpa [W, hmean a] using hproj.symm
  have hcross : TauCeti.HasCrossCov P W W S :=
    TauCeti.hasCrossCov_iff.mpr (TauCeti.covariance_inner_eq_inner_covMatrix_map hW.memLp_two)
  have hW_law : HasLaw W (multivariateGaussian 0 S) P :=
    hW.hasLaw_multivariateGaussian hzero hcross
  have hS : S.PosSemidef := hcross.posSemidef hW.memLp_two
  refine ⟨hW_law, hS, fun a b ↦ ?_⟩
  dsimp only [S]
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun (PiLp.continuous_apply 2 _ a).aestronglyMeasurable
      (PiLp.continuous_apply 2 _ b).aestronglyMeasurable hW.aemeasurable]

/-- Covariance-matrix representation for the joint distribution of the `r`-th largest row order
statistics of a centered Gaussian array `X : Ω → Fin n → Fin d → ℝ` on an arbitrary probability
space `(Ω, P)`. -/
theorem array_hasLaw_orderStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) {X : Ω → Fin n → Fin d → ℝ}
    (hX : HasGaussianLaw X P) (hmean : ∀ i k, ∫ ω, X ω i k ∂P = 0) (u : Fin n → ℝ) :
    ∃ S : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, S.PosSemidef ∧
      (∀ i j k l, S (i, k) (j, l) = cov[fun ω ↦ X ω i k, fun ω ↦ X ω j l; P]) ∧
      (∀ i k, S (i, k) (i, k) = Var[fun ω ↦ X ω i k; P]) ∧
      P.real {ω | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (X ω i) ≤ u i} =
        (multivariateGaussian 0 S).real {x : EuclideanSpace ℝ (Fin n × Fin d) |
          ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i} := by
  let L : (Fin n → Fin d → ℝ) →L[ℝ] (Fin n × Fin d → ℝ) :=
    ContinuousLinearMap.pi fun a ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a.2).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin d → ℝ) a.1)
  have hX' : HasGaussianLaw (fun ω (a : Fin n × Fin d) ↦ X ω a.1 a.2) P := hX.map_fun L
  obtain ⟨hW, hS, hcov⟩ := hasLaw_toLp_of_hasGaussianLaw hX' (fun a ↦ hmean a.1 a.2)
  let E : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
    {x | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i}
  have hmeas : MeasurableSet E := measurableSet_orderStatistic_le hr₁ hrd u
  refine ⟨_, hS, fun i j k l ↦ hcov (i, k) (j, l),
    fun i k ↦ by rw [hcov (i, k) (i, k), covariance_self (hX'.eval (i, k)).aemeasurable], ?_⟩
  rw [← hW.map_eq, Measure.real_def, Measure.real_def,
    Measure.map_apply_of_aemeasurable hW.aemeasurable hmeas]
  rfl

/-- **Classical Slepian's lemma for Gaussian random vectors** on arbitrary probability spaces
`(Ω₁, P₁)` and `(Ω₂, P₂)`. -/
theorem slepian_le_of_hasGaussianLaw
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n : ℕ}
    {Y : Ω₁ → Fin n → ℝ} {Z : Ω₂ → Fin n → ℝ}
    (hY : HasGaussianLaw Y P₁) (hZ : HasGaussianLaw Z P₂)
    (hmeanY : ∀ i, ∫ ω, Y ω i ∂P₁ = 0) (hmeanZ : ∀ i, ∫ ω, Z ω i ∂P₂ = 0)
    (hvarY : ∀ i, Var[fun ω ↦ Y ω i; P₁] = 1) (hvarZ : ∀ i, Var[fun ω ↦ Z ω i; P₂] = 1)
    (hcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P₂] ≤
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P₁])
    (u : Fin n → ℝ) :
    P₂.real {ω | ∀ i : Fin n, Z ω i ≤ u i} ≤ P₁.real {ω | ∀ i : Fin n, Y ω i ≤ u i} := by
  let SY := TauCeti.covMatrix (P₁.map fun ω ↦ WithLp.toLp 2 (Y ω))
  let SZ := TauCeti.covMatrix (P₂.map fun ω ↦ WithLp.toLp 2 (Z ω))
  obtain ⟨hWY, hSY, hcovY⟩ := hasLaw_toLp_of_hasGaussianLaw hY hmeanY
  obtain ⟨hWZ, hSZ, hcovZ⟩ := hasLaw_toLp_of_hasGaussianLaw hZ hmeanZ
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ u i} := by
    rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ u i} =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Iic (u i) by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Iic.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hP₁ : P₁.real {ω | ∀ i : Fin n, Y ω i ≤ u i} =
      (multivariateGaussian 0 SY).real {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ u i} := by
    rw [← hWY.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hWY.aemeasurable hmeas]; rfl
  have hP₂ : P₂.real {ω | ∀ i : Fin n, Z ω i ≤ u i} =
      (multivariateGaussian 0 SZ).real {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ u i} := by
    rw [← hWZ.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hWZ.aemeasurable hmeas]; rfl
  rw [hP₁, hP₂]
  refine slepian_le hSY hSZ
    (fun i ↦ by rw [hcovY i i, covariance_self (hY.eval i).aemeasurable, hvarY i])
    (fun i ↦ by rw [hcovZ i i, covariance_self (hZ.eval i).aemeasurable, hvarZ i])
    (fun i j ↦ by rw [hcovZ i j, hcovY i j]; exact hcov i j) u

/-- **Slepian's lemma for order statistics of Gaussian arrays** `Y : Ω₁ → Fin n → Fin d → ℝ` and
`Z : Ω₂ → Fin n → Fin d → ℝ` on arbitrary probability spaces. -/
theorem orderStat_slepian_le_of_hasGaussianLaw
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {Y : Ω₁ → Fin n → Fin d → ℝ} {Z : Ω₂ → Fin n → Fin d → ℝ}
    (hY : HasGaussianLaw Y P₁) (hZ : HasGaussianLaw Z P₂)
    (hmeanY : ∀ i k, ∫ ω, Y ω i k ∂P₁ = 0) (hmeanZ : ∀ i k, ∫ ω, Z ω i k ∂P₂ = 0)
    (hvarY : ∀ i k, Var[fun ω ↦ Y ω i k; P₁] = 1) (hvarZ : ∀ i k, Var[fun ω ↦ Z ω i k; P₂] = 1)
    (hindepY : ∀ i j k l, k ≠ l → cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P₁] = 0)
    (hindepZ : ∀ i j k l, k ≠ l → cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P₂] = 0)
    (hcov : ∀ i j k, cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂] ≤
      cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁])
    (u : Fin n → ℝ) :
    P₂.real {ω | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (Z ω i) ≤ u i} ≤
      P₁.real {ω | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (Y ω i) ≤ u i} := by
  obtain ⟨SY, hSY, hcovY, hvarY', hPY⟩ := array_hasLaw_orderStat hr₁ hrd hY hmeanY u
  obtain ⟨SZ, hSZ, hcovZ, hvarZ', hPZ⟩ := array_hasLaw_orderStat hr₁ hrd hZ hmeanZ u
  rw [hPY, hPZ]
  refine orderStat_slepian_le hr₁ hrd hSY hSZ
    (fun ⟨i, k⟩ ↦ by rw [hvarY', hvarY]) (fun ⟨i, k⟩ ↦ by rw [hvarZ', hvarZ])
    (fun i j k l hkl ↦ by rw [hcovY]; exact hindepY i j k l hkl)
    (fun i j k l hkl ↦ by rw [hcovZ]; exact hindepZ i j k l hkl)
    (fun i j k ↦ by rw [hcovZ, hcovY]; exact hcov i j k) u

end Slepian

end ProbabilityTheory
