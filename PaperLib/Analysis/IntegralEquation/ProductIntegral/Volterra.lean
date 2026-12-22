module

public import PaperLib.Analysis.IntegralEquation.ProductIntegral.Basic
public import Mathlib.Topology.Order.LeftRightLim

import PaperLib.Algebra.BigOperators.ProdSubProd
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stieltjes Product-Integral Volterra Equations, Regularity, and Sharpness

Step-sum and step-product right-continuity and left limits, prefix-telescoping and reciprocal
Volterra algebraic identities, non-anticipating and anticipating discrete and Lebesgue–Stieltjes
Volterra existence and uniqueness theorems (without assuming right-continuity of solutions), and
sharpness counterexamples when a jump factor `1 + c x` vanishes.

## Main results

- `PaperLib.MeasureTheory.continuousWithinAt_sum_filter_Ioc`,
  `PaperLib.MeasureTheory.tendsto_sum_filter_Ioc_nhdsLT`,
  `PaperLib.MeasureTheory.leftLim_sum_filter_Ioc`,
  `PaperLib.MeasureTheory.continuousWithinAt_prod_filter_Ioc`,
  `PaperLib.MeasureTheory.tendsto_prod_filter_Ioc_nhdsLT`,
  `PaperLib.MeasureTheory.leftLim_prod_filter_Ioc`,
  `PaperLib.MeasureTheory.leftLim_productIntegral_sum_finset`,
  `PaperLib.MeasureTheory.continuousWithinAt_productIntegral_sum_finset`,
  `PaperLib.MeasureTheory.leftLim_productIntegral_integral_of_measure_sdiff_eq_zero`,
  `PaperLib.MeasureTheory.continuousWithinAt_productIntegral_integral_of_measure_sdiff_eq_zero`:
  right-continuity and predictable left limits for finite-support jump sums, step products, and
  Lebesgue–Stieltjes product integrals.
- `PaperLib.MeasureTheory.prod_filter_Ioc_eq_one_add_sum`,
  `PaperLib.MeasureTheory.prod_filter_Ioc_sub_eq_one_sub_sum`,
  `PaperLib.MeasureTheory.inv_prod_filter_Ioc_eq_prod_div`,
  `PaperLib.MeasureTheory.inv_prod_filter_Ioc_eq_one_sub_sum`,
  `PaperLib.MeasureTheory.prod_filter_Ioc_sub_eq_inv_prod_div`: exact algebraic prefix-telescoping
  and reciprocal Volterra identities via `Finset.prod_sub_prod_of_linearOrder`.
- `PaperLib.MeasureTheory.prod_filter_Ioc_eq_one_add_sum_leftLim`,
  `PaperLib.MeasureTheory.eq_prod_filter_Ioc_of_eq_one_add_sum_leftLim`,
  `PaperLib.MeasureTheory.prod_filter_Ioc_sub_eq_one_sub_sum_leftLim`,
  `PaperLib.MeasureTheory.eq_prod_filter_Ioc_sub_of_eq_one_sub_sum_leftLim`,
  `PaperLib.MeasureTheory.productIntegral_integral_satisfies_nonanticipating`,
  `PaperLib.MeasureTheory.eq_productIntegral_of_eq_one_add_integral_leftLim`,
  `PaperLib.MeasureTheory.productIntegral_neg_integral_satisfies_nonanticipating`,
  `PaperLib.MeasureTheory.eq_productIntegral_of_eq_one_sub_integral_leftLim`: existence and
  unconditional uniqueness for discrete and Lebesgue–Stieltjes non-anticipating Volterra equations.
- `PaperLib.MeasureTheory.eq_inv_prod_filter_Ioc_of_eq_one_sub_sum`,
  `PaperLib.MeasureTheory.inv_productIntegral_integral_satisfies_anticipating`,
  `PaperLib.MeasureTheory.eq_inv_productIntegral_of_eq_one_sub_integral`: existence and uniqueness
  for anticipating Volterra equations under `1 + c x ≠ 0`.
- `PaperLib.MeasureTheory.exists_no_solution_anticipating_volterra_of_neg_one`,
  `PaperLib.MeasureTheory.exists_nonunique_homogeneous_anticipating_volterra`: sharpness
  counterexamples when `1 + c x = 0`.

## References

- R. D. Gill and S. Johansen, *A Survey of Product-Integration with a View Toward Application in
  Survival Analysis*, Ann. Statist. 18 (1990), no. 4, 1501–1555, DOI `10.1214/aos/1176347865`.
- J. D. Dollard and C. N. Friedman, *Product Integration with Application to Differential
  Equations*, Cambridge University Press, 1984, DOI `10.1017/cbo9781107340701`.
- G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990, DOI `10.1017/cbo9780511662805`.
- J. S. Mac Nerney, *Integral equations and semigroups*, Illinois J. Math. 7 (1963), no. 1,
  DOI `10.1215/ijm/1255637489`.
* Robert L. Strawderman, Benjamin R. Baer, *On the Role of Volterra Integral Equations in
  Self-Consistent, Product-Limit, Inverse Probability of Censoring Weighted, and
  Redistribution-to-the-Right Estimators for the Survival Function*, arXiv:2301.09020 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Step-sum and step-product right-continuity and left limits -/

section Regularity

private lemma eventually_nhdsGE_filter_Ioc (S : Finset ℝ) (a t₀ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≥] t₀, S.filter (fun x ↦ a < x ∧ x ≤ t) = S.filter (fun x ↦ a < x ∧ x ≤ t₀) := by
  let U := S.filter (fun x ↦ t₀ < x)
  rcases U.eq_empty_or_nonempty with hU | hU
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ ≤ t)
    ext x
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hxS, hax, _⟩ ↦ ⟨hxS, hax, le_of_not_gt fun hgt ↦ ?_⟩,
      fun ⟨hxS, hax, hxt₀⟩ ↦ ⟨hxS, hax, hxt₀.trans ht⟩⟩
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxS, hgt⟩
    simp [hU] at hxU
  · let m := U.min' hU
    have hm : t₀ < m := (Finset.mem_filter.mp (U.min'_mem hU)).2
    filter_upwards [Ico_mem_nhdsGE hm] with t ⟨ht₁, ht₂⟩
    ext x
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hxS, hax, hxt⟩ ↦ ⟨hxS, hax, le_of_not_gt fun hgt ↦ ?_⟩,
      fun ⟨hxS, hax, hxt₀⟩ ↦ ⟨hxS, hax, hxt₀.trans ht₁⟩⟩
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxS, hgt⟩
    exact ht₂.not_ge ((U.min'_le x hxU).trans hxt)

private lemma eventually_nhdsLT_filter_Ioc (S : Finset ℝ) (a t₀ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[<] t₀, S.filter (fun x ↦ a < x ∧ x ≤ t) = S.filter (fun x ↦ a < x ∧ x < t₀) := by
  let L := S.filter (fun x ↦ x < t₀)
  rcases L.eq_empty_or_nonempty with hL | hL
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
    ext x
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hxS, hax, hxt⟩ ↦ ⟨hxS, hax, hxt.trans_lt ht⟩, fun ⟨hxS, _, hxt₀⟩ ↦ ?_⟩
    have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hxS, hxt₀⟩
    simp [hL] at hxL
  · let m := L.max' hL
    have hm : m < t₀ := (Finset.mem_filter.mp (L.max'_mem hL)).2
    filter_upwards [Ioo_mem_nhdsLT hm] with t ⟨ht₁, ht₂⟩
    ext x
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hxS, hax, hxt⟩ ↦ ⟨hxS, hax, hxt.trans_lt ht₂⟩, fun ⟨hxS, hax, hxt₀⟩ ↦ ?_⟩
    have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hxS, hxt₀⟩
    exact ⟨hxS, hax, (L.le_max' x hxL).trans ht₁.le⟩

private lemma filter_Ioc_lt_eq_empty_of_le (S : Finset ℝ) {a t₀ : ℝ} (hle : t₀ ≤ a) :
    S.filter (fun x ↦ a < x ∧ x < t₀) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x _ ⟨hax, hxt⟩
  exact absurd (hax.trans hxt) hle.not_gt

/-- Right-continuity of the finite-support step sum `t ↦ ∑ x ∈ S.filter (a < · ≤ t), f x` at
every point `t₀ : ℝ`. -/
theorem continuousWithinAt_sum_filter_Ioc (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    ContinuousWithinAt (fun t ↦ ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), f x) (Set.Ici t₀) t₀ :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsGE_filter_Ioc S a t₀).mono fun _ ht ↦ by dsimp only; rw [ht]

/-- Predictable left-limit convergence of the finite-support step sum
`t ↦ ∑ x ∈ S.filter (a < · ≤ t), f x` along `𝓝[<] t₀`. -/
theorem tendsto_sum_filter_Ioc_nhdsLT (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    Tendsto (fun t ↦ ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), f x) (𝓝[<] t₀)
      (𝓝 (∑ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), f x)) :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsLT_filter_Ioc S a t₀).mono fun _ ht ↦ by dsimp only; rw [ht]

/-- Left limit of the finite-support step sum `t ↦ ∑ x ∈ S.filter (a < · ≤ t), f x` at `t₀`. -/
theorem leftLim_sum_filter_Ioc (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    leftLim (fun t ↦ ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), f x) t₀ =
      ∑ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), f x :=
  leftLim_eq_of_tendsto (tendsto_sum_filter_Ioc_nhdsLT S f a t₀)

/-- Right-continuity of the finite-support step product `t ↦ ∏ x ∈ S.filter (a < · ≤ t), (1 + f x)`
at every point `t₀ : ℝ`. -/
theorem continuousWithinAt_prod_filter_Ioc (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    ContinuousWithinAt (fun t ↦ ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + f x))
      (Set.Ici t₀) t₀ :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsGE_filter_Ioc S a t₀).mono fun _ ht ↦ by dsimp only; rw [ht]

/-- Predictable left-limit convergence of the finite-support step product
`t ↦ ∏ x ∈ S.filter (a < · ≤ t), (1 + f x)` along `𝓝[<] t₀`. -/
theorem tendsto_prod_filter_Ioc_nhdsLT (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    Tendsto (fun t ↦ ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + f x)) (𝓝[<] t₀)
      (𝓝 (∏ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), (1 + f x))) :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsLT_filter_Ioc S a t₀).mono fun _ ht ↦ by dsimp only; rw [ht]

/-- Left limit of the finite-support step product `t ↦ ∏ x ∈ S.filter (a < · ≤ t), (1 + f x)` at
`t₀`. -/
theorem leftLim_prod_filter_Ioc (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    leftLim (fun t ↦ ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + f x)) t₀ =
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), (1 + f x) :=
  leftLim_eq_of_tendsto (tendsto_prod_filter_Ioc_nhdsLT S f a t₀)

/-- Predictable left-limit convergence of the product integral of a finite-support step sum along
`𝓝[<] t₀` for every `t₀ : ℝ`. -/
theorem tendsto_productIntegral_sum_finset_nhdsLT (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    Tendsto
      (fun t ↦ productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) a t)
      (𝓝[<] t₀) (𝓝 (∏ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), (1 + f x))) := by
  rcases le_or_gt t₀ a with hle | hlt
  · rw [filter_Ioc_lt_eq_empty_of_le S hle, Finset.prod_empty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
    exact (productIntegral_of_gt (ht.trans_le hle)).symm
  · refine (tendsto_prod_filter_Ioc_nhdsLT S f a t₀).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ⟨hat, _⟩
    exact (productIntegral_sum_finset S f hat.le).symm

/-- Left limit of `t ↦ productIntegral (fun u v ↦ ∑ x ∈ S.filter (u < · ≤ v), f x) a t` at every
`t₀ : ℝ`. -/
theorem leftLim_productIntegral_sum_finset (S : Finset ℝ) (f : ℝ → ℝ) (a t₀ : ℝ) :
    leftLim
        (fun t ↦ productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) a t)
        t₀ =
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), (1 + f x) :=
  leftLim_eq_of_tendsto (tendsto_productIntegral_sum_finset_nhdsLT S f a t₀)

/-- Right-continuity of `t ↦ productIntegral (fun u v ↦ ∑ x ∈ S.filter (u < · ≤ v), f x) a t` at
every `t₀ ≥ a`. -/
theorem continuousWithinAt_productIntegral_sum_finset (S : Finset ℝ) (f : ℝ → ℝ) {a t₀ : ℝ}
    (ht₀ : a ≤ t₀) :
    ContinuousWithinAt
      (fun t ↦ productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) a t)
      (Set.Ici t₀) t₀ := by
  have hbase := (continuousWithinAt_prod_filter_Ioc S f a t₀).tendsto
  have heq₀ :
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t₀), (1 + f x) =
        productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) a t₀ :=
    (productIntegral_sum_finset S f ht₀).symm
  rw [ContinuousWithinAt, ← heq₀]
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ ≤ t)
  exact (productIntegral_sum_finset S f (ht₀.trans ht)).symm

/-- Predictable left-limit convergence of the Lebesgue–Stieltjes product integral along `𝓝[<] t₀`
for `t₀ ≤ b` when `ν` is locally finite and supported on `S` over `(a, b]`. -/
theorem tendsto_productIntegral_integral_nhdsLT_of_measure_sdiff_eq_zero (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) {t₀ : ℝ} (ht₀ : t₀ ≤ b) :
    Tendsto (fun t ↦ productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t) (𝓝[<] t₀)
      (𝓝 (∏ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), (1 + h x * ν.real {x}))) := by
  rcases le_or_gt t₀ a with hle | hlt
  · rw [filter_Ioc_lt_eq_empty_of_le S hle, Finset.prod_empty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
    exact (productIntegral_of_gt (ht.trans_le hle)).symm
  · refine (tendsto_prod_filter_Ioc_nhdsLT S (fun x ↦ h x * ν.real {x}) a t₀).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ⟨hat, htt₀⟩
    have hsub : ν (Ioc a t \ (S : Set ℝ)) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left (Ioc_subset_Ioc_right (htt₀.le.trans ht₀))) hsupp
    exact (productIntegral_integral_of_measure_sdiff_eq_zero ν hat.le hsub h).symm

/-- Left limit of `t ↦ productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t` at every `t₀ ≤ b`
when `ν` is locally finite and supported on `S` over `(a, b]`. -/
theorem leftLim_productIntegral_integral_of_measure_sdiff_eq_zero (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) {t₀ : ℝ} (ht₀ : t₀ ≤ b) :
    leftLim (fun t ↦ productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t) t₀ =
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x < t₀), (1 + h x * ν.real {x}) :=
  leftLim_eq_of_tendsto
    (tendsto_productIntegral_integral_nhdsLT_of_measure_sdiff_eq_zero ν hsupp h ht₀)

/-- Right-continuity of `t ↦ productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t` at every
`t₀` with `a ≤ t₀ < b` when `ν` is locally finite and supported on `S` over `(a, b]`. -/
theorem continuousWithinAt_productIntegral_integral_of_measure_sdiff_eq_zero (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) {t₀ : ℝ}
    (hat₀ : a ≤ t₀) (ht₀b : t₀ < b) :
    ContinuousWithinAt (fun t ↦ productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t)
      (Set.Ici t₀) t₀ := by
  have hsub₀ : ν (Ioc a t₀ \ (S : Set ℝ)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (Ioc_subset_Ioc_right ht₀b.le)) hsupp
  have heq₀ :
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t₀), (1 + h x * ν.real {x}) =
        productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t₀ :=
    (productIntegral_integral_of_measure_sdiff_eq_zero ν hat₀ hsub₀ h).symm
  have hbase :=
    (continuousWithinAt_prod_filter_Ioc S (fun x ↦ h x * ν.real {x}) a t₀).tendsto
  rw [ContinuousWithinAt, ← heq₀]
  refine hbase.congr' ?_
  filter_upwards [Ico_mem_nhdsGE ht₀b] with t ⟨ht₀t, htb⟩
  have hsub : ν (Ioc a t \ (S : Set ℝ)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (Ioc_subset_Ioc_right htb.le)) hsupp
  exact (productIntegral_integral_of_measure_sdiff_eq_zero ν (hat₀.trans ht₀t) hsub h).symm

end Regularity

/-! ### Algebraic prefix telescoping and reciprocal Volterra identities -/

section AlgebraicIdentities

private lemma prod_eq_one_add_sum (F : Finset ℝ) (f : ℝ → ℝ) :
    ∏ x ∈ F, (1 + f x) =
      1 + ∑ x ∈ F, (∏ y ∈ F.filter (· < x), (1 + f y)) * f x := by
  have h := Finset.prod_sub_prod_of_linearOrder F (fun x ↦ 1 + f x) (fun _ ↦ (1 : ℝ))
  have h1 : (∏ _ ∈ F, (1 : ℝ)) = 1 := Finset.prod_const_one
  have hsum :
      (∑ x ∈ F, (∏ y ∈ F.filter (· < x), (1 + f y)) * (1 + f x - 1) *
          ∏ _ ∈ F.filter (x < ·), (1 : ℝ)) =
        ∑ x ∈ F, (∏ y ∈ F.filter (· < x), (1 + f y)) * f x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [add_sub_cancel_left]
  rw [h1, hsum] at h
  linarith

private lemma filter_Ioc_filter_lt (S : Finset ℝ) (a t x : ℝ) (hx : x ≤ t) :
    (S.filter (fun y ↦ a < y ∧ y ≤ t)).filter (· < x) = S.filter (fun y ↦ a < y ∧ y < x) := by
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hyS, hay, _⟩, hyx⟩ ↦ ⟨hyS, hay, hyx⟩,
    fun ⟨hyS, hay, hyx⟩ ↦ ⟨⟨hyS, hay, hyx.le.trans hx⟩, hyx⟩⟩

private lemma filter_Ioo_filter_lt (S : Finset ℝ) (a b x : ℝ) (hx : x ≤ b) :
    (S.filter (fun y ↦ a < y ∧ y < b)).filter (· < x) = S.filter (fun y ↦ a < y ∧ y < x) := by
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hyS, hay, _⟩, hyx⟩ ↦ ⟨hyS, hay, hyx⟩,
    fun ⟨hyS, hay, hyx⟩ ↦ ⟨⟨hyS, hay, hyx.trans_le hx⟩, hyx⟩⟩

private lemma filter_Ioc_filter_le (S : Finset ℝ) (a t x : ℝ) (hx : x ≤ t) :
    (S.filter (fun y ↦ a < y ∧ y ≤ t)).filter (· ≤ x) = S.filter (fun y ↦ a < y ∧ y ≤ x) := by
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hyS, hay, _⟩, hyx⟩ ↦ ⟨hyS, hay, hyx⟩,
    fun ⟨hyS, hay, hyx⟩ ↦ ⟨⟨hyS, hay, hyx.trans hx⟩, hyx⟩⟩

private lemma filter_Ioo_filter_le (S : Finset ℝ) (a b x : ℝ) (hx : x < b) :
    (S.filter (fun y ↦ a < y ∧ y < b)).filter (· ≤ x) = S.filter (fun y ↦ a < y ∧ y ≤ x) := by
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hyS, hay, _⟩, hyx⟩ ↦ ⟨hyS, hay, hyx⟩,
    fun ⟨hyS, hay, hyx⟩ ↦ ⟨⟨hyS, hay, hyx.trans_lt hx⟩, hyx⟩⟩

private lemma prod_filter_Ioo_eq_one_add_sum (S : Finset ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    ∏ x ∈ S.filter (fun x ↦ a < x ∧ x < b), (1 + f x) =
      1 + ∑ x ∈ S.filter (fun x ↦ a < x ∧ x < b),
        (∏ y ∈ S.filter (fun y ↦ a < y ∧ y < x), (1 + f y)) * f x := by
  rw [prod_eq_one_add_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [filter_Ioo_filter_lt S a b x (Finset.mem_filter.mp hx).2.2.le]

/-- Prefix-telescoping Volterra expansion for finite-support products `∏ (1 + f x)` over
`(a, t]`. -/
theorem prod_filter_Ioc_eq_one_add_sum (S : Finset ℝ) (f : ℝ → ℝ) (a t : ℝ) :
    ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + f x) =
      1 + ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
        (∏ y ∈ S.filter (fun y ↦ a < y ∧ y < x), (1 + f y)) * f x := by
  rw [prod_eq_one_add_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [filter_Ioc_filter_lt S a t x (Finset.mem_filter.mp hx).2.2]

/-- Prefix-telescoping Volterra expansion for finite-support products `∏ (1 - d x)` over
`(a, t]`. -/
theorem prod_filter_Ioc_sub_eq_one_sub_sum (S : Finset ℝ) (d : ℝ → ℝ) (a t : ℝ) :
    ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - d x) =
      1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
        (∏ y ∈ S.filter (fun y ↦ a < y ∧ y < x), (1 - d y)) * d x := by
  have h := prod_filter_Ioc_eq_one_add_sum S (fun x ↦ -d x) a t
  simpa only [← sub_eq_add_neg, mul_neg, Finset.sum_neg_distrib] using h

/-- Reciprocal transformation for finite-support products: when `1 + c x ≠ 0` on `S ∩ (a, t]`,
`(∏ (1 + c x))⁻¹ = ∏ (1 - c x / (1 + c x))`. -/
theorem inv_prod_filter_Ioc_eq_prod_div (S : Finset ℝ) (c : ℝ → ℝ) (a t : ℝ)
    (hc : ∀ x ∈ S, a < x → x ≤ t → 1 + c x ≠ 0) :
    (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + c x))⁻¹ =
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - c x / (1 + c x)) := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  obtain ⟨hxS, hax, hxt⟩ := Finset.mem_filter.mp hx
  have hne : 1 + c x ≠ 0 := hc x hxS hax hxt
  field_simp
  ring

private lemma inv_prod_eq_one_sub_sum (F : Finset ℝ) (c : ℝ → ℝ) (hc : ∀ x ∈ F, 1 + c x ≠ 0) :
    (∏ x ∈ F, (1 + c x))⁻¹ =
      1 - ∑ x ∈ F, (∏ y ∈ F.filter (· ≤ x), (1 + c y))⁻¹ * c x := by
  have h := Finset.prod_sub_prod_of_linearOrder F (fun x ↦ (1 + c x)⁻¹) (fun _ ↦ (1 : ℝ))
  have h1 : (∏ _ ∈ F, (1 : ℝ)) = 1 := Finset.prod_const_one
  have hsum :
      (∑ x ∈ F, (∏ y ∈ F.filter (· < x), (1 + c y)⁻¹) * ((1 + c x)⁻¹ - 1) *
          ∏ _ ∈ F.filter (x < ·), (1 : ℝ)) =
        -∑ x ∈ F, (∏ y ∈ F.filter (· ≤ x), (1 + c y))⁻¹ * c x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : 1 + c x ≠ 0 := hc x hx
    have hle : F.filter (· ≤ x) = insert x (F.filter (· < x)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hyF, hyx⟩ ↦ hyx.eq_or_lt.imp id fun hlt ↦ ⟨hyF, hlt⟩,
        by rintro (rfl | ⟨hyF, hlt⟩) <;> [exact ⟨hx, le_rfl⟩; exact ⟨hyF, hlt.le⟩]⟩
    have hnot : x ∉ F.filter (· < x) := by simp
    have hprod : (∏ y ∈ F.filter (· ≤ x), (1 + c y))⁻¹ =
        (1 + c x)⁻¹ * ∏ y ∈ F.filter (· < x), (1 + c y)⁻¹ := by
      rw [hle, Finset.prod_insert hnot, mul_inv, Finset.prod_inv_distrib]
    have hid : (1 + c x)⁻¹ - 1 = -((1 + c x)⁻¹ * c x) := by
      field_simp
      ring
    rw [Finset.prod_const_one, mul_one, hprod, hid]
    ring
  rw [Finset.prod_inv_distrib, h1, hsum] at h
  linarith

private lemma inv_prod_filter_Ioo_eq_one_sub_sum (S : Finset ℝ) (c : ℝ → ℝ) (a b : ℝ)
    (hc : ∀ x ∈ S, a < x → x < b → 1 + c x ≠ 0) :
    (∏ x ∈ S.filter (fun x ↦ a < x ∧ x < b), (1 + c x))⁻¹ =
      1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x < b),
        (∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ x), (1 + c y))⁻¹ * c x := by
  have hF : ∀ x ∈ S.filter (fun x ↦ a < x ∧ x < b), 1 + c x ≠ 0 := fun x hx ↦ by
    obtain ⟨hxS, hax, hxb⟩ := Finset.mem_filter.mp hx
    exact hc x hxS hax hxb
  rw [inv_prod_eq_one_sub_sum _ c hF]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [filter_Ioo_filter_le S a b x (Finset.mem_filter.mp hx).2.2]

/-- Reciprocal Volterra identity for `Q u := (∏ y ∈ S.filter (a < · ≤ u), (1 + c y))⁻¹`:
when `1 + c x ≠ 0` on `S ∩ (a, t]`, `Q t = 1 - ∑ x ∈ S.filter (a < · ≤ t), Q x * c x`. -/
theorem inv_prod_filter_Ioc_eq_one_sub_sum (S : Finset ℝ) (c : ℝ → ℝ) (a t : ℝ)
    (hc : ∀ x ∈ S, a < x → x ≤ t → 1 + c x ≠ 0) :
    (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + c x))⁻¹ =
      1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
        (∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ x), (1 + c y))⁻¹ * c x := by
  have hF : ∀ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), 1 + c x ≠ 0 := fun x hx ↦ by
    obtain ⟨hxS, hax, hxt⟩ := Finset.mem_filter.mp hx
    exact hc x hxS hax hxt
  rw [inv_prod_eq_one_sub_sum _ c hF]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [filter_Ioc_filter_le S a t x (Finset.mem_filter.mp hx).2.2]

/-- Dual reciprocal Volterra identity for `P u := ∏ y ∈ S.filter (a < · ≤ u), (1 - d y)`:
when `1 - d x ≠ 0` on `S ∩ (a, t]`, `P t = (∏ (1 + d x / (1 - d x)))⁻¹` and
`P t = 1 - ∑ x ∈ S.filter (a < · ≤ t), P x * (d x / (1 - d x))`. -/
theorem prod_filter_Ioc_sub_eq_inv_prod_div (S : Finset ℝ) (d : ℝ → ℝ) (a t : ℝ)
    (hd : ∀ x ∈ S, a < x → x ≤ t → 1 - d x ≠ 0) :
    ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - d x) =
        (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + d x / (1 - d x)))⁻¹ ∧
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - d x) =
        1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
          (∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ x), (1 - d y)) * (d x / (1 - d x)) := by
  let c : ℝ → ℝ := fun x ↦ d x / (1 - d x)
  have hc : ∀ x ∈ S, a < x → x ≤ t → 1 + c x ≠ 0 := fun x hxS hax hxt ↦ by
    have hne := hd x hxS hax hxt
    dsimp only [c]
    rw [show 1 + d x / (1 - d x) = 1 / (1 - d x) by field_simp; ring]
    exact one_div_ne_zero hne
  have hprod_eq : ∀ u ≤ t,
      ∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ u), (1 - d y) =
        (∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ u), (1 + c y))⁻¹ := by
    intro u hu
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    obtain ⟨hyS, hay, hyu⟩ := Finset.mem_filter.mp hy
    have hne := hd y hyS hay (hyu.trans hu)
    dsimp only [c]
    field_simp
    ring
  refine ⟨hprod_eq t le_rfl, ?_⟩
  rw [hprod_eq t le_rfl, inv_prod_filter_Ioc_eq_one_sub_sum S c a t hc]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hprod_eq x (Finset.mem_filter.mp hx).2.2]

end AlgebraicIdentities

/-! ### Discrete and Lebesgue–Stieltjes Volterra existence and uniqueness -/

section VolterraEquations

/-- The finite-support product `g t := ∏ x ∈ S.filter (a < · ≤ t), (1 + f x)` solves the
non-anticipating Volterra equation `g t = 1 + ∑ x ∈ S.filter (a < · ≤ t), leftLim g x * f x`. -/
theorem prod_filter_Ioc_eq_one_add_sum_leftLim (S : Finset ℝ) (f : ℝ → ℝ) (a t : ℝ) :
    ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + f x) =
      1 + ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
        leftLim (fun u ↦ ∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ u), (1 + f y)) x * f x := by
  rw [prod_filter_Ioc_eq_one_add_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [leftLim_prod_filter_Ioc]

/-- The finite-support survival product `g t := ∏ x ∈ S.filter (a < · ≤ t), (1 - d x)` solves the
non-anticipating Volterra equation `g t = 1 - ∑ x ∈ S.filter (a < · ≤ t), leftLim g x * d x`. -/
theorem prod_filter_Ioc_sub_eq_one_sub_sum_leftLim (S : Finset ℝ) (d : ℝ → ℝ) (a t : ℝ) :
    ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - d x) =
      1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
        leftLim (fun u ↦ ∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ u), (1 - d y)) x * d x := by
  have h := prod_filter_Ioc_eq_one_add_sum_leftLim S (fun x ↦ -d x) a t
  simpa only [← sub_eq_add_neg, mul_neg, Finset.sum_neg_distrib] using h

private lemma leftLim_eq_prod_filter_Ioo_of_eq_one_add_sum_leftLim
    (S : Finset ℝ) (f g : ℝ → ℝ) {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b,
      g t = 1 + ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), leftLim g x * f x) :
    ∀ n : ℕ, ∀ x ∈ S, a < x → x ≤ b →
      (S.filter (fun y ↦ a < y ∧ y < x)).card = n →
      leftLim g x = ∏ y ∈ S.filter (fun y ↦ a < y ∧ y < x), (1 + f y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x _ hax hxb hcard
    let L : Finset ℝ := insert a (S.filter (fun y ↦ a < y ∧ y < x))
    let r : ℝ := L.max' (Finset.insert_nonempty _ _)
    have har : a ≤ r := Finset.le_max' L a (Finset.mem_insert_self _ _)
    have hrx : r < x := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyf
      · exact hax
      · exact (Finset.mem_filter.mp hyf).2.2
    have hconst : ∀ u ∈ Set.Ioo r x,
        g u = 1 + ∑ y ∈ S.filter (fun y ↦ a < y ∧ y < x), leftLim g y * f y := by
      intro u ⟨hru, hux⟩
      rw [hg u ⟨har.trans hru.le, hux.le.trans hxb⟩]
      congr 2
      ext y
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hyS, hay, hyu⟩ ↦ ⟨hyS, hay, hyu.trans_lt hux⟩,
        fun ⟨hyS, hay, hyx⟩ ↦ ⟨hyS, hay, ?_⟩⟩
      have hyL : y ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, hay, hyx⟩)
      exact (Finset.le_max' L y hyL).trans hru.le
    have htend : Tendsto g (𝓝[<] x)
        (𝓝 (1 + ∑ y ∈ S.filter (fun y ↦ a < y ∧ y < x), leftLim g y * f y)) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT hrx] with u hu
        exact (hconst u hu).symm
    rw [leftLim_eq_of_tendsto htend]
    have hsum :
        (∑ y ∈ S.filter (fun y ↦ a < y ∧ y < x), leftLim g y * f y) =
          ∑ y ∈ S.filter (fun y ↦ a < y ∧ y < x),
            (∏ z ∈ S.filter (fun z ↦ a < z ∧ z < y), (1 + f z)) * f y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hyS, hay, hyx⟩ := Finset.mem_filter.mp hy
      have hsub : S.filter (fun z ↦ a < z ∧ z < y) ⊂ S.filter (fun z ↦ a < z ∧ z < x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hay, hyx⟩, fun hy' ↦
            (lt_irrefl y) (Finset.mem_filter.mp hy').2.2⟩
        · intro z hz
          obtain ⟨hzS, haz, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzS, haz, hzy.trans hyx⟩
      have hlt : (S.filter (fun z ↦ a < z ∧ z < y)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      rw [ih _ hlt y hyS hay (hyx.le.trans hxb) rfl]
    rw [hsum, ← prod_filter_Ioo_eq_one_add_sum]

/-- Unconditional uniqueness for the discrete non-anticipating Volterra equation
`g t = 1 + ∑ x ∈ S.filter (a < · ≤ t), leftLim g x * f x` on `[a, b]`, without assuming right
continuity of `g` or `1 + f x ≠ 0`. -/
theorem eq_prod_filter_Ioc_of_eq_one_add_sum_leftLim (S : Finset ℝ) (f g : ℝ → ℝ) {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b,
      g t = 1 + ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), leftLim g x * f x) :
    ∀ t ∈ Set.Icc a b,
      g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + f x) ∧
        g t = productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) a t := by
  intro t ht
  have hprod : g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + f x) := by
    rw [hg t ht, prod_filter_Ioc_eq_one_add_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hxS, hax, hxt⟩ := Finset.mem_filter.mp hx
    rw [leftLim_eq_prod_filter_Ioo_of_eq_one_add_sum_leftLim S f g hg _ x hxS hax
      (hxt.trans ht.2) rfl]
  exact ⟨hprod, hprod.trans (productIntegral_sum_finset S f ht.1).symm⟩

/-- Unconditional uniqueness for the discrete non-anticipating survival Volterra equation
`g t = 1 - ∑ x ∈ S.filter (a < · ≤ t), leftLim g x * d x` on `[a, b]`. -/
theorem eq_prod_filter_Ioc_sub_of_eq_one_sub_sum_leftLim (S : Finset ℝ) (d g : ℝ → ℝ) {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b,
      g t = 1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), leftLim g x * d x) :
    ∀ t ∈ Set.Icc a b,
      g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - d x) ∧
        g t = productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), (-d x)) a t := by
  have hg' : ∀ t ∈ Set.Icc a b,
      g t = 1 + ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), leftLim g x * (-d x) := fun t ht ↦ by
    simpa only [← sub_eq_add_neg, mul_neg, Finset.sum_neg_distrib] using hg t ht
  intro t ht
  have h := eq_prod_filter_Ioc_of_eq_one_add_sum_leftLim S (fun x ↦ -d x) g hg' t ht
  simpa only [← sub_eq_add_neg] using h

/-- Existence for the Lebesgue–Stieltjes non-anticipating `+ ∫` Volterra equation when `ν` is
locally finite and supported on `S` over `(a, b]`. -/
theorem productIntegral_integral_satisfies_nonanticipating (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) :
    ∀ t ∈ Set.Icc a b,
      productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t =
        1 + ∫ x in Ioc a t,
          leftLim (fun u ↦ productIntegral (fun v w ↦ ∫ y in Ioc v w, h y ∂ν) a u) x * h x ∂ν := by
  intro t ht
  have hsub_t : ν (Ioc a t \ (S : Set ℝ)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (Ioc_subset_Ioc_right ht.2)) hsupp
  rw [productIntegral_integral_of_measure_sdiff_eq_zero ν ht.1 hsub_t h,
    setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero ν le_rfl ht.2 hsupp,
    prod_filter_Ioc_eq_one_add_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxb : x ≤ b := (Finset.mem_filter.mp hx).2.2.trans ht.2
  rw [leftLim_productIntegral_integral_of_measure_sdiff_eq_zero ν hsupp h hxb]
  ring

/-- Uniqueness for the Lebesgue–Stieltjes non-anticipating `+ ∫` Volterra equation on `[a, b]`
without assuming right-continuity of `g`. -/
theorem eq_productIntegral_of_eq_one_add_integral_leftLim (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) {h g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, g t = 1 + ∫ x in Ioc a t, leftLim g x * h x ∂ν) :
    ∀ t ∈ Set.Icc a b,
      g t = productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t ∧
        g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + h x * ν.real {x}) := by
  have hg_sum : ∀ t ∈ Set.Icc a b,
      g t = 1 + ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
        leftLim g x * (h x * ν.real {x}) := fun t ht ↦ by
    rw [hg t ht, setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero ν le_rfl ht.2 hsupp]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  intro t ht
  have huniq := eq_prod_filter_Ioc_of_eq_one_add_sum_leftLim S (fun x ↦ h x * ν.real {x}) g hg_sum
    t ht
  have hsub_t : ν (Ioc a t \ (S : Set ℝ)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (Ioc_subset_Ioc_right ht.2)) hsupp
  exact ⟨huniq.1.trans (productIntegral_integral_of_measure_sdiff_eq_zero ν ht.1 hsub_t h).symm,
    huniq.1⟩

private lemma productIntegral_neg_integral_eq (ν : Measure ℝ) (h : ℝ → ℝ) (a t : ℝ) :
    productIntegral (fun u v ↦ -∫ x in Ioc u v, h x ∂ν) a t =
      productIntegral (fun u v ↦ ∫ x in Ioc u v, (-h x) ∂ν) a t :=
  productIntegral_congr fun _ _ _ _ _ ↦ (integral_neg h).symm

/-- Existence for the Lebesgue–Stieltjes non-anticipating `- ∫` Volterra equation when `ν` is
locally finite and supported on `S` over `(a, b]`. -/
theorem productIntegral_neg_integral_satisfies_nonanticipating (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) :
    ∀ t ∈ Set.Icc a b,
      productIntegral (fun u v ↦ -∫ x in Ioc u v, h x ∂ν) a t =
        1 - ∫ x in Ioc a t,
          leftLim (fun u ↦ productIntegral (fun v w ↦ -∫ y in Ioc v w, h y ∂ν) a u) x * h x ∂ν := by
  intro t ht
  have hbase := productIntegral_integral_satisfies_nonanticipating ν hsupp (fun x ↦ -h x) t ht
  have hfun : (fun u ↦ productIntegral (fun v w ↦ ∫ y in Ioc v w, (-h y) ∂ν) a u) =
      fun u ↦ productIntegral (fun v w ↦ -∫ y in Ioc v w, h y ∂ν) a u := by
    ext u
    exact (productIntegral_neg_integral_eq ν h a u).symm
  rw [productIntegral_neg_integral_eq, hbase, hfun]
  have hint :
      (∫ x in Ioc a t,
          leftLim (fun u ↦ productIntegral (fun v w ↦ -∫ y in Ioc v w, h y ∂ν) a u) x *
            (-h x) ∂ν) =
        -∫ x in Ioc a t,
          leftLim (fun u ↦ productIntegral (fun v w ↦ -∫ y in Ioc v w, h y ∂ν) a u) x *
            h x ∂ν := by
    simp_rw [mul_neg, integral_neg]
  rw [hint, ← sub_eq_add_neg]

/-- Uniqueness for the Lebesgue–Stieltjes non-anticipating `- ∫` Volterra equation on `[a, b]`
without assuming right-continuity of `g`. -/
theorem eq_productIntegral_of_eq_one_sub_integral_leftLim (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) {h g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, g t = 1 - ∫ x in Ioc a t, leftLim g x * h x ∂ν) :
    ∀ t ∈ Set.Icc a b,
      g t = productIntegral (fun u v ↦ -∫ x in Ioc u v, h x ∂ν) a t ∧
        g t = productIntegral (fun u v ↦ ∫ x in Ioc u v, (-h x) ∂ν) a t ∧
        g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - h x * ν.real {x}) := by
  have hg' : ∀ t ∈ Set.Icc a b, g t = 1 + ∫ x in Ioc a t, leftLim g x * (-h x) ∂ν := fun t ht ↦ by
    simpa only [mul_neg, integral_neg, ← sub_eq_add_neg] using hg t ht
  intro t ht
  have huniq := eq_productIntegral_of_eq_one_add_integral_leftLim ν hsupp hg' t ht
  have hprod : g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - h x * ν.real {x}) := by
    simpa only [neg_mul, ← sub_eq_add_neg] using huniq.2
  exact ⟨huniq.1.trans (productIntegral_neg_integral_eq ν h a t).symm, huniq.1, hprod⟩

private lemma eq_inv_prod_filter_Ioc_at_mem (S : Finset ℝ) (c g : ℝ → ℝ) {a b : ℝ}
    (hc : ∀ x ∈ S, a < x → x ≤ b → 1 + c x ≠ 0)
    (hg : ∀ t ∈ Set.Icc a b, g t = 1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), g x * c x) :
    ∀ n : ℕ, ∀ x ∈ S, a < x → x ≤ b →
      (S.filter (fun y ↦ a < y ∧ y < x)).card = n →
      g x = (∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ x), (1 + c y))⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxS hax hxb hcard
    have hsplit : S.filter (fun y ↦ a < y ∧ y ≤ x) =
        insert x (S.filter (fun y ↦ a < y ∧ y < x)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hyS, hay, hyx⟩ ↦ hyx.eq_or_lt.imp id fun hlt ↦ ⟨hyS, hay, hlt⟩,
        by rintro (rfl | ⟨hyS, hay, hlt⟩) <;> [exact ⟨hxS, hax, le_rfl⟩; exact ⟨hyS, hay, hlt.le⟩]⟩
    have hnot : x ∉ S.filter (fun y ↦ a < y ∧ y < x) := by simp
    have hgx := hg x ⟨hax.le, hxb⟩
    rw [hsplit, Finset.sum_insert hnot] at hgx
    have hsum :
        (∑ y ∈ S.filter (fun y ↦ a < y ∧ y < x), g y * c y) =
          ∑ y ∈ S.filter (fun y ↦ a < y ∧ y < x),
            (∏ z ∈ S.filter (fun z ↦ a < z ∧ z ≤ y), (1 + c z))⁻¹ * c y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hyS, hay, hyx⟩ := Finset.mem_filter.mp hy
      have hsub : S.filter (fun z ↦ a < z ∧ z < y) ⊂ S.filter (fun z ↦ a < z ∧ z < x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hay, hyx⟩, fun hy' ↦
            (lt_irrefl y) (Finset.mem_filter.mp hy').2.2⟩
        · intro z hz
          obtain ⟨hzS, haz, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzS, haz, hzy.trans hyx⟩
      have hlt : (S.filter (fun z ↦ a < z ∧ z < y)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      rw [ih _ hlt y hyS hay (hyx.le.trans hxb) rfl]
    have hlin : g x * (1 + c x) =
        1 - ∑ y ∈ S.filter (fun y ↦ a < y ∧ y < x),
          (∏ z ∈ S.filter (fun z ↦ a < z ∧ z ≤ y), (1 + c z))⁻¹ * c y := by
      rw [← hsum]
      linarith
    have hc_lt : ∀ y ∈ S, a < y → y < x → 1 + c y ≠ 0 :=
      fun y hyS hay hyx ↦ hc y hyS hay (hyx.le.trans hxb)
    rw [← inv_prod_filter_Ioo_eq_one_sub_sum S c a x hc_lt] at hlin
    have hne : 1 + c x ≠ 0 := hc x hxS hax hxb
    rw [hsplit, Finset.prod_insert hnot, mul_inv, mul_comm (1 + c x)⁻¹, eq_mul_inv_iff_mul_eq₀ hne]
    exact hlin

/-- Unconditional uniqueness for the discrete anticipating Volterra equation
`g t = 1 - ∑ x ∈ S.filter (a < · ≤ t), g x * c x` on `[a, b]` when `1 + c x ≠ 0` on
`S ∩ (a, b]`, without assuming right-continuity of `g`. -/
theorem eq_inv_prod_filter_Ioc_of_eq_one_sub_sum (S : Finset ℝ) (c g : ℝ → ℝ) {a b : ℝ}
    (hc : ∀ x ∈ S, a < x → x ≤ b → 1 + c x ≠ 0)
    (hg : ∀ t ∈ Set.Icc a b, g t = 1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), g x * c x) :
    ∀ t ∈ Set.Icc a b,
      g t = (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + c x))⁻¹ ∧
        g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - c x / (1 + c x)) ∧
        g t = (productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), c x) a t)⁻¹ ∧
        g t = productIntegral
          (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), -(c x / (1 + c x))) a t := by
  intro t ht
  have hc_t : ∀ x ∈ S, a < x → x ≤ t → 1 + c x ≠ 0 :=
    fun x hxS hax hxt ↦ hc x hxS hax (hxt.trans ht.2)
  have h1 : g t = (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 + c x))⁻¹ := by
    rw [hg t ht, inv_prod_filter_Ioc_eq_one_sub_sum S c a t hc_t]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hxS, hax, hxt⟩ := Finset.mem_filter.mp hx
    rw [eq_inv_prod_filter_Ioc_at_mem S c g hc hg _ x hxS hax (hxt.trans ht.2) rfl]
  have h2 : g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), (1 - c x / (1 + c x)) :=
    h1.trans (inv_prod_filter_Ioc_eq_prod_div S c a t hc_t)
  have h3 : g t =
      (productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), c x) a t)⁻¹ := by
    rw [productIntegral_sum_finset S c ht.1]
    exact h1
  have h4 : g t = productIntegral
      (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), -(c x / (1 + c x))) a t := by
    rw [productIntegral_sum_finset S (fun x ↦ -(c x / (1 + c x))) ht.1]
    simpa only [← sub_eq_add_neg] using h2
  exact ⟨h1, h2, h3, h4⟩

/-- Existence for the Lebesgue–Stieltjes anticipating Volterra equation when `ν` is locally finite,
supported on `S` over `(a, b]`, and `1 + h x * ν.real {x} ≠ 0` on `S ∩ (a, b]`. -/
theorem inv_productIntegral_integral_satisfies_anticipating (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ}
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ)
    (hnonzero : ∀ x ∈ S, a < x → x ≤ b → 1 + h x * ν.real {x} ≠ 0) :
    ∀ t ∈ Set.Icc a b,
      (productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t)⁻¹ =
        1 - ∫ x in Ioc a t,
          (productIntegral (fun u v ↦ ∫ y in Ioc u v, h y ∂ν) a x)⁻¹ * h x ∂ν := by
  intro t ht
  have hval : ∀ u ∈ Set.Icc a b,
      (productIntegral (fun v w ↦ ∫ x in Ioc v w, h x ∂ν) a u)⁻¹ =
        (∏ y ∈ S.filter (fun y ↦ a < y ∧ y ≤ u), (1 + h y * ν.real {y}))⁻¹ := fun u hu ↦ by
    have hsub_u : ν (Ioc a u \ (S : Set ℝ)) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left (Ioc_subset_Ioc_right hu.2)) hsupp
    rw [productIntegral_integral_of_measure_sdiff_eq_zero ν hu.1 hsub_u h]
  rw [hval t ht, setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero ν le_rfl ht.2 hsupp,
    inv_prod_filter_Ioc_eq_one_sub_sum S (fun x ↦ h x * ν.real {x}) a t
      (fun x hxS hax hxt ↦ hnonzero x hxS hax (hxt.trans ht.2))]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨_, hax, hxt⟩ := Finset.mem_filter.mp hx
  rw [hval x ⟨hax.le, hxt.trans ht.2⟩]
  ring

/-- Unconditional uniqueness for the Lebesgue–Stieltjes anticipating Volterra equation on `[a, b]`
when `1 + h x * ν.real {x} ≠ 0` on `S ∩ (a, b]`, without assuming right-continuity of `g`. -/
theorem eq_inv_productIntegral_of_eq_one_sub_integral (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {S : Finset ℝ} {a b : ℝ} (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) {h g : ℝ → ℝ}
    (hnonzero : ∀ x ∈ S, a < x → x ≤ b → 1 + h x * ν.real {x} ≠ 0)
    (hg : ∀ t ∈ Set.Icc a b, g t = 1 - ∫ x in Ioc a t, g x * h x ∂ν) :
    ∀ t ∈ Set.Icc a b,
      g t = (productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t)⁻¹ ∧
        g t = ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t),
          (1 - h x * ν.real {x} / (1 + h x * ν.real {x})) ∧
        g t = productIntegral
          (fun u v ↦ ∫ x in Ioc u v, -(h x / (1 + h x * ν.real {x})) ∂ν) a t ∧
        g t = productIntegral
          (fun u v ↦ -∫ x in Ioc u v, h x / (1 + h x * ν.real {x}) ∂ν) a t := by
  have hg_sum : ∀ t ∈ Set.Icc a b,
      g t = 1 - ∑ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ t), g x * (h x * ν.real {x}) := fun t ht ↦ by
    rw [hg t ht, setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero ν le_rfl ht.2 hsupp]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  intro t ht
  have huniq := eq_inv_prod_filter_Ioc_of_eq_one_sub_sum S (fun x ↦ h x * ν.real {x}) g
    hnonzero hg_sum t ht
  have hsub_t : ν (Ioc a t \ (S : Set ℝ)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (Ioc_subset_Ioc_right ht.2)) hsupp
  have hpi1 : g t = (productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a t)⁻¹ := by
    rw [productIntegral_integral_of_measure_sdiff_eq_zero ν ht.1 hsub_t h]
    exact huniq.1
  have hpi3 : g t = productIntegral
      (fun u v ↦ ∫ x in Ioc u v, -(h x / (1 + h x * ν.real {x})) ∂ν) a t := by
    rw [productIntegral_integral_of_measure_sdiff_eq_zero ν ht.1 hsub_t
      (fun x ↦ -(h x / (1 + h x * ν.real {x})))]
    convert huniq.2.1 using 2 with x _
    ring
  have hpi4 : g t = productIntegral
      (fun u v ↦ -∫ x in Ioc u v, h x / (1 + h x * ν.real {x}) ∂ν) a t :=
    hpi3.trans (productIntegral_neg_integral_eq ν (fun x ↦ h x / (1 + h x * ν.real {x})) a t).symm
  exact ⟨hpi1, huniq.2.1, hpi3, hpi4⟩

end VolterraEquations

/-! ### Sharpness counterexamples when `1 + c x = 0` -/

section Sharpness

/-- Sharpness (non-existence): when `c 1 = -1` (so `1 + c 1 = 0`), the anticipating Volterra
equation `g t = 1 - ∑ x ∈ ({1} : Finset ℝ).filter (0 < · ≤ t), g x * (-1)` admits no solution on
`[0, 1]`. -/
theorem exists_no_solution_anticipating_volterra_of_neg_one :
    ¬ ∃ g : ℝ → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g t = 1 - ∑ x ∈ ({1} : Finset ℝ).filter (fun x ↦ 0 < x ∧ x ≤ t), g x * (-1) := by
  rintro ⟨g, hg⟩
  have h1 := hg 1 ⟨zero_le_one, le_rfl⟩
  have hfilt : ({1} : Finset ℝ).filter (fun x ↦ 0 < x ∧ x ≤ 1) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by linarith, by linarith⟩⟩
  rw [hfilt, Finset.sum_singleton] at h1
  linarith

/-- Sharpness (non-uniqueness): when `c 1 = -1` (so `1 + c 1 = 0`), the homogeneous anticipating
Volterra equation `g t = - ∑ x ∈ ({1} : Finset ℝ).filter (0 < · ≤ t), g x * (-1)` has distinct
solutions `g₁ = 0` and `g₂ t = if 1 ≤ t then 1 else 0` on `[0, 1]`. -/
theorem exists_nonunique_homogeneous_anticipating_volterra :
    ∃ g₁ g₂ : ℝ → ℝ,
      (∃ t ∈ Set.Icc (0 : ℝ) 1, g₁ t ≠ g₂ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        g₁ t = -∑ x ∈ ({1} : Finset ℝ).filter (fun x ↦ 0 < x ∧ x ≤ t), g₁ x * (-1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        g₂ t = -∑ x ∈ ({1} : Finset ℝ).filter (fun x ↦ 0 < x ∧ x ≤ t), g₂ x * (-1)) := by
  refine ⟨fun _ ↦ 0, fun t ↦ if 1 ≤ t then 1 else 0, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
    fun t _ ↦ by simp, fun t _ ↦ ?_⟩
  rcases lt_or_ge t 1 with hlt | hle
  · have hfilt : ({1} : Finset ℝ).filter (fun x ↦ 0 < x ∧ x ≤ t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx ⟨_, hxt⟩
      rw [Finset.mem_singleton.mp hx] at hxt
      linarith
    dsimp only
    rw [ite_eq_right hlt.not_ge, hfilt, Finset.sum_empty, neg_zero]
  · have hfilt : ({1} : Finset ℝ).filter (fun x ↦ 0 < x ∧ x ≤ t) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by linarith, hx ▸ hle⟩⟩
    dsimp only
    rw [ite_eq_left hle, hfilt, Finset.sum_singleton, ite_eq_left le_rfl]
    norm_num

end Sharpness

end PaperLib.MeasureTheory
