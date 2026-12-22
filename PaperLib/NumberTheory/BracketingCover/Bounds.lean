module

public import PaperLib.NumberTheory.BracketingCover.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# General-Dimension Bracketing Bounds, Errata Refutation, and the Optimality Conjecture

General-dimension volume-ratio lower bounds, dimensional-induction factorial upper bounds,
refutation of the literal misprint in Gnewuch (2008) Eq. (4), and the canonical open asymptotic
optimality conjecture together with its unconditional proof in dimension $d = 1$.

## Main declarations

* `box_prod_pow_sub_le_bracketWeight_pow`: elementary AM--GM box-power inequality
  $\prod_{i=1}^d (v_i^d - u_i^d) \le (V_v - V_u)^d$ for $d \ge 1$ and $0 \le u \le v$.
* `one_le_card_mul_pow_of_isBracketingCover`, `inv_pow_le_bracketingNumber_toNat`,
  `inv_pow_le_setBracketingNumber_anchoredBoxes_toNat`: zero-loss volume-ratio lower bound
  $\delta^{-d} \le N_{[\,]}(\mathcal{C}_d, \delta)$ for all $d \ge 1$ and $\delta > 0$.
* `bracketingLowerBoundConst`, `lower_bound_bracketingNumber_of_nonneg`,
  `lower_bound_bracketingNumber`, `lower_bound_setBracketingNumber_anchoredBoxes`,
  `lower_bound_setBracketingNumber_anchoredBoxes_dim_two`: classical weakened lower bound
  $\delta^{-d}(1 - c_d \delta) \le N_{[\,]}(\mathcal{C}_d, \delta)$ with $c_d = d^d (d - 1)$.
* `exists_isBracketingCover_card_le_factorial_bound`, `bracketingNumber_toNat_le_factorial_bound`,
  `setBracketingNumber_anchoredBoxes_toNat_le_factorial_bound`: dimensional-induction factorial
  upper bound $N_{[\,]}(\mathcal{C}_d, \delta) \le \frac{1}{d!}(d/\delta + 2d - 1)^d$.
* `bracketingNumber_sub_le_bigO`, `setBracketingNumber_anchoredBoxes_sub_le_bigO`,
  `setBracketingNumber_anchoredBoxes_sub_isBigO`, `bracketingNumber_toNat_le_two_pow_mul`,
  `setBracketingNumber_anchoredBoxes_toNat_le_two_pow_mul`,
  `bracketingNumber_toNat_le_pow_mul_inv_add_one_pow`: asymptotic and non-asymptotic factorial
  upper-bound corollaries for all $d \ge 1$ and $\delta \in (0, 1]$.
* `not_bracketingNumber_le_literal_rhs_dim_one_of_pos`,
  `not_bracketingNumber_le_literal_rhs_dim_one`,
  `not_bracketingNumber_le_literal_rhs_dim_two`: machine-checked counterexamples refuting the
  literal $(\delta + 1)^{-d}$ misprint in Gnewuch (2008) Eq. (4).
* `AsymptoticBracketingNumberConjecture`, `IsAsymptoticallyOptimalBracketingCover`,
  `isAsymptoticallyOptimalBracketingCover_equidistantGridCover_one`,
  `asymptoticBracketingNumberConjecture_one`: canonical (under standard Lean axioms) open asymptotic
  optimality
  conjecture, cover criterion, and unconditional proof in dimension $d = 1$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NumberTheory.BracketingCover

/-! ### 1. AM--GM Box-Power Inequality and Zero-Loss Volume-Ratio Lower Bound -/

section LowerBound

/-- Elementary AM--GM box-power inequality: for `1 ≤ d` and `0 ≤ u ≤ v`,
$\prod_{i=1}^d (v_i^d - u_i^d) \le (V_v - V_u)^d$. -/
theorem box_prod_pow_sub_le_bracketWeight_pow {d : ℕ} (hd : 1 ≤ d) {u v : Fin d → ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    ∏ i : Fin d, (v i ^ d - u i ^ d) ≤ bracketWeight u v ^ d := by
  have hv : 0 ≤ v := hu.trans huv
  by_cases hV : cornerVolume v = 0
  · rw [cornerVolume_def, Finset.prod_eq_zero_iff] at hV; rcases hV with ⟨k, _, hk⟩
    have huk : u k = 0 := le_antisymm (hk ▸ huv k) (hu k)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, huk, sub_self])]
    exact pow_nonneg (bracketWeight_nonneg hu huv) d
  · have hVpos : 0 < cornerVolume v := lt_of_le_of_ne (cornerVolume_nonneg hv) (Ne.symm hV)
    have hvpos := pos_of_cornerVolume_pos hv hVpos
    let s : Fin d → ℝ := fun i ↦ (u i / v i) ^ d
    let t : Fin d → ℝ := fun i ↦ 1 - s i
    let w : Fin d → ℝ := fun _ ↦ (d : ℝ)⁻¹
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by simp [w, hdpos.ne']
    have hs_le : ∀ i, s i ≤ 1 := fun i ↦
      pow_le_one₀ (div_nonneg (hu i) (hv i)) ((div_le_one (hvpos i)).mpr (huv i))
    have ham1 := Real.geom_mean_le_arith_mean_weighted Finset.univ w s
      (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ pow_nonneg (div_nonneg (hu i) (hv i)) d)
    have ham2 := Real.geom_mean_le_arith_mean_weighted Finset.univ w t
      (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ sub_nonneg.mpr (hs_le i))
    have hsum_st : ∑ i ∈ Finset.univ, w i * s i + ∑ i ∈ Finset.univ, w i * t i = 1 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun i _ ↦ by dsimp [t]; ring).trans hw_sum
    have hpow_inv : ∀ {a : ℝ}, 0 ≤ a → (a ^ d) ^ (d : ℝ)⁻¹ = a := fun ha ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ hdpos.ne', Real.rpow_one]
    have hprod_s : ∏ i ∈ Finset.univ, s i ^ w i = cornerVolume u / cornerVolume v := by
      simp_rw [show ∀ i, s i ^ w i = u i / v i from
        fun i ↦ hpow_inv (div_nonneg (hu i) (hv i)), Finset.prod_div_distrib, cornerVolume_def]
    have hsub_nn : ∀ i, 0 ≤ v i ^ d - u i ^ d := fun i ↦
      sub_nonneg.mpr (pow_le_pow_left₀ (hu i) (huv i) d)
    have hprod_t : ∏ i ∈ Finset.univ, t i ^ w i =
        (∏ i : Fin d, (v i ^ d - u i ^ d)) ^ (d : ℝ)⁻¹ / cornerVolume v := by
      have htr : ∀ i, t i ^ w i = ((v i ^ d - u i ^ d) ^ (d : ℝ)⁻¹) / v i := fun i ↦ by
        have ht_eq : t i = (v i ^ d - u i ^ d) / v i ^ d := by
          dsimp [t, s]; rw [div_pow, one_sub_div (pow_ne_zero d (hvpos i).ne')]
        rw [ht_eq, Real.div_rpow (hsub_nn i) (pow_nonneg (hv i) d), show w i = (d : ℝ)⁻¹ from rfl,
          hpow_inv (hv i)]
      simp_rw [htr, Finset.prod_div_distrib, cornerVolume_def]
      rw [← Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ hsub_nn i)]
    have hadd : (∏ i ∈ Finset.univ, s i ^ w i) + ∏ i ∈ Finset.univ, t i ^ w i ≤ 1 := by linarith
    rw [hprod_s, hprod_t, ← add_div, div_le_one hVpos] at hadd
    have hpow_le : (∏ i : Fin d, (v i ^ d - u i ^ d)) ^ (d : ℝ)⁻¹ ≤ bracketWeight u v := by
      rw [bracketWeight_def]; linarith
    have hlhs_nn : 0 ≤ ∏ i : Fin d, (v i ^ d - u i ^ d) := Finset.prod_nonneg fun i _ ↦ hsub_nn i
    calc ∏ i : Fin d, (v i ^ d - u i ^ d)
        = ((∏ i : Fin d, (v i ^ d - u i ^ d)) ^ (d : ℝ)⁻¹) ^ d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlhs_nn, inv_mul_cancel₀ hdpos.ne',
            Real.rpow_one]
      _ ≤ bracketWeight u v ^ d := pow_le_pow_left₀ (Real.rpow_nonneg hlhs_nn _) hpow_le d

private lemma setIntegral_closedBox_jacobian {d : ℕ} (hd : 1 ≤ d) {u v : Fin d → ℝ}
    (huv : u ≤ v) :
    ∫ x in closedBox u v, ∏ i : Fin d, (d : ℝ) * x i ^ (d - 1) =
      ∏ i : Fin d, (v i ^ d - u i ^ d) := by
  have hpi : ∫ x in closedBox u v, ∏ i : Fin d, (d : ℝ) * x i ^ (d - 1) =
      ∏ i : Fin d, ∫ t in Set.Icc (u i) (v i), (d : ℝ) * t ^ (d - 1) := by
    rw [closedBox_eq_pi_Icc, volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (fun (_ : Fin d) (t : ℝ) ↦ (d : ℝ) * t ^ (d - 1))
  rw [hpi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (huv i),
    intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hd]
  rw [show ((d - 1 : ℕ) : ℝ) + 1 = d by exact_mod_cast Nat.sub_add_cancel hd,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma integrableOn_closedBox_jacobian {d : ℕ} (u v : Fin d → ℝ) :
    IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i : Fin d, (d : ℝ) * x i ^ (d - 1))
      (closedBox u v) volume :=
  ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop : Continuous _).continuousOn

private lemma jacobian_nonneg_on_closedUnitCube {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ closedUnitCube d) : 0 ≤ ∏ i : Fin d, (d : ℝ) * x i ^ (d - 1) :=
  Finset.prod_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (mem_closedUnitCube_iff.mp hx i).1 _)

private lemma setIntegral_mono_biUnion_of_nonneg {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {A : ι → Set α} {f : α → ℝ}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hf_int : ∀ i ∈ s, IntegrableOn f (A i) μ)
    (hf_nn : ∀ i ∈ s, ∀ x ∈ A i, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ s, A i, f x ∂μ ≤ ∑ i ∈ s, ∫ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hAi := hA i (Finset.mem_insert_self i s)
    have hAs := Finset.measurableSet_biUnion s fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hfi := hf_int i (Finset.mem_insert_self i s)
    have hfs : IntegrableOn f (⋃ j ∈ s, A j) μ :=
      integrableOn_finset_iUnion.mpr fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj)
    have hf_union : ∫ x in A i ∪ ⋃ j ∈ s, A j, f x ∂μ ≤
        ∫ x in A i, f x ∂μ + ∫ x in ⋃ j ∈ s, A j, f x ∂μ := by
      rw [← integral_indicator (hAi.union hAs), ← integral_indicator hAi, ← integral_indicator hAs,
        ← integral_add (hfi.integrable_indicator hAi) (hfs.integrable_indicator hAs)]
      refine integral_mono ((hfi.union hfs).integrable_indicator (hAi.union hAs))
        ((hfi.integrable_indicator hAi).add (hfs.integrable_indicator hAs)) fun x ↦ ?_
      by_cases hx1 : x ∈ A i
      · have hnn2 : 0 ≤ (⋃ j ∈ s, A j).indicator f x := by
          by_cases hx2 : x ∈ ⋃ j ∈ s, A j
          · rw [Set.indicator_of_mem hx2]
            rcases Set.mem_iUnion₂.mp hx2 with ⟨j, hj, hxj⟩
            exact hf_nn j (Finset.mem_insert_of_mem hj) x hxj
          · rw [Set.indicator_of_notMem hx2]
        rw [Set.indicator_of_mem (Set.mem_union_left _ hx1), Set.indicator_of_mem hx1]; linarith
      · by_cases hx2 : x ∈ ⋃ j ∈ s, A j
        · rw [Set.indicator_of_mem (Set.mem_union_right _ hx2), Set.indicator_of_notMem hx1,
            Set.indicator_of_mem hx2, zero_add]
        · have hx12 : x ∉ A i ∪ ⋃ j ∈ s, A j := fun h ↦ h.elim hx1 hx2
          rw [Set.indicator_of_notMem hx12, Set.indicator_of_notMem hx1,
            Set.indicator_of_notMem hx2, add_zero]
    linarith [ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hf_nn j (Finset.mem_insert_of_mem hj))]

/-- For `1 ≤ d`, every $\delta$-bracketing cover $\mathcal{B}$ of $[0, 1]^d$ satisfies
$1 \le |\mathcal{B}| \cdot \delta^d$. -/
theorem one_le_card_mul_pow_of_isBracketingCover {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} (hℬ : IsBracketingCover d δ ℬ) :
    (1 : ℝ) ≤ (ℬ.card : ℝ) * δ ^ d := by
  let w : (Fin d → ℝ) → ℝ := fun x ↦ ∏ i : Fin d, (d : ℝ) * x i ^ (d - 1)
  have h1 : (1 : ℝ) = ∫ x in closedUnitCube d, w x := by
    rw [← closedBox_zero_one d]
    simpa [w, zero_pow (show d ≠ 0 by omega)] using
      (setIntegral_closedBox_jacobian (d := d) hd (u := 0) (v := 1) (fun _ ↦ zero_le_one)).symm
  have hU_int : IntegrableOn w (⋃ p ∈ ℬ, closedBox p.1 p.2) volume :=
    integrableOn_finset_iUnion.mpr fun p _ ↦ integrableOn_closedBox_jacobian p.1 p.2
  have hU_nn : 0 ≤ᵐ[volume.restrict (⋃ p ∈ ℬ, closedBox p.1 p.2)] w := by
    refine ae_restrict_of_forall_mem (Finset.measurableSet_biUnion ℬ fun p _ ↦
      measurableSet_closedBox p.1 p.2) fun x hx ↦ ?_
    rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    exact jacobian_nonneg_on_closedUnitCube (closedBox_subset_closedUnitCube
      (hℬ.1 p hp).left_mem_closedUnitCube (hℬ.1 p hp).right_mem_closedUnitCube hxp)
  have hterm : ∀ p ∈ ℬ, ∫ x in closedBox p.1 p.2, w x ≤ δ ^ d := fun p hp ↦ by
    have hp' := hℬ.1 p hp
    have hu := (mem_closedUnitCube_iff_le.mp hp'.left_mem_closedUnitCube).1
    rw [show ∫ x in closedBox p.1 p.2, w x = ∏ i : Fin d, (p.2 i ^ d - p.1 i ^ d) from
      setIntegral_closedBox_jacobian hd hp'.le]
    exact (box_prod_pow_sub_le_bracketWeight_pow hd hu hp'.le).trans
      (pow_le_pow_left₀ (bracketWeight_nonneg hu hp'.le) hp'.weight_le d)
  calc (1 : ℝ) = ∫ x in closedUnitCube d, w x := h1
    _ ≤ ∫ x in ⋃ p ∈ ℬ, closedBox p.1 p.2, w x :=
        setIntegral_mono_set hU_int hU_nn (Filter.EventuallySubset.of_subset hℬ.2)
    _ ≤ ∑ p ∈ ℬ, ∫ x in closedBox p.1 p.2, w x :=
        setIntegral_mono_biUnion_of_nonneg ℬ (fun p _ ↦ measurableSet_closedBox p.1 p.2)
          (fun p _ ↦ integrableOn_closedBox_jacobian p.1 p.2) fun p hp x hx ↦
            jacobian_nonneg_on_closedUnitCube (closedBox_subset_closedUnitCube
              (hℬ.1 p hp).left_mem_closedUnitCube (hℬ.1 p hp).right_mem_closedUnitCube hx)
    _ ≤ ∑ _p ∈ ℬ, δ ^ d := Finset.sum_le_sum hterm
    _ = (ℬ.card : ℝ) * δ ^ d := by simp

/-- Zero-loss volume-ratio lower bound for the corner-space bracketing number: for `1 ≤ d` and
`0 < δ`, $\delta^{-d} \le N_{[\,]}([0, 1]^d, \delta)$. -/
theorem inv_pow_le_bracketingNumber_toNat {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    δ⁻¹ ^ d ≤ ((bracketingNumber d δ).toNat : ℝ) := by
  obtain ⟨ℬ, hℬ, hcard⟩ :=
    exists_isBracketingCover_card_eq (bracketingNumber_ne_top_of_pos d hδ)
  rw [show (bracketingNumber d δ).toNat = ℬ.card by rw [← hcard, ENat.toNat_natCast], inv_pow]
  have h1 := one_le_card_mul_pow_of_isBracketingCover hd hℬ
  exact (inv_le_iff_one_le_mul₀' (pow_pos hδ d)).mpr (by linarith)

/-- Zero-loss volume-ratio lower bound for $\mathcal{C}_d$: for `1 ≤ d` and `0 < δ`,
$\delta^{-d} \le N_{[\,]}(\mathcal{C}_d, \delta)$. -/
theorem inv_pow_le_setBracketingNumber_anchoredBoxes_toNat {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    δ⁻¹ ^ d ≤ ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact inv_pow_le_bracketingNumber_toNat hd hδ

/-- Classical dimension-dependent lower-bound constant $c_d = d^d (d - 1)$ for the asymptotic
bracketing number bound $\delta^{-d}(1 - c_d \delta) \le N_{[\,]}(\mathcal{C}_d, \delta)$. -/
def bracketingLowerBoundConst (d : ℕ) : ℝ := (d : ℝ) ^ d * ((d : ℝ) - 1)

theorem bracketingLowerBoundConst_def (d : ℕ) :
    bracketingLowerBoundConst d = (d : ℝ) ^ d * ((d : ℝ) - 1) := rfl

@[simp, grind =] theorem bracketingLowerBoundConst_one : bracketingLowerBoundConst 1 = 0 := by
  norm_num [bracketingLowerBoundConst_def]

@[simp, grind =] theorem bracketingLowerBoundConst_two : bracketingLowerBoundConst 2 = 4 := by
  norm_num [bracketingLowerBoundConst_def]

theorem bracketingLowerBoundConst_nonneg {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ bracketingLowerBoundConst d := by
  rw [bracketingLowerBoundConst_def]
  exact mul_nonneg (pow_nonneg (by positivity) d) (sub_nonneg.mpr (Nat.one_le_cast.mpr hd))

/-- General weakened lower bound $\delta^{-d} (1 - c\delta) \le N_{[\,]}([0, 1]^d, \delta)$
for any $c \ge 0$, $d \ge 1$, and $\delta > 0$. -/
theorem lower_bound_bracketingNumber_of_nonneg {d : ℕ} (hd : 1 ≤ d) {δ c : ℝ} (hδ : 0 < δ)
    (hc : 0 ≤ c) :
    δ⁻¹ ^ d * (1 - c * δ) ≤ ((bracketingNumber d δ).toNat : ℝ) :=
  calc δ⁻¹ ^ d * (1 - c * δ)
      ≤ δ⁻¹ ^ d * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 (mul_nonneg hc hδ.le))
          (pow_nonneg (inv_nonneg.mpr hδ.le) d)
    _ = δ⁻¹ ^ d := mul_one _
    _ ≤ ((bracketingNumber d δ).toNat : ℝ) := inv_pow_le_bracketingNumber_toNat hd hδ

/-- Classical weakened volume-ratio lower bound for `[0, 1]^d` with `c_d = d^d (d - 1)`. -/
theorem lower_bound_bracketingNumber {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    δ⁻¹ ^ d * (1 - bracketingLowerBoundConst d * δ) ≤ ((bracketingNumber d δ).toNat : ℝ) :=
  lower_bound_bracketingNumber_of_nonneg hd hδ (bracketingLowerBoundConst_nonneg hd)

/-- Classical weakened volume-ratio lower bound for $\mathcal{C}_d$ with `c_d = d^d (d - 1)`. -/
theorem lower_bound_setBracketingNumber_anchoredBoxes {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    δ⁻¹ ^ d * (1 - bracketingLowerBoundConst d * δ) ≤
      ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact lower_bound_bracketingNumber hd hδ

/-- Two-dimensional specialization $\delta^{-2} (1 - 4\delta) \le N_{[\,]}(\mathcal{C}_2, \delta)$
for all $\delta > 0$. -/
theorem lower_bound_setBracketingNumber_anchoredBoxes_dim_two {δ : ℝ} (hδ : 0 < δ) :
    δ⁻¹ ^ 2 * (1 - 4 * δ) ≤ ((setBracketingNumber (anchoredBoxes 2) δ).toNat : ℝ) := by
  simpa [bracketingLowerBoundConst_two] using
    lower_bound_setBracketingNumber_anchoredBoxes (d := 2) (by omega) hδ

end LowerBound

/-! ### 2. General-Dimension Dimensional-Induction Factorial Upper Bound -/

section UpperBound

private lemma mul_pow_pred_le_add_one_pow_sub {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    (d : ℝ) * u ^ (d - 1) ≤ (u + 1) ^ d - u ^ d := by
  have hadd : (u + 1) ^ d =
      (∑ k ∈ Finset.range d, u ^ k * (d.choose k : ℝ)) + u ^ d := by
    rw [add_pow, Finset.sum_range_succ]; simp
  have hsplit : ∑ k ∈ Finset.range d, u ^ k * (d.choose k : ℝ) =
      (∑ k ∈ Finset.range (d - 1), u ^ k * (d.choose k : ℝ)) +
        u ^ (d - 1) * (d.choose (d - 1) : ℝ) := by
    rw [← Nat.sub_add_cancel hd, Finset.sum_range_succ, Nat.sub_add_cancel hd]
  have hchoose : d.choose (d - 1) = d := by
    rw [← Nat.choose_symm (Nat.sub_le d 1), Nat.sub_sub_self hd, Nat.choose_one_right]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (d - 1), u ^ k * (d.choose k : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hu k) (Nat.cast_nonneg _)
  rw [hadd, hsplit, hchoose]; linarith

private lemma sum_Icc_cast_add_pow_le (d m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (d + 1 : ℝ) * ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) + c) ^ d ≤ (m + c + 1) ^ (d + 1) := by
  have htel : ∑ k ∈ Finset.Icc 1 m, (((k + 1 : ℕ) + c) ^ (d + 1) - ((k : ℝ) + c) ^ (d + 1)) =
      (m + 1 + c) ^ (d + 1) - (1 + c) ^ (d + 1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have hsum : (d + 1 : ℝ) * ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) + c) ^ d ≤
      ∑ k ∈ Finset.Icc 1 m, (((k + 1 : ℕ) + c) ^ (d + 1) - ((k : ℝ) + c) ^ (d + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := mul_pow_pred_le_add_one_pow_sub (d := d + 1) (by omega)
      (by positivity : 0 ≤ (k : ℝ) + c)
    rw [Nat.add_sub_cancel] at h1; push_cast at h1 ⊢
    simpa only [add_assoc, add_comm (1 : ℝ) c] using h1
  rw [htel, show (m : ℝ) + 1 + c = (m : ℝ) + c + 1 by ring] at hsum
  linarith [pow_nonneg (by positivity : 0 ≤ (1 : ℝ) + c) (d + 1)]

private lemma factorial_le_pow_pred_add (d : ℕ) (hd : 1 ≤ d) :
    (d.factorial : ℝ) ≤ (2 * (d : ℝ) - 1) ^ d :=
  (by exact_mod_cast Nat.factorial_le_pow d : (d.factorial : ℝ) ≤ (d : ℝ) ^ d).trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.one_le_cast (α := ℝ).mpr hd]) d)

private lemma isDeltaBracket_snoc {d : ℕ} {δ a b h : ℝ} {u v : Fin d → ℝ}
    (huv : IsDeltaBracket ((δ - h) / a) u v) (ha0 : 0 ≤ a) (hapos : 0 < a) (hab : a ≤ b)
    (hb1 : b ≤ 1) (hba : b - a ≤ h) :
    IsDeltaBracket δ (Fin.snoc u a) (Fin.snoc v b) := by
  have hmem_u := mem_closedUnitCube_iff.mp huv.left_mem_closedUnitCube
  have hmem_v := mem_closedUnitCube_iff.mp huv.right_mem_closedUnitCube
  refine ⟨mem_closedUnitCube_iff.mpr (Fin.forall_fin_succ'.mpr
      ⟨fun i ↦ by simpa using hmem_u i, by simpa using ⟨ha0, hab.trans hb1⟩⟩),
    mem_closedUnitCube_iff.mpr (Fin.forall_fin_succ'.mpr
      ⟨fun i ↦ by simpa using hmem_v i, by simpa using ⟨ha0.trans hab, hb1⟩⟩),
    Fin.forall_fin_succ'.mpr ⟨fun i ↦ by simpa using huv.le i, by simpa using hab⟩, ?_⟩
  rw [bracketWeight_def, cornerVolume_def, cornerVolume_def, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hw := huv.weight_le
  rw [bracketWeight_def, cornerVolume_def, cornerVolume_def, le_div_iff₀ hapos] at hw
  have hVb_le : (∏ i : Fin d, v i) ≤ 1 := by
    simpa [cornerVolume_def] using cornerVolume_le_one huv.right_mem_closedUnitCube
  have hid : (∏ i : Fin d, v i) * b - (∏ i : Fin d, u i) * a =
      ((∏ i : Fin d, v i) - ∏ i : Fin d, u i) * a + (∏ i : Fin d, v i) * (b - a) := by ring
  linarith [(mul_le_of_le_one_left (sub_nonneg.mpr hab) hVb_le).trans hba]

private lemma exists_isBracketingCover_slice_zero {d : ℕ} {δ h : ℝ} (hpos : 0 < h)
    (hδ : h ≤ δ) :
    ∃ ℬ : Finset ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)),
      ℬ.card ≤ 1 ∧ (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧
      (∀ x ∈ closedUnitCube (d + 1), x (Fin.last d) ≤ min 1 h →
        ∃ p ∈ ℬ, x ∈ closedBox p.1 p.2) := by
  let t1 : ℝ := min 1 h
  let v0 : Fin (d + 1) → ℝ := Fin.snoc (1 : Fin d → ℝ) t1
  refine ⟨{(0, v0)}, by simp, fun p hp ↦ ?_, fun x hx hxt ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hp]
    have ht1_nn : 0 ≤ t1 := le_min zero_le_one hpos.le
    refine ⟨zero_mem_closedUnitCube (d + 1),
      mem_closedUnitCube_iff.mpr (Fin.forall_fin_succ'.mpr
        ⟨fun i ↦ by simp [v0], by simpa [v0] using ⟨ht1_nn, min_le_left 1 h⟩⟩),
      Fin.forall_fin_succ'.mpr ⟨fun i ↦ by simp [v0], by simpa [v0] using ht1_nn⟩, ?_⟩
    rw [bracketWeight_def, cornerVolume_def, cornerVolume_def, Fin.prod_univ_castSucc]
    simp only [v0, Pi.zero_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.one_apply,
      Finset.prod_const_one, one_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) rfl, sub_zero]
    exact (min_le_right 1 h).trans hδ
  · refine ⟨(0, v0), Finset.mem_singleton_self _, mem_closedBox_iff_forall.mpr fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [v0] using ⟨(mem_closedUnitCube_iff.mp hx (Fin.last d)).1, hxt⟩
    · simpa [v0] using mem_closedUnitCube_iff.mp hx j.castSucc

private lemma exists_isBracketingCover_slice_pos {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (ih : ∀ {η : ℝ}, 0 < η → ∃ ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
      IsBracketingCover d η ℬ ∧ (ℬ.card : ℝ) ≤ ((d : ℝ) / η + 2 * (d : ℝ) - 1) ^ d /
        (d.factorial : ℝ))
    {k : ℕ} (hk : 2 ≤ k) (hk_lt : ((k - 1 : ℕ) : ℝ) * (δ / (d + 1 : ℝ)) < 1) :
    ∃ ℬ : Finset ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)),
      (ℬ.card : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + 2 * (d : ℝ) - 1) ^ d / (d.factorial : ℝ) ∧
      (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧
      (∀ x ∈ closedUnitCube (d + 1),
        min 1 (((k - 1 : ℕ) : ℝ) * (δ / (d + 1 : ℝ))) ≤ x (Fin.last d) →
        x (Fin.last d) ≤ min 1 ((k : ℝ) * (δ / (d + 1 : ℝ))) →
        ∃ p ∈ ℬ, x ∈ closedBox p.1 p.2) := by
  classical
  set h : ℝ := δ / (d + 1 : ℝ)
  set a : ℝ := ((k - 1 : ℕ) : ℝ) * h
  set b : ℝ := min 1 ((k : ℝ) * h)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < d + 1 := by linarith
  have hh_pos : 0 < h := div_pos hδ hd1_pos
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a := mul_pos hk1_pos hh_pos
  have hab : a ≤ b := le_min hk_lt.le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hh_pos.le)
  have hba_leh : b - a ≤ h := by
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    linarith [min_le_right 1 ((k : ℝ) * h), show (k : ℝ) * h - a = h by dsimp [a]; rw [hk_eq]; ring]
  set η : ℝ := (d : ℝ) / ((k - 1 : ℕ) : ℝ)
  have hη_eq : η = (δ - h) / a := by
    have hδh : δ - h = (d : ℝ) * h := by dsimp [h]; field_simp [hd1_pos.ne']; ring
    dsimp [η, a]; rw [hδh, mul_div_mul_right _ _ hh_pos.ne']
  obtain ⟨ℬ₀, hℬ₀_cov, hℬ₀_card⟩ := ih (div_pos hd_pos hk1_pos)
  let lift : (Fin d → ℝ) × (Fin d → ℝ) → (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    fun p ↦ (Fin.snoc p.1 a, Fin.snoc p.2 b)
  refine ⟨ℬ₀.image lift, ?_, fun q hq ↦ ?_, fun x hx hxa hxb ↦ ?_⟩
  · rw [show (d : ℝ) / η = ((k - 1 : ℕ) : ℝ) by dsimp [η]; field_simp [hd_pos.ne', hk1_pos.ne']]
      at hℬ₀_card
    exact (Nat.cast_le.mpr Finset.card_image_le).trans hℬ₀_card
  · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact isDeltaBracket_snoc (hη_eq ▸ hℬ₀_cov.1 p hp) ha_pos.le ha_pos hab (min_le_left 1 _)
      hba_leh
  · have hinit : Fin.init x ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
      simpa [Fin.init] using mem_closedUnitCube_iff.mp hx i.castSucc
    rcases Set.mem_iUnion₂.mp (hℬ₀_cov.2 hinit) with ⟨p, hp, hpx⟩
    refine ⟨lift p, Finset.mem_image_of_mem lift hp, ?_⟩
    have hxa' : a ≤ x (Fin.last d) := by rwa [min_eq_right hk_lt.le] at hxa
    rw [← Fin.snoc_init_self x, mem_closedBox_iff_forall]
    exact Fin.forall_fin_succ'.mpr
      ⟨fun i ↦ by simpa [lift] using mem_closedBox_iff_forall.mp hpx i,
        by simpa [lift] using ⟨hxa', hxb⟩⟩

private lemma exists_slice_index {m : ℕ} {t h : ℝ} (hm_pos : 1 ≤ m) (hm_ge : 1 ≤ (m : ℝ) * h)
    (ht1 : t ≤ 1) (ht_gt : min 1 h < t) :
    ∃ k₀ ∈ Finset.Icc 2 m, min 1 (((k₀ - 1 : ℕ) : ℝ) * h) ≤ t ∧ t ≤ min 1 ((k₀ : ℝ) * h) := by
  let S := Finset.filter (fun k : ℕ ↦ t ≤ min 1 ((k : ℝ) * h)) (Finset.Icc 2 m)
  have hS_ne : S.Nonempty := by
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, by rwa [min_eq_left hm_ge]⟩⟩
    by_contra hm_lt
    have hm1 : (m : ℝ) = 1 := by exact_mod_cast (by omega : m = 1)
    rw [hm1, one_mul] at hm_ge
    exact (by rwa [min_eq_left hm_ge] at ht_gt : 1 < t).not_ge ht1
  let k₀ := S.min' hS_ne
  have hk₀ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  refine ⟨k₀, hk₀.1, ?_, hk₀.2⟩
  by_cases hk₀2 : k₀ = 2
  · rw [hk₀2]; simpa using ht_gt.le
  · have h2 := (Finset.mem_Icc.mp hk₀.1).1; have hm2 := (Finset.mem_Icc.mp hk₀.1).2
    by_contra hlt
    have hmem' : k₀ - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (not_le.mp hlt).le⟩
    have := Finset.min'_le S (k₀ - 1) hmem'; omega

private lemma factorial_step_bound {n m : ℕ} (hn : 1 ≤ n) (hm_pos : 1 ≤ m) {δ : ℝ}
    (hm_lt : (m : ℝ) < (n + 1 : ℝ) / δ + 1) {card₁ : ℕ} (hcard₁ : card₁ ≤ 1)
    {c : ℕ → ℕ} (hc : ∀ k ∈ Finset.Icc 2 m,
      (c k : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + 2 * (n : ℝ) - 1) ^ n / (n.factorial : ℝ)) :
    (card₁ : ℝ) + ∑ k ∈ Finset.Icc 2 m, (c k : ℝ) ≤
      ((n + 1 : ℝ) / δ + 2 * (n + 1 : ℝ) - 1) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hfac_n : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  let f : ℕ → ℝ := fun k ↦ (((k - 1 : ℕ) : ℝ) + 2 * (n : ℝ) - 1) ^ n / (n.factorial : ℝ)
  have hB1 : (card₁ : ℝ) ≤ f 1 := by
    simp only [f, Nat.sub_self, Nat.cast_zero, zero_add]
    exact (by exact_mod_cast hcard₁ : (card₁ : ℝ) ≤ 1).trans
      ((one_le_div hfac_n).mpr (factorial_le_pow_pred_add n hn))
  have hsplit : ∑ k ∈ Finset.Icc 1 m, f k = f 1 + ∑ k ∈ Finset.Icc 2 m, f k := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hm_pos]; rfl
  have hsum_f : (card₁ : ℝ) + ∑ k ∈ Finset.Icc 2 m, (c k : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, f k := by
    linarith [Finset.sum_le_sum hc]
  have hshift : ∑ k ∈ Finset.Icc 1 m, f k =
      (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) + (2 * (n : ℝ) - 2)) ^ n) / (n.factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [f]; congr 2; rw [Nat.cast_sub (Finset.mem_Icc.mp hk).1]; ring
  have hcn : 0 ≤ 2 * (n : ℝ) - 2 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have htel := sum_Icc_cast_add_pow_le n m hcn
  have hfac_succ : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
  have hdiv : (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) + (2 * (n : ℝ) - 2)) ^ n) / (n.factorial : ℝ) ≤
      ((m : ℝ) + (2 * (n : ℝ) - 2) + 1) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [hfac_succ, ← div_div, div_le_div_iff_of_pos_right hfac_n, le_div_iff₀ hn1_pos]; linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ) + (2 * (n : ℝ) - 2) + 1)
    (by linarith : (m : ℝ) + (2 * (n : ℝ) - 2) + 1 ≤ (n + 1 : ℝ) / δ + 2 * (n + 1 : ℝ) - 1) (n + 1)
  have hfac_pos' : (0 : ℝ) < (n + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (hsum_f.trans (hshift.le.trans hdiv)).trans
    ((div_le_div_iff_of_pos_right hfac_pos').mpr hpow)

/-- Dimensional-induction factorial upper bound: for every `1 ≤ d` and `0 < δ`, there exists a
finite $\delta$-bracketing cover of $[0, 1]^d$ of cardinality at most
$\frac{1}{d!}(d/\delta + 2d - 1)^d$. -/
theorem exists_isBracketingCover_card_le_factorial_bound :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {δ : ℝ}, 0 < δ →
      ∃ ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
        IsBracketingCover d δ ℬ ∧
        (ℬ.card : ℝ) ≤ ((d : ℝ) / δ + 2 * (d : ℝ) - 1) ^ d / (d.factorial : ℝ)
  | 0, hd, _, _ => by omega
  | 1, _, δ, hδ => by
    refine ⟨equidistantGridCover 1 δ, isBracketingCover_equidistantGridCover 1 hδ, ?_⟩
    have hcard : ((equidistantGridCover 1 δ).card : ℝ) ≤ ⌈(1 : ℝ) / δ⌉₊ := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (card_equidistantGridCover_le (d := 1) le_rfl hδ)
    have hceil : (⌈(1 : ℝ) / δ⌉₊ : ℝ) < (1 : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one]; linarith
  | d + 2, _, δ, hδ => by
    classical
    set n : ℕ := d + 1
    have hn : 1 ≤ n := by omega
    have ih : ∀ {η : ℝ}, 0 < η → ∃ ℬ : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        IsBracketingCover n η ℬ ∧
        (ℬ.card : ℝ) ≤ ((n : ℝ) / η + 2 * (n : ℝ) - 1) ^ n / (n.factorial : ℝ) :=
      fun hη ↦ exists_isBracketingCover_card_le_factorial_bound hn hη
    set h : ℝ := δ / (n + 1 : ℝ)
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hh_pos : 0 < h := div_pos hδ hn1_pos
    have hh_le : h ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    set m : ℕ := ⌈(n + 1 : ℝ) / δ⌉₊
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (div_pos hn1_pos hδ)
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) * h := by
      have hm_ceil : (n + 1 : ℝ) / δ ≤ m := Nat.le_ceil _
      rw [div_le_iff₀ hδ] at hm_ceil
      dsimp [h]; rw [mul_div_assoc', le_div_iff₀ hn1_pos]; linarith
    have hk_lt : ∀ k ∈ Finset.Icc 2 m, ((k - 1 : ℕ) : ℝ) * h < 1 := fun k hk ↦ by
      have hk_le : k - 1 < m := by
        have := Finset.mem_Icc.mp hk; omega
      have hsub_lt : ((k - 1 : ℕ) : ℝ) < (n + 1 : ℝ) / δ := Nat.lt_ceil.mp hk_le
      dsimp [h]; rw [mul_div_assoc', div_lt_one hn1_pos]; rwa [lt_div_iff₀ hδ] at hsub_lt
    obtain ⟨ℬ₁, hℬ₁_card, hℬ₁_br, hℬ₁_cov⟩ := exists_isBracketingCover_slice_zero hh_pos hh_le
    have hslice : ∀ k ∈ Finset.Icc 2 m,
        ∃ ℬ : Finset ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)),
          (ℬ.card : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + 2 * (n : ℝ) - 1) ^ n / (n.factorial : ℝ) ∧
          (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧
          (∀ x ∈ closedUnitCube (n + 1),
            min 1 (((k - 1 : ℕ) : ℝ) * h) ≤ x (Fin.last n) →
            x (Fin.last n) ≤ min 1 ((k : ℝ) * h) → ∃ p ∈ ℬ, x ∈ closedBox p.1 p.2) :=
      fun k hk ↦ exists_isBracketingCover_slice_pos hn hδ ih (Finset.mem_Icc.mp hk).1 (hk_lt k hk)
    choose ℬk hℬk_card hℬk_br hℬk_cov using hslice
    let ℬ : Finset ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
      ℬ₁ ∪ (Finset.Icc 2 m).attach.biUnion fun k ↦ ℬk k.val k.property
    refine ⟨ℬ, ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hℬ₁_br p hp₁
      · rcases Finset.mem_biUnion.mp hp₂ with ⟨k, _, hpk⟩; exact hℬk_br k.val k.property p hpk
    · by_cases hx1 : x (Fin.last n) ≤ min 1 h
      · obtain ⟨p, hp, hpx⟩ := hℬ₁_cov x hx hx1
        exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_union_left _ hp, hpx⟩
      · obtain ⟨k₀, hk₀, hge, hle⟩ := exists_slice_index hm_pos hm_ge
          (mem_closedUnitCube_iff.mp hx (Fin.last n)).2 (lt_of_not_ge hx1)
        obtain ⟨p, hp, hpx⟩ := hℬk_cov k₀ hk₀ x hx hge hle
        exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨k₀, hk₀⟩, Finset.mem_attach _ _, hp⟩), hpx⟩
    · let c : ℕ → ℕ := fun k ↦ if hk : k ∈ Finset.Icc 2 m then (ℬk k hk).card else 0
      have hcard_le : (ℬ.card : ℝ) ≤ (ℬ₁.card : ℝ) + ∑ k ∈ Finset.Icc 2 m, (c k : ℝ) := by
        have h1 : ℬ.card ≤ ℬ₁.card +
            ((Finset.Icc 2 m).attach.biUnion fun k ↦ ℬk k.val k.property).card :=
                Finset.card_union_le _ _
        have h2 : ((Finset.Icc 2 m).attach.biUnion fun k ↦ ℬk k.val k.property).card ≤
            ∑ k ∈ (Finset.Icc 2 m).attach, (ℬk k.val k.property).card := Finset.card_biUnion_le
        have h3 : ∑ k ∈ (Finset.Icc 2 m).attach, (ℬk k.val k.property).card =
            ∑ k ∈ Finset.Icc 2 m, c k := by
          rw [← Finset.sum_attach (Finset.Icc 2 m) c]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; rw [dite_eq_left k.property]
        have hnat : ℬ.card ≤ ℬ₁.card + ∑ k ∈ Finset.Icc 2 m, c k :=
          h1.trans ((Nat.add_le_add_left h2 _).trans_eq (by rw [h3]))
        exact_mod_cast hnat
      have hstep := factorial_step_bound hn hm_pos
        (Nat.ceil_lt_add_one (by positivity)) hℬ₁_card (c := c)
        (fun k hk ↦ by dsimp [c]; rw [dite_eq_left hk]; exact hℬk_card k hk)
      have hfinal := hcard_le.trans hstep
      have hn_cast : ((d + 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by dsimp [n]; push_cast; ring
      simpa only [hn_cast] using hfinal

/-- Factorial upper bound on `(bracketingNumber d δ).toNat`: for `1 ≤ d` and `0 < δ`,
$N_{[\,]}([0, 1]^d, \delta) \le \frac{1}{d!}(d / \delta + 2d - 1)^d$. -/
theorem bracketingNumber_toNat_le_factorial_bound {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ((bracketingNumber d δ).toNat : ℝ) ≤
      ((d : ℝ) / δ + 2 * (d : ℝ) - 1) ^ d / (d.factorial : ℝ) := by
  obtain ⟨ℬ, hℬ_cov, hℬ_card⟩ := exists_isBracketingCover_card_le_factorial_bound hd hδ
  exact (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast (bracketingNumber_le_card hℬ_cov))).trans
    hℬ_card

/-- Factorial upper bound on `(setBracketingNumber (anchoredBoxes d) δ).toNat`: for `1 ≤ d` and
`0 < δ`, $N_{[\,]}(\mathcal{C}_d, \delta) \le \frac{1}{d!}(d / \delta + 2d - 1)^d$. -/
theorem setBracketingNumber_anchoredBoxes_toNat_le_factorial_bound {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      ((d : ℝ) / δ + 2 * (d : ℝ) - 1) ^ d / (d.factorial : ℝ) := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact bracketingNumber_toNat_le_factorial_bound hd hδ

private lemma add_pow_split_zero (d : ℕ) (x y : ℝ) :
    (x + y) ^ d = x ^ d + ∑ r ∈ Finset.Icc 1 d, (d.choose r : ℝ) * x ^ (d - r) * y ^ r := by
  have hrev : (x + y) ^ d =
      ∑ r ∈ Finset.range (d + 1), (d.choose r : ℝ) * x ^ (d - r) * y ^ r := by
    rw [add_pow, ← Finset.sum_range_reflect (fun r ↦ (d.choose r : ℝ) * x ^ (d - r) * y ^ r)
      (d + 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.choose_symm hm_le, Nat.sub_sub_self hm_le]
    ring
  have hIcc : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrev, hIcc, Finset.sum_insert (by simp)]
  simp

/-- Explicit non-asymptotic remainder bound for `[0, 1]^d`: for every `1 ≤ d`, there exists
`C` such that for all `δ ∈ (0, 1]`,
$N_{[\,]}([0, 1]^d, \delta) \le \frac{d^d}{d!} \delta^{-d} + C \delta^{-(d-1)}$. -/
theorem bracketingNumber_sub_le_bigO {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ((bracketingNumber d δ).toNat : ℝ) ≤
        ((d : ℝ) ^ d / (d.factorial : ℝ)) * δ⁻¹ ^ d + C * δ⁻¹ ^ (d - 1) := by
  refine ⟨((3 * (d : ℝ) - 1) ^ d - (d : ℝ) ^ d) / (d.factorial : ℝ), fun δ hδ ↦ ?_⟩
  have hinv_ge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ.1).mpr hδ.2
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h2d_nn : 0 ≤ 2 * (d : ℝ) - 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hd]
  have hadd : ((d : ℝ) / δ + 2 * (d : ℝ) - 1) ^ d =
      (d : ℝ) ^ d * δ⁻¹ ^ d +
        ∑ r ∈ Finset.Icc 1 d, (d.choose r : ℝ) * ((d : ℝ) * δ⁻¹) ^ (d - r) *
          (2 * (d : ℝ) - 1) ^ r := by
    rw [show (d : ℝ) / δ + 2 * (d : ℝ) - 1 = (d : ℝ) * δ⁻¹ + (2 * (d : ℝ) - 1) by
      rw [div_eq_mul_inv]; ring, add_pow_split_zero, mul_pow]
  have hcoeff : ∑ r ∈ Finset.Icc 1 d,
      (d.choose r : ℝ) * (d : ℝ) ^ (d - r) * (2 * (d : ℝ) - 1) ^ r =
      (3 * (d : ℝ) - 1) ^ d - (d : ℝ) ^ d := by
    have hbin := add_pow_split_zero d (d : ℝ) (2 * (d : ℝ) - 1)
    rw [show (d : ℝ) + (2 * (d : ℝ) - 1) = 3 * (d : ℝ) - 1 by ring] at hbin; linarith
  have hsum_le : ∑ r ∈ Finset.Icc 1 d, (d.choose r : ℝ) * ((d : ℝ) * δ⁻¹) ^ (d - r) *
      (2 * (d : ℝ) - 1) ^ r ≤ ((3 * (d : ℝ) - 1) ^ d - (d : ℝ) ^ d) * δ⁻¹ ^ (d - 1) := by
    rw [← hcoeff, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hdr : d - r ≤ d - 1 := by have := Finset.mem_Icc.mp hr; omega
    rw [mul_pow]
    calc (d.choose r : ℝ) * ((d : ℝ) ^ (d - r) * δ⁻¹ ^ (d - r)) * (2 * (d : ℝ) - 1) ^ r
        = (d.choose r : ℝ) * (d : ℝ) ^ (d - r) * (2 * (d : ℝ) - 1) ^ r * δ⁻¹ ^ (d - r) := by ring
      _ ≤ (d.choose r : ℝ) * (d : ℝ) ^ (d - r) * (2 * (d : ℝ) - 1) ^ r * δ⁻¹ ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge1 hdr) (by positivity)
  refine (bracketingNumber_toNat_le_factorial_bound hd hδ.1).trans ?_
  rw [hadd, div_le_iff₀ hfac_pos]
  have hmul : (((d : ℝ) ^ d / (d.factorial : ℝ)) * δ⁻¹ ^ d +
      (((3 * (d : ℝ) - 1) ^ d - (d : ℝ) ^ d) / (d.factorial : ℝ)) * δ⁻¹ ^ (d - 1)) *
      (d.factorial : ℝ) =
      (d : ℝ) ^ d * δ⁻¹ ^ d + ((3 * (d : ℝ) - 1) ^ d - (d : ℝ) ^ d) * δ⁻¹ ^ (d - 1) := by
    field_simp [hfac_pos.ne']
  rw [hmul]; linarith

/-- Explicit non-asymptotic remainder bound for $\mathcal{C}_d$ on `(0, 1]`. -/
theorem setBracketingNumber_anchoredBoxes_sub_le_bigO {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
        ((d : ℝ) ^ d / (d.factorial : ℝ)) * δ⁻¹ ^ d + C * δ⁻¹ ^ (d - 1) := by
  simpa only [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes] using
    bracketingNumber_sub_le_bigO hd

/-- Asymptotic upper-bound remainder in `Asymptotics.IsBigO` form for $\mathcal{C}_d$. -/
theorem setBracketingNumber_anchoredBoxes_sub_isBigO {d : ℕ} (hd : 1 ≤ d) :
    (fun δ : ℝ ↦ max 0 (((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) -
      ((d : ℝ) ^ d / (d.factorial : ℝ)) * δ⁻¹ ^ d)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ δ⁻¹ ^ (d - 1)) := by
  obtain ⟨C, hC⟩ := setBracketingNumber_anchoredBoxes_sub_le_bigO hd
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hpow_nn : 0 ≤ δ⁻¹ ^ (d - 1) := pow_nonneg (inv_nonneg.mpr hδ.1.le) _
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg hpow_nn]
  refine max_le (mul_nonneg (le_max_right C 0) hpow_nn) ?_
  have hsub : ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) -
      ((d : ℝ) ^ d / (d.factorial : ℝ)) * δ⁻¹ ^ d ≤ C * δ⁻¹ ^ (d - 1) := by
    linarith [hC δ ⟨hδ.1, hδ.2.le⟩]
  exact hsub.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow_nn)

private lemma three_mul_sub_one_pow_le (d : ℕ) (hd : 1 ≤ d) :
    ((3 * (d : ℝ) - 1) / 2) ^ d ≤ (2 : ℝ) ^ (d - 1) * (d : ℝ) ^ d := by
  have hnum : (3 * (d : ℝ) - 1) ^ d ≤ (2 : ℝ) ^ (d - 1) * (2 * (d : ℝ)) ^ d := by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · norm_num
    · rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd3
      · norm_num
      · have h32 : ∀ n : ℕ, 3 ≤ n → ((3 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n - 1)) := fun n hn ↦ by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            rw [pow_succ, show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
            exact mul_le_mul ih (by norm_num) (by positivity) (by positivity)
        have hd3_r : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
        calc (3 * (d : ℝ) - 1) ^ d ≤ (3 * (d : ℝ)) ^ d :=
              pow_le_pow_left₀ (by linarith) (by linarith) d
          _ = (3 / 2 : ℝ) ^ d * (2 * (d : ℝ)) ^ d := by rw [← mul_pow]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (d - 1) * (2 * (d : ℝ)) ^ d :=
              mul_le_mul_of_nonneg_right (h32 d (by omega)) (by positivity)
  rw [div_pow, div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
  simpa [mul_comm] using hnum

/-- Non-asymptotic upper bound for `[0, 1]^d` for ALL `1 ≤ d` and `δ ∈ (0, 1]`:
$N_{[\,]}([0, 1]^d, \delta) \le 2^{d-1} \frac{d^d}{d!} (\delta^{-1} + 1)^d$. -/
theorem bracketingNumber_toNat_le_two_pow_mul {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ((bracketingNumber d δ).toNat : ℝ) ≤
      (2 : ℝ) ^ (d - 1) * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by
  have hinv_ge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlin : (d : ℝ) / δ + 2 * (d : ℝ) - 1 ≤ ((3 * (d : ℝ) - 1) / 2) * (δ⁻¹ + 1) := by
    rw [div_eq_mul_inv]; nlinarith
  have hpow : ((d : ℝ) / δ + 2 * (d : ℝ) - 1) ^ d ≤
      ((3 * (d : ℝ) - 1) / 2) ^ d * (δ⁻¹ + 1) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by have := div_pos (by positivity : (0 : ℝ) < d) hδ0; linarith) hlin d
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  calc ((bracketingNumber d δ).toNat : ℝ)
      ≤ ((d : ℝ) / δ + 2 * (d : ℝ) - 1) ^ d / (d.factorial : ℝ) :=
        bracketingNumber_toNat_le_factorial_bound hd hδ0
    _ ≤ (((3 * (d : ℝ) - 1) / 2) ^ d * (δ⁻¹ + 1) ^ d) / (d.factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow hfac_pos.le
    _ ≤ ((2 : ℝ) ^ (d - 1) * (d : ℝ) ^ d * (δ⁻¹ + 1) ^ d) / (d.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (three_mul_sub_one_pow_le d hd)
            (pow_nonneg (by positivity) d))
          hfac_pos.le
    _ = (2 : ℝ) ^ (d - 1) * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by ring

/-- Non-asymptotic upper bound for $\mathcal{C}_d$ for ALL `1 ≤ d` and `δ ∈ (0, 1]`:
$N_{[\,]}(\mathcal{C}_d, \delta) \le 2^{d-1} \frac{d^d}{d!} (\delta^{-1} + 1)^d$. -/
theorem setBracketingNumber_anchoredBoxes_toNat_le_two_pow_mul {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      (2 : ℝ) ^ (d - 1) * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact bracketingNumber_toNat_le_two_pow_mul hd hδ0 hδ1

/-- Elementary equidistant-grid upper bound $N_{[\,]}([0, 1]^d, \delta) \le d^d (\delta^{-1} + 1)^d$
for all `1 ≤ d` and `0 < δ`. -/
theorem bracketingNumber_toNat_le_pow_mul_inv_add_one_pow {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((bracketingNumber d δ).toNat : ℝ) ≤ (d : ℝ) ^ d * (δ⁻¹ + 1) ^ d := by
  have hceil_nat : ((bracketingNumber d δ).toNat : ℝ) ≤ (⌈(d : ℝ) / δ⌉₊ : ℝ) ^ d := by
    exact_mod_cast bracketingNumber_toNat_le_ceil_pow hd hδ
  have hceil_lt : (⌈(d : ℝ) / δ⌉₊ : ℝ) < (d : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlin : (⌈(d : ℝ) / δ⌉₊ : ℝ) ≤ (d : ℝ) * (δ⁻¹ + 1) :=
    hceil_lt.le.trans (by rw [div_eq_mul_inv]; nlinarith)
  exact hceil_nat.trans
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hlin d).trans_eq (mul_pow _ _ _))

end UpperBound

/-! ### 3. Machine-Checked Counterexamples to the Literal $(\delta + 1)^{-d}$ Misprint -/

section Erratum

/-- Refutation of the misprinted $(\delta + 1)^{-d}$ bound at $d = 1$ for ALL $\delta > 0$:
the misprinted RHS is $(\delta + 1)^{-1} < 1 \le N_{[\,]}(\mathcal{C}_1, \delta)$. -/
theorem not_bracketingNumber_le_literal_rhs_dim_one_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ¬ (((setBracketingNumber (anchoredBoxes 1) δ).toNat : ℝ) ≤
      (2 : ℝ) ^ (1 - 1) * ((1 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ)) * (δ + 1)⁻¹ ^ 1) := by
  have hrhs : (2 : ℝ) ^ (1 - 1) * ((1 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ)) * (δ + 1)⁻¹ ^ 1 =
      (δ + 1)⁻¹ := by norm_num
  have hlt1 : (δ + 1)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  have hge1 : (1 : ℝ) ≤ ((setBracketingNumber (anchoredBoxes 1) δ).toNat : ℝ) := by
    rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
    obtain ⟨ℬ, hℬ, hcard⟩ :=
      exists_isBracketingCover_card_eq (bracketingNumber_ne_top_of_pos 1 hδ)
    rw [show (bracketingNumber 1 δ).toNat = ℬ.card by rw [← hcard, ENat.toNat_natCast]]
    exact_mod_cast (hℬ.nonempty_of_nonempty ⟨0, zero_mem_closedUnitCube 1⟩).card_pos
  linarith

/-- Counterexample refuting the misprinted $(\delta + 1)^{-d}$ bound at `(d = 1, δ = 1/4)`. -/
theorem not_bracketingNumber_le_literal_rhs_dim_one :
    ¬ (((setBracketingNumber (anchoredBoxes 1) (1 / 4)).toNat : ℝ) ≤
      (2 : ℝ) ^ (1 - 1) * ((1 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ)) *
        ((1 / 4 : ℝ) + 1)⁻¹ ^ 1) :=
  not_bracketingNumber_le_literal_rhs_dim_one_of_pos (by norm_num)

/-- Counterexample refuting the misprinted $(\delta + 1)^{-d}$ bound at `(d = 2, δ = 1/8)`:
the misprinted RHS evaluates to $256 / 81 < 4$, whereas $N_{[\,]}(\mathcal{C}_2, 1/8) \ge 64$. -/
theorem not_bracketingNumber_le_literal_rhs_dim_two :
    ¬ (((setBracketingNumber (anchoredBoxes 2) (1 / 8)).toNat : ℝ) ≤
      (2 : ℝ) ^ (2 - 1) * ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) *
        ((1 / 8 : ℝ) + 1)⁻¹ ^ 2) := by
  have hlow := inv_pow_le_setBracketingNumber_anchoredBoxes_toNat (d := 2) (by omega)
    (δ := 1 / 8) (by norm_num)
  have hlow' : (64 : ℝ) ≤ ((setBracketingNumber (anchoredBoxes 2) (1 / 8)).toNat : ℝ) := by
    norm_num at hlow; exact_mod_cast hlow
  intro hle; norm_num at hle; linarith

end Erratum

/-! ### 4. Canonical Open Asymptotic Optimality Conjecture and 1D Theorem -/

section OptimalityConjecture

private lemma isLittleO_sub_inv_pow_iff_tendsto (d : ℕ) (f : ℝ → ℝ) :
    (fun δ : ℝ ↦ f δ - δ⁻¹ ^ d) =o[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ ^ d) ↔
      Tendsto (fun δ : ℝ ↦ δ ^ d * f δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hgf : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ⁻¹ ^ d = 0 → f δ - δ⁻¹ ^ d = 0 := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) hzero
    exact absurd hzero (pow_ne_zero d (inv_ne_zero hδ.ne'))
  rw [isLittleO_iff_tendsto' hgf]
  have heq : (fun δ : ℝ ↦ (f δ - δ⁻¹ ^ d) / δ⁻¹ ^ d) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ δ ^ d * f δ - 1) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [sub_div, div_self (pow_ne_zero d (inv_ne_zero hδ.ne')), inv_pow, div_inv_eq_mul, mul_comm]
  rw [tendsto_congr' heq, tendsto_sub_nhds_zero_iff]

/-- Canonical (under standard Lean axioms) open asymptotic bracketing-number conjecture: for
dimension `d`,
$N_{[\,]}(\mathcal{C}_d, \delta) = \delta^{-d} + o_d(\delta^{-d})$ as $\delta \to 0^+$. -/
def AsymptoticBracketingNumberConjecture (d : ℕ) : Prop :=
  (fun δ : ℝ ↦ ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) - δ⁻¹ ^ d) =o[
    nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ ^ d)

theorem asymptoticBracketingNumberConjecture_def (d : ℕ) :
    AsymptoticBracketingNumberConjecture d =
      ((fun δ : ℝ ↦ ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) - δ⁻¹ ^ d) =o[
        nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ ^ d)) := rfl

theorem asymptoticBracketingNumberConjecture_iff (d : ℕ) :
    AsymptoticBracketingNumberConjecture d ↔
      (fun δ : ℝ ↦ ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) - δ⁻¹ ^ d) =o[
        nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ ^ d) := Iff.rfl

/-- Corner-space formulation of `AsymptoticBracketingNumberConjecture d`. -/
theorem asymptoticBracketingNumberConjecture_iff_bracketingNumber (d : ℕ) :
    AsymptoticBracketingNumberConjecture d ↔
      (fun δ : ℝ ↦ ((bracketingNumber d δ).toNat : ℝ) - δ⁻¹ ^ d) =o[
        nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ ^ d) := by
  simp only [asymptoticBracketingNumberConjecture_iff,
    bracketingNumber_eq_setBracketingNumber_anchoredBoxes]

/-- Limit characterization $\lim_{\delta \to 0^+} \delta^d N_{[\,]}([0, 1]^d, \delta) = 1$ of
`AsymptoticBracketingNumberConjecture d`. -/
theorem asymptoticBracketingNumberConjecture_iff_tendsto (d : ℕ) :
    AsymptoticBracketingNumberConjecture d ↔
      Tendsto (fun δ : ℝ ↦ δ ^ d * ((bracketingNumber d δ).toNat : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  (asymptoticBracketingNumberConjecture_iff_bracketingNumber d).trans
    (isLittleO_sub_inv_pow_iff_tendsto d _)

/-- Predicate asserting that a family $\delta \mapsto \mathcal{C}(\delta)$ gives valid
$\delta$-bracketing covers of $[0, 1]^d$ on $(0, 1)$ with asymptotically optimal cardinality
$|\mathcal{C}(\delta)| = \delta^{-d} + o(\delta^{-d})$ as $\delta \to 0^+$. -/
def IsAsymptoticallyOptimalBracketingCover (d : ℕ)
    (C : ℝ → Finset ((Fin d → ℝ) × (Fin d → ℝ))) : Prop :=
  (∀ δ ∈ Set.Ioo (0 : ℝ) 1, IsBracketingCover d δ (C δ)) ∧
    (fun δ : ℝ ↦ ((C δ).card : ℝ) - δ⁻¹ ^ d) =o[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ ^ d)

theorem isAsymptoticallyOptimalBracketingCover_def (d : ℕ)
    (C : ℝ → Finset ((Fin d → ℝ) × (Fin d → ℝ))) :
    IsAsymptoticallyOptimalBracketingCover d C =
      ((∀ δ ∈ Set.Ioo (0 : ℝ) 1, IsBracketingCover d δ (C δ)) ∧
        (fun δ : ℝ ↦ ((C δ).card : ℝ) - δ⁻¹ ^ d) =o[nhdsWithin 0 (Set.Ioi 0)]
          (fun δ : ℝ ↦ δ⁻¹ ^ d)) := rfl

theorem isAsymptoticallyOptimalBracketingCover_iff (d : ℕ)
    (C : ℝ → Finset ((Fin d → ℝ) × (Fin d → ℝ))) :
    IsAsymptoticallyOptimalBracketingCover d C ↔
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, IsBracketingCover d δ (C δ)) ∧
        (fun δ : ℝ ↦ ((C δ).card : ℝ) - δ⁻¹ ^ d) =o[nhdsWithin 0 (Set.Ioi 0)]
          (fun δ : ℝ ↦ δ⁻¹ ^ d) := Iff.rfl

private lemma inv_pow_le_bracketingNumber_toNat_all (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    δ⁻¹ ^ d ≤ ((bracketingNumber d δ).toNat : ℝ) := by
  by_cases hd : 1 ≤ d
  · exact inv_pow_le_bracketingNumber_toNat hd hδ
  · have hd0 : d = 0 := by omega
    subst hd0
    obtain ⟨ℬ, hℬ, hcard⟩ :=
      exists_isBracketingCover_card_eq (bracketingNumber_ne_top_of_pos 0 hδ)
    rw [show (bracketingNumber 0 δ).toNat = ℬ.card by rw [← hcard, ENat.toNat_natCast], pow_zero]
    exact_mod_cast (hℬ.nonempty_of_nonempty ⟨0, zero_mem_closedUnitCube 0⟩).card_pos

/-- Any asymptotically optimal bracketing cover family in dimension `d` implies
`AsymptoticBracketingNumberConjecture d`. -/
theorem IsAsymptoticallyOptimalBracketingCover.asymptoticBracketingNumberConjecture {d : ℕ}
    {C : ℝ → Finset ((Fin d → ℝ) × (Fin d → ℝ))}
    (hC : IsAsymptoticallyOptimalBracketingCover d C) :
    AsymptoticBracketingNumberConjecture d := by
  rw [asymptoticBracketingNumberConjecture_iff_bracketingNumber]
  refine (IsBigO.of_bound' ?_).trans_isLittleO hC.2
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hlow := inv_pow_le_bracketingNumber_toNat_all d hδ.1
  have hupp : ((bracketingNumber d δ).toNat : ℝ) ≤ ((C δ).card : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast (bracketingNumber_le_card (hC.1 δ hδ))
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow),
    Real.norm_of_nonneg (sub_nonneg.mpr (hlow.trans hupp))]
  linarith

/-- Asymptotically optimal cover families satisfy
$\lim_{\delta \to 0^+} \delta^d |\mathcal{C}(\delta)| = 1$. -/
theorem IsAsymptoticallyOptimalBracketingCover.tendsto_pow_mul_card {d : ℕ}
    {C : ℝ → Finset ((Fin d → ℝ) × (Fin d → ℝ))}
    (hC : IsAsymptoticallyOptimalBracketingCover d C) :
    Tendsto (fun δ : ℝ ↦ δ ^ d * ((C δ).card : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  (isLittleO_sub_inv_pow_iff_tendsto d _).mp hC.2

/-- In dimension $d = 1$, `equidistantGridCover 1` is an asymptotically optimal bracketing cover. -/
theorem isAsymptoticallyOptimalBracketingCover_equidistantGridCover_one :
    IsAsymptoticallyOptimalBracketingCover 1 (equidistantGridCover 1) := by
  refine ⟨fun δ hδ ↦ isBracketingCover_equidistantGridCover 1 hδ.1, ?_⟩
  have hO : (fun δ : ℝ ↦ ((equidistantGridCover 1 δ).card : ℝ) - δ⁻¹ ^ 1) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hcard_eq : (equidistantGridCover 1 δ).card = ⌈(1 : ℝ) / δ⌉₊ := by
      rw [card_equidistantGridCover, pow_one, Nat.cast_one]
      exact max_eq_right (Nat.ceil_pos.mpr (div_pos zero_lt_one hδ))
    rw [hcard_eq, pow_one]
    have hlow : δ⁻¹ ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) := by simpa [one_div] using Nat.le_ceil ((1 : ℝ) / δ)
    have hupp : (⌈(1 : ℝ) / δ⌉₊ : ℝ) < δ⁻¹ + 1 := by
      simpa [one_div] using Nat.ceil_lt_add_one (a := (1 : ℝ) / δ) (by positivity)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow), norm_one, mul_one]; linarith
  have ho : (fun _ : ℝ ↦ (1 : ℝ)) =o[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ ^ 1) := by
    refine (isLittleO_const_left_of_ne one_ne_zero).mpr (tendsto_inv_nhdsGT_zero.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [pow_one, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact hO.trans_isLittleO ho

/-- Unconditional proof of `AsymptoticBracketingNumberConjecture 1`. -/
theorem asymptoticBracketingNumberConjecture_one :
    AsymptoticBracketingNumberConjecture 1 :=
  isAsymptoticallyOptimalBracketingCover_equidistantGridCover_one
    |>.asymptoticBracketingNumberConjecture

end OptimalityConjecture

end NumberTheory.BracketingCover
