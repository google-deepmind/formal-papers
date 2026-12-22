module

public import PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Cross-Intersecting Sum Bounds via Real-Binomial Quasiconvexity

This module proves strict quasiconvexity of weighted differences of real binomial coefficients
`x ↦ c * Ring.choose x K - Ring.choose x a` (`1 ≤ a < K`, `0 < c`, `K - 1 < x`) and derives the
sharp weighted two-family cross-intersecting sum bound and endpoint rigidity theorem on an
`n`-element ground set (`2 * k < n`):

1. **Real-binomial derivative and strict quasiconvexity**:
   `Ring.hasDerivAt_choose_real`, `Ring.choose_real_weighted_sub_lt_max_of_mem_Ioo`, and
   `Ring.choose_real_weighted_sub_le_max_of_mem_Icc`. The key identity factors the derivative ratio
   `d/dx [Ring.choose x K] / d/dx [Ring.choose x a]` as a strictly increasing function on
   `(K - 1, ∞)`, forcing `x ↦ c * Ring.choose x K - Ring.choose x a` to attain its strict maximum
   on any closed interval `[u, v] ⊆ (K - 1, ∞)` exclusively at the endpoints `u` or `v`.
2. **Weighted two-family cross-intersecting bound and endpoint rigidity**:
   for `1 ≤ k`, `2 * k < Fintype.card α`, `1 ≤ c`, and `k`-uniform cross-intersecting families
   `𝒜, ℬ` with `1 ≤ #ℬ ≤ (Fintype.card α - 1).choose (k - 1)`, Lovász's shadow theorem yields
   `#𝒜 + c * #ℬ ≤ max (n.choose k - (n - k).choose k + c) ((c + 1) * (n - 1).choose (k - 1))`
   (`Finset.card_add_mul_card_le_of_crossIntersecting`), and equality forces `#ℬ = 1` or
   `#ℬ = (n - 1).choose (k - 1)` with exact matching cardinality for `#𝒜`
   (`Finset.card_eq_one_or_choose_pred_of_card_add_mul_card_eq`).
3. **Concrete sharpness witnesses**:
   `Finset.exists_weighted_crossIntersecting_attainment_fin_five` verifies attainment in both
   regimes and strict interior gap on `Fin 5`.

## Main declarations

* `Ring.hasDerivAt_choose_real`
* `Ring.choose_real_weighted_sub_lt_max_of_mem_Ioo`
* `Ring.choose_real_weighted_sub_le_max_of_mem_Icc`
* `Finset.card_add_mul_card_le_of_crossIntersecting`
* `Finset.card_eq_one_or_choose_pred_of_card_add_mul_card_eq`
* `Finset.exists_weighted_crossIntersecting_attainment_fin_five`

## References

* Mingyang Guo, Hongliang Lu, *A stability result for almost perfect matchings*,
  arXiv:2404.09720 (2024) (source licensed under CC0 1.0).
-/

public section

namespace Ring

section RealBinomialQuasiconvexity

/-- Derivative of the real binomial polynomial `y ↦ Ring.choose y m` for `((m - 1 : ℕ) : ℝ) < x`:
its derivative is `Ring.choose x m * ∑ j ∈ Finset.range m, (x - j)⁻¹`. -/
theorem hasDerivAt_choose_real {m : ℕ} {x : ℝ} (hx : ((m - 1 : ℕ) : ℝ) < x) :
    HasDerivAt (fun y : ℝ ↦ Ring.choose y m)
      (Ring.choose x m * ∑ j ∈ Finset.range m, (x - (j : ℝ))⁻¹) x := by
  have hprod : HasDerivAt (fun y : ℝ ↦ ∏ i ∈ Finset.range m, (y - (i : ℝ)))
      (∑ j ∈ Finset.range m, ∏ i ∈ (Finset.range m).erase j, (x - (i : ℝ))) x := by
    convert HasDerivAt.fun_finsetProd (u := Finset.range m)
      (fun i _ ↦ (hasDerivAt_id' x).sub_const (i : ℝ)) using 1
    simp
  have hchoose : (fun y : ℝ ↦ Ring.choose y m) =
      fun y ↦ (∏ i ∈ Finset.range m, (y - (i : ℝ))) / (m.factorial : ℝ) := by
    ext y
    exact Ring.choose_real_eq_prod y m
  rw [hchoose]
  convert hprod.div_const (m.factorial : ℝ) using 1
  rw [Ring.choose_real_eq_prod, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hxj : x - (j : ℝ) ≠ 0 := by
    have hjle : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    linarith
  have hm := (Finset.mul_prod_erase (Finset.range m) (fun i ↦ x - (i : ℝ)) hj).symm
  calc (∏ i ∈ Finset.range m, (x - (i : ℝ))) * (x - (j : ℝ))⁻¹
      = (x - (j : ℝ)) * (∏ i ∈ (Finset.range m).erase j, (x - (i : ℝ))) * (x - (j : ℝ))⁻¹ := by
        rw [hm]
    _ = ∏ i ∈ (Finset.range m).erase j, (x - (i : ℝ)) := by
        rw [mul_right_comm, mul_inv_cancel₀ hxj, one_mul]

private noncomputable def chooseDerivRatio (a K : ℕ) (x : ℝ) : ℝ :=
  ((a.factorial : ℝ) / (K.factorial : ℝ)) *
    ((∏ j ∈ Finset.Ico a K, (x - (j : ℝ))) +
      (∑ i ∈ Finset.Ico a K, ∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ))) /
        (∑ j ∈ Finset.range a, (x - (j : ℝ))⁻¹))

private lemma choose_real_eq_mul_prod_Ico {a K : ℕ} (haK : a ≤ K) (x : ℝ) :
    Ring.choose x K =
      ((a.factorial : ℝ) / (K.factorial : ℝ)) * Ring.choose x a *
        ∏ j ∈ Finset.Ico a K, (x - (j : ℝ)) := by
  rw [Ring.choose_real_eq_prod, Ring.choose_real_eq_prod]
  have hrange : Finset.range K = Finset.range a ∪ Finset.Ico a K := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a K) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rw [Finset.mem_range] at h1
      rw [Finset.mem_Ico] at h2
      omega
  rw [hrange, Finset.prod_union hdisj]
  have ha0 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hK0 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  field_simp

private lemma harmonicSum_pos {a K : ℕ} (ha : 1 ≤ a) (haK : a < K) {x : ℝ}
    (hx : ((K - 1 : ℕ) : ℝ) < x) :
    0 < ∑ j ∈ Finset.range a, (x - (j : ℝ))⁻¹ := by
  refine Finset.sum_pos (fun j hj ↦ inv_pos.mpr ?_) (Finset.nonempty_range_iff.mpr (by omega))
  have hjle : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ K - 1)
  linarith

private lemma deriv_weighted_sub_eq {a K : ℕ} (ha : 1 ≤ a) (haK : a < K) (c : ℝ) {x : ℝ}
    (hx : ((K - 1 : ℕ) : ℝ) < x) :
    c * (Ring.choose x K * ∑ j ∈ Finset.range K, (x - (j : ℝ))⁻¹) -
      Ring.choose x a * ∑ j ∈ Finset.range a, (x - (j : ℝ))⁻¹ =
      (Ring.choose x a * ∑ j ∈ Finset.range a, (x - (j : ℝ))⁻¹) *
        (c * chooseDerivRatio a K x - 1) := by
  set H : ℝ := ∑ j ∈ Finset.range a, (x - (j : ℝ))⁻¹
  have hHpos : 0 < H := harmonicSum_pos ha haK hx
  have hHne : H ≠ 0 := hHpos.ne'
  have hrange : Finset.range K = Finset.range a ∪ Finset.Ico a K := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a K) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rw [Finset.mem_range] at h1
      rw [Finset.mem_Ico] at h2
      omega
  have hsum_split : ∑ j ∈ Finset.range K, (x - (j : ℝ))⁻¹ =
      H + ∑ j ∈ Finset.Ico a K, (x - (j : ℝ))⁻¹ := by
    rw [hrange, Finset.sum_union hdisj]
  have hprod_sum :
      (∏ j ∈ Finset.Ico a K, (x - (j : ℝ))) * (∑ i ∈ Finset.Ico a K, (x - (i : ℝ))⁻¹) =
        ∑ i ∈ Finset.Ico a K, ∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : x - (i : ℝ) ≠ 0 := by
      have hile : (i : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Ico.mp hi).2; omega : i ≤ K - 1)
      linarith
    have hm := (Finset.mul_prod_erase (Finset.Ico a K) (fun j ↦ x - (j : ℝ)) hi).symm
    calc (∏ j ∈ Finset.Ico a K, (x - (j : ℝ))) * (x - (i : ℝ))⁻¹
        = (x - (i : ℝ)) * (∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ))) *
            (x - (i : ℝ))⁻¹ := by rw [hm]
      _ = ∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ)) := by
          rw [mul_right_comm, mul_inv_cancel₀ hxi, one_mul]
  rw [choose_real_eq_mul_prod_Ico haK.le, hsum_split, chooseDerivRatio]
  change c * (((a.factorial : ℝ) / (K.factorial : ℝ)) * Ring.choose x a *
      (∏ j ∈ Finset.Ico a K, (x - (j : ℝ))) *
      (H + ∑ i ∈ Finset.Ico a K, (x - (i : ℝ))⁻¹)) - Ring.choose x a * H =
    Ring.choose x a * H *
      (c * (((a.factorial : ℝ) / (K.factorial : ℝ)) *
        ((∏ j ∈ Finset.Ico a K, (x - (j : ℝ))) +
          (∑ i ∈ Finset.Ico a K, ∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ))) / H)) - 1)
  have hkey :
      ((a.factorial : ℝ) / (K.factorial : ℝ)) * Ring.choose x a *
        (∏ j ∈ Finset.Ico a K, (x - (j : ℝ))) *
        (H + ∑ i ∈ Finset.Ico a K, (x - (i : ℝ))⁻¹) =
      Ring.choose x a * H *
        (((a.factorial : ℝ) / (K.factorial : ℝ)) *
          ((∏ j ∈ Finset.Ico a K, (x - (j : ℝ))) +
            (∑ i ∈ Finset.Ico a K, ∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ))) / H)) := by
    rw [← hprod_sum]
    field_simp
  rw [hkey]
  ring

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

private lemma prod_lt_prod_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase s g ha]
  have hfa : 0 < f a := hf a ha
  have hga : f a < g a := hfg a ha
  have hfs_pos : 0 < ∏ i ∈ s.erase a, f i :=
    Finset.prod_pos fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  have hle : ∏ i ∈ s.erase a, f i ≤ ∏ i ∈ s.erase a, g i :=
    prod_le_prod_nonneg
      (fun i hi ↦ (hf i (Finset.mem_of_mem_erase hi)).le)
      (fun i hi ↦ (hfg i (Finset.mem_of_mem_erase hi)).le)
  exact (mul_lt_mul_of_pos_right hga hfs_pos).trans_le
    (mul_le_mul_of_nonneg_left hle (hfa.trans hga).le)

private lemma strictMonoOn_chooseDerivRatio {a K : ℕ} (ha : 1 ≤ a) (haK : a < K) :
    StrictMonoOn (chooseDerivRatio a K) (Set.Ioi ((K - 1 : ℕ) : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  unfold chooseDerivRatio
  have hfac_pos : 0 < (a.factorial : ℝ) / (K.factorial : ℝ) := by positivity
  refine mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ?_ ?_) hfac_pos
  · refine prod_lt_prod_pos (Finset.nonempty_Ico.mpr haK) (fun j hj ↦ ?_) (fun j _ ↦ by linarith)
    have hjle : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Ico.mp hj).2; omega : j ≤ K - 1)
    linarith
  · have hH_pos_x : 0 < ∑ j ∈ Finset.range a, (x - (j : ℝ))⁻¹ := harmonicSum_pos ha haK hx
    have hH_pos_y : 0 < ∑ j ∈ Finset.range a, (y - (j : ℝ))⁻¹ := harmonicSum_pos ha haK hy
    have hH_le : ∑ j ∈ Finset.range a, (y - (j : ℝ))⁻¹ ≤
        ∑ j ∈ Finset.range a, (x - (j : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun j hj ↦ inv_anti₀ ?_ (by linarith)
      have hjle : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ K - 1)
      linarith
    have hnum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico a K,
        ∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ)) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦ ?_
      have hjle : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        have hj' := Finset.mem_of_mem_erase hj
        exact_mod_cast (by have := (Finset.mem_Ico.mp hj').2; omega : j ≤ K - 1)
      linarith
    have hnum_le :
        ∑ i ∈ Finset.Ico a K, ∏ j ∈ (Finset.Ico a K).erase i, (x - (j : ℝ)) ≤
        ∑ i ∈ Finset.Ico a K, ∏ j ∈ (Finset.Ico a K).erase i, (y - (j : ℝ)) := by
      refine Finset.sum_le_sum fun i _ ↦ prod_le_prod_nonneg (fun j hj ↦ ?_) (fun j _ ↦ by linarith)
      have hjle : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        have hj' := Finset.mem_of_mem_erase hj
        exact_mod_cast (by have := (Finset.mem_Ico.mp hj').2; omega : j ≤ K - 1)
      linarith
    exact div_le_div₀ (hnum_nonneg.trans hnum_le) hnum_le hH_pos_y hH_le

/-- Strict quasiconvexity of weighted real binomial differences: for `1 ≤ a < K`, `0 < c`, and
`((K - 1 : ℕ) : ℝ) < u < x < v`, `c * Ring.choose x K - Ring.choose x a` is strictly smaller than
its maximum at the endpoints `u` and `v`. -/
theorem choose_real_weighted_sub_lt_max_of_mem_Ioo {a K : ℕ} (ha : 1 ≤ a) (haK : a < K)
    {c u x v : ℝ} (hc : 0 < c) (hu : ((K - 1 : ℕ) : ℝ) < u) (hux : u < x) (hxv : x < v) :
    c * Ring.choose x K - Ring.choose x a <
      max (c * Ring.choose u K - Ring.choose u a) (c * Ring.choose v K - Ring.choose v a) := by
  let f : ℝ → ℝ := fun y ↦ c * Ring.choose y K - Ring.choose y a
  let f' : ℝ → ℝ := fun y ↦
    c * (Ring.choose y K * ∑ j ∈ Finset.range K, (y - (j : ℝ))⁻¹) -
      Ring.choose y a * ∑ j ∈ Finset.range a, (y - (j : ℝ))⁻¹
  have hcont : Continuous f :=
    (continuous_const.mul (Ring.continuous_choose_real K)).sub (Ring.continuous_choose_real a)
  have hderiv : ∀ y : ℝ, ((K - 1 : ℕ) : ℝ) < y → HasDerivAt f (f' y) y := fun y hy ↦ by
    have hya : ((a - 1 : ℕ) : ℝ) < y := by
      have : ((a - 1 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a - 1 < K - 1)
      linarith
    exact ((hasDerivAt_choose_real hy).const_mul c).sub (hasDerivAt_choose_real hya)
  have hfac_pos : ∀ y : ℝ, ((K - 1 : ℕ) : ℝ) < y →
      0 < Ring.choose y a * ∑ j ∈ Finset.range a, (y - (j : ℝ))⁻¹ := fun y hy ↦ by
    have hya : ((a - 1 : ℕ) : ℝ) < y := by
      have : ((a - 1 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a - 1 < K - 1)
      linarith
    exact mul_pos (Ring.choose_real_pos_of_sub_one_lt ha hya) (harmonicSum_pos ha haK hy)
  rcases le_or_gt (c * chooseDerivRatio a K x) 1 with hle | hgt
  · have hanti : StrictAntiOn f (Set.Icc u x) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc u x) hcont.continuousOn
        (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · rw [interior_Icc] at hy
        exact (hderiv y (hu.trans hy.1)).hasDerivWithinAt
      · rw [interior_Icc] at hy
        have hyK : ((K - 1 : ℕ) : ℝ) < y := hu.trans hy.1
        have hxK : ((K - 1 : ℕ) : ℝ) < x := hu.trans hux
        have hRlt : chooseDerivRatio a K y < chooseDerivRatio a K x :=
          strictMonoOn_chooseDerivRatio ha haK hyK hxK hy.2
        have hneg : c * chooseDerivRatio a K y - 1 < 0 := by nlinarith
        change c * (Ring.choose y K * ∑ j ∈ Finset.range K, (y - (j : ℝ))⁻¹) -
          Ring.choose y a * ∑ j ∈ Finset.range a, (y - (j : ℝ))⁻¹ < 0
        rw [deriv_weighted_sub_eq ha haK c hyK]
        exact mul_neg_of_pos_of_neg (hfac_pos y hyK) hneg
    exact (hanti ⟨le_rfl, hux.le⟩ ⟨hux.le, le_rfl⟩ hux).trans_le (le_max_left _ _)
  · have hmono : StrictMonoOn f (Set.Icc x v) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc x v) hcont.continuousOn
        (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · rw [interior_Icc] at hy
        exact (hderiv y (hu.trans (hux.trans hy.1))).hasDerivWithinAt
      · rw [interior_Icc] at hy
        have hyK : ((K - 1 : ℕ) : ℝ) < y := hu.trans (hux.trans hy.1)
        have hxK : ((K - 1 : ℕ) : ℝ) < x := hu.trans hux
        have hRlt : chooseDerivRatio a K x < chooseDerivRatio a K y :=
          strictMonoOn_chooseDerivRatio ha haK hxK hyK hy.1
        have hpos : 0 < c * chooseDerivRatio a K y - 1 := by nlinarith
        change 0 < c * (Ring.choose y K * ∑ j ∈ Finset.range K, (y - (j : ℝ))⁻¹) -
          Ring.choose y a * ∑ j ∈ Finset.range a, (y - (j : ℝ))⁻¹
        rw [deriv_weighted_sub_eq ha haK c hyK]
        exact mul_pos (hfac_pos y hyK) hpos
    exact (hmono ⟨le_rfl, hxv.le⟩ ⟨hxv.le, le_rfl⟩ hxv).trans_le (le_max_right _ _)

/-- Closed-interval quasiconvexity of weighted real binomial differences: for `1 ≤ a < K`,
`0 < c`, and `((K - 1 : ℕ) : ℝ) < u ≤ x ≤ v`, `c * Ring.choose x K - Ring.choose x a` is bounded
above by its maximum at the endpoints `u` and `v`. -/
theorem choose_real_weighted_sub_le_max_of_mem_Icc {a K : ℕ} (ha : 1 ≤ a) (haK : a < K)
    {c u x v : ℝ} (hc : 0 < c) (hu : ((K - 1 : ℕ) : ℝ) < u) (hux : u ≤ x) (hxv : x ≤ v) :
    c * Ring.choose x K - Ring.choose x a ≤
      max (c * Ring.choose u K - Ring.choose u a) (c * Ring.choose v K - Ring.choose v a) := by
  rcases eq_or_lt_of_le hux with rfl | hux'
  · exact le_max_left _ _
  · rcases eq_or_lt_of_le hxv with rfl | hxv'
    · exact le_max_right _ _
    · exact (choose_real_weighted_sub_lt_max_of_mem_Ioo ha haK hc hu hux' hxv').le

end RealBinomialQuasiconvexity

end Ring

namespace Finset

section WeightedCrossIntersectingBounds

private lemma choose_pred_eq_choose_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n - 1).choose (k - 1) = (n - 1).choose (n - k) := by
  rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
  congr 1
  omega

private lemma choose_eq_choose_pred_add_choose_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
  have h := Nat.choose_succ_succ (n - 1) (k - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
    Nat.sub_add_cancel hk] at h
  exact h

private lemma lovasz_weighted_exists_param {α : Type*} [Fintype α] [DecidableEq α] {k c : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized k) (hℬ : (ℬ : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)))
    (hℬne : ℬ.Nonempty) (hℬle : #ℬ ≤ (Fintype.card α - 1).choose (k - 1)) :
    ∃ x : ℝ, ((Fintype.card α - k : ℕ) : ℝ) ≤ x ∧ x ≤ ((Fintype.card α - 1 : ℕ) : ℝ) ∧
      Ring.choose x (Fintype.card α - k) = (#ℬ : ℝ) ∧
      (#𝒜 : ℝ) ≤ ((Fintype.card α).choose k : ℝ) - Ring.choose x k ∧
      (#𝒜 : ℝ) + (c : ℝ) * (#ℬ : ℝ) ≤
        ((Fintype.card α).choose k : ℝ) +
          ((c : ℝ) * Ring.choose x (Fintype.card α - k) - Ring.choose x k) := by
  set n := Fintype.card α
  set K := n - k
  have hK : 1 ≤ K := by omega
  have hK_gt : k < K := by omega
  obtain ⟨x, hx_ge_sub, hx_eq⟩ := Ring.exists_choose_real_eq hK (Nat.cast_nonneg #ℬ)
  have hK_ge_sub : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
  have hn1_ge_sub : ((K - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : K - 1 ≤ n - 1)
  have hx_ge_K : (K : ℝ) ≤ x := by
    by_contra hlt
    push Not at hlt
    have hlt_choose := Ring.strictMonoOn_choose_real hK hx_ge_sub hK_ge_sub hlt
    dsimp only at hlt_choose
    rw [hx_eq, Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at hlt_choose
    have h1 : (1 : ℝ) ≤ (#ℬ : ℝ) := by exact_mod_cast card_pos.mpr hℬne
    linarith
  have hx_le_n1 : x ≤ ((n - 1 : ℕ) : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hlt_choose := Ring.strictMonoOn_choose_real hK hn1_ge_sub hx_ge_sub hgt
    dsimp only at hlt_choose
    rw [hx_eq, Ring.choose_natCast, ← choose_pred_eq_choose_sub hk (by omega)] at hlt_choose
    have hle : (#ℬ : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast hℬle
    linarith
  have hsum := card_add_card_shadow_iterate_compls_le_choose
    (a := k) (b := k) (by omega) hℬ h𝒜 hcross.symm
  have hℬbar_sz : (ℬ.compls : Set (Finset α)).Sized K := by
    simpa only [n, K] using hℬ.compls
  have hcard_bar : (#(ℬ.compls) : ℝ) = Ring.choose x K := by
    rw [card_compls, ← hx_eq]
  have hkk := choose_sub_le_card_shadow_iterate (r := K) (k := n - k - k)
    (by omega) hx_ge_K hℬbar_sz hcard_bar.ge
  rw [show K - (n - k - k) = k by omega] at hkk
  have hsumR : (#𝒜 : ℝ) + (#(shadow^[n - k - k] ℬ.compls) : ℝ) ≤ (n.choose k : ℝ) := by
    exact_mod_cast hsum
  have hmul_eq : (c : ℝ) * Ring.choose x K = (c : ℝ) * (#ℬ : ℝ) := by rw [hx_eq]
  refine ⟨x, hx_ge_K, hx_le_n1, hx_eq, by linarith, by linarith⟩

private lemma endpoint_eval_left (n k c : ℕ) :
    (n.choose k : ℝ) +
      ((c : ℝ) * Ring.choose ((n - k : ℕ) : ℝ) (n - k) - Ring.choose ((n - k : ℕ) : ℝ) k) =
      ((n.choose k - (n - k).choose k + c : ℕ) : ℝ) := by
  have hle : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n k)
  rw [Ring.choose_natCast, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.cast_add, Nat.cast_sub hle]
  ring

private lemma endpoint_eval_right {n k c : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    (n.choose k : ℝ) +
      ((c : ℝ) * Ring.choose ((n - 1 : ℕ) : ℝ) (n - k) - Ring.choose ((n - 1 : ℕ) : ℝ) k) =
      (((c + 1) * (n - 1).choose (k - 1) : ℕ) : ℝ) := by
  rw [Ring.choose_natCast, Ring.choose_natCast, ← choose_pred_eq_choose_sub hk (by omega),
    choose_eq_choose_pred_add_choose_sub_one hk (by omega)]
  push_cast
  ring

/-- Sharp weighted two-family cross-intersecting sum bound: for `1 ≤ k`, `2 * k < Fintype.card α`,
`1 ≤ c`, and `k`-uniform cross-intersecting families `𝒜, ℬ` with
`1 ≤ #ℬ ≤ (Fintype.card α - 1).choose (k - 1)`,
`#𝒜 + c * #ℬ ≤ max (n.choose k - (n - k).choose k + c) ((c + 1) * (n - 1).choose (k - 1))`. -/
theorem card_add_mul_card_le_of_crossIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {k c : ℕ} (hk : 1 ≤ k) (hn : 2 * k < Fintype.card α) (hc : 1 ≤ c)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized k)
    (hℬ : (ℬ : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)))
    (hℬne : ℬ.Nonempty) (hℬle : #ℬ ≤ (Fintype.card α - 1).choose (k - 1)) :
    #𝒜 + c * #ℬ ≤
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + c)
        ((c + 1) * (Fintype.card α - 1).choose (k - 1)) := by
  set n := Fintype.card α
  set K := n - k
  obtain ⟨x, hxK, hxn1, _, _, hbound⟩ :=
    lovasz_weighted_exists_param (c := c) hk hn h𝒜 hℬ hcross hℬne hℬle
  have hK_lt : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : K - 1 < K)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hq := Ring.choose_real_weighted_sub_le_max_of_mem_Icc hk (by omega : k < K)
    hc_pos hK_lt hxK hxn1
  have hR : ((#𝒜 + c * #ℬ : ℕ) : ℝ) ≤
      ((max (n.choose k - (n - k).choose k + c) ((c + 1) * (n - 1).choose (k - 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_max, ← endpoint_eval_left n k c,
      ← endpoint_eval_right hk hn, ← add_max]
    exact hbound.trans (add_le_add le_rfl hq)
  exact Nat.cast_le.mp hR

/-- Endpoint rigidity for weighted two-family cross-intersecting sums: if equality holds in
`Finset.card_add_mul_card_le_of_crossIntersecting`, then either `#ℬ = 1` with
`#𝒜 = n.choose k - (n - k).choose k` (and the clique-cover bound dominates), or
`#ℬ = (n - 1).choose (k - 1)` with `#𝒜 = (n - 1).choose (k - 1)` (and the star bound
dominates). -/
theorem card_eq_one_or_choose_pred_of_card_add_mul_card_eq {α : Type*} [Fintype α]
    [DecidableEq α] {k c : ℕ} (hk : 1 ≤ k) (hn : 2 * k < Fintype.card α) (hc : 1 ≤ c)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized k)
    (hℬ : (ℬ : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)))
    (hℬne : ℬ.Nonempty) (hℬle : #ℬ ≤ (Fintype.card α - 1).choose (k - 1))
    (heq : #𝒜 + c * #ℬ =
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + c)
        ((c + 1) * (Fintype.card α - 1).choose (k - 1))) :
    (#ℬ = 1 ∧ #𝒜 = (Fintype.card α).choose k - (Fintype.card α - k).choose k ∧
        (c + 1) * (Fintype.card α - 1).choose (k - 1) ≤
          (Fintype.card α).choose k - (Fintype.card α - k).choose k + c) ∨
      (#ℬ = (Fintype.card α - 1).choose (k - 1) ∧ #𝒜 = (Fintype.card α - 1).choose (k - 1) ∧
        (Fintype.card α).choose k - (Fintype.card α - k).choose k + c ≤
          (c + 1) * (Fintype.card α - 1).choose (k - 1)) := by
  set n := Fintype.card α
  set K := n - k
  obtain ⟨x, hxK, hxn1, hx_eq, h𝒜_le, hbound⟩ :=
    lovasz_weighted_exists_param (c := c) hk hn h𝒜 hℬ hcross hℬne hℬle
  have hK_lt : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : K - 1 < K)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have heqR : (#𝒜 : ℝ) + (c : ℝ) * (#ℬ : ℝ) =
      (n.choose k : ℝ) +
        max ((c : ℝ) * Ring.choose (K : ℝ) K - Ring.choose (K : ℝ) k)
          ((c : ℝ) * Ring.choose ((n - 1 : ℕ) : ℝ) K - Ring.choose ((n - 1 : ℕ) : ℝ) k) := by
    rw [add_max, endpoint_eval_left n k c, endpoint_eval_right hk hn, ← Nat.cast_max, ← heq]
    push_cast
    rfl
  have hphi_eq : (c : ℝ) * Ring.choose x K - Ring.choose x k =
      max ((c : ℝ) * Ring.choose (K : ℝ) K - Ring.choose (K : ℝ) k)
        ((c : ℝ) * Ring.choose ((n - 1 : ℕ) : ℝ) K - Ring.choose ((n - 1 : ℕ) : ℝ) k) := by
    have hq := Ring.choose_real_weighted_sub_le_max_of_mem_Icc hk (by omega : k < K)
      hc_pos hK_lt hxK hxn1
    linarith
  have hx_end : x = (K : ℝ) ∨ x = ((n - 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hxK with rfl | hltK
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hxn1 with rfl | hltn1
      · exact Or.inr rfl
      · exfalso
        have hstrict := Ring.choose_real_weighted_sub_lt_max_of_mem_Ioo hk (by omega : k < K)
          hc_pos hK_lt hltK hltn1
        linarith
  rcases hx_end with rfl | rfl
  · left
    have hℬ_card : #ℬ = 1 := by
      rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at hx_eq
      exact_mod_cast hx_eq.symm
    have hdom : (c + 1) * (n - 1).choose (k - 1) ≤ n.choose k - (n - k).choose k + c := by
      have hle_R : (((c + 1) * (n - 1).choose (k - 1) : ℕ) : ℝ) ≤
          ((n.choose k - (n - k).choose k + c : ℕ) : ℝ) := by
        rw [← endpoint_eval_left n k c, ← endpoint_eval_right hk hn]
        have := le_max_right
          ((c : ℝ) * Ring.choose (K : ℝ) K - Ring.choose (K : ℝ) k)
          ((c : ℝ) * Ring.choose ((n - 1 : ℕ) : ℝ) K - Ring.choose ((n - 1 : ℕ) : ℝ) k)
        linarith
      exact_mod_cast hle_R
    have hmax : max (n.choose k - K.choose k + c) ((c + 1) * (n - 1).choose (k - 1)) =
        n.choose k - K.choose k + c := max_eq_left hdom
    have heq' : #𝒜 + c * #ℬ = n.choose k - (n - k).choose k + c := by
      rw [← hmax]
      exact heq
    rw [hℬ_card, mul_one] at heq'
    exact ⟨hℬ_card, Nat.add_right_cancel heq', hdom⟩
  · right
    have hℬ_card : #ℬ = (n - 1).choose (k - 1) := by
      rw [Ring.choose_natCast, ← choose_pred_eq_choose_sub hk (by omega)] at hx_eq
      exact_mod_cast hx_eq.symm
    have hdom : n.choose k - (n - k).choose k + c ≤ (c + 1) * (n - 1).choose (k - 1) := by
      have hle_R : ((n.choose k - (n - k).choose k + c : ℕ) : ℝ) ≤
          (((c + 1) * (n - 1).choose (k - 1) : ℕ) : ℝ) := by
        rw [← endpoint_eval_left n k c, ← endpoint_eval_right hk hn]
        have := le_max_left
          ((c : ℝ) * Ring.choose (K : ℝ) K - Ring.choose (K : ℝ) k)
          ((c : ℝ) * Ring.choose ((n - 1 : ℕ) : ℝ) K - Ring.choose ((n - 1 : ℕ) : ℝ) k)
        linarith
      exact_mod_cast hle_R
    have heq' : #𝒜 + c * #ℬ = (c + 1) * (n - 1).choose (k - 1) := by
      simpa [n, K, max_eq_right hdom] using heq
    rw [hℬ_card] at heq'
    have h𝒜_card : #𝒜 = (n - 1).choose (k - 1) := by
      have hmul : (c + 1) * (n - 1).choose (k - 1) =
          (n - 1).choose (k - 1) + c * (n - 1).choose (k - 1) := by ring
      omega
    exact ⟨hℬ_card, h𝒜_card, hdom⟩

/-- Concrete attainment and strict interior gap witness on `Fin 5` (`k = 2`, `c = 2`):
both the star regime (`4 + 2 * 4 = 12`) and the strict interior gap (`5 + 2 * 2 = 9 < 12`) are
realized by nonempty `2`-uniform cross-intersecting families. -/
theorem exists_weighted_crossIntersecting_attainment_fin_five :
    Nontrivial (Fin 5) ∧
      (∃ 𝒜 ℬ : Finset (Finset (Fin 5)),
        𝒜.Nonempty ∧ ℬ.Nonempty ∧
        (𝒜 : Set (Finset (Fin 5))).Sized 2 ∧ (ℬ : Set (Finset (Fin 5))).Sized 2 ∧
        Set.CrossIntersecting (𝒜 : Set (Finset (Fin 5))) (ℬ : Set (Finset (Fin 5))) ∧
        #𝒜 + 2 * #ℬ = max ((5).choose 2 - (5 - 2).choose 2 + 2) ((2 + 1) * (5 - 1).choose 1)) ∧
      (∃ 𝒜 ℬ : Finset (Finset (Fin 5)),
        1 < #ℬ ∧ #ℬ < (5 - 1).choose 1 ∧
        (𝒜 : Set (Finset (Fin 5))).Sized 2 ∧ (ℬ : Set (Finset (Fin 5))).Sized 2 ∧
        Set.CrossIntersecting (𝒜 : Set (Finset (Fin 5))) (ℬ : Set (Finset (Fin 5))) ∧
        #𝒜 + 2 * #ℬ < max ((5).choose 2 - (5 - 2).choose 2 + 2) ((2 + 1) * (5 - 1).choose 1)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · let 𝒮 : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}, {0, 3}, {0, 4}}
    refine ⟨𝒮, 𝒮, by decide, by decide, ?_, ?_, ?_, by decide⟩
    · intro A hA
      revert A hA
      decide
    · intro A hA
      revert A hA
      decide
    · intro A hA B hB
      revert A hA B hB
      decide
  · let 𝒜 : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}}
    let ℬ : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}}
    refine ⟨𝒜, ℬ, by decide, by decide, ?_, ?_, ?_, by decide⟩
    · intro A hA
      revert A hA
      decide
    · intro B hB
      revert B hB
      decide
    · intro A hA B hB
      revert A hA B hB
      decide

end WeightedCrossIntersectingBounds

end Finset
