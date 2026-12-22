module

public import PaperLib.Combinatorics.SetFamily.LovaszShadow
public import PaperLib.Combinatorics.SetFamily.Shifting

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Kupavskii–Zakharov Cross-Intersecting Sum Bounds

This module proves the Kupavskii–Zakharov cross-intersecting sum inequalities with exact strictness
characterizations, together with the unconditional biregular-bipartite double-counting bound for
`b ≤ a`, the real-variable Lovász cross-intersecting reduction, and the monotonicity and convexity
estimates for `x ↦ Ring.choose x K - Ring.choose x a`.

## Main declarations

- **Real-variable binomial and Lovász helpers**:
  `Finset.choose_real_le_choose_real_of_top`, `Finset.lovasz_crossIntersecting_of_le`,
  `Finset.strictAntiOn_choose_real_sub_choose_real`,
  `Finset.choose_real_sub_choose_real_le_of_mem_Icc`.
- **Kupavskii–Zakharov cross-intersecting theorems** (for arbitrary `Y : Finset α` and `[Fintype α]`
  specializations):
  `Finset.card_add_card_le_choose_of_crossIntersecting_le_left`,
  `Finset.card_add_card_le_choose_of_crossIntersecting_le`,
  `Finset.card_add_card_le_choose_sub_add_of_crossIntersecting`,
  `Finset.card_add_card_le_choose_of_crossIntersecting`,
  `Finset.card_add_card_le_choose_of_crossIntersecting_zero_right`,
  plus the `Finset.univ` forms `Finset.card_add_card_le_choose_of_crossIntersecting_le_left_univ`,
  `Finset.card_add_card_le_choose_of_crossIntersecting_le_univ`,
  `Finset.card_add_card_le_choose_sub_add_of_crossIntersecting_univ`,
  `Finset.card_add_card_le_choose_of_crossIntersecting_univ`,
  `Finset.card_add_card_le_choose_of_crossIntersecting_zero_right_univ`, and `[Nontrivial]` `Fin 5`
  witnesses `Finset.exists_crossIntersecting_witness_fin_five`.

## References

* Andrey Kupavskii, *Intersecting families with covering number $3$*, arXiv:2405.02621 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Real-variable binomial lemmas and Lovász shadow estimates -/

section RealBinomialHelpers

private lemma choose_le_choose_of_add_le {m a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ m) :
    m.choose a ≤ m.choose b := by
  have hhalf : ∀ x y : ℕ, x ≤ y → y ≤ m / 2 → m.choose x ≤ m.choose y := fun x y hxy hym ↦ by
    induction hxy using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le hym)).trans ih
  by_cases hb : b ≤ m / 2
  · exact hhalf a b hab hb
  · have hle := hhalf a (m - b) (by omega) (by omega)
    rwa [Nat.choose_symm (by omega : b ≤ m)] at hle

private lemma chooseRatio_eq (a K : ℕ) (haK : a ≤ K) (x : ℝ) :
    (Ring.choose x K : ℝ) = Ring.choose x a * ∏ i ∈ Finset.Ico a K, (x - i) / (i + 1) := by
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a K) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hprod : ∏ i ∈ Finset.range K, (x - i) =
      (∏ i ∈ Finset.range a, (x - i)) * ∏ i ∈ Finset.Ico a K, (x - i) := by
    rw [← Finset.prod_union hdisj]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hfac : (K.factorial : ℝ) = (a.factorial : ℝ) * ∏ i ∈ Finset.Ico a K, ((i + 1 : ℕ) : ℝ) := by
    have hid : ∀ m : ℕ, m.factorial = ∏ i ∈ Finset.range m, (i + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]
    have hnat : K.factorial = a.factorial * ∏ i ∈ Finset.Ico a K, (i + 1) := by
      rw [hid K, hid a, ← Finset.prod_union hdisj]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    exact_mod_cast hnat
  have hden : (∏ i ∈ Finset.Ico a K, ((i + 1 : ℕ) : ℝ)) =
      ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl
  rw [Ring.choose_real_eq_prod, Ring.choose_real_eq_prod, hprod, hfac, hden,
    Finset.prod_div_distrib, div_mul_div_comm]

private lemma prod_Ico_sub_le_prod_succ {a K T : ℕ} (haK : a < K) (hT : T ≤ K + a)
    {y : ℝ} (hy1 : ((K - 1 : ℕ) : ℝ) ≤ y) (hy2 : y ≤ (T : ℝ)) :
    ∏ i ∈ Finset.Ico a K, (y - i) ≤ ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) := by
  have hnn : ∀ i ∈ Finset.Ico a K, 0 ≤ y - (i : ℝ) := fun i hi ↦ by
    have : (i : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Ico.mp hi).2; omega : i ≤ K - 1)
    linarith
  calc ∏ i ∈ Finset.Ico a K, (y - i)
      ≤ ∏ i ∈ Finset.Ico a K, (((K + a : ℕ) : ℝ) - i) :=
        Finset.prod_le_prod₀ hnn fun _ _ ↦
          sub_le_sub_right (hy2.trans (by exact_mod_cast hT)) _
    _ = ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) :=
        Finset.prod_bij (fun i _ ↦ K + a - 1 - i)
          (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
          (fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            exact ⟨K + a - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          fun i hi ↦ by
            rw [Finset.mem_Ico] at hi
            have hnat : K + a - 1 - i + 1 + i = K + a := by omega
            have hcast : ((K + a - 1 - i : ℕ) : ℝ) + 1 + (i : ℝ) = ((K + a : ℕ) : ℝ) := by
              exact_mod_cast hnat
            linarith

/-- Real-variable binomial comparison `Ring.choose y K ≤ Ring.choose y a` for `a < K` and
`K - 1 ≤ y ≤ T ≤ K + a`. -/
theorem choose_real_le_choose_real_of_top {a K T : ℕ} (haK : a < K) (hT : T ≤ K + a)
    {y : ℝ} (hy1 : ((K - 1 : ℕ) : ℝ) ≤ y) (hy2 : y ≤ (T : ℝ)) :
    Ring.choose y K ≤ Ring.choose y a := by
  have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have ha_nonneg : 0 ≤ Ring.choose y a := Ring.choose_real_nonneg_of_sub_one_le <| by
    have : ((a - 1 : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a - 1 ≤ K - 1)
    exact this.trans hy1
  rw [chooseRatio_eq a K haK.le y, Finset.prod_div_distrib]
  exact mul_le_of_le_one_right ha_nonneg
    ((div_le_one hden_pos).mpr (prod_Ico_sub_le_prod_succ haK hT hy1 hy2))

private lemma choose_real_lt_choose_real_of_lt_add {a K : ℕ} (ha : 1 ≤ a) (haK : a < K)
    {y : ℝ} (hy1 : ((K - 1 : ℕ) : ℝ) ≤ y) (hy2 : y < ((K + a : ℕ) : ℝ)) :
    Ring.choose y K < Ring.choose y a := by
  have ha_pos : 0 < Ring.choose y a := Ring.choose_real_pos_of_sub_one_lt ha <| by
    have : ((a - 1 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a - 1 < K - 1)
    exact this.trans_le hy1
  rcases eq_or_lt_of_le hy1 with rfl | hy1_gt
  · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : K - 1 < K), Nat.cast_zero]
    exact ha_pos
  · have hnum_lt : ∏ i ∈ Finset.Ico a K, (y - i) < ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) := by
      calc ∏ i ∈ Finset.Ico a K, (y - i)
          < ∏ i ∈ Finset.Ico a K, (((K + a : ℕ) : ℝ) - i) :=
            Finset.prod_lt_prod_of_nonempty₀ (fun i hi ↦ by
              have : (i : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by have := (Finset.mem_Ico.mp hi).2; omega : i ≤ K - 1)
              linarith) (fun _ _ ↦ sub_lt_sub_right hy2 _) ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, haK⟩⟩
        _ = ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) :=
            Finset.prod_bij (fun i _ ↦ K + a - 1 - i)
              (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
              (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
              (fun j hj ↦ by
                rw [Finset.mem_Ico] at hj
                exact ⟨K + a - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
              fun i hi ↦ by
                rw [Finset.mem_Ico] at hi
                have hnat : K + a - 1 - i + 1 + i = K + a := by omega
                have hcast : ((K + a - 1 - i : ℕ) : ℝ) + 1 + (i : ℝ) = ((K + a : ℕ) : ℝ) := by
                  exact_mod_cast hnat
                linarith
    have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    rw [chooseRatio_eq a K haK.le y, Finset.prod_div_distrib]
    exact mul_lt_of_lt_one_right ha_pos ((div_lt_one hden_pos).mpr hnum_lt)

end RealBinomialHelpers

/-! ### 2. Lovász cross-intersecting inequality and `chooseDiff` monotonicity -/

section CrossIntersectingHelpers

private def liftSub {α : Type*} [DecidableEq α] (Y A : Finset α) : Finset {x // x ∈ Y} :=
  A.subtype (· ∈ Y)

private lemma sized_liftSub_powersetCard {α : Type*} [DecidableEq α] {Y : Finset α} {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard r) :
    ((𝒜.image (liftSub Y) : Finset (Finset {x // x ∈ Y})) : Set (Finset {x // x ∈ Y})).Sized
      r := by
  intro A' hA'
  rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
  obtain ⟨hAY, hcard⟩ := mem_powersetCard.mp (h𝒜 hA)
  rw [liftSub, Finset.card_subtype, filter_eq_self.mpr fun _ hx ↦ hAY hx, hcard]

private lemma card_image_liftSub {α : Type*} [DecidableEq α] {Y : Finset α} {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard r) :
    #(𝒜.image (liftSub Y)) = #𝒜 := by
  refine card_image_of_injOn fun A hA B hB hEq ↦ ?_
  have hAY : A ⊆ Y := (mem_powersetCard.mp (h𝒜 hA)).1
  have hBY : B ⊆ Y := (mem_powersetCard.mp (h𝒜 hB)).1
  ext x; constructor <;> intro hx
  · have hmem : (⟨x, hAY hx⟩ : {y // y ∈ Y}) ∈ liftSub Y A := by
      simpa [liftSub, mem_subtype] using hx
    rw [hEq, liftSub, mem_subtype] at hmem; exact hmem
  · have hmem : (⟨x, hBY hx⟩ : {y // y ∈ Y}) ∈ liftSub Y B := by
      simpa [liftSub, mem_subtype] using hx
    rw [← hEq, liftSub, mem_subtype] at hmem; exact hmem

private lemma crossIntersecting_image_liftSub {α : Type*} [DecidableEq α] {Y : Finset α}
    {r s : ℕ} {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard r)
    (hℬ : ℬ ⊆ Y.powersetCard s)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    Set.CrossIntersecting ((𝒜.image (liftSub Y) : Finset (Finset {x // x ∈ Y})) :
      Set (Finset {x // x ∈ Y})) (ℬ.image (liftSub Y)) := by
  intro A' hA' B' hB' hdisj
  rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
  have hAY : A ⊆ Y := (mem_powersetCard.mp (h𝒜 hA)).1
  have hBY : B ⊆ Y := (mem_powersetCard.mp (hℬ hB)).1
  refine hcross hA hB (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
  exact Finset.disjoint_left.mp hdisj
    (by simpa [liftSub, mem_subtype] using hxA : (⟨x, hAY hxA⟩ : {y // y ∈ Y}) ∈ liftSub Y A)
    (by simpa [liftSub, mem_subtype] using hxB : (⟨x, hBY hxB⟩ : {y // y ∈ Y}) ∈ liftSub Y B)

/-- Lovász real-valued cross-intersecting inequality: for `1 ≤ a`, `a + b < #Y`, and
cross-intersecting `𝒜 ⊆ Y.powersetCard a`, `ℬ ⊆ Y.powersetCard b` with
`Ring.choose x (#Y - b) = (#ℬ : ℝ)` (`#Y - b ≤ x`),
`(#𝒜 : ℝ) + (#ℬ : ℝ) ≤ ((#Y).choose a : ℝ) + Ring.choose x (#Y - b) - Ring.choose x a`. -/
theorem lovasz_crossIntersecting_of_le {α : Type*} [DecidableEq α] {Y : Finset α}
    {a b : ℕ} (ha : 1 ≤ a) (hab : a + b < #Y)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ)
    {x : ℝ} (hx_ge : ((#Y - b : ℕ) : ℝ) ≤ x)
    (hx_eq : Ring.choose x (#Y - b) = (#ℬ : ℝ)) :
    (#𝒜 : ℝ) + (#ℬ : ℝ) ≤ ((#Y).choose a : ℝ) + Ring.choose x (#Y - b) - Ring.choose x a := by
  let 𝒜' : Finset (Finset {y // y ∈ Y}) := 𝒜.image (liftSub Y)
  let ℬ' : Finset (Finset {y // y ∈ Y}) := ℬ.image (liftSub Y)
  have h𝒜' := sized_liftSub_powersetCard h𝒜
  have hℬ' := sized_liftSub_powersetCard hℬ
  have hcross' := crossIntersecting_image_liftSub h𝒜 hℬ hcross
  have hcard𝒜 : #𝒜' = #𝒜 := card_image_liftSub h𝒜
  have hcardℬ : #ℬ' = #ℬ := card_image_liftSub hℬ
  have hcardY : Fintype.card {y // y ∈ Y} = #Y := Fintype.card_coe Y
  have hsum := card_add_card_shadow_iterate_compls_le_choose
    (a := b) (b := a) (by omega) hℬ' h𝒜' hcross'.symm
  rw [hcardY, hcard𝒜] at hsum
  have hℬbar_sz : (ℬ'ᶜˢ : Set (Finset {y // y ∈ Y})).Sized (#Y - b) := by
    simpa only [hcardY] using hℬ'.compls
  have hcard_bar : (#(ℬ'ᶜˢ) : ℝ) = Ring.choose x (#Y - b) := by
    rw [card_compls, hcardℬ, ← hx_eq]
  have hkk := choose_sub_le_card_shadow_iterate (r := #Y - b) (k := #Y - b - a)
    (by omega) hx_ge hℬbar_sz hcard_bar.ge
  rw [show #Y - b - (#Y - b - a) = a by omega] at hkk
  have hsumR : (#𝒜 : ℝ) + (#(∂^[#Y - b - a] ℬ'ᶜˢ) : ℝ) ≤ ((#Y).choose a : ℝ) := by
    exact_mod_cast (by omega : #𝒜 + #(∂^[#Y - b - a] ℬ'ᶜˢ) ≤ (#Y).choose a)
  linarith



private noncomputable def chooseDiff (K a : ℕ) (x : ℝ) : ℝ := Ring.choose x K - Ring.choose x a

private lemma hasDerivAt_choose_real_of_gt {m : ℕ} {x : ℝ} (hx : ((m - 1 : ℕ) : ℝ) < x) :
    HasDerivAt (fun y : ℝ ↦ Ring.choose y m)
      (Ring.choose x m * ∑ j ∈ Finset.range m, (x - j)⁻¹) x := by
  have hprod : HasDerivAt (fun y : ℝ ↦ ∏ i ∈ Finset.range m, (y - (i : ℝ)))
      (∑ j ∈ Finset.range m, ∏ i ∈ (Finset.range m).erase j, (x - (i : ℝ))) x := by
    convert HasDerivAt.fun_finsetProd (u := Finset.range m)
      (fun i _ ↦ (hasDerivAt_id' x).sub_const (i : ℝ)) using 1
    simp
  have hchoose : (fun y : ℝ ↦ Ring.choose y m) =
      fun y ↦ (∏ i ∈ Finset.range m, (y - (i : ℝ))) / m.factorial := by
    ext y; rw [Ring.choose_real_eq_prod]
  rw [hchoose]
  convert hprod.div_const (m.factorial : ℝ) using 1
  rw [Ring.choose_real_eq_prod, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hxj : x - (j : ℝ) ≠ 0 := by
    have : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    linarith
  have hm := (Finset.mul_prod_erase (Finset.range m) (fun i ↦ x - (i : ℝ)) hj).symm
  calc (∏ i ∈ Finset.range m, (x - (i : ℝ))) * (x - (j : ℝ))⁻¹
      = (x - (j : ℝ)) * (∏ i ∈ (Finset.range m).erase j, (x - (i : ℝ))) * (x - (j : ℝ))⁻¹ := by
        rw [hm]
    _ = _ := by rw [mul_right_comm, mul_inv_cancel₀ hxj, one_mul]

private lemma hasDerivAt_sum_inv_choose_real {m : ℕ} {x : ℝ} (hx : ((m - 1 : ℕ) : ℝ) < x) :
    HasDerivAt (fun y : ℝ ↦ Ring.choose y m * ∑ j ∈ Finset.range m, (y - j)⁻¹)
      (2 * Ring.choose x m *
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, ((x - i) * (x - j))⁻¹) x := by
  have hinv : ∀ j ∈ Finset.range m,
      HasDerivAt (fun y : ℝ ↦ (y - (j : ℝ))⁻¹) (-(((x - j) ^ 2)⁻¹)) x := fun j hj ↦ by
    have hxj : x - (j : ℝ) ≠ 0 := by
      have : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
      linarith
    simpa [neg_div, one_div] using ((hasDerivAt_id' x).sub_const (j : ℝ)).fun_inv hxj
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.range m, (y - (j : ℝ))⁻¹)
      (∑ j ∈ Finset.range m, -(((x - j) ^ 2)⁻¹)) x := by
    convert HasDerivAt.sum hinv; simp
  have hmul := (hasDerivAt_choose_real_of_gt hx).mul hsum
  convert hmul using 1
  have hpair : (∑ i ∈ Finset.range m, (x - (i : ℝ))⁻¹) *
      (∑ j ∈ Finset.range m, (x - (j : ℝ))⁻¹) =
      (∑ i ∈ Finset.range m, ((x - (i : ℝ)) ^ 2)⁻¹) +
        2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, ((x - i) * (x - j))⁻¹ := by
    rw [Finset.sum_mul]
    have hsplit : ∀ i ∈ Finset.range m,
        (x - (i : ℝ))⁻¹ * (∑ j ∈ Finset.range m, (x - (j : ℝ))⁻¹) =
          ((x - (i : ℝ)) ^ 2)⁻¹ + (∑ j ∈ Finset.Ioo i m, ((x - i) * (x - j))⁻¹) +
            (∑ j ∈ Finset.range i, ((x - i) * (x - j))⁻¹) := fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      have hpart : Finset.range m = insert i (Finset.Ioo i m ∪ Finset.range i) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo, Finset.mem_range]
        omega
      have hdisj2 : Disjoint (Finset.Ioo i m) (Finset.range i) := Finset.disjoint_left.mpr
        fun j h1 h2 ↦ by rw [Finset.mem_Ioo] at h1; rw [Finset.mem_range] at h2; omega
      rw [hpart, Finset.sum_insert (by simp), Finset.sum_union hdisj2, mul_add, mul_add,
        Finset.mul_sum, Finset.mul_sum, ← mul_inv, ← sq]
      simp_rw [← mul_inv]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hswap : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, ((x - i) * (x - j))⁻¹ =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, ((x - i) * (x - j))⁻¹ := by
      have hL := (Finset.sum_sigma (Finset.range m) (fun i ↦ Finset.range i)
        (fun p ↦ ((x - p.1) * (x - p.2))⁻¹)).symm
      have hR := (Finset.sum_sigma (Finset.range m) (fun i ↦ Finset.Ioo i m)
        (fun p ↦ ((x - p.1) * (x - p.2))⁻¹)).symm
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp ⊢; omega)
        (fun p₁ _ p₂ _ h ↦ by
          obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
          exact Sigma.ext (by simpa using h2) (by simpa using h1))
        (fun q hq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hq
          exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
        (fun _ _ ↦ by ring)
    rw [hswap]; ring
  calc 2 * Ring.choose x m *
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, ((x - i) * (x - j))⁻¹
      = Ring.choose x m * ((∑ i ∈ Finset.range m, (x - (i : ℝ))⁻¹) *
          (∑ j ∈ Finset.range m, (x - (j : ℝ))⁻¹) +
          ∑ j ∈ Finset.range m, -(((x - j) ^ 2)⁻¹)) := by
        rw [hpair, Finset.sum_neg_distrib]; ring
    _ = _ := by ring

private lemma chooseRatio_at_top {a K : ℕ} (ha : 2 ≤ a) (haK : a < K) :
    (∏ i ∈ Finset.Ico a K, (((K + a - 2 : ℕ) : ℝ) - i) / (i + 1)) =
      (a * (a - 1) : ℝ) / (K * (K - 1)) := by
  have ha1_ne : (a : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast (by omega : 3 ≤ K)
    linarith
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hK_succ : K = a + 1
  · subst hK_succ
    have hI : Finset.Ico a (a + 1) = {a} := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hI, Finset.prod_singleton, show a + 1 + a - 2 = 2 * a - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ 2 * a), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have h1 : (2 * (a : ℝ) - 1 - a) / (a + 1) = (a - 1) / (a + 1) := by ring
    have h2 : (a : ℝ) * (a - 1) / ((a + 1) * a) = (a - 1) / (a + 1) := by field_simp
    rw [h1, h2]
  · have ha2K : a + 2 ≤ K := by omega
    rw [Finset.prod_div_distrib]
    have hnum : ∏ i ∈ Finset.Ico a K, (((K + a - 2 : ℕ) : ℝ) - i) =
        ∏ j ∈ Finset.Ico (a - 1) (K - 1), (j : ℝ) :=
      Finset.prod_bij (fun i _ ↦ K + a - 2 - i)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact ⟨K + a - 2 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [← Nat.cast_sub (by omega : i ≤ K + a - 2)]
    have hden : ∏ i ∈ Finset.Ico a K, ((i : ℝ) + 1) =
        ∏ j ∈ Finset.Ico (a + 1) (K + 1), (j : ℝ) :=
      Finset.prod_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun _ _ ↦ by push_cast; rfl
    have hsplit1 : ∏ j ∈ Finset.Ico (a - 1) (K - 1), (j : ℝ) =
        ((a - 1 : ℕ) : ℝ) * ((a : ℕ) : ℝ) * ∏ j ∈ Finset.Ico (a + 1) (K - 1), (j : ℝ) := by
      have hI : Finset.Ico (a - 1) (K - 1) =
          insert (a - 1) (insert a (Finset.Ico (a + 1) (K - 1))) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hI, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
        Finset.prod_insert (by simp only [Finset.mem_Ico]; omega), mul_assoc]
    have hsplit2 : ∏ j ∈ Finset.Ico (a + 1) (K + 1), (j : ℝ) =
        (∏ j ∈ Finset.Ico (a + 1) (K - 1), (j : ℝ)) * ((K - 1 : ℕ) : ℝ) * ((K : ℕ) : ℝ) := by
      have hI : Finset.Ico (a + 1) (K + 1) =
          insert K (insert (K - 1) (Finset.Ico (a + 1) (K - 1))) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hI, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
        Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
      ring
    have hmid_ne : (∏ j ∈ Finset.Ico (a + 1) (K - 1), (j : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ Nat.cast_ne_zero.mpr (by
        rw [Finset.mem_Ico] at hj; omega)
    rw [hnum, hden, hsplit1, hsplit2, Nat.cast_sub (by omega : 1 ≤ a),
      Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast; field_simp

private lemma chooseDiff_deriv_neg_on {a K : ℕ} (ha : 2 ≤ a) (haK : a < K)
    {x : ℝ} (hx1 : (K : ℝ) ≤ x) (hx2 : x ≤ ((K + a - 2 : ℕ) : ℝ)) :
    Ring.choose x K * ∑ j ∈ Finset.range K, (x - j)⁻¹ -
      Ring.choose x a * ∑ j ∈ Finset.range a, (x - j)⁻¹ < 0 := by
  let R : ℝ → ℝ := fun y ↦ ∏ i ∈ Finset.Ico a K, (y - i) / (i + 1)
  let S : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.Ico a K, (y - j)⁻¹
  let Ha : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range a, (y - j)⁻¹
  have hR_deriv : ∀ y : ℝ, (K : ℝ) ≤ y → R y * S y = ∑ j ∈ Finset.Ico a K,
      ((j + 1 : ℝ)⁻¹ * ∏ i ∈ (Finset.Ico a K).erase j, (y - i) / (i + 1)) := fun y hy ↦ by
    dsimp only [R, S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hyj : y - (j : ℝ) ≠ 0 := by
      have : (j : ℝ) < K := by exact_mod_cast (Finset.mem_Ico.mp hj).2
      linarith
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [← Finset.mul_prod_erase (Finset.Ico a K) (fun i ↦ (y - i) / (i + 1)) hj]; field_simp
  have hRS_mono : R x * S x ≤ R ((K + a - 2 : ℕ) : ℝ) * S ((K + a - 2 : ℕ) : ℝ) := by
    rw [hR_deriv x hx1, hR_deriv ((K + a - 2 : ℕ) : ℝ) (hx1.trans hx2)]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.prod_le_prod₀ (fun i hi ↦ div_nonneg (by
      have : (i : ℝ) < K := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hi)).2
      linarith) (by positivity)) fun _ _ ↦ div_le_div_of_nonneg_right (sub_le_sub_right hx2 _)
        (by positivity)
  have hR_le : R x ≤ R ((K + a - 2 : ℕ) : ℝ) :=
    Finset.prod_le_prod₀ (fun i hi ↦ div_nonneg (by
      have : (i : ℝ) < K := by exact_mod_cast (Finset.mem_Ico.mp hi).2
      linarith) (by positivity))
      fun _ _ ↦ div_le_div_of_nonneg_right (sub_le_sub_right hx2 _) (by positivity)
  have hRtop : R ((K + a - 2 : ℕ) : ℝ) = (a * (a - 1) : ℝ) / (K * (K - 1)) :=
    chooseRatio_at_top ha haK
  have hHa_pos : 0 < Ha ((K + a - 2 : ℕ) : ℝ) :=
    Finset.sum_pos (fun j hj ↦ inv_pos.mpr (by
      have : (j : ℝ) < ((K + a - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < K + a - 2)
      linarith)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hHa_ge : Ha ((K + a - 2 : ℕ) : ℝ) ≤ Ha x :=
    Finset.sum_le_sum fun j hj ↦ inv_anti₀ (by
      have : (j : ℝ) < K := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < K)
      linarith) (sub_le_sub_right hx2 _)
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hKa : (a : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : a + 1 ≤ K)
  have hRtop_lt_one : R ((K + a - 2 : ℕ) : ℝ) < 1 := by
    rw [hRtop, div_lt_one (by nlinarith)]; nlinarith
  have h1RHa : (1 - R ((K + a - 2 : ℕ) : ℝ)) * Ha ((K + a - 2 : ℕ) : ℝ) ≤ (1 - R x) * Ha x :=
    mul_le_mul (by linarith) hHa_ge hHa_pos.le (by linarith)
  have hStop : S ((K + a - 2 : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) := by
    calc S ((K + a - 2 : ℕ) : ℝ)
        ≤ ∑ _ ∈ Finset.Ico a K, (((a - 1 : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum fun j hj ↦ inv_anti₀ (by exact_mod_cast (by omega : 0 < a - 1)) (by
            have hj_le : j ≤ K - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
            have hcast : ((a - 1 : ℕ) : ℝ) ≤ ((K + a - 2 - j : ℕ) : ℝ) := by
              exact_mod_cast (by omega : a - 1 ≤ K + a - 2 - j)
            rwa [Nat.cast_sub (by omega : j ≤ K + a - 2)] at hcast)
      _ = ((K - a : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]
  have hHatop : (a : ℝ) / ((K + a - 2 : ℕ) : ℝ) ≤ Ha ((K + a - 2 : ℕ) : ℝ) := by
    calc (a : ℝ) / ((K + a - 2 : ℕ) : ℝ)
        = ∑ _ ∈ Finset.range a, (((K + a - 2 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ Ha ((K + a - 2 : ℕ) : ℝ) := Finset.sum_le_sum fun j hj ↦ inv_anti₀ (by
          have : (j : ℝ) < ((K + a - 2 : ℕ) : ℝ) := by
            exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < K + a - 2)
          linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hkey : R ((K + a - 2 : ℕ) : ℝ) * S ((K + a - 2 : ℕ) : ℝ) <
      (1 - R ((K + a - 2 : ℕ) : ℝ)) * Ha ((K + a - 2 : ℕ) : ℝ) := by
    have hRnn : 0 ≤ R ((K + a - 2 : ℕ) : ℝ) := by
      rw [hRtop]; exact div_nonneg (by nlinarith) (by nlinarith)
    have htop_sub : ((K + a - 2 : ℕ) : ℝ) = (K : ℝ) + a - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ K + a), Nat.cast_add]; simp
    have h1 : R ((K + a - 2 : ℕ) : ℝ) * S ((K + a - 2 : ℕ) : ℝ) ≤
        (a * ((K : ℝ) - a)) / (K * (K - 1)) := by
      calc R ((K + a - 2 : ℕ) : ℝ) * S ((K + a - 2 : ℕ) : ℝ)
          ≤ ((a * (a - 1) : ℝ) / (K * (K - 1))) * (((K - a : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
            rw [← hRtop]; exact mul_le_mul_of_nonneg_left hStop hRnn
        _ = (a * ((K : ℝ) - a)) / (K * (K - 1)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub haK.le]
            push_cast
            have ha1 : (a : ℝ) - 1 ≠ 0 := by linarith
            have hK0 : (K : ℝ) ≠ 0 := by linarith
            have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
            field_simp
    have h2 : (a * ((K : ℝ) - a)) / (K * (K - 1)) <
        (1 - (a * (a - 1) : ℝ) / (K * (K - 1))) * ((a : ℝ) / ((K + a - 2 : ℕ) : ℝ)) := by
      rw [htop_sub]
      have hK0 : (K : ℝ) ≠ 0 := by linarith
      have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
      have htop0 : (K : ℝ) + a - 2 ≠ 0 := by linarith
      have hdiff_id : (1 - (a * (a - 1) : ℝ) / (K * (K - 1))) * ((a : ℝ) / (K + a - 2)) -
          (a * ((K : ℝ) - a)) / (K * (K - 1)) =
          (a * (K - a)) / (K * (K - 1) * (K + a - 2)) := by
        field_simp; ring
      have hpos : 0 < (a * ((K : ℝ) - a)) / (K * (K - 1) * (K + a - 2)) :=
        div_pos (by nlinarith) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      linarith
    have h3 : (1 - (a * (a - 1) : ℝ) / (K * (K - 1))) * ((a : ℝ) / ((K + a - 2 : ℕ) : ℝ)) ≤
        (1 - R ((K + a - 2 : ℕ) : ℝ)) * Ha ((K + a - 2 : ℕ) : ℝ) := by
      rw [← hRtop]; exact mul_le_mul_of_nonneg_left hHatop (by linarith)
    linarith
  have hfa_pos : 0 < Ring.choose x a := Ring.choose_real_pos_of_sub_one_lt (by omega : 1 ≤ a) <| by
    have : ((a - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : a - 1 < K)
    linarith
  have hsplit_sum : ∑ j ∈ Finset.range K, (x - j)⁻¹ = Ha x + S x := by
    have hU : Finset.range K = Finset.range a ∪ Finset.Ico a K := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hU, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have hval : Ring.choose x K * ∑ j ∈ Finset.range K, (x - j)⁻¹ -
      Ring.choose x a * ∑ j ∈ Finset.range a, (x - j)⁻¹ =
      Ring.choose x a * (R x * S x - (1 - R x) * Ha x) := by
    rw [chooseRatio_eq a K haK.le x, hsplit_sum]
    change Ring.choose x a * R x * (Ha x + S x) - Ring.choose x a * Ha x = _
    ring
  rw [hval]
  exact mul_neg_of_pos_of_neg hfa_pos (by linarith)

/-- For `2 ≤ a < K`, `x ↦ Ring.choose x K - Ring.choose x a` is strictly antitone on
`[K, K + a - 2]`. -/
theorem strictAntiOn_choose_real_sub_choose_real {a K : ℕ} (ha : 2 ≤ a) (haK : a < K) :
    StrictAntiOn (fun x : ℝ ↦ Ring.choose x K - Ring.choose x a)
      (Set.Icc (K : ℝ) ((K + a - 2 : ℕ) : ℝ)) := by
  change StrictAntiOn (chooseDiff K a) (Set.Icc (K : ℝ) ((K + a - 2 : ℕ) : ℝ))
  by_cases hlen : (K : ℝ) < ((K + a - 2 : ℕ) : ℝ)
  · let f' : ℝ → ℝ := fun y ↦
      Ring.choose y K * ∑ j ∈ Finset.range K, (y - j)⁻¹ -
        Ring.choose y a * ∑ j ∈ Finset.range a, (y - j)⁻¹
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc _ _)
      ((Ring.continuous_choose_real K).sub (Ring.continuous_choose_real a)).continuousOn
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have hxK : ((K - 1 : ℕ) : ℝ) < x :=
        (by exact_mod_cast (by omega : K - 1 < K) : ((K - 1 : ℕ) : ℝ) < K).trans hx.1
      have hxa : ((a - 1 : ℕ) : ℝ) < x :=
        (by exact_mod_cast (by omega : a - 1 < K - 1) :
          ((a - 1 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ)).trans hxK
      exact ((hasDerivAt_choose_real_of_gt hxK).sub
        (hasDerivAt_choose_real_of_gt hxa)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact chooseDiff_deriv_neg_on ha haK hx.1.le hx.2.le
  · intro x hx y hy _; exfalso
    exact hlen (lt_of_le_of_lt hx.1 (by linarith [hx.2, hy.2]) |>.trans_le hy.2)

private lemma pairInvSum_mono_step (m : ℕ) (hm : 2 ≤ m) {x : ℝ} (hx : (m : ℝ) < x) :
    ((m + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, ((x - i) * (x - j))⁻¹ ≤
      ((m - 1 : ℕ) : ℝ) *
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ioo i (m + 1), ((x - i) * (x - j))⁻¹ := by
  let c : ℕ → ℕ → ℝ := fun i j ↦ ((x - i) * (x - j))⁻¹
  have hsplit : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ioo i (m + 1), c i j =
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, c i j) + ∑ k ∈ Finset.range m, c k m := by
    have hIoo_m : Finset.Ioo m (m + 1) = ∅ := by ext j; simp
    rw [Finset.sum_range_succ, hIoo_m, Finset.sum_empty, add_zero]
    have hrow : ∀ i ∈ Finset.range m,
        ∑ j ∈ Finset.Ioo i (m + 1), c i j = (∑ j ∈ Finset.Ioo i m, c i j) + c i m := fun i hi ↦ by
      have him : i < m := Finset.mem_range.mp hi
      have hIoo : Finset.Ioo i (m + 1) = insert m (Finset.Ioo i m) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [hIoo, Finset.sum_insert (by simp), add_comm]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hbound : 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, c i j ≤
      ((m - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range m, c k m := by
    have hdiag : ((m - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range m, c k m =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, (c i m + c j m) := by
      have h1 : ∑ i ∈ Finset.range m, (#(Finset.Ioo i m) : ℝ) * c i m =
          ∑ k ∈ Finset.range m, ((m - 1 - k : ℕ) : ℝ) * c k m :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Nat.card_Ioo]; congr 2; omega
      have h2 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, c j m =
          ∑ k ∈ Finset.range m, (k : ℝ) * c k m := by
        rw [← Finset.sum_sigma (Finset.range m) (fun i ↦ Finset.Ioo i m) (fun p ↦ c p.2 m)]
        have hswap : ∑ p ∈ (Finset.range m).sigma (fun i ↦ Finset.Ioo i m), c p.2 m =
            ∑ p ∈ (Finset.range m).sigma (fun k ↦ Finset.range k), c p.1 m :=
          Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
            (fun p hp ↦ by
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp ⊢; omega)
            (fun p₁ _ p₂ _ h ↦ by
              obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
              exact Sigma.ext (by simpa using h2) (by simpa using h1))
            (fun q hq ↦ by
              simp only [Finset.mem_sigma, Finset.mem_range] at hq
              exact ⟨⟨q.2, q.1⟩,
                by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]; omega, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hswap, Finset.sum_sigma]
        exact Finset.sum_congr rfl fun k _ ↦ by
          change ∑ _ ∈ Finset.range k, c k m = (k : ℝ) * c k m
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_eq : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m, (c i m + c j m) =
          ∑ k ∈ Finset.range m, ((m - 1 : ℕ) : ℝ) * c k m := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < m := Finset.mem_range.mp hk
        rw [← add_mul]; congr 1; exact_mod_cast (by omega : m - 1 - k + k = m - 1)
      rw [hsum_eq, ← Finset.mul_sum]
    rw [hdiag, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_Ioo.mp hj).1
    have hjm : j < m := (Finset.mem_Ioo.mp hj).2
    have hxi : 0 < x - i := by
      have : (i : ℝ) < m := by exact_mod_cast Finset.mem_range.mp hi
      linarith
    have hxj : 0 < x - j := by
      have : (j : ℝ) < m := by exact_mod_cast hjm
      linarith
    have hxm : 0 < x - m := by linarith
    have hc1 : c i j ≤ c i m := inv_anti₀ (mul_pos hxi hxm)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast hjm.le) x) hxi.le)
    have hc2 : c i j ≤ c j m := inv_anti₀ (mul_pos hxj hxm) <| by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij.le
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm.le
      nlinarith
    dsimp only [c] at hc1 hc2 ⊢; linarith
  rw [hsplit, mul_add, show ((m + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 2 by
    exact_mod_cast (by omega : m + 1 = m - 1 + 2)]
  linarith

private lemma pairInvAvg_mono {a K : ℕ} (ha : 2 ≤ a) (haK : a ≤ K) {x : ℝ}
    (hx : ((K - 1 : ℕ) : ℝ) < x) :
    ((K * (K - 1) : ℕ) : ℝ) *
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹ ≤
      ((a * (a - 1) : ℕ) : ℝ) *
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((x - i) * (x - j))⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haK
  induction d with
  | zero => simp
  | succ d ih =>
    have hm2 : 2 ≤ a + d := by omega
    have hxm : ((a + d : ℕ) : ℝ) < x := by
      have : ((a + d : ℕ) : ℝ) ≤ ((a + (d + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a + d ≤ a + (d + 1) - 1)
      linarith
    have hxprev : ((a + d - 1 : ℕ) : ℝ) < x := by
      have : ((a + d - 1 : ℕ) : ℝ) < ((a + d : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a + d - 1 < a + d)
      exact this.trans hxm
    have ih' := ih (Nat.le_add_right a d) hxprev
    have hstep := pairInvSum_mono_step (a + d) hm2 hxm
    have hpos_m1 : (0 : ℝ) < ((a + d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + d - 1)
    have hpos_m2 : (0 : ℝ) < ((a + d + 1 : ℕ) : ℝ) := by positivity
    have hcomb : ((a + d - 1 : ℕ) : ℝ) * ((((a + d + 1) * (a + d) : ℕ) : ℝ) *
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹) ≤
        ((a + d - 1 : ℕ) : ℝ) * (((a * (a - 1) : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (a + d + 1),
            ∑ j ∈ Finset.Ioo i (a + d + 1), ((x - i) * (x - j))⁻¹) := by
      calc ((a + d - 1 : ℕ) : ℝ) * ((((a + d + 1) * (a + d) : ℕ) : ℝ) * _)
          = ((a + d + 1 : ℕ) : ℝ) * ((((a + d) * (a + d - 1) : ℕ) : ℝ) * _) := by
            push_cast; ring
        _ ≤ ((a + d + 1 : ℕ) : ℝ) * (((a * (a - 1) : ℕ) : ℝ) * _) :=
            mul_le_mul_of_nonneg_left ih' hpos_m2.le
        _ = ((a * (a - 1) : ℕ) : ℝ) * (((a + d + 1 : ℕ) : ℝ) * _) := by ring
        _ ≤ ((a * (a - 1) : ℕ) : ℝ) * (((a + d - 1 : ℕ) : ℝ) * _) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = _ := by ring
    simpa [Nat.add_assoc] using le_of_mul_le_mul_left hcomb hpos_m1

private lemma chooseDiff_secondDeriv_pos_on {a K : ℕ} (ha : 2 ≤ a) (haK : a < K)
    {x : ℝ} (hx1 : ((K + a - 2 : ℕ) : ℝ) < x) :
    0 < 2 * Ring.choose x K *
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((x - i) * (x - j))⁻¹ -
      2 * Ring.choose x a *
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹ := by
  have hxK_ge : ((K - 1 : ℕ) : ℝ) < x :=
    (by exact_mod_cast (by omega : K - 1 < K + a - 2) :
      ((K - 1 : ℕ) : ℝ) < ((K + a - 2 : ℕ) : ℝ)).trans hx1
  let R : ℝ := ∏ i ∈ Finset.Ico a K, (x - i) / (i + 1)
  have hR_gt : ((a * (a - 1) : ℕ) : ℝ) / ((K * (K - 1) : ℕ) : ℝ) < R := by
    have htop := chooseRatio_at_top ha haK
    have hcast_lhs : ((a * (a - 1) : ℕ) : ℝ) / ((K * (K - 1) : ℕ) : ℝ) =
        (a * (a - 1) : ℝ) / (K * (K - 1)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a),
        Nat.cast_sub (by omega : 1 ≤ K)]
      push_cast; rfl
    rw [hcast_lhs, ← htop]
    exact Finset.prod_lt_prod_of_nonempty₀
      (fun i hi ↦ div_pos (by
        have : (i : ℝ) < ((K + a - 2 : ℕ) : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Ico.mp hi).2; omega : i < K + a - 2)
        linarith) (by positivity))
      (fun _ _ ↦ div_lt_div_of_pos_right (sub_lt_sub_right hx1 _) (by positivity))
      ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, haK⟩⟩
  have hfa_pos : 0 < Ring.choose x a := Ring.choose_real_pos_of_sub_one_lt (by omega : 1 ≤ a) <| by
    have : ((a - 1 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a - 1 < K - 1)
    exact this.trans hxK_ge
  have hEa_pos : 0 < ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹ :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j hj ↦ by
      have hi' : (i : ℝ) < x := (by exact_mod_cast (by have := Finset.mem_Ioo.mp hj; omega :
        i < K - 1) : (i : ℝ) < ((K - 1 : ℕ) : ℝ)).trans hxK_ge
      have hj' : (j : ℝ) < x := (by exact_mod_cast (by have := Finset.mem_Ioo.mp hj; omega :
        j ≤ K - 1) : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ)).trans_lt hxK_ge
      positivity) ⟨0, Finset.mem_range.mpr (by omega), Finset.sum_pos (fun j hj ↦ by
        have hj' : (j : ℝ) < x := (by exact_mod_cast (by have := Finset.mem_Ioo.mp hj; omega :
          j ≤ K - 1) : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ)).trans_lt hxK_ge
        have hx0 : 0 < x - ((0 : ℕ) : ℝ) := by
          have : ((0 : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
          linarith
        positivity) ⟨1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩⟩
  have havg := pairInvAvg_mono ha haK.le hxK_ge
  have hKden : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K - 1)
  have haden : (0 : ℝ) < ((a * (a - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < a) (by omega : 0 < a - 1)
  have hR_mul : ((a * (a - 1) : ℕ) : ℝ) *
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹ <
      R * (((K * (K - 1) : ℕ) : ℝ) *
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹) := by
    have hlt := mul_lt_mul_of_pos_right hR_gt (mul_pos hKden hEa_pos)
    rwa [← mul_assoc, div_mul_cancel₀ _ hKden.ne'] at hlt
  have hEK_gt : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹ <
      R * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((x - i) * (x - j))⁻¹ := by
    have h1 : ((a * (a - 1) : ℕ) : ℝ) *
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹ <
        ((a * (a - 1) : ℕ) : ℝ) * (R *
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((x - i) * (x - j))⁻¹) := by
      calc _ < R * (((K * (K - 1) : ℕ) : ℝ) * _) := hR_mul
        _ ≤ R * (((a * (a - 1) : ℕ) : ℝ) * _) := mul_le_mul_of_nonneg_left havg
            (le_trans (div_nonneg haden.le hKden.le) hR_gt.le)
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left h1 haden.le
  rw [chooseRatio_eq a K haK.le x]
  change 0 < 2 * (Ring.choose x a * R) *
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((x - i) * (x - j))⁻¹ -
    2 * Ring.choose x a * ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹
  have hf : 2 * (Ring.choose x a * R) *
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((x - i) * (x - j))⁻¹ -
    2 * Ring.choose x a * ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹ =
    2 * Ring.choose x a * (R * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((x - i) * (x - j))⁻¹ -
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((x - i) * (x - j))⁻¹) := by ring
  rw [hf]; exact mul_pos (by positivity) (sub_pos.mpr hEK_gt)

private lemma chooseDiff_eq_at_top {a K : ℕ} (ha : 1 ≤ a) (haK : a ≤ K) :
    chooseDiff K a ((K + a - 2 : ℕ) : ℝ) = chooseDiff K a ((K + a - 1 : ℕ) : ℝ) := by
  rw [chooseDiff, chooseDiff, Ring.choose_natCast, Ring.choose_natCast,
    Ring.choose_natCast, Ring.choose_natCast]
  by_cases ha2 : 2 ≤ a
  · rw [← Nat.choose_symm (by omega : K ≤ K + a - 2), show K + a - 2 - K = a - 2 by omega,
      ← Nat.choose_symm (by omega : K ≤ K + a - 1), show K + a - 1 - K = a - 1 by omega]
    have hp1 := Nat.choose_succ_succ (K + a - 2) (a - 2)
    have hp2 := Nat.choose_succ_succ (K + a - 2) (a - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show K + a - 2 + 1 = K + a - 1 by omega,
      show a - 2 + 1 = a - 1 by omega] at hp1
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show K + a - 2 + 1 = K + a - 1 by omega,
      show a - 1 + 1 = a by omega] at hp2
    have hnat : (K + a - 1).choose (a - 1) + (K + a - 2).choose a =
        (K + a - 2).choose (a - 2) + (K + a - 1).choose a := by omega
    have hcast : ((K + a - 1).choose (a - 1) : ℝ) + ((K + a - 2).choose a : ℝ) =
        ((K + a - 2).choose (a - 2) : ℝ) + ((K + a - 1).choose a : ℝ) := by exact_mod_cast hnat
    linarith
  · have : a = 1 := by omega
    subst this
    rw [show K + 1 - 2 = K - 1 by omega, show K + 1 - 1 = K by omega,
      Nat.choose_eq_zero_of_lt (by omega : K - 1 < K), Nat.choose_self, Nat.choose_one_right,
      Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast; ring

private lemma chooseDiff_lt_on_top_Ioo {a K : ℕ} (ha : 2 ≤ a) (haK : a < K)
    {x : ℝ} (hx1 : ((K + a - 2 : ℕ) : ℝ) < x) (hx2 : x < ((K + a - 1 : ℕ) : ℝ)) :
    chooseDiff K a x < chooseDiff K a ((K + a - 2 : ℕ) : ℝ) := by
  let c : ℝ := ((K + a - 2 : ℕ) : ℝ)
  let d : ℝ := ((K + a - 1 : ℕ) : ℝ)
  let f' : ℝ → ℝ := fun y ↦
    Ring.choose y K * ∑ j ∈ Finset.range K, (y - j)⁻¹ -
      Ring.choose y a * ∑ j ∈ Finset.range a, (y - j)⁻¹
  let f'' : ℝ → ℝ := fun y ↦
    2 * Ring.choose y K * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ioo i K, ((y - i) * (y - j))⁻¹ -
      2 * Ring.choose y a * ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ioo i a, ((y - i) * (y - j))⁻¹
  have hc_lt : ((K - 1 : ℕ) : ℝ) < c := by
    dsimp only [c]; exact_mod_cast (by omega : K - 1 < K + a - 2)
  have hf_deriv : ∀ y ∈ Set.Ioo c d, HasDerivAt (chooseDiff K a) (f' y) y := fun y hy ↦ by
    have hyK : ((K - 1 : ℕ) : ℝ) < y := hc_lt.trans hy.1
    have hya : ((a - 1 : ℕ) : ℝ) < y :=
      (by exact_mod_cast (by omega : a - 1 < K - 1) :
        ((a - 1 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ)).trans hyK
    exact (hasDerivAt_choose_real_of_gt hyK).sub (hasDerivAt_choose_real_of_gt hya)
  have hf'_mono : StrictMonoOn f' (Set.Ioo c d) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f'')
      (convex_Ioo c d) ?_ (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · refine ContinuousOn.sub ?_ ?_
      · exact (Ring.continuous_choose_real K).continuousOn.mul
          (continuousOn_finsetSum _ fun j hj ↦ ContinuousOn.inv₀
            (continuousOn_id.sub continuousOn_const) fun y hy ↦ by
              have hyK : ((K - 1 : ℕ) : ℝ) < y := hc_lt.trans hy.1
              have hjK : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
              linarith)
      · exact (Ring.continuous_choose_real a).continuousOn.mul
          (continuousOn_finsetSum _ fun j hj ↦ ContinuousOn.inv₀
            (continuousOn_id.sub continuousOn_const) fun y hy ↦ by
              have hyK : ((K - 1 : ℕ) : ℝ) < y := hc_lt.trans hy.1
              have hja : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ K - 1)
              linarith)
    · rw [interior_Ioo] at hy
      have hyK : ((K - 1 : ℕ) : ℝ) < y := hc_lt.trans hy.1
      have hya : ((a - 1 : ℕ) : ℝ) < y :=
        (by exact_mod_cast (by omega : a - 1 < K - 1) :
          ((a - 1 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ)).trans hyK
      dsimp only [f', f'']
      exact ((hasDerivAt_sum_inv_choose_real hyK).sub
        (hasDerivAt_sum_inv_choose_real hya)).hasDerivWithinAt
    · rw [interior_Ioo] at hy
      dsimp only [f'']
      exact chooseDiff_secondDeriv_pos_on ha haK hy.1
  have hderiv_eq : ∀ y ∈ interior (Set.Icc c d), deriv (chooseDiff K a) y = f' y := fun y hy ↦ by
    rw [interior_Icc] at hy; exact (hf_deriv y hy).deriv
  have hsc : StrictConvexOn ℝ (Set.Icc c d) (chooseDiff K a) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc c d)
      ((Ring.continuous_choose_real K).sub (Ring.continuous_choose_real a)).continuousOn ?_
    rw [interior_Icc]; exact hf'_mono.congr fun y hy ↦ (hderiv_eq y (by rwa [interior_Icc])).symm
  have heq : chooseDiff K a c = chooseDiff K a d := chooseDiff_eq_at_top (by omega : 1 ≤ a) haK.le
  have hcd : c < d := by
    dsimp only [c, d]; exact_mod_cast (by omega : K + a - 2 < K + a - 1)
  let t : ℝ := (x - c) / (d - c)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hx1) (sub_pos.mpr hcd)
  have ht1 : 0 < 1 - t := by
    have : t < 1 := (div_lt_one (sub_pos.mpr hcd)).mpr (sub_lt_sub_right hx2 c); linarith
  have hcomb : (1 - t) • c + t • d = x := by
    dsimp only [t, smul_eq_mul]; field_simp [(sub_pos.mpr hcd).ne']; ring
  have hcv := hsc.2 (Set.left_mem_Icc.mpr hcd.le) (Set.right_mem_Icc.mpr hcd.le) hcd.ne ht1 ht0
    (by ring)
  rw [hcomb, ← heq, smul_eq_mul, smul_eq_mul] at hcv
  linarith

/-- For `2 ≤ a < K` and `K ≤ u ≤ K + a - 2`, `u ≤ z ≤ K + a - 1`,
`Ring.choose z K - Ring.choose z a ≤ Ring.choose u K - Ring.choose u a`. -/
theorem choose_real_sub_choose_real_le_of_mem_Icc {a K : ℕ} (ha : 2 ≤ a) (haK : a < K)
    {u z : ℝ} (hu : (K : ℝ) ≤ u) (hu_top : u ≤ ((K + a - 2 : ℕ) : ℝ))
    (huz : u ≤ z) (hz : z ≤ ((K + a - 1 : ℕ) : ℝ)) :
    Ring.choose z K - Ring.choose z a ≤ Ring.choose u K - Ring.choose u a := by
  change chooseDiff K a z ≤ chooseDiff K a u
  let t : ℝ := ((K + a - 2 : ℕ) : ℝ)
  have htK : (K : ℝ) ≤ t := by
    dsimp only [t]; exact_mod_cast (by omega : K ≤ K + a - 2)
  by_cases hz_le : z ≤ t
  · rcases eq_or_lt_of_le huz with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_choose_real_sub_choose_real ha haK ⟨hu, hu_top⟩
        ⟨hu.trans hlt.le, hz_le⟩ hlt).le
  · have htz : t < z := lt_of_not_ge hz_le
    have hz_bound : chooseDiff K a z ≤ chooseDiff K a t := by
      rcases eq_or_lt_of_le hz with rfl | hz_lt
      · exact (chooseDiff_eq_at_top (by omega : 1 ≤ a) haK.le).symm.le
      · exact (chooseDiff_lt_on_top_Ioo ha haK htz hz_lt).le
    have hu_bound : chooseDiff K a t ≤ chooseDiff K a u := by
      rcases eq_or_lt_of_le hu_top with rfl | hu_lt
      · exact le_rfl
      · exact (strictAntiOn_choose_real_sub_choose_real ha haK ⟨hu, hu_top⟩ ⟨htK, le_rfl⟩ hu_lt).le
    exact hz_bound.trans hu_bound

private lemma chooseDiff_lt_of_nat_lt {a K : ℕ} (ha : 1 ≤ a) (haK : a < K)
    {M : ℕ} (hMK : K ≤ M) (hMmax : M ≤ K + a - 1)
    {z : ℝ} (hz1 : (M : ℝ) < z) (hz2 : z ≤ ((K + a - 1 : ℕ) : ℝ))
    (hnot : ¬ (M = K + a - 2 ∧ z = ((K + a - 1 : ℕ) : ℝ))) :
    chooseDiff K a z < chooseDiff K a (M : ℝ) := by
  have hM_lt_top : M < K + a - 1 := by
    by_contra hge
    have hMeq : (M : ℝ) = ((K + a - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show M = K + a - 1 by omega)
    linarith
  have ha2 : 2 ≤ a := by omega
  have hM_le_t : (M : ℝ) ≤ ((K + a - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show M ≤ K + a - 2 by omega)
  let t : ℝ := ((K + a - 2 : ℕ) : ℝ)
  have htK : (K : ℝ) ≤ t := by
    dsimp only [t]; exact_mod_cast (by omega : K ≤ K + a - 2)
  by_cases hz_le : z ≤ t
  · exact strictAntiOn_choose_real_sub_choose_real ha2 haK ⟨by exact_mod_cast hMK, hM_le_t⟩
      ⟨(by exact_mod_cast hMK : (K : ℝ) ≤ M).trans hz1.le, hz_le⟩ hz1
  · have htz : t < z := lt_of_not_ge hz_le
    rcases eq_or_lt_of_le hz2 with rfl | hz_lt
    · have hM_lt : (M : ℝ) < t := by
        dsimp only [t]
        exact_mod_cast (by by_contra hge; exact hnot ⟨by omega, rfl⟩ : M < K + a - 2)
      rw [← chooseDiff_eq_at_top ha haK.le]
      exact strictAntiOn_choose_real_sub_choose_real ha2 haK
        ⟨by exact_mod_cast hMK, hM_le_t⟩ ⟨htK, le_rfl⟩ hM_lt
    · have hz_lt_t : chooseDiff K a z < chooseDiff K a t :=
        chooseDiff_lt_on_top_Ioo ha2 haK htz hz_lt
      have ht_le_M : chooseDiff K a t ≤ chooseDiff K a (M : ℝ) := by
        rcases eq_or_lt_of_le hM_le_t with hMeq | hMlt
        · rw [hMeq]
        · exact (strictAntiOn_choose_real_sub_choose_real ha2 haK ⟨by exact_mod_cast hMK, hM_le_t⟩
            ⟨htK, le_rfl⟩ hMlt).le
      exact hz_lt_t.trans_le ht_le_M

private lemma chooseDiff_le_of_nat_le {a K : ℕ} (ha : 1 ≤ a) (haK : a < K)
    {M : ℕ} (hMK : K ≤ M) (hMmax : M ≤ K + a - 1)
    {z : ℝ} (hz1 : (M : ℝ) ≤ z) (hz2 : z ≤ ((K + a - 1 : ℕ) : ℝ)) :
    chooseDiff K a z ≤ chooseDiff K a (M : ℝ) := by
  rcases eq_or_lt_of_le hz1 with rfl | hlt
  · exact le_rfl
  · by_cases hnot : M = K + a - 2 ∧ z = ((K + a - 1 : ℕ) : ℝ)
    · rw [hnot.1, hnot.2, chooseDiff_eq_at_top ha haK.le]
    · exact (chooseDiff_lt_of_nat_lt ha haK hMK hMmax hlt hz2 hnot).le

end CrossIntersectingHelpers

/-! ### 3. Kupavskii–Zakharov cross-intersecting theorems -/

section CrossIntersecting

variable {α : Type*} [DecidableEq α]

/-- **Unconditional biregular-bipartite cross-intersecting sum bound (`b ≤ a`)**: for any
cross-intersecting families `𝒜 ⊆ Y.powersetCard a` and `ℬ ⊆ Y.powersetCard b` with `b ≤ a` and
`a + b ≤ #Y`, `#𝒜 + #ℬ ≤ (#Y).choose a` (with no upper bound on `#ℬ`, covering `b = a`, `b = 0`,
and `a + b = #Y`). -/
theorem card_add_card_le_choose_of_crossIntersecting_le_left {Y : Finset α} {a b : ℕ}
    (hba : b ≤ a) (hab : a + b ≤ #Y)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    #𝒜 + #ℬ ≤ (#Y).choose a := by
  let 𝒜c := Y.powersetCard a \ 𝒜
  let P := (𝒜c ×ˢ ℬ).filter (fun p ↦ Disjoint p.1 p.2)
  have hP_left : #P = #ℬ * (#Y - b).choose a := by
    rw [Finset.card_filter, Finset.sum_product_right]
    calc ∑ B ∈ ℬ, ∑ A ∈ 𝒜c, (if Disjoint A B then 1 else 0)
        = ∑ B ∈ ℬ, #((Y \ B).powersetCard a) := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [← Finset.card_filter]
          congr 1; ext A
          simp only [mem_filter, mem_sdiff, mem_powersetCard, subset_sdiff, 𝒜c]
          constructor
          · rintro ⟨⟨⟨hAY, hAc⟩, _⟩, hdisj⟩
            exact ⟨⟨hAY, hdisj⟩, hAc⟩
          · rintro ⟨⟨hAY, hdisj⟩, hAc⟩
            exact ⟨⟨⟨hAY, hAc⟩, fun hA ↦ hcross hA hB hdisj⟩, hdisj⟩
      _ = ∑ _ ∈ ℬ, (#Y - b).choose a := Finset.sum_congr rfl fun B hB ↦ by
          obtain ⟨hBY, hBc⟩ := mem_powersetCard.mp (hℬ hB)
          rw [card_powersetCard, card_sdiff_of_subset hBY, hBc]
      _ = #ℬ * (#Y - b).choose a := by rw [Finset.sum_const, smul_eq_mul]
  have hP_right : #P ≤ ((#Y).choose a - #𝒜) * (#Y - a).choose b := by
    rw [Finset.card_filter, Finset.sum_product]
    calc ∑ A ∈ 𝒜c, ∑ B ∈ ℬ, (if Disjoint A B then 1 else 0)
        ≤ ∑ _ ∈ 𝒜c, (#Y - a).choose b := by
          refine Finset.sum_le_sum fun A hA ↦ ?_
          obtain ⟨hAY, hAc⟩ := mem_powersetCard.mp (mem_sdiff.mp hA).1
          rw [← Finset.card_filter]
          calc #{B ∈ ℬ | Disjoint A B}
              ≤ #((Y \ A).powersetCard b) := card_le_card fun B hB ↦ by
                obtain ⟨hBℬ, hdisj⟩ := mem_filter.mp hB
                obtain ⟨hBY, hBc⟩ := mem_powersetCard.mp (hℬ hBℬ)
                exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hBY, hdisj.symm⟩, hBc⟩
            _ = (#Y - a).choose b := by rw [card_powersetCard, card_sdiff_of_subset hAY, hAc]
      _ = ((#Y).choose a - #𝒜) * (#Y - a).choose b := by
          rw [Finset.sum_const, smul_eq_mul, card_sdiff_of_subset h𝒜, card_powersetCard]
  have hmul_eq : (#Y).choose a * (#Y - a).choose b = (#Y).choose b * (#Y - b).choose a := by
    have h1 := Nat.choose_mul (n := #Y) (k := #Y - a) (s := b) (by omega)
    rwa [Nat.choose_symm (by omega : a ≤ #Y), show #Y - a - b = #Y - b - a by omega,
      Nat.choose_symm (by omega : a ≤ #Y - b)] at h1
  have hchoose_le : (#Y).choose b ≤ (#Y).choose a := choose_le_choose_of_add_le hba (by omega)
  have hstep_le : (#Y - a).choose b ≤ (#Y - b).choose a := by
    have hpos : 0 < (#Y).choose a := Nat.choose_pos (by omega)
    exact Nat.le_of_mul_le_mul_left
      (hmul_eq.trans_le (Nat.mul_le_mul_right _ hchoose_le)) hpos
  have hprod_le : #ℬ * (#Y - b).choose a ≤ ((#Y).choose a - #𝒜) * (#Y - b).choose a :=
    hP_left.symm.trans_le (hP_right.trans (Nat.mul_le_mul_left _ hstep_le))
  have hcancel : #ℬ ≤ (#Y).choose a - #𝒜 :=
    Nat.le_of_mul_le_mul_right hprod_le (Nat.choose_pos (by omega : a ≤ #Y - b))
  have h𝒜_le : #𝒜 ≤ (#Y).choose a := by simpa [card_powersetCard] using card_le_card h𝒜
  omega

/-- **Kupavskii–Zakharov cross-intersecting theorem (`b ≤ a` case)**: for cross-intersecting
families `𝒜 ⊆ Y.powersetCard a` and `ℬ ⊆ Y.powersetCard b` with `1 ≤ b`, `b ≤ a`, and
`a + b < #Y`, `#𝒜 + #ℬ ≤ (#Y).choose a`, with strict inequality whenever `ℬ.Nonempty` and
(`b < a` or `𝒜.Nonempty` or `#ℬ < (#Y).choose a`). -/
theorem card_add_card_le_choose_of_crossIntersecting_le {Y : Finset α} {a b : ℕ}
    (hb : 1 ≤ b) (hba : b ≤ a) (hab : a + b < #Y)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    #𝒜 + #ℬ ≤ (#Y).choose a ∧
      (ℬ.Nonempty → (b < a ∨ 𝒜.Nonempty ∨ #ℬ < (#Y).choose a) →
        #𝒜 + #ℬ < (#Y).choose a) := by
  have ha : 1 ≤ a := hb.trans hba
  have hK_gt : a < #Y - b := by omega
  rcases ℬ.eq_empty_or_nonempty with rfl | hℬne
  · refine ⟨?_, fun h _ ↦ by simp at h⟩
    calc #𝒜 + #(∅ : Finset (Finset α)) = #𝒜 := by simp
      _ ≤ #(Y.powersetCard a) := card_le_card h𝒜
      _ = (#Y).choose a := card_powersetCard a Y
  · have hℬ_pos : (0 : ℝ) < (#ℬ : ℝ) := by exact_mod_cast hℬne.card_pos
    have hℬ_le : #ℬ ≤ (#Y).choose b := by simpa [card_powersetCard] using card_le_card hℬ
    obtain ⟨x, hx_ge, hx_eq⟩ := Ring.exists_choose_real_eq (r := #Y - b) (by omega) hℬ_pos.le
    have hx_ge_K : ((#Y - b : ℕ) : ℝ) ≤ x := by
      by_contra hlt
      have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ #Y - b) hx_ge
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : #Y - b - 1 ≤ #Y - b))) (lt_of_not_ge hlt)
      dsimp only at h1
      rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, hx_eq] at h1
      have : (1 : ℝ) ≤ #ℬ := by exact_mod_cast hℬne.card_pos
      linarith
    have hx_le : x ≤ (#Y : ℝ) := by
      by_contra hlt
      have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ #Y - b)
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : #Y - b - 1 ≤ #Y))) hx_ge (lt_of_not_ge hlt)
      dsimp only at h1
      have hsym : (#Y).choose (#Y - b) = (#Y).choose b := by
        rw [← Nat.choose_symm (by omega : #Y - b ≤ #Y), show #Y - (#Y - b) = b by omega]
      rw [Ring.choose_natCast, hsym, hx_eq] at h1
      have : (#ℬ : ℝ) ≤ ((#Y).choose b : ℝ) := by exact_mod_cast hℬ_le
      linarith
    have hlov := lovasz_crossIntersecting_of_le ha hab h𝒜 hℬ hcross hx_ge_K hx_eq
    have hle_diff := choose_real_le_choose_real_of_top hK_gt
      (by omega : #Y ≤ #Y - b + a) hx_ge hx_le
    have hle_nat : #𝒜 + #ℬ ≤ (#Y).choose a := by
      have : (#𝒜 : ℝ) + (#ℬ : ℝ) ≤ ((#Y).choose a : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨hle_nat, fun _ hcond ↦ ?_⟩
    rcases lt_or_eq_of_le hx_le with hx_lt | rfl
    · have hlt_diff := choose_real_lt_choose_real_of_lt_add ha hK_gt hx_ge
        (hx_lt.trans_le (by exact_mod_cast (by omega : #Y ≤ #Y - b + a)))
      have : (#𝒜 : ℝ) + (#ℬ : ℝ) < ((#Y).choose a : ℝ) := by linarith
      exact_mod_cast this
    · have hx_eq_nat : #ℬ = (#Y).choose b := by
        have hsymm : (#Y).choose (#Y - b) = (#Y).choose b := by
          rw [← Nat.choose_symm (by omega : #Y - b ≤ #Y), show #Y - (#Y - b) = b by omega]
        exact_mod_cast (by rw [← hx_eq, Ring.choose_natCast, hsymm] :
          (#ℬ : ℝ) = ((#Y).choose b : ℝ))
      rcases hcond with hba_lt | h𝒜ne | hℬlt
      · have hlt_diff := choose_real_lt_choose_real_of_lt_add ha hK_gt hx_ge
          (by exact_mod_cast (by omega : #Y < #Y - b + a))
        have : (#𝒜 : ℝ) + (#ℬ : ℝ) < ((#Y).choose a : ℝ) := by linarith
        exact_mod_cast this
      · obtain ⟨A, hA⟩ := h𝒜ne
        have hAY : A ⊆ Y := (mem_powersetCard.mp (h𝒜 hA)).1
        have hAcard : #A = a := (mem_powersetCard.mp (h𝒜 hA)).2
        have hb_le_diff : b ≤ #(Y \ A) := by rw [card_sdiff_of_subset hAY, hAcard]; omega
        obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hb_le_diff
        have hℬ_eq : ℬ = Y.powersetCard b :=
          eq_of_subset_of_card_le hℬ (by rw [card_powersetCard]; exact hx_eq_nat.ge)
        have hBmem : B ∈ ℬ := hℬ_eq ▸ mem_powersetCard.mpr ⟨hBsub.trans sdiff_subset, hBcard⟩
        exact absurd (hcross hA hBmem (disjoint_sdiff_self_right.mono_right hBsub)) id
      · rcases eq_or_lt_of_le hba with rfl | hba_lt
        · omega
        · have hlt_diff := choose_real_lt_choose_real_of_lt_add ha hK_gt hx_ge
            (by exact_mod_cast (by omega : #Y < #Y - b + a))
          have : (#𝒜 : ℝ) + (#ℬ : ℝ) < ((#Y).choose a : ℝ) := by linarith
          exact_mod_cast this

/-- **Kupavskii–Zakharov intermediate cross-intersecting theorem (`1 ≤ a, b`)**:
if `1 ≤ a`, `1 ≤ b`, `a + b < #Y`, `b + 1 ≤ a + j`, `j ≤ b`, and cross-intersecting
families `𝒜 ⊆ Y.powersetCard a` and `ℬ ⊆ Y.powersetCard b` satisfy
`(#Y - j).choose (b - j) ≤ #ℬ` and (when `a ≤ b`) `#ℬ ≤ (#Y - (b + 1 - a)).choose (a - 1)`, then
`#𝒜 + #ℬ ≤ (#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j)`, with strict inequality
whenever `(#Y - j).choose (b - j) < #ℬ` and
`¬ (j + a = b + 2 ∧ #ℬ = (#Y + a - b - 1).choose (a - 1))`. -/
theorem card_add_card_le_choose_sub_add_of_crossIntersecting {Y : Finset α} {a b j : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < #Y)
    (hj1 : b + 1 ≤ a + j) (hj2 : j ≤ b)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ)
    (hℬ_lo : (#Y - j).choose (b - j) ≤ #ℬ)
    (hℬ_hi : a ≤ b → #ℬ ≤ (#Y - (b + 1 - a)).choose (a - 1)) :
    #𝒜 + #ℬ ≤ (#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j) ∧
      ((#Y - j).choose (b - j) < #ℬ →
        ¬ (j + a = b + 2 ∧ #ℬ = (#Y + a - b - 1).choose (a - 1)) →
        #𝒜 + #ℬ < (#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j)) := by
  set K := #Y - b
  have hK_gt : a < K := by omega
  have hsymm_lo : (#Y - j).choose (b - j) = (#Y - j).choose K := by
    rw [← Nat.choose_symm (by omega : K ≤ #Y - j)]; congr 1; omega
  have hsymm_hi : (#Y + a - b - 1).choose (a - 1) = (K + a - 1).choose K := by
    rw [show #Y + a - b - 1 = K + a - 1 by omega,
      ← Nat.choose_symm (by omega : K ≤ K + a - 1)]
    congr 1; omega
  have hℬ_hi' : #ℬ ≤ (#Y + a - b - 1).choose (a - 1) := by
    by_cases hab_le : a ≤ b
    · simpa [show #Y - (b + 1 - a) = #Y + a - b - 1 by omega] using hℬ_hi hab_le
    · have hℬ_le : #ℬ ≤ (#Y).choose b := by simpa [card_powersetCard] using card_le_card hℬ
      have hsym : (#Y).choose b = (#Y).choose K := by
        rw [← Nat.choose_symm (by omega : K ≤ #Y), show #Y - K = b by omega]
      rw [hsymm_hi]
      exact hℬ_le.trans (hsym ▸ Nat.choose_le_choose K (by omega : #Y ≤ K + a - 1))
  have hℬ_pos : (0 : ℝ) < (#ℬ : ℝ) := by
    exact_mod_cast (Nat.choose_pos (by omega : b - j ≤ #Y - j)).trans_le hℬ_lo
  obtain ⟨x, hx_ge, hx_eq⟩ := Ring.exists_choose_real_eq (r := K) (by omega : 1 ≤ K) hℬ_pos.le
  have hx_ge_M : ((#Y - j : ℕ) : ℝ) ≤ x := by
    by_contra hlt
    have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ K) hx_ge
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : K - 1 ≤ #Y - j))) (lt_of_not_ge hlt)
    dsimp only at h1; rw [Ring.choose_natCast, ← hsymm_lo, hx_eq] at h1
    have : ((#Y - j).choose (b - j) : ℝ) ≤ #ℬ := by exact_mod_cast hℬ_lo
    linarith
  have hx_le_top : x ≤ ((K + a - 1 : ℕ) : ℝ) := by
    by_contra hlt
    have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ K)
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : K - 1 ≤ K + a - 1))) hx_ge (lt_of_not_ge hlt)
    dsimp only at h1; rw [Ring.choose_natCast, ← hsymm_hi, hx_eq] at h1
    have : (#ℬ : ℝ) ≤ ((#Y + a - b - 1).choose (a - 1) : ℝ) := by exact_mod_cast hℬ_hi'
    linarith
  have hx_ge_K : (K : ℝ) ≤ x :=
    (by exact_mod_cast (show K ≤ #Y - j by omega) : (K : ℝ) ≤ (#Y - j : ℕ)).trans hx_ge_M
  have hlov := lovasz_crossIntersecting_of_le ha hab h𝒜 hℬ hcross hx_ge_K hx_eq
  have hdiff_le := chooseDiff_le_of_nat_le ha hK_gt (by omega : K ≤ #Y - j)
    (by omega : #Y - j ≤ K + a - 1) hx_ge_M hx_le_top
  have hsub_le : (#Y - j).choose a ≤ (#Y).choose a := Nat.choose_le_choose a (Nat.sub_le #Y j)
  have hreal_bound : (#𝒜 : ℝ) + (#ℬ : ℝ) ≤
      ((#Y).choose a : ℝ) - ((#Y - j).choose a : ℝ) + ((#Y - j).choose (b - j) : ℝ) := by
    dsimp only [chooseDiff] at hdiff_le
    rw [Ring.choose_natCast, Ring.choose_natCast, ← hsymm_lo] at hdiff_le
    linarith
  have hnat_bound : #𝒜 + #ℬ ≤ (#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j) := by
    have hcast : ((#𝒜 + #ℬ : ℕ) : ℝ) ≤
        (((#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hsub_le]; exact hreal_bound
    exact_mod_cast hcast
  refine ⟨hnat_bound, fun hℬ_gt hnot ↦ ?_⟩
  have hx_gt_M : ((#Y - j : ℕ) : ℝ) < x := by
    rcases eq_or_lt_of_le hx_ge_M with heq | hlt
    · exfalso
      have : #ℬ = (#Y - j).choose (b - j) := by
        exact_mod_cast (by rw [← hx_eq, ← heq, Ring.choose_natCast, ← hsymm_lo] :
          (#ℬ : ℝ) = ((#Y - j).choose (b - j) : ℝ))
      omega
    · exact hlt
  have hnot' : ¬ (#Y - j = K + a - 2 ∧ x = ((K + a - 1 : ℕ) : ℝ)) := by
    rintro ⟨hM_eq, hx_top⟩; apply hnot; refine ⟨by omega, ?_⟩
    exact_mod_cast (by rw [← hx_eq, hx_top, Ring.choose_natCast, ← hsymm_hi] :
      (#ℬ : ℝ) = ((#Y + a - b - 1).choose (a - 1) : ℝ))
  have hdiff_lt := chooseDiff_lt_of_nat_lt ha hK_gt (by omega : K ≤ #Y - j)
    (by omega : #Y - j ≤ K + a - 1) hx_gt_M hx_le_top hnot'
  have hreal_lt : (#𝒜 : ℝ) + (#ℬ : ℝ) <
      ((#Y).choose a : ℝ) - ((#Y - j).choose a : ℝ) + ((#Y - j).choose (b - j) : ℝ) := by
    dsimp only [chooseDiff] at hdiff_lt
    rw [Ring.choose_natCast, Ring.choose_natCast, ← hsymm_lo] at hdiff_lt
    linarith
  have hcast : ((#𝒜 + #ℬ : ℕ) : ℝ) <
      (((#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hsub_le]; exact hreal_lt
  exact_mod_cast hcast

/-- **Kupavskii–Zakharov cross-intersecting theorem (`1 ≤ a, b`)**:
if `1 ≤ a`, `1 ≤ b`, `a + b < #Y`, `𝒜 ⊆ Y.powersetCard a`, `ℬ ⊆ Y.powersetCard b` are
cross-intersecting, and `a ≤ b → #ℬ ≤ (#Y - (b + 1 - a)).choose (a - 1)`, then
`#𝒜 + #ℬ ≤ (#Y).choose a`, with strict inequality whenever `ℬ.Nonempty`. -/
theorem card_add_card_le_choose_of_crossIntersecting {Y : Finset α} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < #Y)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ)
    (hhi : a ≤ b → #ℬ ≤ (#Y - (b + 1 - a)).choose (a - 1)) :
    #𝒜 + #ℬ ≤ (#Y).choose a ∧ (ℬ.Nonempty → #𝒜 + #ℬ < (#Y).choose a) := by
  by_cases hba : b ≤ a
  · have h := card_add_card_le_choose_of_crossIntersecting_le hb hba hab h𝒜 hℬ hcross
    refine ⟨h.1, fun hℬne ↦ h.2 hℬne ?_⟩
    rcases lt_or_eq_of_le hba with hlt | rfl
    · exact Or.inl hlt
    · by_cases h𝒜ne : 𝒜.Nonempty
      · exact Or.inr (Or.inl h𝒜ne)
      · have hle : #ℬ ≤ (#Y - 1).choose (b - 1) := by simpa [Nat.sub_self] using hhi le_rfl
        have hlt_all : (#Y - 1).choose (b - 1) < (#Y).choose b := by
          have hps := Nat.choose_succ_succ (#Y - 1) (b - 1)
          rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega : 1 ≤ #Y), Nat.sub_add_cancel hb] at hps
          have hpos : 0 < (#Y - 1).choose b := Nat.choose_pos (by omega)
          omega
        exact Or.inr (Or.inr (hle.trans_lt hlt_all))
  · have hab_le : a ≤ b := Nat.le_of_not_ge hba
    rcases ℬ.eq_empty_or_nonempty with rfl | hℬne
    · refine ⟨?_, fun h ↦ by simp at h⟩
      calc #𝒜 + #(∅ : Finset (Finset α)) = #𝒜 := by simp
        _ ≤ #(Y.powersetCard a) := card_le_card h𝒜
        _ = (#Y).choose a := card_powersetCard a Y
    · have hmain := card_add_card_le_choose_sub_add_of_crossIntersecting ha hb hab
        (j := b) (by omega) le_rfl h𝒜 hℬ hcross
        (by simpa [Nat.sub_self] using hℬne.card_pos) hhi
      have hle_sub : (#Y - b).choose a ≤ (#Y).choose a :=
        Nat.choose_le_choose a (Nat.sub_le #Y b)
      have hone : (#Y - b).choose (b - b) = 1 := by simp
      rw [hone] at hmain
      have h2 : a + 1 ≤ (#Y - b).choose a := by
        calc a + 1 = (a + 1).choose a := by simp
          _ ≤ (#Y - b).choose a := Nat.choose_le_choose a (by omega)
      exact ⟨by omega, fun _ ↦ by omega⟩

/-- Boundary case `b = 0` of the Kupavskii–Zakharov cross-intersecting theorem: if `a < #Y`,
`𝒜 ⊆ Y.powersetCard a`, and `ℬ ⊆ Y.powersetCard 0` are cross-intersecting, then
`#𝒜 + #ℬ ≤ (#Y).choose a`, with strict inequality when `ℬ.Nonempty` and `1 ≤ a`. -/
theorem card_add_card_le_choose_of_crossIntersecting_zero_right {Y : Finset α} {a : ℕ}
    (haY : a + 0 < #Y) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard 0)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    #𝒜 + #ℬ ≤ (#Y).choose a ∧ (ℬ.Nonempty → 1 ≤ a → #𝒜 + #ℬ < (#Y).choose a) := by
  rcases ℬ.eq_empty_or_nonempty with rfl | hℬne
  · refine ⟨?_, fun h _ ↦ by simp at h⟩
    calc #𝒜 + #(∅ : Finset (Finset α)) = #𝒜 := by simp
      _ ≤ #(Y.powersetCard a) := card_le_card h𝒜
      _ = (#Y).choose a := card_powersetCard a Y
  · have hℬ_eq : ℬ = {∅} := by
      have hsub : ℬ ⊆ {∅} := by simpa [powersetCard_zero] using hℬ
      exact eq_of_subset_of_card_le hsub (by simpa using hℬne.card_pos)
    have h𝒜_eq : 𝒜 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      exact hcross hA (hℬ_eq ▸ mem_singleton_self ∅) (disjoint_empty_right A)
    have ha_pos : 1 ≤ (#Y).choose a := Nat.choose_pos (by omega)
    rw [h𝒜_eq, hℬ_eq, card_empty, card_singleton, zero_add]
    refine ⟨ha_pos, fun _ ha1 ↦ ?_⟩
    have h2 : a + 1 ≤ (#Y).choose a := by
      calc a + 1 = (a + 1).choose a := by simp
        _ ≤ (#Y).choose a := Nat.choose_le_choose a (by omega)
    omega

section Univ

variable [Fintype α]

/-- `Finset.univ` specialization of
`Finset.card_add_card_le_choose_of_crossIntersecting_le_left`. -/
theorem card_add_card_le_choose_of_crossIntersecting_le_left_univ {a b : ℕ}
    (hba : b ≤ a) (hab : a + b ≤ Fintype.card α)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized a)
    (hℬ : (ℬ : Set (Finset α)).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    #𝒜 + #ℬ ≤ (Fintype.card α).choose a :=
  card_add_card_le_choose_of_crossIntersecting_le_left (Y := Finset.univ) hba
    (by simpa using hab)
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, h𝒜 hA⟩)
    (fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hℬ hB⟩) hcross

/-- `Finset.univ` specialization of `Finset.card_add_card_le_choose_of_crossIntersecting_le`. -/
theorem card_add_card_le_choose_of_crossIntersecting_le_univ {a b : ℕ}
    (hb : 1 ≤ b) (hba : b ≤ a) (hab : a + b < Fintype.card α)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized a)
    (hℬ : (ℬ : Set (Finset α)).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    #𝒜 + #ℬ ≤ (Fintype.card α).choose a ∧
      (ℬ.Nonempty → (b < a ∨ 𝒜.Nonempty ∨ #ℬ < (Fintype.card α).choose a) →
        #𝒜 + #ℬ < (Fintype.card α).choose a) := by
  have h := card_add_card_le_choose_of_crossIntersecting_le (Y := Finset.univ) hb hba
    (by simpa using hab)
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, h𝒜 hA⟩)
    (fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hℬ hB⟩) hcross
  simpa using h

/-- `Finset.univ` specialization of
`Finset.card_add_card_le_choose_sub_add_of_crossIntersecting`. -/
theorem card_add_card_le_choose_sub_add_of_crossIntersecting_univ {a b j : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < Fintype.card α)
    (hj1 : b + 1 ≤ a + j) (hj2 : j ≤ b)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized a)
    (hℬ : (ℬ : Set (Finset α)).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ)
    (hℬ_lo : (Fintype.card α - j).choose (b - j) ≤ #ℬ)
    (hℬ_hi : a ≤ b → #ℬ ≤ (Fintype.card α - (b + 1 - a)).choose (a - 1)) :
    #𝒜 + #ℬ ≤
        (Fintype.card α).choose a - (Fintype.card α - j).choose a +
          (Fintype.card α - j).choose (b - j) ∧
      ((Fintype.card α - j).choose (b - j) < #ℬ →
        ¬ (j + a = b + 2 ∧ #ℬ = (Fintype.card α + a - b - 1).choose (a - 1)) →
        #𝒜 + #ℬ <
          (Fintype.card α).choose a - (Fintype.card α - j).choose a +
            (Fintype.card α - j).choose (b - j)) := by
  have h := card_add_card_le_choose_sub_add_of_crossIntersecting (Y := Finset.univ)
    ha hb (by simpa using hab) hj1 hj2
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, h𝒜 hA⟩)
    (fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hℬ hB⟩) hcross
    (by simpa using hℬ_lo) (by simpa using hℬ_hi)
  simpa using h

/-- `Finset.univ` specialization of `Finset.card_add_card_le_choose_of_crossIntersecting`. -/
theorem card_add_card_le_choose_of_crossIntersecting_univ {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < Fintype.card α)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized a)
    (hℬ : (ℬ : Set (Finset α)).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ)
    (hhi : a ≤ b → #ℬ ≤ (Fintype.card α - (b + 1 - a)).choose (a - 1)) :
    #𝒜 + #ℬ ≤ (Fintype.card α).choose a ∧
      (ℬ.Nonempty → #𝒜 + #ℬ < (Fintype.card α).choose a) := by
  have h := card_add_card_le_choose_of_crossIntersecting (Y := Finset.univ)
    ha hb (by simpa using hab)
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, h𝒜 hA⟩)
    (fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hℬ hB⟩) hcross (by simpa using hhi)
  simpa using h

/-- `Finset.univ` specialization of
`Finset.card_add_card_le_choose_of_crossIntersecting_zero_right`. -/
theorem card_add_card_le_choose_of_crossIntersecting_zero_right_univ {a : ℕ}
    (ha : a + 0 < Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized a) (hℬ : (ℬ : Set (Finset α)).Sized 0)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    #𝒜 + #ℬ ≤ (Fintype.card α).choose a ∧
      (ℬ.Nonempty → 1 ≤ a → #𝒜 + #ℬ < (Fintype.card α).choose a) := by
  have h := card_add_card_le_choose_of_crossIntersecting_zero_right (Y := Finset.univ)
    (by simpa using ha)
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, h𝒜 hA⟩)
    (fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hℬ hB⟩) hcross
  simpa using h

end Univ

/-- `[Nontrivial]` witnesses on `Fin 5` for the Kupavskii–Zakharov cross-intersecting bounds:
1. For `a = 2, b = 1` (`1 ≤ b < a`, `a + b = 3 < 5`), the nonempty cross-intersecting pair
   `{{0, 1}, {0, 2}, {0, 3}, {0, 4}}` and `{{0}}` satisfies `#𝒜 + #ℬ = 5 < Nat.choose 5 2 = 10`
   and attains equality in the `j = b = 1` intermediate bound `5 = 10 - 6 + 1`.
2. For `a = 2, b = 2` (`b ≤ a`, `a + b = 4 ≤ 5`), `∅` and `univ.powersetCard 2` attain equality
   `#𝒜 + #ℬ = Nat.choose 5 2 = 10`.
3. For `a = 1, b = 2` (`a < b`, `a + b = 3 < 5`), `∅` and `univ.powersetCard 2` are
   cross-intersecting with `#𝒜 + #ℬ = 10 > Nat.choose 5 1 = 5`, demonstrating necessity of the
   `#ℬ` upper bound when `a < b`. -/
theorem exists_crossIntersecting_witness_fin_five :
    Nontrivial (Fin 5) ∧
    (∃ 𝒜 ℬ : Finset (Finset (Fin 5)),
      (𝒜 : Set (Finset (Fin 5))).Sized 2 ∧ (ℬ : Set (Finset (Fin 5))).Sized 1 ∧
      𝒜.Nonempty ∧ ℬ.Nonempty ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin 5))) ℬ ∧ #𝒜 + #ℬ < Nat.choose 5 2 ∧
      #𝒜 + #ℬ = Nat.choose 5 2 - Nat.choose 4 2 + Nat.choose 4 0) ∧
    (∃ 𝒜 ℬ : Finset (Finset (Fin 5)),
      (𝒜 : Set (Finset (Fin 5))).Sized 2 ∧ (ℬ : Set (Finset (Fin 5))).Sized 2 ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin 5))) ℬ ∧ #𝒜 + #ℬ = Nat.choose 5 2) ∧
    (∃ 𝒜 ℬ : Finset (Finset (Fin 5)),
      (𝒜 : Set (Finset (Fin 5))).Sized 1 ∧ (ℬ : Set (Finset (Fin 5))).Sized 2 ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin 5))) ℬ ∧ Nat.choose 5 1 < #𝒜 + #ℬ) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · refine ⟨{{0, 1}, {0, 2}, {0, 3}, {0, 4}}, {{0}}, ?_, ?_, by simp, by simp, ?_,
      by decide, by decide⟩
    · intro A hA
      simp only [mem_coe, mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl <;> decide
    · intro B hB
      simp only [mem_coe, mem_singleton] at hB
      rcases hB with rfl
      decide
    · intro A hA B hB
      simp only [mem_coe, mem_insert, mem_singleton] at hA hB
      rcases hB with rfl
      rcases hA with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨∅, (univ : Finset (Fin 5)).powersetCard 2, by simp, Set.sized_powersetCard univ 2,
      by simp, by decide⟩
  · refine ⟨∅, (univ : Finset (Fin 5)).powersetCard 2, by simp, Set.sized_powersetCard univ 2,
      by simp, by decide⟩

end CrossIntersecting

end Finset

end
