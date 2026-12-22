module

public import PaperLib.Combinatorics.Additive.ConvexFinset
public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.DifferenceSet.DillonDihedral

import PaperLib.Combinatorics.PlanarIncidence.CurveIncidence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Convex Representations, Sumset Multiplicities, and Rich Differences

This module develops real analytic order-automorphism representations for additively convex finite
subsets of `ℝ` and derives Elekes-type Szemerédi–Trotter incidence bounds for their additive
representation functions and high-multiplicity difference sets:

1. **Order-automorphism representation (`Finset.IsAddConvex.exists_strictConvexOn_orderIso`)**:
   every additively convex finite subset `A ⊆ ℝ` is the image `{e(1), ..., e(|A|)}` of a
   globally strictly convex order automorphism `e : ℝ ≃o ℝ`, obtained by splicing a strictly
   convex exponential tail onto `(-∞, 1]` with matching value and strictly smaller slope at `1`.
2. **Sumset representation bound (`Finset.IsAddConvex.addSumCount_le`)**: for every additively
   convex finite subset `A ⊆ ℝ` and every target `C : ℝ`, the number of pairs `(u, v) ∈ A ×ˢ A`
   with `u + v = C` satisfies
   $$\mathrm{addSumCount}(A, A, C) \le 29 \, |A|^{2/3}.$$
3. **Rich-difference cardinality bound (`Finset.IsAddConvex.card_filter_addDiffCount_ge_le`)**: for
   every additively convex finite subset `A ⊆ ℝ` and every multiplicity threshold `t ≥ 1`,
   $$|\{d \in A - A : \mathrm{addDiffCount}(A, A, d) \ge t\}| \le \frac{32768 \, |A|^3}{t^3}.$$
4. **Positive and negative witnesses**: `{1, 2, 4} ⊆ ℝ` realizes the representation and incidence
   bounds non-vacuously, whereas the arithmetic progression `{1, 2, ..., 30000} ⊆ ℝ` fails to be
   additively convex and violates the `29 |A|^{2/3}` sumset multiplicity bound at `C = 30001`.

## Main declarations

* `Finset.IsAddConvex.exists_strictConvexOn_orderIso`: global strictly convex order-automorphism
  representation of an additively convex finite subset of `ℝ`.
* `Finset.IsAddConvex.addSumCount_le`: $O(|A|^{2/3})$ upper bound on the number of sum
  representations $u + v = C$ in an additively convex set $A \subseteq \mathbb{R}$.
* `Finset.IsAddConvex.card_filter_addDiffCount_ge_le`: $O(|A|^3 / t^3)$ upper bound on the number
  of differences occurring at least $t$ times in $A - A$.
* `Finset.exists_convexRepresentation_witness`: nontrivial witness on `{1, 2, 4} ⊆ ℝ`.
* `Finset.exists_nonconvex_addSumCount_counterexample`: sharpness counterexample on
  `{1, 2, ..., 30000} ⊆ ℝ` showing that additive convexity is essential.

## References

* Oliver Roche-Newton, Audie Warren, *A convex set with a rich difference*, arXiv:2208.03258
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### 1. Global Strictly Convex Order-Automorphism Representation -/

section OrderIsoRep

/-- Secant slopes of a globally strictly convex function `f : ℝ → ℝ` strictly increase across
adjacent triples `x < y < z`. -/
private lemma strictConvexOn_secant_lt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    (f y - f x) / (y - x) < (f z - f y) / (z - y) := by
  have hxz : x < z := lt_trans hxy hyz
  have h1 : (f y - f x) / (y - x) < (f z - f x) / (z - x) :=
    hf.secant_strict_mono (Set.mem_univ x) (Set.mem_univ y) (Set.mem_univ z)
      hxy.ne' hxz.ne' hyz
  have h2 : (f x - f z) / (x - z) < (f y - f z) / (y - z) :=
    hf.secant_strict_mono (Set.mem_univ z) (Set.mem_univ x) (Set.mem_univ y)
      hxz.ne hyz.ne hxy
  have h2' : (f z - f x) / (z - x) < (f z - f y) / (z - y) := by
    have ha_eq : (f x - f z) / (x - z) = (f z - f x) / (z - x) := by
      rw [← neg_div_neg_eq]; ring_nf
    have hc_eq : (f y - f z) / (y - z) = (f z - f y) / (z - y) := by
      rw [← neg_div_neg_eq]; ring_nf
    linarith
  exact lt_trans h1 h2'

/-- Every additively convex finite subset `A ⊆ ℝ` is the image `{e 1, ..., e |A|}` of
`{1, ..., |A|}` under a globally strictly convex order automorphism `e : ℝ ≃o ℝ`. -/
theorem IsAddConvex.exists_strictConvexOn_orderIso {A : Finset ℝ} (hA : A.IsAddConvex) :
    ∃ e : ℝ ≃o ℝ, StrictConvexOn ℝ Set.univ e ∧
      A = (Finset.Icc 1 #A).image (fun k : ℕ ↦ e k) := by
  rcases isAddConvex_iff_exists_strictConvexOn_strictMono.mp hA with
    ⟨f₀, hf₀_conv, hf₀_mono, hA_eq⟩
  let m : ℝ := (f₀ 1 - f₀ 0) / 2
  have hm_pos : 0 < m := by
    have h01 : f₀ 0 < f₀ 1 := hf₀_mono (by norm_num : (0 : ℝ) < 1)
    dsimp only [m]
    linarith
  let g : ℝ → ℝ := fun x ↦ f₀ 1 + m * (x - 1) + (m / 4) * (Real.exp (x - 1) - 1)
  let eFun : ℝ → ℝ := fun x ↦ if 1 ≤ x then f₀ x else g x
  have hg1 : g 1 = f₀ 1 := by
    dsimp only [g]
    simp
  have he_eq_g : ∀ {u : ℝ}, u ≤ 1 → eFun u = g u := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hlt
    · simp [eFun, hg1]
    · simp [eFun, not_le.mpr hlt]
  have he_eq_f₀ : ∀ {u : ℝ}, 1 ≤ u → eFun u = f₀ u := fun hu ↦ by
    simp [eFun, hu]
  have hg_conv : StrictConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hsub_ne : x - 1 ≠ y - 1 := fun h ↦ hxy (by linarith)
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1))
      hsub_ne ha hb hab
    have harg : a • (x - 1) + b • (y - 1) = (a • x + b • y) - 1 := by
      simp only [smul_eq_mul]
      calc
        a * (x - 1) + b * (y - 1) = a * x + b * y - (a + b) := by ring
        _ = a * x + b * y - 1 := by rw [hab]
    rw [harg] at hexp
    have hexp_mul : (m / 4) * Real.exp (a * x + b * y - 1) <
        (m / 4) * (a * Real.exp (x - 1) + b * Real.exp (y - 1)) :=
      mul_lt_mul_of_pos_left (by simpa [smul_eq_mul] using hexp) (by positivity)
    simp only [g, smul_eq_mul]
    have hlin : f₀ 1 + m * (a * x + b * y - 1) - m / 4 =
        a * (f₀ 1 + m * (x - 1) - m / 4) + b * (f₀ 1 + m * (y - 1) - m / 4) := by
      calc
        f₀ 1 + m * (a * x + b * y - 1) - m / 4
            = (f₀ 1 - m - m / 4) * 1 + m * (a * x + b * y) := by ring
        _ = (f₀ 1 - m - m / 4) * (a + b) + m * (a * x + b * y) := by rw [hab]
        _ = a * (f₀ 1 + m * (x - 1) - m / 4) + b * (f₀ 1 + m * (y - 1) - m / 4) := by ring
    linarith
  have hg_slope_lt : ∀ {u v : ℝ}, u < v → v ≤ 1 →
      (g v - g u) / (v - u) < (5 / 4) * m := by
    intro u v huv hv1
    have huv_pos : 0 < v - u := sub_pos.mpr huv
    have hexp_sub : Real.exp (v - 1) - Real.exp (u - 1) < v - u := by
      have hfac : Real.exp (v - 1) - Real.exp (u - 1) =
          Real.exp (v - 1) * (1 - Real.exp (u - v)) := by
        rw [mul_one_sub, ← Real.exp_add, show (v - 1) + (u - v) = u - 1 by ring]
      have h1 : Real.exp (v - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 0 < 1 - Real.exp (u - v) := by
        rw [sub_pos, Real.exp_lt_one_iff]
        linarith
      have h3 : 1 - Real.exp (u - v) < v - u := by
        have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr huv.ne)
        linarith
      have h4 : Real.exp (v - 1) * (1 - Real.exp (u - v)) ≤ 1 * (1 - Real.exp (u - v)) :=
        mul_le_mul_of_nonneg_right h1 h2.le
      linarith
    rw [div_lt_iff₀ huv_pos]
    have hdiff : g v - g u = m * (v - u) + (m / 4) * (Real.exp (v - 1) - Real.exp (u - 1)) := by
      dsimp only [g]
      ring
    have hmul : (m / 4) * (Real.exp (v - 1) - Real.exp (u - 1)) < (m / 4) * (v - u) :=
      mul_lt_mul_of_pos_left hexp_sub (by positivity)
    linarith
  have hf₀_slope_gt : ∀ {w : ℝ}, 1 < w → 2 * m < (f₀ w - f₀ 1) / (w - 1) := by
    intro w hw
    have h := strictConvexOn_secant_lt hf₀_conv (by norm_num : (0 : ℝ) < 1) hw
    have hm2 : (f₀ 1 - f₀ 0) / (1 - 0) = 2 * m := by
      dsimp only [m]
      ring
    rwa [hm2] at h
  have he_conv : StrictConvexOn ℝ Set.univ eFun := by
    refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
    by_cases hz1 : z ≤ 1
    · rw [he_eq_g ((hxy.trans hyz).le.trans hz1), he_eq_g (hyz.le.trans hz1), he_eq_g hz1]
      exact strictConvexOn_secant_lt hg_conv hxy hyz
    · push Not at hz1
      by_cases hx1 : 1 ≤ x
      · rw [he_eq_f₀ hx1, he_eq_f₀ (hx1.trans hxy.le),
          he_eq_f₀ (hx1.trans (hxy.trans hyz).le)]
        exact strictConvexOn_secant_lt hf₀_conv hxy hyz
      · push Not at hx1
        by_cases hy1 : 1 ≤ y
        · rw [he_eq_g hx1.le, he_eq_f₀ hy1, he_eq_f₀ (hy1.trans hyz.le)]
          rcases eq_or_lt_of_le hy1 with rfl | hy_gt
          · have hL := hg_slope_lt hx1 le_rfl
            have hR := hf₀_slope_gt hyz
            rw [hg1] at hL
            linarith
          · have hS1 := hg_slope_lt hx1 le_rfl
            have hS2 := hf₀_slope_gt hy_gt
            have hS23 := strictConvexOn_secant_lt hf₀_conv hy_gt hyz
            have h1x : 0 < 1 - x := sub_pos.mpr hx1
            have hy1_pos : 0 < y - 1 := sub_pos.mpr hy_gt
            have hL1 : g 1 - g x < (5 / 4) * m * (1 - x) := (div_lt_iff₀ h1x).mp hS1
            have hL2 : 2 * m * (y - 1) < f₀ y - f₀ 1 := (lt_div_iff₀ hy1_pos).mp hS2
            have hid : (f₀ y - f₀ 1) * (y - x) - (f₀ y - g x) * (y - 1) =
                ((f₀ y - f₀ 1) - 2 * m * (y - 1)) * (1 - x) +
                  ((5 / 4) * m * (1 - x) - (g 1 - g x)) * (y - 1) +
                  (3 / 4) * m * (1 - x) * (y - 1) := by
              rw [hg1]
              ring
            have ht1 : 0 < ((f₀ y - f₀ 1) - 2 * m * (y - 1)) * (1 - x) :=
              mul_pos (sub_pos.mpr hL2) h1x
            have ht2 : 0 < ((5 / 4) * m * (1 - x) - (g 1 - g x)) * (y - 1) :=
              mul_pos (sub_pos.mpr hL1) hy1_pos
            have ht3 : 0 < (3 / 4) * m * (1 - x) * (y - 1) := by positivity
            have hcross : (f₀ y - g x) * (y - 1) < (f₀ y - f₀ 1) * (y - x) := by linarith
            have hL : (f₀ y - g x) / (y - x) < (f₀ y - f₀ 1) / (y - 1) :=
              (div_lt_div_iff₀ (sub_pos.mpr hxy) hy1_pos).mpr hcross
            exact lt_trans hL hS23
        · push Not at hy1
          rw [he_eq_g (hxy.trans hy1).le, he_eq_g hy1.le, he_eq_f₀ hz1.le]
          have hL := strictConvexOn_secant_lt hg_conv hxy hy1
          have hT1 := hg_slope_lt hy1 le_rfl
          have hT2 := hf₀_slope_gt hz1
          have h1y : 0 < 1 - y := sub_pos.mpr hy1
          have hz1_pos : 0 < z - 1 := sub_pos.mpr hz1
          have hR1 : g 1 - g y < (5 / 4) * m * (1 - y) := (div_lt_iff₀ h1y).mp hT1
          have hR2 : 2 * m * (z - 1) < f₀ z - f₀ 1 := (lt_div_iff₀ hz1_pos).mp hT2
          have hid : (f₀ z - g y) * (1 - y) - (g 1 - g y) * (z - y) =
              ((f₀ z - f₀ 1) - 2 * m * (z - 1)) * (1 - y) +
                ((5 / 4) * m * (1 - y) - (g 1 - g y)) * (z - 1) +
                (3 / 4) * m * (1 - y) * (z - 1) := by
            rw [hg1]
            ring
          have ht1 : 0 < ((f₀ z - f₀ 1) - 2 * m * (z - 1)) * (1 - y) :=
            mul_pos (sub_pos.mpr hR2) h1y
          have ht2 : 0 < ((5 / 4) * m * (1 - y) - (g 1 - g y)) * (z - 1) :=
            mul_pos (sub_pos.mpr hR1) hz1_pos
          have ht3 : 0 < (3 / 4) * m * (1 - y) * (z - 1) := by positivity
          have hcross : (g 1 - g y) * (z - y) < (f₀ z - g y) * (1 - y) := by linarith
          have hR : (g 1 - g y) / (1 - y) < (f₀ z - g y) / (z - y) :=
            (div_lt_div_iff₀ h1y (sub_pos.mpr hyz)).mpr hcross
          exact lt_trans hL hR
  have hg_mono : ∀ {u v : ℝ}, u < v → g u < g v := by
    intro u v huv
    have hexp : Real.exp (u - 1) < Real.exp (v - 1) := Real.exp_strictMono (by linarith)
    dsimp only [g]
    nlinarith
  have he_mono : StrictMono eFun := by
    intro u v huv
    by_cases hv1 : v ≤ 1
    · rw [he_eq_g (huv.le.trans hv1), he_eq_g hv1]
      exact hg_mono huv
    · push Not at hv1
      by_cases hu1 : 1 ≤ u
      · rw [he_eq_f₀ hu1, he_eq_f₀ (hu1.trans huv.le)]
        exact hf₀_mono huv
      · push Not at hu1
        rw [he_eq_g hu1.le, he_eq_f₀ hv1.le]
        exact (hg_mono hu1).trans (hg1 ▸ hf₀_mono hv1)
  have he_cont : Continuous eFun :=
    continuousOn_univ.mp (he_conv.convexOn.continuousOn isOpen_univ)
  have he_surj : Function.Surjective eFun := by
    intro y
    let a : ℝ := min 0 (1 + (y - f₀ 1) / m)
    let b : ℝ := max 2 (1 + (y - f₀ 1) / (2 * m))
    have ha0 : a ≤ 0 := min_le_left _ _
    have hb2 : 2 ≤ b := le_max_left _ _
    have hab : a ≤ b := by linarith
    have ha_le : eFun a ≤ y := by
      rw [he_eq_g (by linarith)]
      have hexp : Real.exp (a - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have ha_bound : a ≤ 1 + (y - f₀ 1) / m := min_le_right _ _
      have hma : m * (a - 1) ≤ y - f₀ 1 := by
        have h1 : a - 1 ≤ (y - f₀ 1) / m := by linarith
        calc
          m * (a - 1) ≤ m * ((y - f₀ 1) / m) := mul_le_mul_of_nonneg_left h1 hm_pos.le
          _ = y - f₀ 1 := mul_div_cancel₀ _ hm_pos.ne'
      have hexp_term : (m / 4) * (Real.exp (a - 1) - 1) ≤ 0 := by nlinarith
      dsimp only [g]
      linarith
    have hb_ge : y ≤ eFun b := by
      have hb1 : 1 < b := by linarith
      rw [he_eq_f₀ hb1.le]
      have hslope := hf₀_slope_gt hb1
      have hfb : 2 * m * (b - 1) < f₀ b - f₀ 1 := (lt_div_iff₀ (sub_pos.mpr hb1)).mp hslope
      have hb_bound : 1 + (y - f₀ 1) / (2 * m) ≤ b := le_max_right _ _
      have h2m_pos : 0 < 2 * m := by linarith
      have hmb : y - f₀ 1 ≤ 2 * m * (b - 1) := by
        have h1 : (y - f₀ 1) / (2 * m) ≤ b - 1 := by linarith
        calc
          y - f₀ 1 = (2 * m) * ((y - f₀ 1) / (2 * m)) := (mul_div_cancel₀ _ h2m_pos.ne').symm
          _ ≤ (2 * m) * (b - 1) := mul_le_mul_of_nonneg_left h1 h2m_pos.le
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab he_cont.continuousOn ⟨ha_le, hb_ge⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective eFun he_mono he_surj
  refine ⟨e, he_conv, ?_⟩
  refine hA_eq.trans (Finset.image_congr fun k hk ↦ ?_)
  exact (he_eq_f₀ (by exact_mod_cast (Finset.mem_Icc.mp hk).1)).symm

end OrderIsoRep

/-! ### 2. Szemerédi–Trotter Incidence Bounds for Convex Sumsets and Differences -/

section IncidenceBounds

private lemma rpow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_sq_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ (2 / 3 : ℝ) = x ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma four_rpow_two_thirds_le : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 := by
  by_contra hlt
  push Not at hlt
  have h1 : (3 : ℝ) ^ 3 < ((4 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by decide)
  rw [rpow_two_thirds_cube (by norm_num)] at h1
  norm_num at h1

private lemma two_rpow_two_thirds_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have h1 : (2 : ℝ) ^ 3 < ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by decide)
  rw [rpow_two_thirds_cube (by norm_num)] at h1
  norm_num at h1

private lemma card_image_Icc_two_mul_le (n : ℕ) :
    ((Finset.Icc 2 (2 * n)).image (Nat.cast : ℕ → ℝ)).card ≤ 2 * n := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Icc]
  omega

/-- For any additively convex finite set `A ⊆ ℝ` and any constant `C : ℝ`, the number of pairs
`(u, v) ∈ A ×ˢ A` with `u + v = C` satisfies `addSumCount A A C ≤ 29 * |A| ^ (2 / 3)`. -/
theorem IsAddConvex.addSumCount_le {A : Finset ℝ} (hA : A.IsAddConvex) (C : ℝ) :
    (PaperLib.Finset.addSumCount A A C : ℝ) ≤ 29 * (#A : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  by_cases h0 : #A = 0
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    subst hA0
    simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, n = #A := ⟨_, rfl⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (hn ▸ h0)
    obtain ⟨e, he_conv, hA_eq⟩ := hA.exists_strictConvexOn_orderIso
    rw [← hn] at hA_eq
    let I₁ : Finset ℕ := Finset.Icc 1 n
    let I₂ : Finset ℕ := Finset.Icc 2 (2 * n)
    have hI₁_card : #I₁ = n := by
      dsimp only [I₁]
      rw [Nat.card_Icc]
      omega
    obtain ⟨P, hP_def⟩ : ∃ P : Finset (ℝ × ℝ),
        P = (I₂.image (Nat.cast : ℕ → ℝ)) ×ˢ (I₂.image (Nat.cast : ℕ → ℝ)) := ⟨_, rfl⟩
    have hP_card : #P ≤ 4 * n ^ 2 := by
      rw [hP_def, Finset.card_product]
      have hle := card_image_Icc_two_mul_le n
      calc
        #((I₂.image (Nat.cast : ℕ → ℝ))) * #((I₂.image (Nat.cast : ℕ → ℝ)))
            ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hle hle
        _ = 4 * n ^ 2 := by ring
    let mkCurve : ℕ → ℕ → C(ℝ, ℝ) := fun a b ↦
      ⟨fun x ↦ (b : ℝ) + e.symm (C - e (x - (a : ℝ))),
        continuous_const.add (e.symm.toHomeomorph.continuous.comp
          (continuous_const.sub (e.toHomeomorph.continuous.comp
            (continuous_id.sub continuous_const))))⟩
    have hmk_apply : ∀ (a b : ℕ) (x : ℝ),
        mkCurve a b x = (b : ℝ) + e.symm (C - e (x - (a : ℝ))) := fun _ _ _ ↦ rfl
    have hmk_inj : Function.Injective (fun ab : ℕ × ℕ ↦ mkCurve ab.1 ab.2) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      by_contra hne
      have hab_real : ((a₁ : ℝ), (b₁ : ℝ)) ≠ ((a₂ : ℝ), (b₂ : ℝ)) := fun heq ↦
        hne (Prod.ext (Nat.cast_injective (congrArg Prod.fst heq))
          (Nat.cast_injective (congrArg Prod.snd heq)))
      have hsub := he_conv.subsingleton_add_orderIso_symm_eq e C hab_real
      have hmem : ∀ x : ℝ,
          x ∈ {x : ℝ | (b₁ : ℝ) + e.symm (C - e (x - (a₁ : ℝ))) =
            (b₂ : ℝ) + e.symm (C - e (x - (a₂ : ℝ)))} := fun x ↦
        DFunLike.congr_fun h x
      have h01 : (0 : ℝ) = 1 := hsub (hmem 0) (hmem 1)
      norm_num at h01
    obtain ⟨F, hF_def⟩ : ∃ F : Finset C(ℝ, ℝ),
        F = (I₁ ×ˢ I₁).image fun ab : ℕ × ℕ ↦ mkCurve ab.1 ab.2 := ⟨_, rfl⟩
    have hF_card : #F ≤ n ^ 2 := by
      rw [hF_def]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, hI₁_card, sq]
    have hF : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x} := by
      intro f₁ hf₁ f₂ hf₂ hne
      rw [hF_def] at hf₁ hf₂
      rcases Finset.mem_image.mp hf₁ with ⟨⟨a₁, b₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨⟨a₂, b₂⟩, _, rfl⟩
      have hab_real : ((a₁ : ℝ), (b₁ : ℝ)) ≠ ((a₂ : ℝ), (b₂ : ℝ)) := fun heq ↦
        hne (congrArg (fun p : ℕ × ℕ ↦ mkCurve p.1 p.2)
          (Prod.ext (Nat.cast_injective (congrArg Prod.fst heq))
            (Nat.cast_injective (congrArg Prod.snd heq))))
      exact he_conv.subsingleton_add_orderIso_symm_eq e C hab_real
    have hex_idx : ∀ u : ℝ, u ∈ A → ∃ i ∈ I₁, e (i : ℝ) = u := by
      intro u hu
      rw [hA_eq] at hu
      exact Finset.mem_image.mp hu
    let idx : ℝ → ℕ := fun u ↦ if hu : u ∈ A then Classical.choose (hex_idx u hu) else 0
    have hidx_mem : ∀ {u : ℝ}, u ∈ A → idx u ∈ I₁ := fun {u} hu ↦ by
      simp only [idx, hu, ↓reduceDIte]
      exact (Classical.choose_spec (hex_idx u hu)).1
    have hidx_eq : ∀ {u : ℝ}, u ∈ A → e (idx u : ℝ) = u := fun {u} hu ↦ by
      simp only [idx, hu, ↓reduceDIte]
      exact (Classical.choose_spec (hex_idx u hu)).2
    let S : Finset (ℝ × ℝ) := (A ×ˢ A).filter fun p : ℝ × ℝ ↦ p.1 + p.2 = C
    let Inc : Finset ((ℝ × ℝ) × C(ℝ, ℝ)) :=
      (P ×ˢ F).filter fun pf : (ℝ × ℝ) × C(ℝ, ℝ) ↦ pf.2 pf.1.1 = pf.1.2
    let φ : (ℝ × ℝ) × (ℕ × ℕ) → (ℝ × ℝ) × C(ℝ, ℝ) := fun x ↦
      ((((idx x.1.1 + x.2.1 : ℕ) : ℝ), ((idx x.1.2 + x.2.2 : ℕ) : ℝ)), mkCurve x.2.1 x.2.2)
    have hinc_le : #S * n ^ 2 ≤ #Inc := by
      have hprod_card : #(S ×ˢ (I₁ ×ˢ I₁)) = #S * n ^ 2 := by
        rw [Finset.card_product, Finset.card_product, hI₁_card, sq]
      rw [← hprod_card]
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · rintro ⟨⟨u, v⟩, ⟨a, b⟩⟩ hx
        have hxS : (u, v) ∈ S := (Finset.mem_product.mp hx).1
        have hxI : (a, b) ∈ I₁ ×ˢ I₁ := (Finset.mem_product.mp hx).2
        have huA : u ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hxS).1).1
        have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hxS).1).2
        have huvC : u + v = C := (Finset.mem_filter.mp hxS).2
        have haI : a ∈ I₁ := (Finset.mem_product.mp hxI).1
        have hbI : b ∈ I₁ := (Finset.mem_product.mp hxI).2
        have hi_mem : idx u ∈ I₁ := hidx_mem huA
        have hj_mem : idx v ∈ I₁ := hidx_mem hvA
        have hia_mem : idx u + a ∈ I₂ := by
          have hi1 := (Finset.mem_Icc.mp hi_mem).1
          have hin := (Finset.mem_Icc.mp hi_mem).2
          have ha1 := (Finset.mem_Icc.mp haI).1
          have han := (Finset.mem_Icc.mp haI).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hjb_mem : idx v + b ∈ I₂ := by
          have hj1 := (Finset.mem_Icc.mp hj_mem).1
          have hjn := (Finset.mem_Icc.mp hj_mem).2
          have hb1 := (Finset.mem_Icc.mp hbI).1
          have hbn := (Finset.mem_Icc.mp hbI).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hp_mem : (((idx u + a : ℕ) : ℝ), ((idx v + b : ℕ) : ℝ)) ∈ P := by
          rw [hP_def]
          exact Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hia_mem, Finset.mem_image_of_mem _ hjb_mem⟩
        have hf_mem : mkCurve a b ∈ F := by
          rw [hF_def]
          exact Finset.mem_image_of_mem _ hxI
        have hinc_eq : mkCurve a b ((idx u + a : ℕ) : ℝ) = ((idx v + b : ℕ) : ℝ) := by
          rw [hmk_apply]
          have hsub : ((idx u + a : ℕ) : ℝ) - (a : ℝ) = (idx u : ℝ) := by
            push_cast
            ring
          have hev : C - u = e (idx v : ℝ) := by linarith [hidx_eq hvA]
          rw [hsub, hidx_eq huA, hev, e.symm_apply_apply]
          push_cast
          ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp_mem, hf_mem⟩, hinc_eq⟩
      · rintro ⟨⟨u₁, v₁⟩, ⟨a₁, b₁⟩⟩ hx₁ ⟨⟨u₂, v₂⟩, ⟨a₂, b₂⟩⟩ hx₂ heq
        have hu₁A : u₁ ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp
          (Finset.mem_product.mp hx₁).1).1).1
        have hv₁A : v₁ ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp
          (Finset.mem_product.mp hx₁).1).1).2
        have hu₂A : u₂ ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp
          (Finset.mem_product.mp hx₂).1).1).1
        have hv₂A : v₂ ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp
          (Finset.mem_product.mp hx₂).1).1).2
        have hmk_eq : mkCurve a₁ b₁ = mkCurve a₂ b₂ := congrArg Prod.snd heq
        have hab_eq : (a₁, b₁) = (a₂, b₂) := hmk_inj hmk_eq
        obtain ⟨rfl, rfl⟩ := hab_eq
        have hp_eq := congrArg Prod.fst heq
        have hi_eq : idx u₁ = idx u₂ :=
          Nat.add_right_cancel (Nat.cast_injective (congrArg Prod.fst hp_eq))
        have hj_eq : idx v₁ = idx v₂ :=
          Nat.add_right_cancel (Nat.cast_injective (congrArg Prod.snd hp_eq))
        have hu_eq : u₁ = u₂ := by
          rw [← hidx_eq hu₁A, ← hidx_eq hu₂A, hi_eq]
        have hv_eq : v₁ = v₂ := by
          rw [← hidx_eq hv₁A, ← hidx_eq hv₂A, hj_eq]
        exact Prod.ext (Prod.ext hu_eq hv_eq) rfl
    have hcount_le : PaperLib.Finset.addSumCount A A C * n ^ 2 ≤
        ContinuousMap.pointCurveIncidences P F := by
      rw [PaperLib.Finset.addSumCount_def, ContinuousMap.pointCurveIncidences_def]
      exact hinc_le
    have hst := ContinuousMap.pointCurveIncidences_le_szemerediTrotter P F hF
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
    have hP_real : (#P : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast hP_card
    have hF_real : (#F : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hF_card
    have hP_pow : (#P : ℝ) ^ (2 / 3 : ℝ) ≤ 3 * (n : ℝ) ^ (4 / 3 : ℝ) := by
      have h1 : (#P : ℝ) ^ (2 / 3 : ℝ) ≤ (4 * (n : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hP_real (by norm_num)
      have h2 : (4 * (n : ℝ) ^ 2) ^ (2 / 3 : ℝ) =
          (4 : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
        Real.mul_rpow (by norm_num) (sq_nonneg _)
      have h3 := rpow_sq_two_thirds hn_pos_real.le
      have h4 := four_rpow_two_thirds_le
      have hn43_nonneg : 0 ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_nonneg hn_pos_real.le _
      nlinarith
    have hF_pow : (#F : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
      have h1 : (#F : ℝ) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hF_real (by norm_num)
      linarith [rpow_sq_two_thirds hn_pos_real.le]
    have hprod_pow : 4 * (#P : ℝ) ^ (2 / 3 : ℝ) * (#F : ℝ) ^ (2 / 3 : ℝ) ≤
        12 * (n : ℝ) ^ (8 / 3 : ℝ) := by
      have hPF : (#P : ℝ) ^ (2 / 3 : ℝ) * (#F : ℝ) ^ (2 / 3 : ℝ) ≤
          (3 * (n : ℝ) ^ (4 / 3 : ℝ)) * (n : ℝ) ^ (4 / 3 : ℝ) :=
        mul_le_mul hP_pow hF_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      have hexp : (4 / 3 : ℝ) + 4 / 3 = 8 / 3 := by norm_num
      have hadd : (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos_real, hexp]
      linarith
    have hsq_le_83 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (8 / 3 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn_real (by norm_num)
    have hI_real : (PaperLib.Finset.addSumCount A A C : ℝ) * (n : ℝ) ^ 2 ≤
        (ContinuousMap.pointCurveIncidences P F : ℝ) := by
      exact_mod_cast hcount_le
    have hmul_le : (PaperLib.Finset.addSumCount A A C : ℝ) * (n : ℝ) ^ 2 ≤
        (29 * (n : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ 2 := by
      have hexp : (2 / 3 : ℝ) + ((2 : ℕ) : ℝ) = 8 / 3 := by norm_num
      have hsplit : (n : ℝ) ^ (8 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos_real, hexp]
      linarith
    rw [← hn]
    exact le_of_mul_le_mul_right hmul_le (sq_pos_of_pos hn_pos_real)

/-- For any additively convex finite set `A ⊆ ℝ` and multiplicity threshold `t ≥ 1`, the number
of differences `d ∈ A - A` having at least `t` representations `u - v = d` (`u, v ∈ A`) is at
most `32768 * |A| ^ 3 / t ^ 3`. -/
theorem IsAddConvex.card_filter_addDiffCount_ge_le {A : Finset ℝ} (hA : A.IsAddConvex)
    {t : ℕ} (ht : 1 ≤ t) :
    (((A - A).filter fun d ↦ t ≤ Finset.addDiffCount A A d).card : ℝ) ≤
      32768 * (#A : ℝ) ^ 3 / (t : ℝ) ^ 3 := by
  classical
  obtain ⟨D, hD_def⟩ : ∃ D : Finset ℝ,
      D = (A - A).filter fun d ↦ t ≤ Finset.addDiffCount A A d := ⟨_, rfl⟩
  rw [← hD_def]
  by_cases hD0 : #D = 0
  · rw [hD0]
    simp only [Nat.cast_zero]
    positivity
  · have hD_pos : 0 < #D := Nat.pos_of_ne_zero hD0
    obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hD_pos
    rw [hD_def] at hd₀
    have hd₀_sub : d₀ ∈ A - A := (Finset.mem_filter.mp hd₀).1
    rw [Finset.mem_sub] at hd₀_sub
    obtain ⟨u₀, hu₀, _, _, _⟩ := hd₀_sub
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = #A := ⟨_, rfl⟩
    have hn_pos : 0 < n := hn ▸ Finset.card_pos.mpr ⟨u₀, hu₀⟩
    rw [← hn]
    by_cases ht1 : t = 1
    · subst ht1
      have hD_le_sub : #D ≤ #(A - A) := by
        rw [hD_def]
        exact Finset.card_filter_le _ _
      have hsub_le : #(A - A) ≤ n ^ 2 := by
        have hsub_eq : A - A = (A ×ˢ A).image fun p : ℝ × ℝ ↦ p.1 - p.2 := by
          ext x
          simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_product, Prod.exists]
          exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩,
            fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩
        rw [hsub_eq]
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, ← hn, sq]
      have hD_real : (#D : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hD_le_sub.trans hsub_le
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hsq_cube : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      simp only [Nat.cast_one, one_pow, div_one]
      linarith
    · have ht2 : 2 ≤ t := by omega
      obtain ⟨e, he_conv, hA_eq⟩ := hA.exists_strictConvexOn_orderIso
      rw [← hn] at hA_eq
      let I₁ : Finset ℕ := Finset.Icc 1 n
      let I₂ : Finset ℕ := Finset.Icc 2 (2 * n)
      have hI₁_card : #I₁ = n := by
        dsimp only [I₁]
        rw [Nat.card_Icc]
        omega
      obtain ⟨P, hP_def⟩ : ∃ P : Finset (ℝ × ℝ),
          P = (I₂.image (Nat.cast : ℕ → ℝ)) ×ˢ A := ⟨_, rfl⟩
      have hP_card : #P ≤ 2 * n ^ 2 := by
        rw [hP_def, Finset.card_product, ← hn]
        have hle := card_image_Icc_two_mul_le n
        calc
          #((I₂.image (Nat.cast : ℕ → ℝ))) * n ≤ (2 * n) * n := Nat.mul_le_mul_right n hle
          _ = 2 * n ^ 2 := by ring
      let mkDiffCurve : ℕ → ℝ → C(ℝ, ℝ) := fun a d ↦
        ⟨fun x ↦ e (x - (a : ℝ)) - d,
          (e.toHomeomorph.continuous.comp (continuous_id.sub continuous_const)).sub
            continuous_const⟩
      have hmk_apply : ∀ (a : ℕ) (d x : ℝ),
          mkDiffCurve a d x = e (x - (a : ℝ)) - d := fun _ _ _ ↦ rfl
      have hmk_inj : Function.Injective (fun ad : ℕ × ℝ ↦ mkDiffCurve ad.1 ad.2) := by
        rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
        by_cases ha : a₁ = a₂
        · subst ha
          have h0 : mkDiffCurve a₁ d₁ 0 = mkDiffCurve a₁ d₂ 0 := DFunLike.congr_fun h 0
          rw [hmk_apply, hmk_apply] at h0
          exact Prod.ext rfl (by linarith)
        · have ha_real : (a₁ : ℝ) ≠ (a₂ : ℝ) := Nat.cast_injective.ne ha
          have hsub := he_conv.subsingleton_eq_translate ha_real (d₁ - d₂)
          have hmem : ∀ x : ℝ,
              x ∈ {x : ℝ | e (x - (a₁ : ℝ)) - e (x - (a₂ : ℝ)) = d₁ - d₂} := by
            intro x
            have hx := DFunLike.congr_fun h x
            rw [hmk_apply, hmk_apply] at hx
            simp only [Set.mem_ofPred_eq]
            linarith
          have h01 : (0 : ℝ) = 1 := hsub (hmem 0) (hmem 1)
          norm_num at h01
      obtain ⟨F, hF_def⟩ : ∃ F : Finset C(ℝ, ℝ),
          F = (I₁ ×ˢ D).image fun ad : ℕ × ℝ ↦ mkDiffCurve ad.1 ad.2 := ⟨_, rfl⟩
      have hF_card : #F ≤ n * #D := by
        rw [hF_def]
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, hI₁_card]
      have hF : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → Set.Subsingleton {x : ℝ | f₁ x = f₂ x} := by
        intro f₁ hf₁ f₂ hf₂ hne
        rw [hF_def] at hf₁ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨⟨a₁, d₁⟩, _, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨⟨a₂, d₂⟩, _, rfl⟩
        by_cases ha : a₁ = a₂
        · subst ha
          have hd : d₁ ≠ d₂ := fun h ↦ hne (by subst h; rfl)
          intro x₁ hx₁ x₂ _
          simp only [Set.mem_ofPred_eq] at hx₁
          rw [hmk_apply, hmk_apply] at hx₁
          exact (hd (by linarith)).elim
        · have ha_real : (a₁ : ℝ) ≠ (a₂ : ℝ) := Nat.cast_injective.ne ha
          have hsub := he_conv.subsingleton_eq_translate ha_real (d₁ - d₂)
          intro x₁ hx₁ x₂ hx₂
          simp only [Set.mem_ofPred_eq] at hx₁ hx₂
          rw [hmk_apply, hmk_apply] at hx₁ hx₂
          exact hsub (by simp only [Set.mem_ofPred_eq]; linarith)
            (by simp only [Set.mem_ofPred_eq]; linarith)
      have hex_idx : ∀ u : ℝ, u ∈ A → ∃ i ∈ I₁, e (i : ℝ) = u := by
        intro u hu
        rw [hA_eq] at hu
        exact Finset.mem_image.mp hu
      let idx : ℝ → ℕ := fun u ↦ if hu : u ∈ A then Classical.choose (hex_idx u hu) else 0
      have hidx_mem : ∀ {u : ℝ}, u ∈ A → idx u ∈ I₁ := fun {u} hu ↦ by
        simp only [idx, hu, ↓reduceDIte]
        exact (Classical.choose_spec (hex_idx u hu)).1
      have hidx_eq : ∀ {u : ℝ}, u ∈ A → e (idx u : ℝ) = u := fun {u} hu ↦ by
        simp only [idx, hu, ↓reduceDIte]
        exact (Classical.choose_spec (hex_idx u hu)).2
      obtain ⟨S, hS_def⟩ : ∃ S : Finset (ℝ × (ℝ × ℝ) × ℕ),
          S = (D ×ˢ (A ×ˢ A) ×ˢ I₁).filter fun p ↦ p.2.1.1 - p.2.1.2 = p.1 := ⟨_, rfl⟩
      have hS_low : t * n * #D ≤ #S := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := D)
          fun p hp ↦ by
            rw [hS_def] at hp
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        rw [hfib]
        have hterm : ∀ d ∈ D, t * n ≤ (S.filter fun p ↦ p.1 = d).card := by
          intro d hd
          have hd' := hd
          rw [hD_def] at hd'
          have ht_le : t ≤ Finset.addDiffCount A A d := (Finset.mem_filter.mp hd').2
          obtain ⟨Ad, hAd_def⟩ : ∃ Ad : Finset (ℝ × ℝ),
              Ad = (A ×ˢ A).filter fun uv : ℝ × ℝ ↦ uv.1 - uv.2 = d := ⟨_, rfl⟩
          have hAd_card : #Ad = Finset.addDiffCount A A d := by
            rw [hAd_def, Finset.addDiffCount_eq_card_filter_sub]
          have hmul_le : t * n ≤ #(Ad ×ˢ I₁) := by
            rw [Finset.card_product, hAd_card, hI₁_card]
            exact Nat.mul_le_mul_right n ht_le
          refine hmul_le.trans (Finset.card_le_card_of_injOn (fun x ↦ (d, x.1, x.2)) ?_ ?_)
          · intro x hx
            rcases x with ⟨⟨u, v⟩, a⟩
            have huv_mem : (u, v) ∈ Ad := (Finset.mem_product.mp hx).1
            have ha_mem : a ∈ I₁ := (Finset.mem_product.mp hx).2
            rw [hAd_def] at huv_mem
            have huvA : (u, v) ∈ A ×ˢ A := (Finset.mem_filter.mp huv_mem).1
            have huvd : u - v = d := (Finset.mem_filter.mp huv_mem).2
            refine Finset.mem_filter.mpr ⟨?_, rfl⟩
            rw [hS_def]
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hd, Finset.mem_product.mpr ⟨huvA, ha_mem⟩⟩, huvd⟩
          · intro x₁ _ x₂ _ heq
            rcases x₁ with ⟨⟨u₁, v₁⟩, a₁⟩
            rcases x₂ with ⟨⟨u₂, v₂⟩, a₂⟩
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (Prod.ext heq.2.1.1 heq.2.1.2) heq.2.2
        calc
          t * n * #D = ∑ _d ∈ D, t * n := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ d ∈ D, (S.filter fun p ↦ p.1 = d).card := Finset.sum_le_sum hterm
      let Inc : Finset ((ℝ × ℝ) × C(ℝ, ℝ)) :=
        (P ×ˢ F).filter fun pf : (ℝ × ℝ) × C(ℝ, ℝ) ↦ pf.2 pf.1.1 = pf.1.2
      let ψ : ℝ × (ℝ × ℝ) × ℕ → (ℝ × ℝ) × C(ℝ, ℝ) := fun p ↦
        ((((idx p.2.1.1 + p.2.2 : ℕ) : ℝ), p.2.1.2), mkDiffCurve p.2.2 p.1)
      have hS_inc : #S ≤ #Inc := by
        refine Finset.card_le_card_of_injOn ψ ?_ ?_
        · rintro ⟨d, ⟨u, v⟩, a⟩ hp
          rw [hS_def] at hp
          have hp_prod := (Finset.mem_filter.mp hp).1
          have huvd : u - v = d := (Finset.mem_filter.mp hp).2
          have hdD : d ∈ D := (Finset.mem_product.mp hp_prod).1
          have hp_prod2 := (Finset.mem_product.mp hp_prod).2
          have huvA : (u, v) ∈ A ×ˢ A := (Finset.mem_product.mp hp_prod2).1
          have haI : a ∈ I₁ := (Finset.mem_product.mp hp_prod2).2
          have huA : u ∈ A := (Finset.mem_product.mp huvA).1
          have hvA : v ∈ A := (Finset.mem_product.mp huvA).2
          have hi_mem : idx u ∈ I₁ := hidx_mem huA
          have hia_mem : idx u + a ∈ I₂ := by
            have hi1 := (Finset.mem_Icc.mp hi_mem).1
            have hin := (Finset.mem_Icc.mp hi_mem).2
            have ha1 := (Finset.mem_Icc.mp haI).1
            have han := (Finset.mem_Icc.mp haI).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hp_mem : (((idx u + a : ℕ) : ℝ), v) ∈ P := by
            rw [hP_def]
            exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨idx u + a, hia_mem, rfl⟩, hvA⟩
          have hf_mem : mkDiffCurve a d ∈ F := by
            rw [hF_def]
            exact Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨haI, hdD⟩, rfl⟩
          have hinc_eq : mkDiffCurve a d ((idx u + a : ℕ) : ℝ) = v := by
            rw [hmk_apply]
            have hsub : ((idx u + a : ℕ) : ℝ) - (a : ℝ) = (idx u : ℝ) := by
              push_cast
              ring
            rw [hsub, hidx_eq huA]
            linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp_mem, hf_mem⟩, hinc_eq⟩
        · rintro ⟨d₁, ⟨u₁, v₁⟩, a₁⟩ hp₁ ⟨d₂, ⟨u₂, v₂⟩, a₂⟩ hp₂ heq
          rw [hS_def] at hp₁ hp₂
          have hp₁_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
          have hp₂_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
          have hu₁A : u₁ ∈ A := (Finset.mem_product.mp (Finset.mem_product.mp hp₁_prod.2).1).1
          have hu₂A : u₂ ∈ A := (Finset.mem_product.mp (Finset.mem_product.mp hp₂_prod.2).1).1
          have had_eq : (a₁, d₁) = (a₂, d₂) := hmk_inj (congrArg Prod.snd heq)
          obtain ⟨rfl, rfl⟩ := had_eq
          have hp_eq := congrArg Prod.fst heq
          have hv_eq : v₁ = v₂ := congrArg Prod.snd hp_eq
          have hi_eq : idx u₁ = idx u₂ :=
            Nat.add_right_cancel (Nat.cast_injective (congrArg Prod.fst hp_eq))
          have hu_eq : u₁ = u₂ := by
            rw [← hidx_eq hu₁A, ← hidx_eq hu₂A, hi_eq]
          exact Prod.ext rfl (Prod.ext (Prod.ext hu_eq hv_eq) rfl)
      have hcount_le : t * n * #D ≤ ContinuousMap.pointCurveIncidences P F := by
        rw [ContinuousMap.pointCurveIncidences_def]
        exact hS_low.trans hS_inc
      have hst := ContinuousMap.pointCurveIncidences_le_szemerediTrotter P F hF
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
      have hD_real_ge1 : (1 : ℝ) ≤ (#D : ℝ) := by exact_mod_cast hD_pos
      have hD_pos_real : (0 : ℝ) < (#D : ℝ) := by linarith
      have ht_real_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hP_real : (#P : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hP_card
      have hF_real : (#F : ℝ) ≤ (n : ℝ) * (#D : ℝ) := by exact_mod_cast hF_card
      have hmain_term : 4 * (#P : ℝ) ^ (2 / 3 : ℝ) * (#F : ℝ) ^ (2 / 3 : ℝ) ≤
          8 * (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) := by
        have hP_pow : (#P : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (n : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hP_real (by norm_num)
        have hF_pow : (#F : ℝ) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) * (#D : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hF_real (by norm_num)
        have hPF : (#P : ℝ) ^ (2 / 3 : ℝ) * (#F : ℝ) ^ (2 / 3 : ℝ) ≤
            (2 * (n : ℝ) ^ 2) ^ (2 / 3 : ℝ) * ((n : ℝ) * (#D : ℝ)) ^ (2 / 3 : ℝ) :=
          mul_le_mul hP_pow hF_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        have hcomb : (2 * (n : ℝ) ^ 2) ^ (2 / 3 : ℝ) * ((n : ℝ) * (#D : ℝ)) ^ (2 / 3 : ℝ) =
            (2 : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
            Real.mul_rpow hn_pos_real.le hD_pos_real.le]
          have hexp : (4 / 3 : ℝ) + 2 / 3 = ((2 : ℕ) : ℝ) := by norm_num
          have hn2 : ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ 2 := by
            rw [rpow_sq_two_thirds hn_pos_real.le, ← Real.rpow_add hn_pos_real, hexp,
              Real.rpow_natCast]
          calc
            (2 : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) *
                ((n : ℝ) ^ (2 / 3 : ℝ) * (#D : ℝ) ^ (2 / 3 : ℝ))
              = (2 : ℝ) ^ (2 / 3 : ℝ) *
                  (((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) *
                  (#D : ℝ) ^ (2 / 3 : ℝ) := by ring
            _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) := by rw [hn2]
        have h2le := two_rpow_two_thirds_le
        have hnonneg : 0 ≤ (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) :=
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hD_pos_real.le _)
        nlinarith
      have hD_pow_ge1 : (1 : ℝ) ≤ (#D : ℝ) ^ (2 / 3 : ℝ) :=
        Real.one_le_rpow hD_real_ge1 (by norm_num)
      have hlin_term : 4 * (#P : ℝ) ≤ 8 * (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) := by
        have h1 : 4 * (#P : ℝ) ≤ 8 * (n : ℝ) ^ 2 := by linarith
        have h2 : 8 * (n : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) := by
          nlinarith [sq_nonneg (n : ℝ)]
        linarith
      have hI_real : (t : ℝ) * (n : ℝ) * (#D : ℝ) ≤
          (ContinuousMap.pointCurveIncidences P F : ℝ) := by
        exact_mod_cast hcount_le
      have hsub_linear : ((t : ℝ) - 1) * (n : ℝ) * (#D : ℝ) ≤
          16 * (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) := by
        linarith
      have hhalf : (t : ℝ) * (n : ℝ) * (#D : ℝ) ≤
          32 * (n : ℝ) ^ 2 * (#D : ℝ) ^ (2 / 3 : ℝ) := by
        have ht_half : (t : ℝ) / 2 ≤ (t : ℝ) - 1 := by linarith
        have hprod_nonneg : 0 ≤ (n : ℝ) * (#D : ℝ) := mul_nonneg hn_pos_real.le hD_pos_real.le
        have h1 : ((t : ℝ) / 2) * ((n : ℝ) * (#D : ℝ)) ≤
            ((t : ℝ) - 1) * ((n : ℝ) * (#D : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_half hprod_nonneg
        linarith
      have hcancel_n : (t : ℝ) * (#D : ℝ) ≤ 32 * (n : ℝ) * (#D : ℝ) ^ (2 / 3 : ℝ) := by
        have h1 : ((t : ℝ) * (#D : ℝ)) * (n : ℝ) ≤
            (32 * (n : ℝ) * (#D : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right h1 hn_pos_real
      have ht_pos_real : (0 : ℝ) < (t : ℝ) := by linarith
      have hcube : ((t : ℝ) * (#D : ℝ)) ^ 3 ≤
          (32 * (n : ℝ) * (#D : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg ht_pos_real.le hD_pos_real.le) hcancel_n 3
      have h32 : (32 : ℝ) ^ 3 = 32768 := by norm_num
      have hrhs_cube : (32 * (n : ℝ) * (#D : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
          32768 * (n : ℝ) ^ 3 * (#D : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, rpow_two_thirds_cube hD_pos_real.le, h32]
      rw [mul_pow, hrhs_cube] at hcube
      have hcancel_D2 : (t : ℝ) ^ 3 * (#D : ℝ) ≤ 32768 * (n : ℝ) ^ 3 := by
        have h1 : ((t : ℝ) ^ 3 * (#D : ℝ)) * (#D : ℝ) ^ 2 ≤
            (32768 * (n : ℝ) ^ 3) * (#D : ℝ) ^ 2 := by
          linarith
        exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hD_pos_real)
      exact (le_div_iff₀ (pow_pos ht_pos_real 3)).mpr (by linarith)

end IncidenceBounds

/-! ### 3. Positive Witness and Non-Convex Counterexample -/

section Witnesses

/-- Nontrivial witness for `IsAddConvex.exists_strictConvexOn_orderIso`,
`IsAddConvex.addSumCount_le`, and `IsAddConvex.card_filter_addDiffCount_ge_le`: the set
`A = {1, 2, 4} ⊆ ℝ` has cardinality `3`, is additively convex, admits a globally strictly convex
order automorphism `e : ℝ ≃o ℝ` mapping `{1, 2, 3}` onto `A`, and satisfies
`addSumCount A A 5 = 2` and `1 ≤ #{d ∈ A - A | 2 ≤ addDiffCount A A d}`. -/
theorem exists_convexRepresentation_witness :
    ∃ (A : Finset ℝ) (e : ℝ ≃o ℝ),
      A = {1, 2, 4} ∧
      A.card = 3 ∧
      A.IsAddConvex ∧
      StrictConvexOn ℝ Set.univ e ∧
      A = (Finset.Icc 1 #A).image (fun k : ℕ ↦ e k) ∧
      PaperLib.Finset.addSumCount A A 5 = 2 ∧
      1 ≤ ((A - A).filter fun d ↦ 2 ≤ Finset.addDiffCount A A d).card := by
  classical
  let A : Finset ℝ := {1, 2, 4}
  have hcard : A.card = 3 := by
    have h12 : (1 : ℝ) ∉ ({2, 4} : Finset ℝ) := by norm_num
    have h24 : (2 : ℝ) ∉ ({4} : Finset ℝ) := by norm_num
    rw [Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h24,
      Finset.card_singleton]
  have hconv : A.IsAddConvex := by
    rw [Finset.isAddConvex_triple_iff (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨e, he_conv, he_img⟩ := hconv.exists_strictConvexOn_orderIso
  have hprod5 : PaperLib.Finset.addSumCount A A 5 = 2 := by
    rw [PaperLib.Finset.addSumCount_def]
    have hfilt : (A ×ˢ A).filter (fun p : ℝ × ℝ ↦ p.1 + p.2 = 5) = {(1, 4), (4, 1)} := by
      ext ⟨x, y⟩
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl | rfl, rfl | rfl | rfl⟩, h⟩ <;> norm_num at h <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
    rw [hfilt, Finset.card_pair (by norm_num)]
  have hdiff2 : 1 ≤ ((A - A).filter fun d ↦ 2 ≤ Finset.addDiffCount A A d).card := by
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_sub.mpr ⟨1, Finset.mem_insert_self 1 _,
        1, Finset.mem_insert_self 1 _, sub_self 1⟩
    · rw [Finset.addDiffCount_self_zero, hcard]
      decide
  exact ⟨A, e, rfl, hcard, hconv, he_conv, he_img, hprod5, hdiff2⟩

/-- Hypothesis-sharpness counterexample showing that the additive convexity hypothesis in
`IsAddConvex.addSumCount_le` is essential: the arithmetic progression
`A = {1, 2, ..., 30000} ⊆ ℝ` is not additively convex and has
`addSumCount A A 30001 = 30000 > 29 * (30000 : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem exists_nonconvex_addSumCount_counterexample :
    ∃ (A : Finset ℝ) (C : ℝ),
      ¬ A.IsAddConvex ∧
      A.card = 30000 ∧
      C = 30001 ∧
      PaperLib.Finset.addSumCount A A C = 30000 ∧
      29 * (A.card : ℝ) ^ (2 / 3 : ℝ) < (PaperLib.Finset.addSumCount A A C : ℝ) := by
  classical
  obtain ⟨A, hA_def⟩ : ∃ A : Finset ℝ,
      A = (Finset.Icc 1 30000).image (Nat.cast : ℕ → ℝ) := ⟨_, rfl⟩
  have hcard : A.card = 30000 := by
    rw [hA_def, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
  have hnot_conv : ¬ A.IsAddConvex := by
    rw [hA_def, Finset.isAddConvex_image_Icc_nat_iff (fun x _ y _ hxy ↦ Nat.cast_lt.mpr hxy)]
    intro h
    have h1 := h 1 (by decide) (by decide)
    norm_num at h1
  have hprod : PaperLib.Finset.addSumCount A A 30001 = 30000 := by
    rw [PaperLib.Finset.addSumCount_def]
    have hbij : ((A ×ˢ A).filter fun p : ℝ × ℝ ↦ p.1 + p.2 = 30001).card =
        (Finset.Icc 1 30000).card := by
      refine Finset.card_bij (fun p _ ↦ Nat.floor p.1) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        rw [Finset.mem_filter, Finset.mem_product, hA_def, Finset.mem_image] at hp
        rcases hp.1.1 with ⟨k, hk, rfl⟩
        simpa [Nat.floor_natCast] using hk
      · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hfl
        rw [Finset.mem_filter, Finset.mem_product, hA_def, Finset.mem_image] at hp₁ hp₂
        rcases hp₁.1.1 with ⟨k₁, _, rfl⟩
        rcases hp₂.1.1 with ⟨k₂, _, rfl⟩
        simp only [Nat.floor_natCast] at hfl
        subst hfl
        exact Prod.ext rfl (by linarith [hp₁.2, hp₂.2])
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk' : 30001 - k ∈ Finset.Icc 1 30000 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine ⟨((k : ℝ), ((30001 - k : ℕ) : ℝ)), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hA_def ▸ Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hk),
            hA_def ▸ Finset.mem_image_of_mem _ hk'⟩, ?_⟩, Nat.floor_natCast k⟩
        have hsum : k + (30001 - k) = 30001 := by omega
        dsimp only
        exact_mod_cast hsum
    rw [hbij, Nat.card_Icc]
  have hlt : 29 * (A.card : ℝ) ^ (2 / 3 : ℝ) < (PaperLib.Finset.addSumCount A A 30001 : ℝ) := by
    rw [hcard, hprod]
    by_contra hle
    push Not at hle
    have hcube : ((30000 : ℕ) : ℝ) ^ 3 ≤ (29 * ((30000 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hle 3
    rw [mul_pow, rpow_two_thirds_cube (by norm_num)] at hcube
    norm_num at hcube
  exact ⟨A, 30001, hnot_conv, hcard, rfl, hprod, hlt⟩

end Witnesses

end Finset
