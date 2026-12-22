module

public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.Analysis.SpecialFunctions.MeijerG.ContourShift
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Slater's Left-Contour Residue Expansion for Meijer $G$-Functions

This module proves Slater's expansion of the Mellin–Barnes Meijer $G$-function
$G^{p, 0}_{p, p}(u \mid a_1, \dots, a_p ; b_1, \dots, b_p)$ on the unit interval $0 < u < 1$ as a
finite sum of generalized hypergeometric functions ${}_pF_{p-1}(u)$ (Slater, *Generalized
Hypergeometric Functions*, §4.6; Prudnikov, Brychkov, and Marichev, *Integrals and Series, Vol. 3*,
§8.2.2; DLMF §16.17.2), together with its $p = 4$ specialization and concrete sharpness witnesses.

## Main declarations

* `Complex.inv_Gamma_sub_natCast`, `Complex.Gamma_sub_natCast`: backward integer-shift identities
  relating $\Gamma(z - k)^{-1}$ and $\Gamma(z - k)$ to rising Pochhammer symbols $(1 - z)_k$.
* `Real.meijerG_self_zero_eq_sum_generalized`: Slater's left-contour residue expansion for
  $G^{n+1, 0}_{n+1, n+1}(u \mid a ; b)$ on $0 < u < 1$ under distinct-pole separation
  $b_{j_1} - b_{j_2} \notin \mathbb{Z}$ ($j_1 \neq j_2$) and vertical-strip $L^1$ decay
  $\sum_{j=0}^n (b_j - a_j) < -1$.
* `Real.meijerG_four_zero_eq_sum_generalized`: specialization to $G^{4, 0}_{4, 4}(u \mid a ; b)$ in
  terms of four ${}_4F_3(u)$ hypergeometric series.
* `Real.meijerG_one_zero_two_zero_half`, `Real.slater_four_zero_hypotheses_witness`,
  `Real.meijerG_four_zero_ne_slater_at_zero`, `Real.not_slater_distinct_poles_coincident`:
  concrete evaluation, non-vacuity, and boundary sharpness witnesses.

## References

* K. A. Penson, K. Górska, A. Horzela, G. H. E. Duchamp, *Hausdorff moment problem for
  combinatorial numbers of Brown and Tutte: exact solution*, arXiv:2209.06574 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Finset Polynomial
open scoped Topology Interval

namespace Complex

/-! ### Backward integer-shift identities for the Gamma function -/

/-- Unconditional backward integer-shift identity for the reciprocal Gamma function:
$(\Gamma(z - k))^{-1} = (-1)^k (1 - z)_k (\Gamma(z))^{-1}$ for all $z \in \mathbb{C}$ and
$k \in \mathbb{N}$. -/
theorem inv_Gamma_sub_natCast (z : ℂ) (k : ℕ) :
    (Gamma (z - k))⁻¹ = (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 - z) * (Gamma z)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : z - ((k + 1 : ℕ) : ℂ) = (z - k) - 1 := by push_cast; ring
    have hstep : (z - k) - 1 = -((1 - z) + k) := by ring
    rw [hsub, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((z - k) - 1),
      sub_add_cancel, ih, hstep, ascPochhammer_succ_eval, pow_succ]
    ring

/-- Backward integer-shift identity for $\Gamma(z - k)$ when $z \notin \mathbb{N}$:
$\Gamma(z - k) = \Gamma(z) / ((-1)^k (1 - z)_k)$. -/
theorem Gamma_sub_natCast {z : ℂ} (k : ℕ) (hz : ∀ m : ℕ, z ≠ (m : ℂ)) :
    Gamma (z - k) = Gamma z / ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 - z)) := by
  have hpoch_ne : (ascPochhammer ℂ k).eval (1 - z) ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      refine mul_ne_zero ih fun h0 ↦ hz (k + 1) ?_
      push_cast; linear_combination -h0
  have hden_ne : (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 - z) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num)) hpoch_ne
  by_cases hneg : ∃ r : ℕ, z = -(r : ℂ)
  · obtain ⟨r, rfl⟩ := hneg
    rw [show -(r : ℂ) - (k : ℂ) = -((r + k : ℕ) : ℂ) by push_cast; ring,
      Complex.Gamma_neg_nat_eq_zero, Complex.Gamma_neg_nat_eq_zero, zero_div]
  · push Not at hneg
    have hΓz : Gamma z ≠ 0 := Complex.Gamma_ne_zero hneg
    have hinv := inv_Gamma_sub_natCast z k
    have hΓ_ne : Gamma (z - k) ≠ 0 := fun h0 ↦ by
      rw [h0, inv_zero] at hinv
      exact mul_ne_zero hden_ne (inv_ne_zero hΓz) hinv.symm
    rw [eq_div_iff hden_ne]
    calc
      Gamma (z - k) * ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 - z)) =
          Gamma (z - k) * ((Gamma (z - k))⁻¹ * Gamma z) := by
        rw [hinv, mul_assoc, inv_mul_cancel₀ hΓz, mul_one]
      _ = Gamma z := by rw [← mul_assoc, mul_inv_cancel₀ hΓ_ne, one_mul]

end Complex

namespace Real

/-! ### Private analytic estimates on vertical strips and left contours -/

private lemma differentiableAt_inv_Gamma_everywhere (w : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) w := by
  by_cases hw : ∀ m : ℕ, w ≠ -(m : ℂ)
  · exact (Complex.differentiableAt_Gamma w hw).inv (Complex.Gamma_ne_zero hw)
  · push Not at hw; obtain ⟨m, rfl⟩ := hw
    exact (Complex.hasDerivAt_inv_Gamma_neg_nat m).differentiableAt

private lemma continuous_finset_prod' {ι α R : Type*} [TopologicalSpace α] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) (f : ι → α → R)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma meijerGKernel_self_zero_eq {n : ℕ} (a b : Fin (n + 1) → ℝ) (s : ℂ) :
    Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) s =
      (∏ j : Fin (n + 1), Complex.Gamma ((b j : ℂ) + s)) *
        (∏ i : Fin (n + 1), (Complex.Gamma ((a i : ℂ) + s))⁻¹) := by
  rw [Complex.meijerGKernel_def]
  simp only [Nat.not_lt_zero, ↓reduceIte, Fin.is_lt]

private lemma exists_strip_meijerGKernel_bound {n : ℕ} (a b : Fin (n + 1) → ℝ) (σ₀ σ₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ (∑ j : Fin (n + 1), (b j - a j)) := by
  have hnum : ∀ j : Fin (n + 1), ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((b j : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        c * |t| ^ (b j + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := fun j ↦ by
    obtain ⟨_, c₂, _, hc₂, hbd⟩ := Complex.exists_vertical_strip_Gamma_bounds (b j + σ₀) (b j + σ₁)
    refine ⟨c₂, hc₂, fun σ hσ t ht ↦ ?_⟩
    rw [show (b j : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((b j + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring]
    exact (hbd (b j + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).2
  have hden : ∀ i : Fin (n + 1), ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Icc σ₀ σ₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gamma ((a i : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        c * |t| ^ (-(a i + σ - 1 / 2)) * Real.exp (Real.pi * |t| / 2) := fun i ↦ by
    obtain ⟨c₁, _, hc₁, _, hbd⟩ := Complex.exists_vertical_strip_Gamma_bounds (a i + σ₀) (a i + σ₁)
    refine ⟨c₁⁻¹, inv_pos.mpr hc₁, fun σ hσ t ht ↦ ?_⟩
    rw [show (a i : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((a i + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, norm_inv]
    have ht_pos : 0 < |t| := by linarith
    have hpos : 0 < c₁ * |t| ^ (a i + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) :=
      mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos ht_pos _)) (Real.exp_pos _)
    refine (inv_anti₀ hpos (hbd (a i + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).1).trans
      (le_of_eq ?_)
    rw [mul_inv, mul_inv, Real.rpow_neg ht_pos.le, ← Real.exp_neg,
      show -(-Real.pi * |t| / 2) = Real.pi * |t| / 2 by ring]
  choose cnum hcnum_pos hcnum_bd using hnum
  choose cden hcden_pos hcden_bd using hden
  refine ⟨(∏ j : Fin (n + 1), cnum j) * (∏ i : Fin (n + 1), cden i),
    mul_pos (Finset.prod_pos fun j _ ↦ hcnum_pos j) (Finset.prod_pos fun i _ ↦ hcden_pos i),
    fun σ hσ t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith
  rw [meijerGKernel_self_zero_eq, norm_mul, norm_prod, norm_prod]
  have hprod1 : (∏ j : Fin (n + 1), ‖Complex.Gamma ((b j : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖) ≤
      (∏ j : Fin (n + 1), cnum j) * |t| ^ (∑ j : Fin (n + 1), (b j + σ - 1 / 2)) *
        Real.exp ((n + 1 : ℝ) * (-Real.pi * |t| / 2)) := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ hcnum_bd j σ hσ t ht)).trans ?_
    simp_rw [Finset.prod_mul_distrib]
    rw [← Real.rpow_sum_of_pos ht_pos, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← exp_natCast_mul, Nat.cast_add, Nat.cast_one]
  have hprod2 : (∏ i : Fin (n + 1), ‖(Complex.Gamma ((a i : ℂ) + ((σ : ℂ) +
      (t : ℂ) * Complex.I)))⁻¹‖) ≤
      (∏ i : Fin (n + 1), cden i) * |t| ^ (∑ i : Fin (n + 1), -(a i + σ - 1 / 2)) *
        Real.exp ((n + 1 : ℝ) * (Real.pi * |t| / 2)) := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ hcden_bd i σ hσ t ht)).trans ?_
    simp_rw [Finset.prod_mul_distrib]
    rw [← Real.rpow_sum_of_pos ht_pos, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← exp_natCast_mul, Nat.cast_add, Nat.cast_one]
  have hcnum_nn : 0 ≤ ∏ j : Fin (n + 1), cnum j := Finset.prod_nonneg fun j _ ↦ (hcnum_pos j).le
  refine (mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  have hsum_eq : (∑ j : Fin (n + 1), (b j + σ - 1 / 2)) +
      (∑ i : Fin (n + 1), -(a i + σ - 1 / 2)) = ∑ j : Fin (n + 1), (b j - a j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc _ = (∏ j : Fin (n + 1), cnum j) * (∏ i : Fin (n + 1), cden i) *
          (|t| ^ (∑ j : Fin (n + 1), (b j + σ - 1 / 2)) *
            |t| ^ (∑ i : Fin (n + 1), -(a i + σ - 1 / 2))) *
          (Real.exp ((n + 1 : ℝ) * (-Real.pi * |t| / 2)) *
            Real.exp ((n + 1 : ℝ) * (Real.pi * |t| / 2))) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht_pos, ← Real.exp_add,
        show (n + 1 : ℝ) * (-Real.pi * |t| / 2) + (n + 1 : ℝ) * (Real.pi * |t| / 2) = 0 by ring,
        Real.exp_zero, mul_one, hsum_eq]

private lemma continuous_meijerGKernel_vertical {n : ℕ} (a b : Fin (n + 1) → ℝ) {σ : ℝ}
    (hσ : ∀ (j : Fin (n + 1)) (m : ℕ), σ + b j ≠ -(m : ℝ)) :
    Continuous fun t : ℝ ↦
      Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  simp_rw [meijerGKernel_self_zero_eq]
  refine Continuous.mul (continuous_finset_prod' Finset.univ _ fun j _ ↦ ?_)
    (continuous_finset_prod' Finset.univ _ fun i _ ↦ ?_)
  · refine continuous_iff_continuousAt.mpr fun t ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
    by_cases ht : t = 0
    · subst ht; have hre : b j + σ = -(m : ℝ) := by simpa using congrArg Complex.re hm
      exact hσ j m (by linarith)
    · exact ht (by simpa using congrArg Complex.im hm)
  · exact continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_inv_Gamma_everywhere _).continuousAt.comp (by fun_prop)

private lemma integrableOn_abs_rpow_compl_Icc {α : ℝ} (hα : α < -1) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ α) (Set.Icc (-1 : ℝ) 1)ᶜ volume := by
  have hsplit : (Set.Icc (-1 : ℝ) 1)ᶜ = Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
    ext x
    simp only [mem_compl_iff, Set.mem_Icc, not_and_or, not_le, mem_union, Set.mem_Iio, Set.mem_Ioi]
  rw [hsplit]
  have hpos : IntegrableOn (fun t : ℝ ↦ t ^ α) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt hα zero_lt_one
  refine IntegrableOn.union ?_
    (hpos.congr_fun (fun t (ht : 1 < t) ↦ by rw [abs_of_pos (by linarith)]) measurableSet_Ioi)
  have hneg : IntegrableOn (fun t : ℝ ↦ (-t) ^ α) (Iio (-1 : ℝ)) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ t ^ α) (s := Ioi (1 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by ext x; simp [lt_neg]
    rw [hpre] at hcomp
    exact hcomp.mpr hpos
  exact hneg.congr_fun (fun t (ht : t < -1) ↦ by rw [abs_of_neg (by linarith)]) measurableSet_Iio

private lemma verticalIntegrable_meijerGKernel_of_non_neg_nat {n : ℕ} (a b : Fin (n + 1) → ℝ)
    {σ : ℝ} (hσ : ∀ (j : Fin (n + 1)) (m : ℕ), σ + b j ≠ -(m : ℝ))
    (hsum : (∑ j : Fin (n + 1), (b j - a j)) < -1) :
    Complex.VerticalIntegrable
      (Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))) σ := by
  rw [Complex.VerticalIntegrable]
  have hcont := continuous_meijerGKernel_vertical a b hσ
  obtain ⟨C, _, hbd⟩ := exists_strip_meijerGKernel_bound a b σ σ
  rw [← integrableOn_univ, ← union_compl_self (Set.Icc (-1 : ℝ) 1)]
  refine IntegrableOn.union hcont.integrableOn_Icc
    (((integrableOn_abs_rpow_compl_Icc hsum).const_mul C).mono'
      hcont.aestronglyMeasurable.restrict ?_)
  filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with t ht
  have ht_not : ¬ (-1 ≤ t ∧ t ≤ 1) := by simpa [Set.mem_Icc] using ht
  have ht1 : 1 ≤ |t| := by
    rcases not_and_or.mp ht_not with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hbd σ (left_mem_Icc.mpr le_rfl) t ht1

private lemma tendsto_horizontal_meijerG_integrand {n : ℕ} (a b : Fin (n + 1) → ℝ)
    {u c₀ c₁ : ℝ} (hu0 : 0 < u) (hc : c₀ ≤ c₁)
    (hsum : (∑ j : Fin (n + 1), (b j - a j)) < -1) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ ↦ ∫ σ : ℝ in c₀..c₁,
      (u : ℂ) ^ (-((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) *
        Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
          ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_strip_meijerGKernel_bound a b c₀ c₁
  set M : ℝ := max (u ^ (-c₀)) (u ^ (-c₁)) * C
  refine squeeze_zero_norm'
    (a := fun T : ℝ ↦ (c₁ - c₀) * (M * T ^ (∑ j : Fin (n + 1), (b j - a j)))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_eq : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := c₁)
      (f := fun σ : ℝ ↦
        (u : ℂ) ^ (-((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) *
          Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
            ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
      (C := M * T ^ (∑ j : Fin (n + 1), (b j - a j))) fun σ hσ ↦ ?_
    · refine hle.trans (le_of_eq ?_)
      rw [abs_of_nonneg (sub_nonneg.mpr hc), mul_comm (c₁ - c₀)]
    · rw [uIoc_of_le hc] at hσ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
        show (-((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)).re = -σ by simp]
      have hu_le : u ^ (-σ) ≤ max (u ^ (-c₀)) (u ^ (-c₁)) := by
        rcases le_total u 1 with hu1 | hu1
        · exact (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith [hσ.2])).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hσ.1])).trans (le_max_left _ _)
      have hK_le := hbd σ ⟨hσ.1.le, hσ.2⟩ (sgn * T) (by linarith)
      rw [hT_eq] at hK_le
      exact (mul_le_mul hu_le hK_le (norm_nonneg _) (by positivity)).trans
        (le_of_eq (by dsimp [M]; ring))
  · simpa using ((tendsto_rpow_neg_atTop
      (show 0 < -(∑ j : Fin (n + 1), (b j - a j)) by linarith)).const_mul M).const_mul (c₁ - c₀)

private lemma meijerGKernel_self_zero_reflection {n : ℕ} (a b : Fin (n + 1) → ℝ) {s : ℂ}
    (hsin : ∀ j : Fin (n + 1), Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + s)) ≠ 0)
    (ha_re : ∀ i : Fin (n + 1), ((a i : ℂ) + s).re ≤ 0) :
    Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) s =
      (∏ j : Fin (n + 1),
        Complex.sin ((Real.pi : ℂ) * ((a j : ℂ) + s)) /
          Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + s))) *
      (∏ j : Fin (n + 1),
        Complex.Gamma (1 - (a j : ℂ) - s) / Complex.Gamma (1 - (b j : ℂ) - s)) := by
  rw [meijerGKernel_self_zero_eq]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb_refl : ∀ j : Fin (n + 1),
      Complex.Gamma ((b j : ℂ) + s) =
        (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + s)) *
          Complex.Gamma (1 - (b j : ℂ) - s)) := fun j ↦ by
    have href := Complex.Gamma_mul_Gamma_one_sub ((b j : ℂ) + s)
    rw [show 1 - ((b j : ℂ) + s) = 1 - (b j : ℂ) - s by ring] at href
    have hΓ1_ne : Complex.Gamma (1 - (b j : ℂ) - s) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at href; exact div_ne_zero hpi_ne (hsin j) href.symm
    have hmul : Complex.Gamma ((b j : ℂ) + s) * Complex.Gamma (1 - (b j : ℂ) - s) *
        Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + s)) = (Real.pi : ℂ) := by
      rw [href, div_mul_cancel₀ _ (hsin j)]
    rw [eq_div_iff (mul_ne_zero (hsin j) hΓ1_ne)]; linear_combination hmul
  have ha_refl : ∀ i : Fin (n + 1),
      (Complex.Gamma ((a i : ℂ) + s))⁻¹ =
        Complex.sin ((Real.pi : ℂ) * ((a i : ℂ) + s)) *
          Complex.Gamma (1 - (a i : ℂ) - s) / (Real.pi : ℂ) := fun i ↦ by
    by_cases hpole : ∃ m : ℕ, (a i : ℂ) + s = -(m : ℂ)
    · obtain ⟨m, hm⟩ := hpole
      rw [hm, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_neg, Complex.sin_neg,
        mul_comm (Real.pi : ℂ), Complex.sin_nat_mul_pi, neg_zero, zero_mul, zero_div]
    · push Not at hpole
      have hΓ_ne : Complex.Gamma ((a i : ℂ) + s) ≠ 0 := Complex.Gamma_ne_zero hpole
      have hre1 : 0 < (1 - (a i : ℂ) - s).re := by
        have hre := ha_re i; simp only [Complex.add_re, Complex.ofReal_re] at hre
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith
      have hΓ1_ne : Complex.Gamma (1 - (a i : ℂ) - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre1
      have href := Complex.Gamma_mul_Gamma_one_sub ((a i : ℂ) + s)
      rw [show 1 - ((a i : ℂ) + s) = 1 - (a i : ℂ) - s by ring] at href
      have hsin_a : Complex.sin ((Real.pi : ℂ) * ((a i : ℂ) + s)) ≠ 0 := fun hs0 ↦ by
        rw [hs0, div_zero] at href; exact mul_ne_zero hΓ_ne hΓ1_ne href
      have hmul : Complex.Gamma ((a i : ℂ) + s) * Complex.Gamma (1 - (a i : ℂ) - s) *
          Complex.sin ((Real.pi : ℂ) * ((a i : ℂ) + s)) = (Real.pi : ℂ) := by
        rw [href, div_mul_cancel₀ _ hsin_a]
      rw [eq_div_iff hpi_ne, inv_mul_eq_iff_eq_mul₀ hΓ_ne]; linear_combination -hmul
  simp_rw [hb_refl, ha_refl, div_eq_mul_inv, mul_inv, Finset.prod_mul_distrib]
  have hpi_prod : (∏ _j : Fin (n + 1), (Real.pi : ℂ)) *
      (∏ _i : Fin (n + 1), (Real.pi : ℂ)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun _ _ ↦ mul_inv_cancel₀ hpi_ne
  calc
    (∏ _j : Fin (n + 1), (Real.pi : ℂ)) *
        ((∏ j : Fin (n + 1), (Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + s)))⁻¹) *
          (∏ j : Fin (n + 1), (Complex.Gamma (1 - (b j : ℂ) - s))⁻¹)) *
        ((∏ i : Fin (n + 1), Complex.sin ((Real.pi : ℂ) * ((a i : ℂ) + s))) *
          (∏ i : Fin (n + 1), Complex.Gamma (1 - (a i : ℂ) - s)) *
          (∏ _i : Fin (n + 1), (Real.pi : ℂ)⁻¹)) =
      ((∏ _j : Fin (n + 1), (Real.pi : ℂ)) * (∏ _i : Fin (n + 1), (Real.pi : ℂ)⁻¹)) *
        ((∏ j : Fin (n + 1), Complex.sin ((Real.pi : ℂ) * ((a j : ℂ) + s))) *
          (∏ j : Fin (n + 1), (Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + s)))⁻¹)) *
        ((∏ j : Fin (n + 1), Complex.Gamma (1 - (a j : ℂ) - s)) *
          (∏ j : Fin (n + 1), (Complex.Gamma (1 - (b j : ℂ) - s))⁻¹)) := by ring
    _ = _ := by rw [hpi_prod, one_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private lemma exists_uniform_sin_ratio_bound {n : ℕ} (a b : Fin (n + 1) → ℝ) {c₀ : ℝ}
    (hc₀ : ∀ (j : Fin (n + 1)) (m : ℤ), c₀ + b j ≠ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t : ℝ),
      (∀ j : Fin (n + 1),
        Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≠ 0) ∧
      ‖∏ j : Fin (n + 1),
        Complex.sin ((Real.pi : ℂ) * ((a j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I)) /
          Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
            C := by
  have hsingle : ∀ j : Fin (n + 1), ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (t : ℝ),
      Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 ∧
      ‖Complex.sin ((Real.pi : ℂ) * ((a j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I)) /
        Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          ε⁻¹ := fun j ↦ by
    have hsin0 : Real.sin (Real.pi * (c₀ + b j)) ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
      exact hc₀ j k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
    set δ : ℝ := min |Real.sin (Real.pi * (c₀ + b j))| 1
    have hδ : 0 < δ := lt_min (abs_pos.mpr hsin0) zero_lt_one
    refine ⟨δ, hδ, fun N t ↦ ?_⟩
    have hsin_shift : |Real.sin (Real.pi * (c₀ + b j - N))| =
        |Real.sin (Real.pi * (c₀ + b j))| := by
      rw [show Real.pi * (c₀ + b j - N) = Real.pi * (c₀ + b j) - N * Real.pi by ring,
        Real.sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsq_b : ‖Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) +
        (t : ℂ) * Complex.I))‖ ^ 2 =
        Real.sin (Real.pi * (c₀ + b j)) ^ 2 + Real.sinh (Real.pi * t) ^ 2 := by
      rw [show (Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          ((Real.pi * (c₀ + b j - N) : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ExplicitPrimeAbundancy.sq_norm_sin_add_mul_I, ← sq_abs, hsin_shift, sq_abs]
    have hsq_a : ‖Complex.sin ((Real.pi : ℂ) * ((a j : ℂ) + ((c₀ - N : ℝ) : ℂ) +
        (t : ℂ) * Complex.I))‖ ^ 2 =
        Real.sin (Real.pi * (c₀ + a j - N)) ^ 2 + Real.sinh (Real.pi * t) ^ 2 := by
      rw [show (Real.pi : ℂ) * ((a j : ℂ) + ((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          ((Real.pi * (c₀ + a j - N) : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ExplicitPrimeAbundancy.sq_norm_sin_add_mul_I]
    have hden_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) +
        (t : ℂ) * Complex.I))‖ := by
      by_contra h0
      have h0' : ‖Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) +
          (t : ℂ) * Complex.I))‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [h0', sq, zero_mul] at hsq_b
      linarith [add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hsin0)
        (sq_nonneg (Real.sinh (Real.pi * t)))]
    refine ⟨norm_ne_zero_iff.mp hden_pos.ne', ?_⟩
    rw [norm_div, div_le_iff₀ hden_pos]
    have hsq_cmp : ‖Complex.sin ((Real.pi : ℂ) * ((a j : ℂ) + ((c₀ - N : ℝ) : ℂ) +
        (t : ℂ) * Complex.I))‖ ^ 2 ≤
        (δ⁻¹ * ‖Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) + ((c₀ - N : ℝ) : ℂ) +
          (t : ℂ) * Complex.I))‖) ^ 2 := by
      rw [hsq_a, mul_pow, hsq_b]
      have hsin_le1 : Real.sin (Real.pi * (c₀ + a j - N)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hδ1 : δ ^ 2 ≤ Real.sin (Real.pi * (c₀ + b j)) ^ 2 :=
        (pow_le_pow_left₀ hδ.le (min_le_left _ _) 2).trans (le_of_eq (sq_abs _))
      have hδ2 : δ ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ hδ.le (min_le_right _ _) 2).trans (le_of_eq (one_pow 2))
      have hmul_le : δ ^ 2 * (1 + Real.sinh (Real.pi * t) ^ 2) ≤
          Real.sin (Real.pi * (c₀ + b j)) ^ 2 + Real.sinh (Real.pi * t) ^ 2 := by
        nlinarith [sq_nonneg (Real.sinh (Real.pi * t))]
      have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
      calc
        Real.sin (Real.pi * (c₀ + a j - N)) ^ 2 + Real.sinh (Real.pi * t) ^ 2 ≤
            (δ ^ 2)⁻¹ * (δ ^ 2 * (1 + Real.sinh (Real.pi * t) ^ 2)) := by
          rw [inv_mul_cancel_left₀ hδ_sq_pos.ne']; linarith
        _ ≤ (δ⁻¹) ^ 2 * (Real.sin (Real.pi * (c₀ + b j)) ^ 2 + Real.sinh (Real.pi * t) ^ 2) := by
          rw [← inv_pow]; exact mul_le_mul_of_nonneg_left hmul_le (by positivity)
    by_contra hgt; push Not at hgt
    have hsq_gt := pow_lt_pow_left₀ (n := 2) hgt
      (mul_nonneg (inv_nonneg.mpr hδ.le) hden_pos.le) (by norm_num)
    linarith
  choose ε hε_pos hε_bd using hsingle
  refine ⟨∏ j : Fin (n + 1), (ε j)⁻¹, Finset.prod_pos fun j _ ↦ inv_pos.mpr (hε_pos j),
    fun N t ↦ ⟨fun j ↦ (hε_bd j N t).1, ?_⟩⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ (hε_bd j N t).2)

private lemma gamma_div_sub_step_norm_le {α β t R : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hR : 1 + |α - β| / β ≤ R) :
    ‖Complex.Gamma (((α + 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
      Complex.Gamma (((β + 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ ≤
      R * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I) /
        Complex.Gamma ((β : ℂ) - (t : ℂ) * Complex.I)‖ := by
  have hα_ne : (α : ℂ) - (t : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hβ_ne : (β : ℂ) - (t : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  rw [show ((α + 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I = ((α : ℂ) - (t : ℂ) * Complex.I) + 1 by
        push_cast; ring,
    show ((β + 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I = ((β : ℂ) - (t : ℂ) * Complex.I) + 1 by
        push_cast; ring,
    Complex.Gamma_add_one _ hα_ne, Complex.Gamma_add_one _ hβ_ne,
    mul_div_mul_comm, norm_mul, norm_div]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hden_pos : 0 < ‖(β : ℂ) - (t : ℂ) * Complex.I‖ := norm_pos_iff.mpr hβ_ne
  rw [div_le_iff₀ hden_pos]
  have htri : ‖(α : ℂ) - (t : ℂ) * Complex.I‖ ≤ ‖(β : ℂ) - (t : ℂ) * Complex.I‖ + |α - β| := by
    rw [show (α : ℂ) - (t : ℂ) * Complex.I =
      ((β : ℂ) - (t : ℂ) * Complex.I) + ((α - β : ℝ) : ℂ) by push_cast; ring]
    exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
  have hβ_le : β ≤ ‖(β : ℂ) - (t : ℂ) * Complex.I‖ := by
    have hre : ((β : ℂ) - (t : ℂ) * Complex.I).re = β := by simp
    calc β = |((β : ℂ) - (t : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos hβ]
      _ ≤ ‖(β : ℂ) - (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
  have hdiv_le : |α - β| / ‖(β : ℂ) - (t : ℂ) * Complex.I‖ ≤ |α - β| / β :=
    div_le_div_of_nonneg_left (abs_nonneg _) hβ hβ_le
  calc ‖(α : ℂ) - (t : ℂ) * Complex.I‖
      ≤ (1 + |α - β| / ‖(β : ℂ) - (t : ℂ) * Complex.I‖) * ‖(β : ℂ) - (t : ℂ) * Complex.I‖ := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']; exact htri
    _ ≤ R * ‖(β : ℂ) - (t : ℂ) * Complex.I‖ := mul_le_mul_of_nonneg_right (by linarith) hden_pos.le

private lemma integrable_gamma_div_sub_prod {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hα : ∀ j : Fin (n + 1), 0 < α j) (hβ : ∀ j : Fin (n + 1), 0 < β j)
    (hsum : (∑ j : Fin (n + 1), (α j - β j)) < -1) :
    Integrable (fun t : ℝ ↦
      ∏ j : Fin (n + 1),
        ‖Complex.Gamma ((α j : ℂ) - (t : ℂ) * Complex.I) /
          Complex.Gamma ((β j : ℂ) - (t : ℂ) * Complex.I)‖) volume := by
  have hcont : Continuous (fun t : ℝ ↦
      ∏ j : Fin (n + 1),
        ‖Complex.Gamma ((α j : ℂ) - (t : ℂ) * Complex.I) /
          Complex.Gamma ((β j : ℂ) - (t : ℂ) * Complex.I)‖) := by
    refine continuous_finset_prod' Finset.univ _ fun j _ ↦
      Continuous.norm (Continuous.div ?_ ?_ fun t ↦ ?_)
    · refine continuous_iff_continuousAt.mpr fun t ↦
        (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
      have hre := congrArg Complex.re hm; simp at hre; linarith [hα j, Nat.cast_nonneg (α := ℝ) m]
    · refine continuous_iff_continuousAt.mpr fun t ↦
        (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
      have hre := congrArg Complex.re hm; simp at hre; linarith [hβ j, Nat.cast_nonneg (α := ℝ) m]
    · refine Complex.Gamma_ne_zero fun m hm ↦ ?_
      have hre := congrArg Complex.re hm; simp at hre; linarith [hβ j, Nat.cast_nonneg (α := ℝ) m]
  have hbd : ∀ j : Fin (n + 1), ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((α j : ℂ) - (t : ℂ) * Complex.I) /
        Complex.Gamma ((β j : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (α j - β j) := fun j ↦ by
    obtain ⟨_, c₂, _, hc₂, h⟩ := Complex.exists_vertical_Gamma_div_sub_bounds (α j) (β j)
    refine ⟨c₂, hc₂, fun t ht ↦ ?_⟩
    have h1 := (h (-t) (by simpa using ht)).2
    rw [show ((α j : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (α j : ℂ) - (t : ℂ) * Complex.I by
          push_cast; ring,
      show ((β j : ℂ) - ((-t : ℝ) : ℂ) * Complex.I) = (β j : ℂ) + (t : ℂ) * Complex.I by
          push_cast; ring,
      abs_neg, norm_div, Complex.norm_Gamma_sub_mul_I] at h1
    rwa [norm_div, Complex.norm_Gamma_sub_mul_I (α j) t, Complex.norm_Gamma_sub_mul_I (β j) t]
  choose c _ hc_bd using hbd
  rw [← integrableOn_univ, ← union_compl_self (Set.Icc (-1 : ℝ) 1)]
  refine IntegrableOn.union hcont.integrableOn_Icc
    (((integrableOn_abs_rpow_compl_Icc hsum).const_mul (∏ j : Fin (n + 1), c j)).mono'
      hcont.aestronglyMeasurable.restrict ?_)
  filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with t ht
  have ht_not : ¬ (-1 ≤ t ∧ t ≤ 1) := by simpa [Set.mem_Icc] using ht
  have ht1 : 1 ≤ |t| := by
    rcases not_and_or.mp ht_not with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hc_bd j t ht1)).trans
    (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by linarith)]

private lemma left_vertical_gamma_rewrite {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (c₀ t : ℝ) (N₁ d : ℕ) :
    (∏ j : Fin (n + 1),
      ‖Complex.Gamma (1 - (a j : ℂ) - (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) /
        Complex.Gamma (1 - (b j : ℂ) - (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I))‖) =
    ∏ j : Fin (n + 1),
      ‖Complex.Gamma (((1 - a j - c₀ + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
        Complex.Gamma (((1 - b j - c₀ + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ :=
  Finset.prod_congr rfl fun j _ ↦ by
    rw [show 1 - (a j : ℂ) - (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((1 - a j - c₀ + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I by push_cast; ring,
      show 1 - (b j : ℂ) - (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((1 - b j - c₀ + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I by push_cast; ring]

private lemma left_vertical_pow_alg {u R_g : ℝ} (hu0 : 0 < u) (N₁ d : ℕ)
    (hr_pow : R_g = u ^ (-(1 / 2 : ℝ))) :
    u ^ (N₁ + d) * R_g ^ d = u ^ ((N₁ : ℝ) / 2) * (u ^ (1 / 2 : ℝ)) ^ (N₁ + d) := by
  rw [hr_pow, pow_add, ← Real.rpow_natCast u N₁, ← Real.rpow_natCast u d,
    ← Real.rpow_natCast (u ^ (-(1 / 2 : ℝ))) d, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) (N₁ + d),
    ← Real.rpow_mul hu0.le, ← Real.rpow_mul hu0.le,
    ← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
  congr 1; push_cast; ring

private lemma left_vertical_meijerG_integrand_norm_le {n : ℕ} (a b : Fin (n + 1) → ℝ)
    {u c₀ Csin R_g : ℝ} (N₁ d : ℕ) (hu0 : 0 < u) (hCsin : 0 < Csin)
    (hsin1 : ∀ j : Fin (n + 1), ∀ t : ℝ,
      Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) +
        (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ≠ 0)
    (hsin2 : ∀ t : ℝ, ‖∏ j : Fin (n + 1),
      Complex.sin ((Real.pi : ℂ) * ((a j : ℂ) +
        (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))) /
      Complex.sin ((Real.pi : ℂ) * ((b j : ℂ) +
        (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ Csin)
    (ha_re : ∀ i : Fin (n + 1), a i + (c₀ - ((N₁ + d : ℕ) : ℝ)) ≤ 0)
    (hr_pow : R_g = u ^ (-(1 / 2 : ℝ)))
    (g : ℝ → ℝ)
    (hstep : ∀ t : ℝ,
      (∏ j : Fin (n + 1),
        ‖Complex.Gamma (((1 - a j - c₀ + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
          Complex.Gamma (((1 - b j - c₀ + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖) ≤
        R_g ^ d * g t)
    (t : ℝ) :
    ‖(u : ℂ) ^ (-(((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
      Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
        (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (u ^ (-c₀) * u ^ ((N₁ : ℝ) / 2) * Csin * (u ^ (1 / 2 : ℝ)) ^ (N₁ + d)) * g t := by
  have h1 : ‖(u : ℂ) ^ (-(((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ =
      u ^ (-c₀) * u ^ (N₁ + d) := by
    have hre : (-(((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
        -c₀ + ((N₁ + d : ℕ) : ℝ) := by
      simp; ring
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre, Real.rpow_add hu0, Real.rpow_natCast]
  have ha_re_c : ∀ i : Fin (n + 1),
      ((a i : ℂ) + (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ 0 := fun i ↦ by
    have hre : ((a i : ℂ) + (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
        a i + (c₀ - ((N₁ + d : ℕ) : ℝ)) := by simp
    rw [hre]; exact ha_re i
  have hK : ‖Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
      (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Csin * (R_g ^ d * g t) := by
    rw [meijerGKernel_self_zero_reflection a b (fun j ↦ hsin1 j t) ha_re_c, norm_mul]
    refine mul_le_mul (hsin2 t) ?_ (norm_nonneg _) hCsin.le
    rw [norm_prod, left_vertical_gamma_rewrite]
    exact hstep t
  have hpow_alg := left_vertical_pow_alg hu0 N₁ d hr_pow
  have hu_nn : 0 ≤ u ^ (-c₀) * u ^ (N₁ + d) :=
    mul_nonneg (Real.rpow_nonneg hu0.le _) (pow_nonneg hu0.le _)
  have hmul_eq : u ^ (-c₀) * u ^ (N₁ + d) * (Csin * (R_g ^ d * g t)) =
      (u ^ (-c₀) * u ^ ((N₁ : ℝ) / 2) * Csin * (u ^ (1 / 2 : ℝ)) ^ (N₁ + d)) * g t := by
    calc u ^ (-c₀) * u ^ (N₁ + d) * (Csin * (R_g ^ d * g t))
        = u ^ (-c₀) * (u ^ (N₁ + d) * R_g ^ d) * Csin * g t := by ring
      _ = _ := by rw [hpow_alg]; ring
  rw [norm_mul, h1]
  exact (mul_le_mul_of_nonneg_left hK hu_nn).trans hmul_eq.le

private lemma tendsto_left_vertical_meijerG_integral {n : ℕ} (a b : Fin (n + 1) → ℝ)
    {u c₀ : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hc₀ : ∀ (j : Fin (n + 1)) (m : ℤ), c₀ + b j ≠ m)
    (hsum : (∑ j : Fin (n + 1), (b j - a j)) < -1) :
    Tendsto (fun N : ℕ ↦ ∫ t : ℝ,
      (u : ℂ) ^ (-(((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
          (((c₀ - N : ℝ) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨Csin, hCsin, hsin_bd⟩ := exists_uniform_sin_ratio_bound a b hc₀
  set α₀ : Fin (n + 1) → ℝ := fun j ↦ 1 - a j - c₀
  set β₀ : Fin (n + 1) → ℝ := fun j ↦ 1 - b j - c₀
  set r : ℝ := u ^ (-(1 / (2 * (n + 1 : ℝ))))
  have hr_gt1 : 1 < r := by
    dsimp [r]; rw [Real.rpow_neg hu0.le]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos hu0 _)).mpr
      (Real.rpow_lt_one hu0.le hu1 (by positivity))
  have hN1_ex : ∃ N₁ : ℕ, ∀ j : Fin (n + 1), ∀ m : ℕ, N₁ ≤ m →
      0 < α₀ j + m ∧ 0 < β₀ j + m ∧ a j + (c₀ - m) ≤ 0 ∧
      1 + |α₀ j - β₀ j| / (β₀ j + m) ≤ r := by
    have hsingle : ∀ j : Fin (n + 1), ∃ N_j : ℕ, ∀ m : ℕ, N_j ≤ m →
        0 < α₀ j + m ∧ 0 < β₀ j + m ∧ a j + (c₀ - m) ≤ 0 ∧
        1 + |α₀ j - β₀ j| / (β₀ j + m) ≤ r := fun j ↦ by
      have hden_atTop : Tendsto (fun m : ℕ ↦ β₀ j + (m : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (β₀ j) tendsto_natCast_atTop_atTop
      have hnum_atTop : Tendsto (fun m : ℕ ↦ α₀ j + (m : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (α₀ j) tendsto_natCast_atTop_atTop
      have hlim : Tendsto (fun m : ℕ ↦ 1 + |α₀ j - β₀ j| / (β₀ j + (m : ℝ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden_atTop)
      have hev1 : ∀ᶠ m : ℕ in atTop, 1 + |α₀ j - β₀ j| / (β₀ j + (m : ℝ)) ≤ r :=
        ((tendsto_order.mp hlim).2 r hr_gt1).mono fun _ h ↦ h.le
      have hev2 : ∀ᶠ m : ℕ in atTop, (0 : ℝ) < α₀ j + (m : ℝ) :=
        (Filter.tendsto_atTop.mp hnum_atTop 1).mono fun _ h ↦ by linarith
      have hev3 : ∀ᶠ m : ℕ in atTop, (0 : ℝ) < β₀ j + (m : ℝ) :=
        (Filter.tendsto_atTop.mp hden_atTop 1).mono fun _ h ↦ by linarith
      have hev4 : ∀ᶠ m : ℕ in atTop, a j + (c₀ - (m : ℝ)) ≤ 0 := by
        filter_upwards [eventually_ge_atTop (Nat.ceil (max 0 (a j + c₀)))] with m hm
        have hm' : max 0 (a j + c₀) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
        linarith [le_max_right (0 : ℝ) (a j + c₀)]
      obtain ⟨N_j, hN_j⟩ := eventually_atTop.mp (hev2.and (hev3.and (hev4.and hev1)))
      exact ⟨N_j, fun m hm ↦ ⟨(hN_j m hm).1, (hN_j m hm).2.1, (hN_j m hm).2.2.1, (hN_j m hm).2.2.2⟩⟩
    choose Nj hNj using hsingle
    exact ⟨Finset.univ.sup Nj, fun j m hm ↦ hNj j m ((Finset.le_sup (Finset.mem_univ j)).trans hm)⟩
  obtain ⟨N₁, hN₁⟩ := hN1_ex
  set g : ℝ → ℝ := fun t ↦
    ∏ j : Fin (n + 1),
      ‖Complex.Gamma (((α₀ j + N₁ : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
        Complex.Gamma (((β₀ j + N₁ : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖
  have hg_int : Integrable g volume := by
    refine integrable_gamma_div_sub_prod (fun j ↦ α₀ j + N₁) (fun j ↦ β₀ j + N₁)
      (fun j ↦ (hN₁ j N₁ le_rfl).1) (fun j ↦ (hN₁ j N₁ le_rfl).2.1) ?_
    rw [show (∑ j : Fin (n + 1), ((α₀ j + N₁) - (β₀ j + N₁))) =
      ∑ j : Fin (n + 1), (b j - a j) from Finset.sum_congr rfl fun j _ ↦ by dsimp [α₀, β₀]; ring]
    exact hsum
  have hstep_ind : ∀ (d : ℕ) (t : ℝ),
      (∏ j : Fin (n + 1),
        ‖Complex.Gamma (((α₀ j + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
          Complex.Gamma (((β₀ j + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖) ≤
      (r ^ (n + 1)) ^ d * g t := by
    intro d t
    induction d with
    | zero => simp [g]
    | succ d ih =>
      have hprod_step :
          (∏ j : Fin (n + 1),
            ‖Complex.Gamma (((α₀ j + (N₁ + (d + 1) : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
              Complex.Gamma (((β₀ j + (N₁ + (d + 1) : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖) ≤
          (∏ _j : Fin (n + 1), r) *
            (∏ j : Fin (n + 1),
              ‖Complex.Gamma (((α₀ j + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
                Complex.Gamma (((β₀ j + (N₁ + d : ℕ) : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
        rw [show α₀ j + (N₁ + (d + 1) : ℕ) = (α₀ j + (N₁ + d : ℕ)) + 1 by push_cast; ring,
          show β₀ j + (N₁ + (d + 1) : ℕ) = (β₀ j + (N₁ + d : ℕ)) + 1 by push_cast; ring]
        have hprop := hN₁ j (N₁ + d) (Nat.le_add_right N₁ d)
        exact gamma_div_sub_step_norm_le hprop.1 hprop.2.1 (by
          rw [show α₀ j + ((N₁ + d : ℕ) : ℝ) - (β₀ j + ((N₁ + d : ℕ) : ℝ)) = α₀ j - β₀ j by ring]
          exact hprop.2.2.2)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_step
      exact (hprod_step.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans
        (le_of_eq (by rw [pow_succ']; ring))
  have hr_pow : r ^ (n + 1) = u ^ (-(1 / 2 : ℝ)) := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1; push_cast; field_simp
  set C₀ : ℝ := u ^ (-c₀) * u ^ ((N₁ : ℝ) / 2) * Csin * (∫ t : ℝ, g t)
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ C₀ * (u ^ (1 / 2 : ℝ)) ^ N) ?_ ?_
  · filter_upwards [eventually_ge_atTop N₁] with N hN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ t : ℝ,
        ‖(u : ℂ) ^ (-(((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
            (((c₀ - (N₁ + d : ℕ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (u ^ (-c₀) * u ^ ((N₁ : ℝ) / 2) * Csin * (u ^ (1 / 2 : ℝ)) ^ (N₁ + d)) * g t :=
      fun t ↦ left_vertical_meijerG_integrand_norm_le a b (R_g := r ^ (n + 1)) N₁ d hu0 hCsin
        (fun j t' ↦ by
          convert (hsin_bd (N₁ + d) t').1 j using 2; ring)
        (fun t' ↦ by
          convert (hsin_bd (N₁ + d) t').2 using 2
          exact Finset.prod_congr rfl fun j _ ↦ by
            congr 1 <;> congr 1 <;> ring)
        (fun i ↦ (hN₁ i (N₁ + d) (Nat.le_add_right N₁ d)).2.2.1) hr_pow g
        (fun t' ↦ hstep_ind d t') t
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hg_int.const_mul _) (Eventually.of_forall hpt)).trans
      (le_of_eq (by rw [integral_const_mul]; dsimp [C₀]; ring))
  · simpa [C₀] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg hu0.le _) (Real.rpow_lt_one hu0.le hu1 (by norm_num))).const_mul C₀

/-! ### Multi-pole rectangle residue theorem and Slater residue identification -/

private lemma differentiableAt_finset_prod {n : ℕ} (S : Finset (Fin (n + 1)))
    (g : Fin (n + 1) → ℂ → ℂ) (s : ℂ) (hg : ∀ i ∈ S, DifferentiableAt ℂ (g i) s) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ S, g i w) s := by
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).mul (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private def slaterResidue {n : ℕ} (a b : Fin (n + 1) → ℝ) (u : ℝ)
    (j₀ : Fin (n + 1)) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (u : ℂ) ^ (((b j₀ + k : ℝ) : ℂ)) *
    (∏ j ∈ Finset.univ.erase j₀, Complex.Gamma (((b j - b j₀ - k : ℝ) : ℂ))) *
    (∏ i : Fin (n + 1), (Complex.Gamma (((a i - b j₀ - k : ℝ) : ℂ)))⁻¹)


private lemma tendsto_meijerG_integrand_sub_slaterResidue {n : ℕ} (a b : Fin (n + 1) → ℝ)
    {u : ℝ} (hu0 : 0 < u)
    (hb_diff : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → ∀ m : ℤ, b j₁ - b j₂ ≠ m)
    (j₀ : Fin (n + 1)) (k : ℕ) :
    ∃ L : ℂ, Tendsto (fun s : ℂ ↦
      (u : ℂ) ^ (-s) *
        Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) s -
      slaterResidue a b u j₀ k * (s - ((-b j₀ - k : ℝ) : ℂ))⁻¹)
      (𝓝[≠] ((-b j₀ - k : ℝ) : ℂ)) (𝓝 L) := by
  set p : ℂ := ((-b j₀ - k : ℝ) : ℂ)
  set H : ℂ → ℂ := fun s ↦
    (u : ℂ) ^ (-s) *
      (∏ j ∈ Finset.univ.erase j₀, Complex.Gamma ((b j : ℂ) + s)) *
      (∏ i : Fin (n + 1), (Complex.Gamma ((a i : ℂ) + s))⁻¹)
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  have hpow_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (u : ℂ) ^ (-s)) p :=
    (differentiableAt_id.neg).const_cpow (Or.inl hu_ne)
  have hH_diff : DifferentiableAt ℂ H p := by
    refine ((hpow_diff.mul ?_).mul ?_)
    · refine differentiableAt_finset_prod (Finset.univ.erase j₀) _ p fun j hj ↦ ?_
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp p
        ((differentiableAt_const (b j : ℂ)).add differentiableAt_id)
      have hre := congrArg Complex.re hm
      simp only [p, Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      exact hb_diff j j₀ (Finset.ne_of_mem_erase hj) ((k : ℤ) - (m : ℤ)) (by push_cast; linarith)
    · exact differentiableAt_finset_prod Finset.univ _ p fun i _ ↦
        (differentiableAt_inv_Gamma_everywhere _).comp p
          ((differentiableAt_const (a i : ℂ)).add differentiableAt_id)
  obtain ⟨L0, hL0⟩ := Complex.tendsto_gamma_sub_residue_neg_nat k
  have hmap : Tendsto (fun s : ℂ ↦ (b j₀ : ℂ) + s) (𝓝[≠] p) (𝓝[≠] (-(k : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs h0 ↦ hs ?_⟩
    · have hc : ContinuousAt (fun s : ℂ ↦ (b j₀ : ℂ) + s) p :=
        continuousAt_const.add continuousAt_id
      have hval : (b j₀ : ℂ) + p = -(k : ℂ) := by dsimp [p]; push_cast; ring
      have hct := hc.continuousWithinAt (s := {p}ᶜ)
      rw [ContinuousWithinAt, hval] at hct
      exact hct
    · have hmem : s ∈ ({p}ᶜ : Set ℂ) := hs
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hmem
      have h0' : (b j₀ : ℂ) + s = -(k : ℂ) := h0
      have hsp : s = p := by
        have h1 : s = -(k : ℂ) - (b j₀ : ℂ) := eq_sub_of_add_eq' h0'
        rw [h1]; dsimp [p]
        rw [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_natCast]; ring
      exact absurd hsp hmem
  have hgam_lim : Tendsto
      (fun s : ℂ ↦ Complex.Gamma ((b j₀ : ℂ) + s) -
        (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) * (s - p)⁻¹)
      (𝓝[≠] p) (𝓝 L0) := by
    refine (hL0.comp hmap).congr fun s ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show (b j₀ : ℂ) + s - -(k : ℂ) = s - p by dsimp [p]; push_cast; ring]
  obtain ⟨L', hL'⟩ := Complex.tendsto_mul_holomorphic_sub_residue hgam_lim hH_diff
  refine ⟨L', hL'.congr fun s ↦ ?_⟩
  have hprod_eq : (u : ℂ) ^ (-s) *
      Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) s =
      Complex.Gamma ((b j₀ : ℂ) + s) * H s := by
    rw [meijerGKernel_self_zero_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    dsimp [H]; ring
  have hres_eq : (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) * H p = slaterResidue a b u j₀ k := by
    dsimp [H, slaterResidue, p]
    have hpow : -((-b j₀ - k : ℝ) : ℂ) = ((b j₀ + k : ℝ) : ℂ) := by push_cast; ring
    have hb_arg : ∀ j : Fin (n + 1),
        (b j : ℂ) + ((-b j₀ - k : ℝ) : ℂ) = ((b j - b j₀ - k : ℝ) : ℂ) := fun j ↦ by
      push_cast; ring
    have ha_arg : ∀ i : Fin (n + 1),
        (a i : ℂ) + ((-b j₀ - k : ℝ) : ℂ) = ((a i - b j₀ - k : ℝ) : ℂ) := fun i ↦ by
      push_cast; ring
    simp only [hpow, hb_arg, ha_arg]; ring
  rw [hprod_eq, hres_eq]

private lemma slaterResidue_eq_ofReal_generalizedCoeff {n : ℕ} (a b : Fin (n + 1) → ℝ)
    {u : ℝ} (hu0 : 0 < u)
    (hb_diff : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → ∀ m : ℤ, b j₁ - b j₂ ≠ m)
    (j₀ : Fin (n + 1)) (k : ℕ) :
    slaterResidue a b u j₀ k =
      ((u ^ (b j₀) *
          ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
            (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) *
          Hypergeometric.generalizedCoeff
            (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
            (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
            u k : ℝ) : ℂ) := by
  have hpoch1 : (ascPochhammer ℂ k).eval (1 : ℂ) ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      refine mul_ne_zero ih ?_
      norm_cast; omega
  dsimp [slaterResidue]
  have hb_shift : ∀ j ∈ Finset.univ.erase j₀,
      Complex.Gamma (((b j - b j₀ - k : ℝ) : ℂ)) =
        Complex.Gamma ((b j - b j₀ : ℝ) : ℂ) /
          ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (((1 - b j + b j₀ : ℝ) : ℂ))) := by
    intro j hj
    have harg : ((b j - b j₀ - k : ℝ) : ℂ) = ((b j - b j₀ : ℝ) : ℂ) - k := by push_cast; ring
    have h1sub : 1 - ((b j - b j₀ : ℝ) : ℂ) = ((1 - b j + b j₀ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.Gamma_sub_natCast k fun m hm ↦ ?_, h1sub]
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.natCast_re] at hre
    exact hb_diff j j₀ (Finset.ne_of_mem_erase hj) (m : ℤ) (by exact_mod_cast hre)
  have ha_shift : ∀ i : Fin (n + 1),
      (Complex.Gamma (((a i - b j₀ - k : ℝ) : ℂ)))⁻¹ =
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (((1 - a i + b j₀ : ℝ) : ℂ)) *
          (Complex.Gamma ((a i - b j₀ : ℝ) : ℂ))⁻¹ := by
    intro i
    have harg : ((a i - b j₀ - k : ℝ) : ℂ) = ((a i - b j₀ : ℝ) : ℂ) - k := by push_cast; ring
    have h1sub : 1 - ((a i - b j₀ : ℝ) : ℂ) = ((1 - a i + b j₀ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.inv_Gamma_sub_natCast, h1sub]
  have hprod_b : (∏ j ∈ Finset.univ.erase j₀, Complex.Gamma (((b j - b j₀ - k : ℝ) : ℂ))) =
      ((-1 : ℂ) ^ k)⁻¹ ^ n *
        (∏ j ∈ Finset.univ.erase j₀, Complex.Gamma ((b j - b j₀ : ℝ) : ℂ)) *
        (∏ j : Fin n, (ascPochhammer ℂ k).eval (((1 - b (j₀.succAbove j) + b j₀ : ℝ) : ℂ)))⁻¹ := by
    rw [Finset.prod_congr rfl hb_shift]; simp_rw [div_eq_mul_inv, mul_inv, Finset.prod_mul_distrib]
    have hsign : (∏ _j ∈ Finset.univ.erase j₀, ((-1 : ℂ) ^ k)⁻¹) = ((-1 : ℂ) ^ k)⁻¹ ^ n := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel]
    have herase_succ :
        (∏ j ∈ Finset.univ.erase j₀,
          ((ascPochhammer ℂ k).eval (((1 - b j + b j₀ : ℝ) : ℂ)))⁻¹) =
        ∏ j : Fin n,
          ((ascPochhammer ℂ k).eval (((1 - b (j₀.succAbove j) + b j₀ : ℝ) : ℂ)))⁻¹ := by
      let f : Fin (n + 1) → ℂ := fun j ↦
        ((ascPochhammer ℂ k).eval (((1 - b j + b j₀ : ℝ) : ℂ)))⁻¹
      have hf0 : f j₀ ≠ 0 := by
        dsimp [f]
        rw [show ((1 - b j₀ + b j₀ : ℝ) : ℂ) = (1 : ℂ) by push_cast; ring]
        exact inv_ne_zero hpoch1
      exact mul_left_cancel₀ hf0
        ((Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j₀)).trans
          (Fin.prod_univ_succAbove f j₀))
    rw [hsign, herase_succ, Finset.prod_inv_distrib]; ring
  have hprod_a : (∏ i : Fin (n + 1), (Complex.Gamma (((a i - b j₀ - k : ℝ) : ℂ)))⁻¹) =
      ((-1 : ℂ) ^ k) ^ (n + 1) *
        (∏ i : Fin (n + 1), (ascPochhammer ℂ k).eval (((1 - a i + b j₀ : ℝ) : ℂ))) *
        (∏ i : Fin (n + 1), Complex.Gamma ((a i - b j₀ : ℝ) : ℂ))⁻¹ := by
    simp_rw [ha_shift, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_inv_distrib]
  have hupow : (u : ℂ) ^ (((b j₀ + k : ℝ) : ℂ)) = (u : ℂ) ^ (b j₀ : ℂ) * (u : ℂ) ^ k := by
    rw [show ((b j₀ + k : ℝ) : ℂ) = (b j₀ : ℂ) + (k : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne'), Complex.cpow_natCast]
  have hsigns : (-1 : ℂ) ^ k * (((-1 : ℂ) ^ k)⁻¹ ^ n * ((-1 : ℂ) ^ k) ^ (n + 1)) = 1 := by
    have hinv_pow : ((-1 : ℂ) ^ k)⁻¹ ^ n * ((-1 : ℂ) ^ k) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero k (by norm_num)), one_pow]
    calc (-1 : ℂ) ^ k * (((-1 : ℂ) ^ k)⁻¹ ^ n * ((-1 : ℂ) ^ k) ^ (n + 1))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (((-1 : ℂ) ^ k)⁻¹ ^ n * ((-1 : ℂ) ^ k) ^ n) := by
          rw [pow_succ']; ring
      _ = 1 := by rw [hinv_pow, mul_one, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hmap := Hypergeometric.map_generalizedCoeff (Complex.ofRealHom : ℝ →+* ℂ)
    (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
    (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀) u k
  rw [hprod_b, hprod_a, hupow]; simp_rw [Complex.Gamma_ofReal]
  have hcoeff_c :
      ((Hypergeometric.generalizedCoeff
        (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
        (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀) u k : ℝ) : ℂ) =
      ((∏ i : Fin (n + 1), (ascPochhammer ℂ k).eval (((1 - a i + b j₀ : ℝ) : ℂ))) *
        (u : ℂ) ^ k) /
      ((k.factorial : ℂ) *
        ∏ j : Fin n, (ascPochhammer ℂ k).eval (((1 - b (j₀.succAbove j) + b j₀ : ℝ) : ℂ))) := by
    change Complex.ofRealHom _ = _
    rw [hmap, Hypergeometric.generalizedCoeff_def]
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_add]
  push_cast; rw [← Complex.ofReal_cpow hu0.le, hcoeff_c]; simp only [div_eq_mul_inv, mul_inv]
  have hcast_a : (∏ i : Fin (n + 1), (ascPochhammer ℂ k).eval (((1 - a i + b j₀ : ℝ) : ℂ))) =
      ∏ i : Fin (n + 1), (ascPochhammer ℂ k).eval (1 - (a i : ℂ) + (b j₀ : ℂ)) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl
  have hcast_b : (∏ j : Fin n,
      (ascPochhammer ℂ k).eval (((1 - b (j₀.succAbove j) + b j₀ : ℝ) : ℂ))) =
      ∏ j : Fin n, (ascPochhammer ℂ k).eval (1 - (b (j₀.succAbove j) : ℂ) + (b j₀ : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl
  rw [hcast_a, hcast_b]
  calc (-1 : ℂ) ^ k * (k.factorial : ℂ)⁻¹ * (((u ^ (b j₀) : ℝ) : ℂ) * (u : ℂ) ^ k) *
        (((-1 : ℂ) ^ k)⁻¹ ^ n * (∏ j ∈ Finset.univ.erase j₀, (Real.Gamma (b j - b j₀) : ℂ)) *
          (∏ j : Fin n, (ascPochhammer ℂ k).eval (1 - (b (j₀.succAbove j) : ℂ) + (b j₀ : ℂ)))⁻¹) *
        (((-1 : ℂ) ^ k) ^ (n + 1) *
          (∏ i : Fin (n + 1), (ascPochhammer ℂ k).eval (1 - (a i : ℂ) + (b j₀ : ℂ))) *
          (∏ i : Fin (n + 1), (Real.Gamma (a i - b j₀) : ℂ))⁻¹)
      = ((-1 : ℂ) ^ k * (((-1 : ℂ) ^ k)⁻¹ ^ n * ((-1 : ℂ) ^ k) ^ (n + 1))) *
        (((u ^ (b j₀) : ℝ) : ℂ) *
          ((∏ j ∈ Finset.univ.erase j₀, (Real.Gamma (b j - b j₀) : ℂ)) *
            (∏ i : Fin (n + 1), (Real.Gamma (a i - b j₀) : ℂ))⁻¹) *
          ((∏ i : Fin (n + 1), (ascPochhammer ℂ k).eval (1 - (a i : ℂ) + (b j₀ : ℂ))) *
            (u : ℂ) ^ k * ((k.factorial : ℂ)⁻¹ *
              (∏ j : Fin n, (ascPochhammer ℂ k).eval (1 - (b (j₀.succAbove j) : ℂ) +
                (b j₀ : ℂ)))⁻¹))) := by ring
    _ = _ := by rw [hsigns, one_mul]

/-! ### Main Slater expansion theorems and sharpness witnesses -/

private lemma exists_non_int_abscissa_gt {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    ∃ c₀ : ℝ, meijerGAbscissa (n + 1) 0 a b < c₀ ∧
      ∀ (j : Fin (n + 1)) (m : ℤ), c₀ + b j ≠ m := by
  set σ₀ : ℝ := meijerGAbscissa (n + 1) 0 a b
  let bad : Finset ℝ := Finset.univ.image (fun j : Fin (n + 1) ↦ (Int.ceil (σ₀ + b j) : ℝ) - b j)
  obtain ⟨c₀, hc₀_mem, hc₀_not_bad⟩ :=
    ((Set.Ioo_infinite (lt_add_one σ₀)).sdiff bad.finite_toSet).nonempty
  refine ⟨c₀, hc₀_mem.1, fun j m hm ↦ hc₀_not_bad ?_⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨j, Finset.mem_univ j, ?_⟩
  have hceil : Int.ceil (σ₀ + b j) = m :=
    Int.ceil_eq_iff.mpr ⟨by linarith [hc₀_mem.2], by linarith [hc₀_mem.1]⟩
  rw [hceil]; linarith

/-- **Slater's left-contour residue expansion** for $G^{p, 0}_{p, p}(u \mid a ; b)$
($p = n + 1 \ge 1$) on $0 < u < 1$: under distinct lower-pole separation
$b_{j_1} - b_{j_2} \notin \mathbb{Z}$ ($j_1 \neq j_2$) and vertical-strip $L^1$ decay
$\sum_{j=0}^n (b_j - a_j) < -1$,
$$G^{n+1, 0}_{n+1, n+1}(u \mid a ; b) = \sum_{j_0=0}^n u^{b_{j_0}}
  \frac{\prod_{j \ne j_0} \Gamma(b_j - b_{j_0})}{\prod_{i=0}^n \Gamma(a_i - b_{j_0})}
  {}_{n+1}F_n\!\left(\begin{matrix} (1 - a_i + b_{j_0})_{0 \le i \le n} \\
  (1 - b_j + b_{j_0})_{j \ne j_0} \end{matrix}; u\right).$$ -/
theorem meijerG_self_zero_eq_sum_generalized {n : ℕ} (a b : Fin (n + 1) → ℝ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hb_diff : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → ∀ k : ℤ, b j₁ - b j₂ ≠ k)
    (hsum : (∑ j : Fin (n + 1), (b j - a j)) < -1) :
    meijerG (n + 1) 0 a b u =
      ∑ j₀ : Fin (n + 1),
        u ^ (b j₀) *
          ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
            (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) *
          Hypergeometric.generalized
            (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
            (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
            u := by
  have hsep : MeijerGSeparated (n + 1) 0 a b :=
    meijerGSeparated_iff.mpr ⟨le_rfl, Nat.zero_le _, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  set σ₀ : ℝ := meijerGAbscissa (n + 1) 0 a b
  have hvalid₀ := (meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)).2.2.1
  obtain ⟨c₀, hc₀_gt, hc₀_non_int⟩ := exists_non_int_abscissa_gt a b
  set K : ℂ → ℂ :=
    Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
  set F : ℂ → ℂ := fun s ↦ (u : ℂ) ^ (-s) * K s
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  have hvert_c₀ : Complex.VerticalIntegrable K c₀ :=
    verticalIntegrable_meijerGKernel_of_non_neg_nat a b
      (fun j m hm ↦ hc₀_non_int j (-m) (by push_cast; exact hm)) hsum
  have hvert_σ₀ : Complex.VerticalIntegrable K σ₀ :=
    verticalIntegrable_meijerGKernel_of_non_neg_nat a b (fun j m hm ↦ by
      have := hvalid₀ j j.isLt; have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith) hsum
  have hmellin_shift : mellinInv σ₀ K u = mellinInv c₀ K u := by
    set a_strip : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ -b j)
    have ha_lt_σ₀ : a_strip < σ₀ := (Finset.sup'_lt_iff _).mpr fun j _ ↦ hvalid₀ j j.isLt
    refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
      (a := a_strip) (b := c₀ + 1) ⟨ha_lt_σ₀, by linarith⟩
      ⟨ha_lt_σ₀.trans hc₀_gt, lt_add_one c₀⟩ hu0 ?_ hvert_σ₀ hvert_c₀ ?_
    · intro s hs
      have hdiff_s : DifferentiableAt ℂ K s := by
        change DifferentiableAt ℂ
          (fun w : ℂ ↦ Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) w) s
        simp_rw [meijerGKernel_self_zero_eq]
        refine (differentiableAt_finset_prod Finset.univ _ s fun j _ ↦ ?_).mul
          (differentiableAt_finset_prod Finset.univ _ s fun i _ ↦
            (differentiableAt_inv_Gamma_everywhere _).comp s
              (differentiableAt_const _ |>.add differentiableAt_id))
        refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp s
          (differentiableAt_const _ |>.add differentiableAt_id)
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        have hle_a : -b j ≤ a_strip :=
          Finset.le_sup' (fun k : Fin (n + 1) ↦ -b k) (Finset.mem_univ j)
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith [hs.1]
      exact hdiff_s.differentiableWithinAt
    · obtain ⟨C, hCpos, hbd⟩ := exists_strip_meijerGKernel_bound a b (min σ₀ c₀) (max σ₀ c₀)
      intro ε hε
      let E : ℝ := ∑ j : Fin (n + 1), (b j - a j)
      have hE_neg : 0 < -E := by dsimp [E]; linarith
      refine ⟨max 1 ((C / ε) ^ (1 / (-E))), fun t ht σ hσ ↦ ?_⟩
      have ht_pow_ge : (C / ε) ^ (1 / (-E)) ≤ |t| := (le_max_right _ _).trans ht
      have ht_pos : 0 < |t| := by linarith [(le_max_left _ _).trans ht]
      have hpow_le : C / ε ≤ |t| ^ (-E) := by
        have h1 := Real.rpow_le_rpow (by positivity) ht_pow_ge hE_neg.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hE_neg.ne', Real.rpow_one] at h1
      have hrpow_le : |t| ^ E ≤ ε / C := by
        rw [show E = -(-E) by ring, Real.rpow_neg ht_pos.le]
        exact (inv_anti₀ (div_pos hCpos hε) hpow_le).trans (inv_div C ε).le
      calc ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ C * |t| ^ E := hbd σ hσ t ((le_max_left _ _).trans ht)
        _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hrpow_le hCpos.le
        _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hrect_identity : ∀ N : ℕ, 1 ≤ N →
      mellinInv c₀ K u - mellinInv (c₀ - (N : ℝ)) K u =
        ∑ j₀ : Fin (n + 1),
          ((u ^ (b j₀) *
              ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
                (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) : ℝ) : ℂ) *
            ∑ k ∈ (Finset.range (Nat.ceil (max 0
                (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ |b j|) - c₀)) + N +
                  1)).filter
                (fun k : ℕ ↦ c₀ - (N : ℝ) < -b j₀ - (k : ℝ)),
              ((Hypergeometric.generalizedCoeff
                (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
                (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
                u k : ℝ) : ℂ) := by
    intro N hN1
    set c_N : ℝ := c₀ - (N : ℝ)
    have hcN_lt : c_N < c₀ := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega); dsimp [c_N]; linarith
    have hcN_non_int : ∀ (j : Fin (n + 1)) (m : ℤ), c_N + b j ≠ m := fun j m hm ↦
      hc₀_non_int j (m + (N : ℤ)) (by dsimp [c_N] at hm; push_cast; linarith)
    have hvert_cN : Complex.VerticalIntegrable K c_N :=
      verticalIntegrable_meijerGKernel_of_non_neg_nat a b
        (fun j m hm ↦ hcN_non_int j (-m) (by push_cast; exact hm)) hsum
    set Bmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ |b j|)
    set M_N : ℕ := Nat.ceil (max 0 (Bmax - c₀)) + N + 1
    set S_N : Finset (Fin (n + 1) × ℕ) :=
      (Finset.univ ×ˢ Finset.range M_N).filter (fun jk ↦ c_N < -b jk.1 - (jk.2 : ℝ))
    let polePt : Fin (n + 1) × ℕ → ℂ := fun jk ↦ ((-b jk.1 - (jk.2 : ℝ) : ℝ) : ℂ)
    have hpole_inj : Set.InjOn polePt (S_N : Set (Fin (n + 1) × ℕ)) := fun jk₁ _ jk₂ _ heq ↦ by
      have hre := congrArg Complex.re heq; simp only [polePt, Complex.ofReal_re] at hre
      by_cases hj : jk₁.1 = jk₂.1
      · exact Prod.ext hj
          (Nat.cast_injective (show (jk₁.2 : ℝ) = (jk₂.2 : ℝ) by rw [hj] at hre; linarith))
      · exact absurd (by push_cast; linarith) (hb_diff jk₁.1 jk₂.1 hj ((jk₂.2 : ℤ) - (jk₁.2 : ℤ)))
    have hL_ex : ∀ jk ∈ S_N, ∃ L : ℂ,
        Tendsto (fun s : ℂ ↦ F s - slaterResidue a b u jk.1 jk.2 * (s - polePt jk)⁻¹)
          (𝓝[≠] polePt jk) (𝓝 L) := fun jk _ ↦
      tendsto_meijerG_integrand_sub_slaterResidue a b hu0 hb_diff jk.1 jk.2
    choose LMap hLMap using hL_ex
    have hrect_T : ∀ T : ℝ, 1 ≤ T →
        (∫ x : ℝ in c_N..c₀, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in c_N..c₀, F ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-T)..T, F ((c₀ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T)..T, F ((c_N : ℂ) + (y : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) * Complex.I * ∑ jk ∈ S_N, slaterResidue a b u jk.1 jk.2 := by
      intro T hT
      set z : ℂ := (c_N : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
      set w : ℂ := (c₀ : ℂ) + (T : ℂ) * Complex.I
      have hz_re : z.re = c_N := by simp [z]
      have hz_im : z.im = -T := by simp [z]
      have hw_re : w.re = c₀ := by simp [w]
      have hw_im : w.im = T := by simp [w]
      have hpoles_in : ∀ jk ∈ S_N, polePt jk ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
        intro jk hjk
        have hjk_f := (Finset.mem_filter.mp hjk).2
        have hbj_lt : -b jk.1 < c₀ := (hvalid₀ jk.1 jk.1.isLt).trans hc₀_gt
        have hk_nn : (0 : ℝ) ≤ (jk.2 : ℝ) := Nat.cast_nonneg _
        rw [hz_re, hw_re, hz_im, hw_im]
        refine ⟨⟨by simpa [polePt] using hjk_f, by simp only [polePt, Complex.ofReal_re]; linarith⟩,
          ⟨by simp only [polePt, Complex.ofReal_im]; linarith,
           by simp only [polePt, Complex.ofReal_im]; linarith⟩⟩
      have hF_diff : ∀ s ∈ Complex.Rectangle z w, (∀ jk ∈ S_N, s ≠ polePt jk) →
          DifferentiableAt ℂ F s := by
        intro s hs hs_not_P
        dsimp [F, K]; simp_rw [meijerGKernel_self_zero_eq, ← mul_assoc]
        refine (((differentiableAt_id.neg).const_cpow (Or.inl hu_ne)).mul
          (differentiableAt_finset_prod Finset.univ _ s fun j _ ↦ ?_)).mul
          (differentiableAt_finset_prod Finset.univ _ s fun i _ ↦
            (differentiableAt_inv_Gamma_everywhere _).comp s
              (differentiableAt_const _ |>.add differentiableAt_id))
        refine (Complex.differentiableAt_Gamma _ fun k hk ↦ ?_).comp s
          (differentiableAt_const _ |>.add differentiableAt_id)
        have hs_eq : s = polePt (j, k) := by
          dsimp [polePt]; rw [eq_sub_of_add_eq' hk]; push_cast; ring
        have hs_re := hs.1
        rw [hz_re, hw_re, Set.uIcc_of_le hcN_lt.le, Set.mem_preimage, Set.mem_Icc] at hs_re
        have hs_re_eq : s.re = -b j - (k : ℝ) := by rw [hs_eq]; simp [polePt]
        have hbj_le : -b j ≤ Bmax :=
          (neg_le_abs (b j)).trans (Finset.le_sup' (fun r : Fin (n +
            1) ↦ |b r|) (Finset.mem_univ j))
        have hceil_le : Bmax - c₀ ≤ (Nat.ceil (max 0 (Bmax - c₀)) : ℝ) :=
          (le_max_right _ _).trans (Nat.le_ceil _)
        have hM : (M_N : ℝ) = (Nat.ceil (max 0 (Bmax - c₀)) : ℝ) + (N : ℝ) + 1 := by
          dsimp [M_N]; push_cast; ring
        have hk_lt : k < M_N := Nat.cast_lt.mp (show (k : ℝ) < (M_N : ℝ) by linarith [hs_re.1])
        have hne_cN : -b j - (k : ℝ) ≠ c_N := fun heq ↦
          hcN_non_int j (-k) (by push_cast; linarith)
        refine hs_not_P (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j,
          Finset.mem_range.mpr hk_lt⟩, lt_of_le_of_ne (by linarith [hs_re.1]) hne_cN.symm⟩) hs_eq
      simpa [hz_re, hz_im, hw_re, hw_im] using Complex.integral_boundary_rect_eq_of_simple_poles
        S_N polePt (fun jk ↦ slaterResidue a b u jk.1 jk.2)
        (fun jk ↦ if hjk : jk ∈ S_N then LMap jk hjk else 0) hpoles_in hpole_inj hF_diff
        (fun jk hjk ↦ by simpa [hjk] using hLMap jk hjk)
    have hbot_lim : Tendsto (fun T : ℝ ↦
        ∫ x : ℝ in c_N..c₀, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [F, K, neg_one_mul] using
        tendsto_horizontal_meijerG_integrand a b hu0 hcN_lt.le hsum (-1) (by norm_num)
    have htop_lim : Tendsto (fun T : ℝ ↦
        ∫ x : ℝ in c_N..c₀, F ((x : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [F, K, one_mul] using
        tendsto_horizontal_meijerG_integrand a b hu0 hcN_lt.le hsum 1 (by norm_num)
    have hvert_lim : ∀ c : ℝ, Complex.VerticalIntegrable K c →
        Tendsto (fun T : ℝ ↦ Complex.I * (∫ y : ℝ in (-T)..T, F ((c : ℂ) + (y : ℂ) * Complex.I)))
          atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * mellinInv c K u)) := fun c hc ↦ by
      refine ((MeasureTheory.tendsto_verticalSegmentIntegral_mellinInv (φ := K)
        hu0 hc).const_mul (2 * (Real.pi : ℂ) * Complex.I)).congr fun T ↦ ?_
      dsimp only [Function.comp_apply, F]
      have hcomm : (∫ y : ℝ in (-T)..T,
          (u : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * K ((c : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y : ℝ in (-T)..T,
            K ((c : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) :=
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
      rw [hcomm, intervalIntegral.integral_mul_const]
      set J : ℂ := ∫ y : ℝ in (-T)..T,
        K ((c : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))
      calc 2 * (Real.pi : ℂ) * Complex.I * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (J * Complex.I))
          = ((2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
            (Complex.I * J) := by ring
        _ = Complex.I * J := by rw [mul_inv_cancel₀ h2piI_ne, one_mul]
    have hlhs_lim : Tendsto (fun T : ℝ ↦
        (∫ x : ℝ in c_N..c₀, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in c_N..c₀, F ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-T)..T, F ((c₀ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T)..T, F ((c_N : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * (mellinInv c₀ K u - mellinInv c_N K u))) := by
      convert ((hbot_lim.sub htop_lim).add (hvert_lim c₀ hvert_c₀)).sub (hvert_lim c_N hvert_cN)
        using 2; ring
    have hsum_eq_diff : mellinInv c₀ K u - mellinInv c_N K u =
        ∑ jk ∈ S_N, slaterResidue a b u jk.1 jk.2 :=
      mul_left_cancel₀ h2piI_ne <| tendsto_nhds_unique
        (hlhs_lim.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun T hT ↦ hrect_T T hT))
        tendsto_const_nhds
    rw [hsum_eq_diff, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    simp_rw [slaterResidue_eq_ofReal_generalizedCoeff a b hu0 hb_diff j₀, ← Finset.sum_filter,
      Complex.ofReal_mul, ← Finset.mul_sum]
  have hleft_mellin_lim : Tendsto (fun N : ℕ ↦ mellinInv (c₀ - (N : ℝ)) K u) atTop (𝓝 0) := by
    have hlim2 : Tendsto (fun N : ℕ ↦ (2 * (Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (u : ℂ) ^ (-(((c₀ - (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.meijerGKernel (n + 1) 0 (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
            (((c₀ - (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_left_vertical_meijerG_integral a b hu0 hu1 hc₀_non_int hsum).const_mul
          (2 * (Real.pi : ℝ) : ℂ)⁻¹
    refine hlim2.congr fun N ↦ ?_
    simp only [mellinInv, Complex.real_smul, smul_eq_mul, K, one_div]; push_cast; ring
  have hrhs_each_lim : ∀ j₀ : Fin (n + 1),
      Tendsto (fun N : ℕ ↦
        ((u ^ (b j₀) *
            ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
              (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) : ℝ) : ℂ) *
          ∑ k ∈ (Finset.range (Nat.ceil (max 0
              (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ |b j|) - c₀)) + N +
                1)).filter
              (fun k : ℕ ↦ c₀ - (N : ℝ) < -b j₀ - (k : ℝ)),
            ((Hypergeometric.generalizedCoeff
              (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
              (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
              u k : ℝ) : ℂ))
        atTop
        (𝓝 (((u ^ (b j₀) *
            ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
              (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) *
            Hypergeometric.generalized
              (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
              (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
              u : ℝ) : ℂ))) := by
    intro j₀
    let αc : Fin (n + 1) → ℂ := fun i ↦ ((1 - a i + b j₀ : ℝ) : ℂ)
    let βc : Fin n → ℂ := fun j ↦ ((1 - b (j₀.succAbove j) + b j₀ : ℝ) : ℂ)
    have hdiff_neg : Hypergeometric.NonResonantDiff (fun j : Fin (n + 1) ↦ -(b j : ℂ)) := by
      rw [Hypergeometric.nonResonantDiff_iff]
      intro j₁ j₂ hne k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.intCast_re] at hre
      exact hb_diff j₁ j₂ hne (-k) (by push_cast; linarith)
    have hnonres_c : Hypergeometric.NonResonantLower βc := by
      rw [Hypergeometric.nonResonantLower_iff]
      have hraw := (Hypergeometric.nonResonantLower_iff _).mp
        (hdiff_neg.nonResonantLower_frobenius j₀)
      intro j m hm
      refine hraw j m ?_
      dsimp only [βc] at hm; push_cast at hm ⊢; linear_combination hm
    have hu_norm : ‖(u : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]; exact hu1
    have hsumm_c : Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff αc βc (u : ℂ) k) :=
      Hypergeometric.summable_generalizedCoeff_of_norm_lt_one le_rfl αc hnonres_c hu_norm
    have hcoeff_eq : ∀ k : ℕ,
        ((Hypergeometric.generalizedCoeff
          (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
          (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
          u k : ℝ) : ℂ) =
        Hypergeometric.generalizedCoeff αc βc (u : ℂ) k := fun k ↦
      Hypergeometric.map_generalizedCoeff (Complex.ofRealHom : ℝ →+* ℂ)
        (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
        (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀) u k
    have htsum_eq :
        ((Hypergeometric.generalized
          (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
          (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
          u : ℝ) : ℂ) =
        ∑' k : ℕ, Hypergeometric.generalizedCoeff αc βc (u : ℂ) k := by
      rw [Hypergeometric.generalized_def, Complex.ofReal_tsum]
      exact tsum_congr hcoeff_eq
    have hfilter_atTop : Tendsto (fun N : ℕ ↦
        (Finset.range (Nat.ceil (max 0
            (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ |b j|) - c₀)) + N +
              1)).filter
          (fun k : ℕ ↦ c₀ - (N : ℝ) < -b j₀ - (k : ℝ))) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro s₀; set K₀ : ℕ := s₀.sup id
      refine Filter.eventually_atTop.mpr
        ⟨Nat.ceil (max 0 (b j₀ + c₀ + (K₀ : ℝ))) + K₀ + 1, fun N hN k hk ↦ ?_⟩
      have hk_real : (k : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hk)
      have hceil_le : b j₀ + c₀ + (K₀ : ℝ) ≤ (Nat.ceil (max 0 (b j₀ + c₀ + (K₀ : ℝ))) : ℝ) :=
        (le_max_right _ _).trans (Nat.le_ceil _)
      have hN_real : (Nat.ceil (max 0 (b j₀ + c₀ + (K₀ : ℝ))) : ℝ) + (K₀ : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast hN
      have hceil_nn : (0 : ℝ) ≤ Nat.ceil (max 0 (b j₀ + c₀ + (K₀ : ℝ))) := Nat.cast_nonneg _
      have hk_lt_N : k < N := Nat.cast_lt.mp (show (k : ℝ) < (N : ℝ) by linarith)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by linarith⟩
    have hseries_lim : Tendsto (fun N : ℕ ↦
        ∑ k ∈ (Finset.range (Nat.ceil (max 0
            (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ |b j|) - c₀)) + N +
              1)).filter
            (fun k : ℕ ↦ c₀ - (N : ℝ) < -b j₀ - (k : ℝ)),
          ((Hypergeometric.generalizedCoeff
            (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
            (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
            u k : ℝ) : ℂ))
        atTop
        (𝓝 ((Hypergeometric.generalized
          (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
          (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
          u : ℝ) : ℂ)) := by
      rw [htsum_eq]
      exact (hsumm_c.hasSum.comp hfilter_atTop).congr fun N ↦
        Finset.sum_congr rfl fun k _ ↦ (hcoeff_eq k).symm
    simpa only [Complex.ofReal_mul] using
      hseries_lim.const_mul (((u ^ (b j₀) *
        ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
          (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) : ℝ) : ℂ))
  have hlhs_N_lim : Tendsto (fun N : ℕ ↦ mellinInv c₀ K u - mellinInv (c₀ - (N : ℝ)) K u)
      atTop (𝓝 (mellinInv c₀ K u)) := by
    simpa using tendsto_const_nhds.sub hleft_mellin_lim
  have hrhs_sum_lim : ∀ S : Finset (Fin (n + 1)), Tendsto (fun N : ℕ ↦
      ∑ j₀ ∈ S,
        ((u ^ (b j₀) *
            ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
              (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) : ℝ) : ℂ) *
          ∑ k ∈ (Finset.range (Nat.ceil (max 0
              (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ |b j|) - c₀)) + N +
                1)).filter
              (fun k : ℕ ↦ c₀ - (N : ℝ) < -b j₀ - (k : ℝ)),
            ((Hypergeometric.generalizedCoeff
              (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
              (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
              u k : ℝ) : ℂ))
      atTop
      (𝓝 (∑ j₀ ∈ S,
        ((u ^ (b j₀) *
            ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
              (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) *
            Hypergeometric.generalized
              (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
              (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
              u : ℝ) : ℂ))) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j₀ S hj₀ ih => simp only [Finset.sum_insert hj₀]; exact (hrhs_each_lim j₀).add ih
  have hcomplex_eq : mellinInv c₀ K u =
      ∑ j₀ : Fin (n + 1),
        ((u ^ (b j₀) *
            ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
              (∏ i : Fin (n + 1), Real.Gamma (a i - b j₀))) *
            Hypergeometric.generalized
              (fun i : Fin (n + 1) ↦ 1 - a i + b j₀)
              (fun j : Fin n ↦ 1 - b (j₀.succAbove j) + b j₀)
              u : ℝ) : ℂ) :=
    tendsto_nhds_unique
      (hlhs_N_lim.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ hrect_identity N hN))
      (hrhs_sum_lim Finset.univ)
  exact Complex.ofReal_injective <| by
    have hmeijer := ofReal_meijerG_eq_mellinInv hu0 hsep
    change (meijerG (n + 1) 0 a b u : ℂ) = mellinInv σ₀ K u at hmeijer
    rw [hmeijer, hmellin_shift, hcomplex_eq, Complex.ofReal_sum]

/-- **Slater's left-contour residue expansion** for $G^{4, 0}_{4, 4}(u \mid a ; b)$ on
$0 < u < 1$ in terms of four ${}_4F_3(u)$ generalized hypergeometric series. -/
theorem meijerG_four_zero_eq_sum_generalized (a b : Fin 4 → ℝ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hb_diff : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ k : ℤ, b j₁ - b j₂ ≠ k)
    (hsum : (∑ j : Fin 4, (b j - a j)) < -1) :
    meijerG 4 0 a b u =
      ∑ j₀ : Fin 4,
        u ^ (b j₀) *
          ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
            (∏ i : Fin 4, Real.Gamma (a i - b j₀))) *
          Hypergeometric.generalized
            (fun i : Fin 4 ↦ 1 - a i + b j₀)
            (fun j : Fin 3 ↦ 1 - b (j₀.succAbove j) + b j₀)
            u :=
  meijerG_self_zero_eq_sum_generalized a b hu0 hu1 hb_diff hsum

/-- Concrete $p = 1$ evaluation $G^{1, 0}_{1, 1}(1/2 \mid 2 ; 0) = 1/2$ via Slater's residue
expansion. -/
theorem meijerG_one_zero_two_zero_half :
    meijerG 1 0 ![2] ![0] (1 / 2) = 1 / 2 := by
  have h := meijerG_self_zero_eq_sum_generalized (n := 0) ![2] ![0] (u := 1 / 2)
    (by norm_num) (by norm_num) (fun _ _ hne _ ↦ absurd (Fin.ext (by omega)) hne) (by norm_num)
  rw [h, Fin.sum_univ_one]
  have hΓ2 : Real.Gamma (2 : ℝ) = 1 := Real.Gamma_two
  rw [show (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ by decide, Finset.prod_empty,
    Fin.prod_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Real.rpow_zero, sub_zero, one_mul, one_div]
  rw [hΓ2, inv_one, one_mul]
  have hterm : Hypergeometric.generalized (fun _ : Fin 1 ↦ 1 - (2 : ℝ) + 0)
      (fun j : Fin 0 ↦ 1 - (![0] : Fin 1 → ℝ) ((0 : Fin 1).succAbove j) + 0) (1 / 2) =
      Hypergeometric.terminatingGeneralized 1 (fun _ : Fin 1 ↦ 1 - (2 : ℝ) + 0)
        (fun j : Fin 0 ↦ 1 - (![0] : Fin 1 → ℝ) ((0 : Fin 1).succAbove j) + 0) (1 / 2) :=
    (Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0) _ (1 / 2)
      (by norm_num)).symm
  simp only [show (fun i : Fin 1 ↦ 1 - (![2] : Fin 1 → ℝ) i + 0) =
      (fun _ : Fin 1 ↦ 1 - (2 : ℝ) + 0) by ext i; fin_cases i; rfl,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  rw [hterm, Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ,
    Finset.sum_range_one, Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Nat.factorial_one, Nat.cast_one,
    ascPochhammer_one, Polynomial.eval_X, pow_one, mul_one, div_one]
  norm_num

/-- Non-vacuity witness: there exist parameter tuples $a, b \in \mathbb{R}^4$ and $u \in (0, 1)$
satisfying all hypotheses of `Real.meijerG_four_zero_eq_sum_generalized`. -/
theorem slater_four_zero_hypotheses_witness :
    ∃ (a b : Fin 4 → ℝ) (u : ℝ),
      0 < u ∧ u < 1 ∧
      (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ k : ℤ, b j₁ - b j₂ ≠ k) ∧
      (∑ j : Fin 4, (b j - a j)) < -1 := by
  let b : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
  refine ⟨![2, 2, 2, 2], b, 1 / 2, by norm_num, by norm_num, fun j₁ j₂ hne k hk ↦ ?_,
    by rw [Fin.sum_univ_four]; norm_num [b]⟩
  have hdiff_lt : |b j₁ - b j₂| < 1 := by
    fin_cases j₁ <;> fin_cases j₂ <;> (try exact absurd rfl hne) <;> norm_num [b]
  have hdiff_ne : b j₁ - b j₂ ≠ 0 := by
    fin_cases j₁ <;> fin_cases j₂ <;> (try exact absurd rfl hne) <;> norm_num [b]
  have hk0 : k ≠ 0 := fun h0 ↦ hdiff_ne (by simpa [h0] using hk)
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  linarith [show |(k : ℝ)| < 1 by rw [← hk]; exact hdiff_lt]

/-- Sharpness witness for the domain condition $0 < u$: at $u = 0$,
$G^{4,0}_{4,4}(0 \mid a ; b) = 0$, whereas the Slater series evaluates to a strictly positive
product of Gamma values. -/
theorem meijerG_four_zero_ne_slater_at_zero :
    let a : Fin 4 → ℝ := ![1, 1, 1, 1]
    let b : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
    meijerG 4 0 a b 0 ≠
      ∑ j₀ : Fin 4,
        (0 : ℝ) ^ (b j₀) *
          ((∏ j ∈ Finset.univ.erase j₀, Real.Gamma (b j - b j₀)) /
            (∏ i : Fin 4, Real.Gamma (a i - b j₀))) *
          Hypergeometric.generalized
            (fun i : Fin 4 ↦ 1 - a i + b j₀)
            (fun j : Fin 3 ↦ 1 - b (j₀.succAbove j) + b j₀)
            0 := by
  intro a b
  rw [meijerG_of_nonpos 4 0 a b le_rfl]
  simp_rw [Hypergeometric.generalized_zero, mul_one]
  rw [Fin.sum_univ_four]
  have hb0 : b 0 = 0 := rfl; have hb1 : b 1 = 1 / 4 := rfl
  have hb2 : b 2 = 1 / 2 := rfl; have hb3 : b 3 = 3 / 4 := rfl
  rw [hb0, hb1, hb2, hb3, Real.rpow_zero, one_mul,
    Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
    zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  have hnum_pos : 0 < ∏ j ∈ Finset.univ.erase (0 : Fin 4), Real.Gamma (b j - b 0) :=
    Finset.prod_pos fun j hj ↦ Real.Gamma_pos_of_pos (by fin_cases j <;> simp [b] at hj ⊢)
  have hden_pos : 0 < ∏ i : Fin 4, Real.Gamma (a i - b 0) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by fin_cases i <;> simp [a, b])
  exact (div_pos hnum_pos hden_pos).ne

/-- Sharpness witness for distinct lower poles: coincident lower parameters $b_0 = b_1 = 0$
violate the simple-pole separation hypothesis $b_{j_1} - b_{j_2} \notin \mathbb{Z}$. -/
theorem not_slater_distinct_poles_coincident :
    ¬ (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ k : ℤ,
      (![0, 0, 1 / 2, 3 / 4] : Fin 4 → ℝ) j₁ - (![0, 0, 1 / 2, 3 / 4] : Fin 4 → ℝ) j₂ ≠ k) :=
  fun h ↦ h 0 1 (by decide) 0 (by norm_num)

end Real
