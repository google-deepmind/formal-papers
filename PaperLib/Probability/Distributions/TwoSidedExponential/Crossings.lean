/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SignRegularity.CrossingInequalities
public import PaperLib.Probability.Distributions.TwoSidedExponential.HalfLine
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv

/-!
# Two-Sided Exponential Family: Three-Crossing Structure on `(0, ∞)`

Continuity of `normTwoSidedExpAbsPDFReal t` on `[0, ∞)` for `t ∈ (0, 1]` and the three-crossing
property (`Real.HasSignChangesOnIoi ... 3 1`) of `f_1 - f_t` and `f_t - f_0` on `(0, ∞)` for
`0 < t < 1`.

## Main declarations

- `ProbabilityTheory.continuousOn_normTwoSidedExpAbsPDFReal`: continuity of `f_t` on `[0, ∞)` for
  `0 < t ≤ 1`.
- `ProbabilityTheory.hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_one_sub`: `f_1 - f_t` has `3`
  strict sign changes `(+, -, +, -)` on `(0, ∞)` for `0 < t < 1`.
- `ProbabilityTheory.hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_sub_zero`: `f_t - f_0` has `3`
  strict sign changes `(+, -, +, -)` on `(0, ∞)` for `0 < t < 1`.

## References

* James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz, *From simplex slicing to sharp
  reverse Hölder inequalities*, arXiv:2505.00944 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- For every `t ∈ (0, 1]`, `normTwoSidedExpAbsPDFReal t` is continuous on `[0, ∞)`. -/
theorem continuousOn_normTwoSidedExpAbsPDFReal {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ContinuousOn (normTwoSidedExpAbsPDFReal t) (Ici 0) := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ContinuousOn.congr (fun x _ ↦ Real.continuous_exp.continuousAt.comp_continuousWithinAt
      continuousWithinAt_id.neg) fun x hx ↦ ?_
    exact normTwoSidedExpAbsPDFReal_one hx
  · set μ := twoSidedExpNormFactor t
    have hμ : 0 < μ := twoSidedExpNormFactor_pos (by linarith [ht.1])
    let α : ℝ := μ⁻¹ * (1 - t)
    have hα_pos : 0 < α := mul_pos (inv_pos.mpr hμ) (sub_pos.mpr ht1)
    have hunion : Ici (0 : ℝ) = Icc 0 α ∪ Ici α := (Icc_union_Ici_eq_Ici hα_pos.le).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · refine ContinuousOn.congr
        (by fun_prop : ContinuousOn (fun x : ℝ ↦ μ ^ 2 * Real.cosh (μ * x)) (Icc 0 α))
        fun x hx ↦ ?_
      exact normTwoSidedExpAbsPDFReal_of_le ⟨ht.1.le, ht1.le⟩ hx.1 hx.2
    · refine ContinuousOn.congr
        (by fun_prop : ContinuousOn (fun x : ℝ ↦ (1 / 2 : ℝ) * μ ^ 2 *
          (Real.exp (-(μ * x)) + Real.exp (-(μ * x) / t + 1 / t - t))) (Ici α))
        fun x hx ↦ ?_
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxgt
      · rw [normTwoSidedExpAbsPDFReal_of_le ⟨ht.1.le, ht1.le⟩ hα_pos.le le_rfl, Real.cosh_eq]
        have hμα : μ * α = 1 - t := by
          dsimp only [α]
          rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
        have hexp_eq : -(μ * α) / t + 1 / t - t = μ * α := by
          rw [hμα]
          have ht0 : t ≠ 0 := ht.1.ne'
          field_simp
          ring
        rw [hexp_eq]
        ring
      · exact normTwoSidedExpAbsPDFReal_of_lt ⟨ht.1, ht1⟩ hxgt

private lemma not_hasWeakSignChanges_le_one_of_sub {t s : ℝ}
    (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hst : s < t)
    (hcont : ContinuousOn (fun x ↦ normTwoSidedExpAbsPDFReal t x - normTwoSidedExpAbsPDFReal s x)
      (Icc 0 (min ((twoSidedExpNormFactor t)⁻¹ * (1 - t))
        ((twoSidedExpNormFactor s)⁻¹ * (1 - s)))))
    {k : ℕ} (hk : k ≤ 1) (s₀ : ℝ) :
    ¬ Real.HasWeakSignChangesOnIoi
      (fun x ↦ normTwoSidedExpAbsPDFReal t x - normTwoSidedExpAbsPDFReal s x) k s₀ := by
  let h : ℝ → ℝ := fun x ↦ normTwoSidedExpAbsPDFReal t x - normTwoSidedExpAbsPDFReal s x
  have hInt0 : IntegrableOn h (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 0) ht (by norm_num)).sub
      (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 0) hs (by norm_num)) |>.congr_fun
      (fun x _ ↦ by simp [h]) measurableSet_Ioi
  have hInt1 : IntegrableOn (fun x ↦ h x * x) (Ioi 0) :=
    ((integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 1) ht (by norm_num)).sub
      (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 1) hs (by norm_num))).congr_fun
      (fun x _ ↦ by simp [h]; ring) measurableSet_Ioi
  have hz0 : ∫ x in Ioi 0, h x = 0 := by
    have ht0 : IntegrableOn (normTwoSidedExpAbsPDFReal t) (Ioi 0) := by
      simpa using integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 0) ht (by norm_num)
    have hs0 : IntegrableOn (normTwoSidedExpAbsPDFReal s) (Ioi 0) := by
      simpa using integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 0) hs (by norm_num)
    rw [show h = fun x ↦ normTwoSidedExpAbsPDFReal t x - normTwoSidedExpAbsPDFReal s x from rfl,
      integral_sub ht0 hs0, integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one ht,
      integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one hs, sub_self]
  have hz1 : ∫ x in Ioi 0, h x * x = 0 := by
    have ht1 : IntegrableOn (fun x ↦ normTwoSidedExpAbsPDFReal t x * x) (Ioi 0) := by
      simpa using integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 1) ht (by norm_num)
    have hs1 : IntegrableOn (fun x ↦ normTwoSidedExpAbsPDFReal s x * x) (Ioi 0) := by
      simpa using integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi (p := 1) hs (by norm_num)
    rw [show (fun x ↦ h x * x) =
        fun x ↦ normTwoSidedExpAbsPDFReal t x * x - normTwoSidedExpAbsPDFReal s x * x from
        funext fun x ↦ sub_mul _ _ _,
      integral_sub ht1 hs1, integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one ht,
      integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one hs, sub_self]
  have hne : ¬ (h =ᵐ[volume.restrict (Ioi 0)] 0) := by
    intro hae
    have hnull : (volume.restrict (Ioi (0 : ℝ))) {x | h x ≠ 0} = 0 := ae_iff.mp hae
    have hμs : 0 < twoSidedExpNormFactor s := twoSidedExpNormFactor_pos (by linarith [hs.1])
    have hμt : 0 < twoSidedExpNormFactor t := twoSidedExpNormFactor_pos (by linarith [ht.1])
    have hμ_lt : twoSidedExpNormFactor s < twoSidedExpNormFactor t :=
      strictMonoOn_twoSidedExpNormFactor hs ht hst
    have h0_pos : 0 < h 0 := by
      have ht_val : normTwoSidedExpAbsPDFReal t 0 = (twoSidedExpNormFactor t) ^ 2 := by
        rw [normTwoSidedExpAbsPDFReal_of_le ht le_rfl
          (mul_nonneg (inv_nonneg.mpr hμt.le) (sub_nonneg.mpr ht.2))]
        simp
      have hs_val : normTwoSidedExpAbsPDFReal s 0 = (twoSidedExpNormFactor s) ^ 2 := by
        rw [normTwoSidedExpAbsPDFReal_of_le hs le_rfl
          (mul_nonneg (inv_nonneg.mpr hμs.le) (sub_nonneg.mpr hs.2))]
        simp
      dsimp only [h]
      rw [ht_val, hs_val]
      nlinarith
    have hnhds : ∀ᶠ x in nhdsWithin (0 : ℝ)
        (Icc 0 (min ((twoSidedExpNormFactor t)⁻¹ * (1 - t))
          ((twoSidedExpNormFactor s)⁻¹ * (1 - s)))), 0 < h x :=
      hcont.continuousWithinAt (left_mem_Icc.mpr (le_min
        (mul_nonneg (inv_nonneg.mpr hμt.le) (sub_nonneg.mpr ht.2))
        (mul_nonneg (inv_nonneg.mpr hμs.le) (sub_nonneg.mpr hs.2)))) |>.eventually
        (lt_mem_nhds h0_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hnhds
    let m : ℝ := min (δ / 2)
      (min ((twoSidedExpNormFactor t)⁻¹ * (1 - t)) ((twoSidedExpNormFactor s)⁻¹ * (1 - s)))
    rcases lt_or_ge 0 (min ((twoSidedExpNormFactor t)⁻¹ * (1 - t))
      ((twoSidedExpNormFactor s)⁻¹ * (1 - s))) with hmin | hmin
    · have hm_pos : 0 < m := lt_min (half_pos hδ_pos) hmin
      have hvol_pos : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 m) := by
        rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioi, max_eq_right le_rfl,
          Real.volume_Ioo]
        simp [hm_pos]
      have hsub : Ioo 0 m ⊆ {x | h x ≠ 0} := by
        intro x hx
        refine (hδ ⟨?_, ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩⟩).ne'
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact lt_of_lt_of_le hx.2 ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
      exact hvol_pos.ne' (measure_mono_null hsub hnull)
    · have ht_ge : 0 ≤ (twoSidedExpNormFactor t)⁻¹ * (1 - t) :=
        mul_nonneg (inv_nonneg.mpr hμt.le) (sub_nonneg.mpr ht.2)
      have hs_pos : 0 < (twoSidedExpNormFactor s)⁻¹ * (1 - s) :=
        mul_pos (inv_pos.mpr hμs) (by linarith [ht.2])
      have ht_eq : (twoSidedExpNormFactor t)⁻¹ * (1 - t) = 0 := by
        rcases min_le_iff.mp hmin with hle | hle
        · exact le_antisymm hle ht_ge
        · exact absurd hle hs_pos.not_ge
      have ht1 : t = 1 := by
        rcases mul_eq_zero.mp ht_eq with hinv | h1t
        · exact absurd hinv (inv_ne_zero hμt.ne')
        · linarith
      subst ht1
      let s₀ : ℝ := (twoSidedExpNormFactor s)⁻¹ * (1 - s)
      have hcont1 : ContinuousWithinAt
          (fun x ↦ normTwoSidedExpAbsPDFReal 1 x - normTwoSidedExpAbsPDFReal s x) (Icc 0 s₀) 0 := by
        have h1c : ContinuousWithinAt (normTwoSidedExpAbsPDFReal 1) (Ici 0) 0 :=
          (continuousOn_normTwoSidedExpAbsPDFReal ⟨zero_lt_one, le_rfl⟩).continuousWithinAt
            (mem_Ici.mpr le_rfl)
        have hsc : ContinuousWithinAt (normTwoSidedExpAbsPDFReal s) (Icc 0 s₀) 0 :=
          (ContinuousOn.congr
            (by fun_prop : ContinuousOn (fun x ↦ (twoSidedExpNormFactor s) ^ 2 *
              Real.cosh (twoSidedExpNormFactor s * x)) (Icc 0 s₀))
            fun x hx ↦ normTwoSidedExpAbsPDFReal_of_le hs hx.1 hx.2).continuousWithinAt
            (left_mem_Icc.mpr hs_pos.le)
        exact (h1c.mono Icc_subset_Ici_self).sub hsc
      obtain ⟨ε, hε_pos, hε⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
        (hcont1.eventually (lt_mem_nhds h0_pos))
      let u : ℝ := min (ε / 2) s₀
      have hu_pos : 0 < u := lt_min (half_pos hε_pos) hs_pos
      have hvol_pos : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 u) := by
        rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioi, max_eq_right le_rfl,
          Real.volume_Ioo]
        simp [hu_pos]
      have hsub : Ioo 0 u ⊆ {x | h x ≠ 0} := by
        intro x hx
        refine (hε ⟨?_, ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩⟩).ne'
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact lt_of_lt_of_le hx.2 ((min_le_left _ _).trans (half_lt_self hε_pos).le)
      exact hvol_pos.ne' (measure_mono_null hsub hnull)
  exact Real.not_hasWeakSignChangesOnIoi_le_one_of_integral_eq_zero hInt0 hInt1 hz0 hz1 hne hk s₀

private lemma hasWeakSignChanges_one_of_partition {h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ x ∈ Ioo 0 c, 0 ≤ h x) (hge : ∀ x ∈ Ioi c, h x ≤ 0) :
    Real.HasWeakSignChangesOnIoi h 1 1 := by
  refine ⟨![c], Or.inl rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
    fun i ↦ by fin_cases i; exact hc, fun j x hx ↦ ?_⟩
  fin_cases j
  · have hj0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [hj0, Real.signChangeInterval_succ_zero] at hx
    simpa using hle x hx
  · have hj1 : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
    rw [hj1, Real.signChangeInterval_succ_last] at hx
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast] at hx
    simpa [Fin.last] using hge x hx

private lemma hasSignChangesOnIoi_three_of_intervals {h : ℝ → ℝ} {x₀ x₁ x₂ : ℝ}
    (hx₀ : 0 < x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂)
    (hI0 : ∀ x ∈ Ioo 0 x₀, 0 < h x)
    (hI1 : ∀ x ∈ Ioo x₀ x₁, h x < 0)
    (hI2 : ∀ x ∈ Ioo x₁ x₂, 0 < h x)
    (hI3 : ∀ x ∈ Ioi x₂, h x < 0) :
    Real.HasSignChangesOnIoi h 3 1 := by
  let nodes : Fin 3 → ℝ := ![x₀, x₁, x₂]
  have hmono : StrictMono nodes := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp [nodes, h01, h12]
  have hpos : ∀ i, 0 < nodes i := fun i ↦ by
    fin_cases i <;> simp [nodes] <;> linarith
  refine ⟨nodes, Or.inl rfl, hmono, hpos, fun j x hx ↦ ?_⟩
  fin_cases j
  · have hj0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [hj0, Real.signChangeInterval_succ_zero] at hx
    simpa [nodes] using hI0 x hx
  · have hj1 : (⟨1, by omega⟩ : Fin 4) = (0 : Fin 2).succ.castSucc := rfl
    rw [hj1, Real.signChangeInterval_succ_succ_castSucc] at hx
    simpa [nodes] using hI1 x hx
  · have hj2 : (⟨2, by omega⟩ : Fin 4) = (1 : Fin 2).succ.castSucc := rfl
    rw [hj2, Real.signChangeInterval_succ_succ_castSucc] at hx
    simpa [nodes] using hI2 x hx
  · have hj3 : (⟨3, by omega⟩ : Fin 4) = Fin.last 3 := rfl
    rw [hj3, Real.signChangeInterval_succ_last] at hx
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hlast] at hx
    have hneg : h x < 0 := hI3 x hx
    norm_num
    linarith

private lemma monotone_mul_exp_mul (c : ℝ) : Monotone (fun x : ℝ ↦ c * Real.exp (c * x)) := by
  intro x y hxy
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hexp : Real.exp (c * y) ≤ Real.exp (c * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy hc.le)
    exact mul_le_mul_of_nonpos_left hexp hc.le
  · simp
  · have hexp : Real.exp (c * x) ≤ Real.exp (c * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hc.le)
    exact mul_le_mul_of_nonneg_left hexp hc.le

private lemma strictMono_mul_exp_mul {c : ℝ} (hc : 0 < c) :
    StrictMono (fun x : ℝ ↦ c * Real.exp (c * x)) := fun _x _y hxy ↦
  mul_lt_mul_of_pos_left (Real.exp_strictMono (mul_lt_mul_of_pos_left hxy hc)) hc

private lemma cosh_lt_cosh_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Real.cosh u < Real.cosh v := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp v - Real.exp u := sub_pos.mpr (Real.exp_strictMono huv)
  have h2 : 0 < 1 - Real.exp (-(u + v)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hmul : 0 < (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) := mul_pos h1 h2
  have hid : (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) =
      (Real.exp v + Real.exp (-v)) - (Real.exp u + Real.exp (-u)) := by
    have e1 : Real.exp v * Real.exp (-(u + v)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp u * Real.exp (-(u + v)) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v)))
        = Real.exp v - Real.exp v * Real.exp (-(u + v)) - Real.exp u +
            Real.exp u * Real.exp (-(u + v)) := by ring
      _ = (Real.exp v + Real.exp (-v)) - (Real.exp u + Real.exp (-u)) := by rw [e1, e2]; ring
  linarith

private lemma cosh_le_cosh_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact (cosh_lt_cosh_of_nonneg hu hlt).le

private lemma strictConvexOn_exp_tail (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    StrictConvexOn ℝ (Ici α)
      (fun x : ℝ ↦ a * (Real.exp (b * x) + Real.exp (d + c * x))) := by
  let f : ℝ → ℝ := fun x ↦ a * (Real.exp (b * x) + Real.exp (d + c * x))
  let f' : ℝ → ℝ := fun x ↦ a * (b * Real.exp (b * x) + c * Real.exp (d + c * x))
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici α) (by fun_prop) fun _x _ y _ hxy ↦ ?_
  have hd : ∀ z : ℝ, HasDerivAt f (f' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (b * s)) (b * Real.exp (b * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul b).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (d + c * s)) (c * Real.exp (d + c * z)) z := by
      simpa [mul_comm] using (((hasDerivAt_id z).const_mul c).const_add d).exp
    exact (h1.add h2).const_mul a
  rw [(hd _x).deriv, (hd y).deriv]
  have h1 : b * Real.exp (b * _x) < b * Real.exp (b * y) := strictMono_mul_exp_mul hb hxy
  have h2 : c * Real.exp (d + c * _x) ≤ c * Real.exp (d + c * y) := by
    have hmono := monotone_mul_exp_mul c hxy.le
    have heq : ∀ z : ℝ, c * Real.exp (d + c * z) = Real.exp d * (c * Real.exp (c * z)) := fun z ↦ by
      rw [Real.exp_add]
      ring
    rw [heq _x, heq y]
    exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos d).le
  exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le h1 h2) ha

private lemma strictConvexOn_lt_of_eq_one_lt_one {f : ℝ → ℝ} {α x₁ y x₂ : ℝ}
    (hconv : StrictConvexOn ℝ (Ici α) f) (hα : α < x₁) (h1y : x₁ < y) (hy2 : y < x₂)
    (hx₁ : f x₁ = 1) (hy : f y < 1) (hx₂ : f x₂ = 1) :
    (∀ x ∈ Ico α x₁, 1 < f x) ∧ (∀ x ∈ Ioo x₁ x₂, f x < 1) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlt : x < x₁ := hx.2
    let θ : ℝ := (y - x₁) / (y - x)
    let φ : ℝ := (x₁ - x) / (y - x)
    have hθ : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hφ : 0 < φ := div_pos (by linarith) (by linarith)
    have hsum : θ + φ = 1 := by
      dsimp only [θ, φ]
      field_simp [show y - x ≠ 0 by linarith]
      ring
    have hcomb : θ • x + φ • y = x₁ := by
      simp only [smul_eq_mul, θ, φ]
      field_simp [show y - x ≠ 0 by linarith]
      ring
    have hc := hconv.convexOn.2 (show x ∈ Ici α from hx.1)
      (show y ∈ Ici α from (hα.trans h1y).le) hθ hφ.le hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul, hx₁] at hc
    nlinarith
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · let θ : ℝ := (y - x) / (y - x₁)
      let φ : ℝ := (x - x₁) / (y - x₁)
      have hθ : 0 < θ := div_pos (by linarith) (by linarith)
      have hφ : 0 < φ := div_pos (by linarith [hx.1]) (by linarith)
      have hsum : θ + φ = 1 := by
        dsimp only [θ, φ]
        field_simp [show y - x₁ ≠ 0 by linarith]
        ring
      have hcomb : θ • x₁ + φ • y = x := by
        simp only [smul_eq_mul, θ, φ]
        field_simp [show y - x₁ ≠ 0 by linarith]
        ring
      have hc := hconv.2 (show x₁ ∈ Ici α from hα.le)
        (show y ∈ Ici α from (hα.trans h1y).le) h1y.ne hθ hφ hsum
      rw [hcomb, smul_eq_mul, smul_eq_mul, hx₁] at hc
      nlinarith
    · exact hy
    · let θ : ℝ := (x₂ - x) / (x₂ - y)
      let φ : ℝ := (x - y) / (x₂ - y)
      have hθ : 0 < θ := div_pos (by linarith [hx.2]) (by linarith)
      have hφ : 0 < φ := div_pos (by linarith) (by linarith)
      have hsum : θ + φ = 1 := by
        dsimp only [θ, φ]
        field_simp [show x₂ - y ≠ 0 by linarith]
        ring
      have hcomb : θ • y + φ • x₂ = x := by
        simp only [smul_eq_mul, θ, φ]
        field_simp [show x₂ - y ≠ 0 by linarith]
        ring
      have hc := hconv.2 (show y ∈ Ici α from (hα.trans h1y).le)
        (show x₂ ∈ Ici α from (hα.trans (h1y.trans hy2)).le) hy2.ne hθ hφ hsum
      rw [hcomb, smul_eq_mul, smul_eq_mul, hx₂] at hc
      nlinarith

private lemma strictConvexOn_tail_gt_one {f : ℝ → ℝ} {α y x₂ x : ℝ}
    (hconv : StrictConvexOn ℝ (Ici α) f) (hα : α ≤ y) (hy2 : y < x₂) (h2x : x₂ < x)
    (hy : f y < 1) (hx₂ : f x₂ = 1) : 1 < f x := by
  let θ : ℝ := (x - x₂) / (x - y)
  let φ : ℝ := (x₂ - y) / (x - y)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hφ : 0 < φ := div_pos (by linarith) (by linarith)
  have hsum : θ + φ = 1 := by
    dsimp only [θ, φ]
    field_simp [show x - y ≠ 0 by linarith]
    ring
  have hcomb : θ • y + φ • x = x₂ := by
    simp only [smul_eq_mul, θ, φ]
    field_simp [show x - y ≠ 0 by linarith]
    ring
  have hc := hconv.2 (show y ∈ Ici α from hα)
    (show x ∈ Ici α from hα.trans (hy2.trans h2x).le) (by linarith) hθ hφ hsum
  rw [hcomb, smul_eq_mul, smul_eq_mul, hx₂] at hc
  nlinarith

/-- For every `0 < t < 1`, `f_1 - f_t` has `3` strict sign changes on `(0, ∞)` with sign pattern
`(+, -, +, -)`. -/
theorem hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_one_sub {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Real.HasSignChangesOnIoi
      (fun x : ℝ ↦ normTwoSidedExpAbsPDFReal 1 x - normTwoSidedExpAbsPDFReal t x) 3 1 := by
  set μ := twoSidedExpNormFactor t
  have hμ_pos : 0 < μ := twoSidedExpNormFactor_pos (by linarith [ht.1])
  have hμ_lt : μ < 1 := twoSidedExpNormFactor_lt_one ⟨ht.1.le, ht.2⟩
  let α : ℝ := μ⁻¹ * (1 - t)
  have hα_pos : 0 < α := mul_pos (inv_pos.mpr hμ_pos) (sub_pos.mpr ht.2)
  let h₁ : ℝ → ℝ := fun x ↦ normTwoSidedExpAbsPDFReal 1 x - normTwoSidedExpAbsPDFReal t x
  let r₁ : ℝ → ℝ := fun x ↦ 1 - Real.exp x * h₁ x
  have hr₁_eq_h₁ : ∀ x : ℝ, h₁ x = Real.exp (-x) * (1 - r₁ x) := fun x ↦ by
    dsimp only [r₁]
    rw [Real.exp_neg]
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp
    ring
  have hr₁_cont : ContinuousOn r₁ (Ici 0) := by
    have hh₁_cont : ContinuousOn h₁ (Ici 0) :=
      (continuousOn_normTwoSidedExpAbsPDFReal ⟨zero_lt_one, le_rfl⟩).sub
        (continuousOn_normTwoSidedExpAbsPDFReal ⟨ht.1, ht.2.le⟩)
    exact continuousOn_const.sub (Real.continuous_exp.continuousOn.mul hh₁_cont)
  have hr₁_le : ∀ x ∈ Icc 0 α,
      r₁ x = (1 / 2 : ℝ) * μ ^ 2 * (Real.exp ((1 + μ) * x) + Real.exp ((1 - μ) * x)) := by
    intro x hx
    dsimp only [r₁, h₁]
    rw [normTwoSidedExpAbsPDFReal_one hx.1,
      normTwoSidedExpAbsPDFReal_of_le ⟨ht.1.le, ht.2.le⟩ hx.1 hx.2, Real.cosh_eq]
    have h1 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp x * Real.exp (μ * x) = Real.exp ((1 + μ) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp x * Real.exp (-(μ * x)) = Real.exp ((1 - μ) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 1 - Real.exp x *
          (Real.exp (-x) - μ ^ 2 * ((Real.exp (μ * x) + Real.exp (-(μ * x))) / 2))
        = (1 - Real.exp x * Real.exp (-x)) +
            (1 / 2 : ℝ) * μ ^ 2 * (Real.exp x * Real.exp (μ * x) +
              Real.exp x * Real.exp (-(μ * x))) := by ring
      _ = (1 / 2 : ℝ) * μ ^ 2 * (Real.exp ((1 + μ) * x) + Real.exp ((1 - μ) * x)) := by
          rw [h1, h2, h3]; ring
  have hr₁_ge : ∀ x ∈ Ici α,
      r₁ x = (1 / 2 : ℝ) * μ ^ 2 *
        (Real.exp ((1 - μ) * x) + Real.exp (1 / t - t + (1 - μ / t) * x)) := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxgt
    · rw [hr₁_le α ⟨hα_pos.le, le_rfl⟩]
      have hμα : μ * α = 1 - t := by
        dsimp only [α]
        rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
      have hexp : (1 + μ) * α = 1 / t - t + (1 - μ / t) * α := by
        have ht0 : t ≠ 0 := ht.1.ne'
        calc (1 + μ) * α = α + μ * α := by ring
          _ = α + (1 - t) := by rw [hμα]
          _ = 1 / t - t + (α - (1 - t) / t) := by field_simp; ring
          _ = 1 / t - t + (α - (μ * α) / t) := by rw [hμα]
          _ = 1 / t - t + (1 - μ / t) * α := by ring
      rw [hexp, add_comm]
    · dsimp only [r₁, h₁]
      have hx0 : 0 ≤ x := (hα_pos.trans hxgt).le
      rw [normTwoSidedExpAbsPDFReal_one hx0, normTwoSidedExpAbsPDFReal_of_lt ht hxgt]
      have h1 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp x * Real.exp (-(μ * x)) = Real.exp ((1 - μ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp x * Real.exp (-(μ * x) / t + 1 / t - t) =
          Real.exp (1 / t - t + (1 - μ / t) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 1 - Real.exp x * (Real.exp (-x) - (1 / 2 : ℝ) * μ ^ 2 *
            (Real.exp (-(μ * x)) + Real.exp (-(μ * x) / t + 1 / t - t)))
          = (1 - Real.exp x * Real.exp (-x)) +
              (1 / 2 : ℝ) * μ ^ 2 * (Real.exp x * Real.exp (-(μ * x)) +
                Real.exp x * Real.exp (-(μ * x) / t + 1 / t - t)) := by ring
        _ = (1 / 2 : ℝ) * μ ^ 2 *
              (Real.exp ((1 - μ) * x) + Real.exp (1 / t - t + (1 - μ / t) * x)) := by
            rw [h1, h2, h3, sub_self, zero_add]
  have hr₁_mono : StrictMonoOn r₁ (Icc 0 α) := by
    intro x hx y hy hxy
    rw [hr₁_le x hx, hr₁_le y hy]
    have h1 : Real.exp ((1 + μ) * x) < Real.exp ((1 + μ) * y) :=
      Real.exp_strictMono (mul_lt_mul_of_pos_left hxy (by linarith))
    have h2 : Real.exp ((1 - μ) * x) < Real.exp ((1 - μ) * y) :=
      Real.exp_strictMono (mul_lt_mul_of_pos_left hxy (by linarith))
    nlinarith [sq_pos_of_pos hμ_pos]
  let R₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * μ ^ 2 *
    (Real.exp ((1 - μ) * x) + Real.exp (1 / t - t + (1 - μ / t) * x))
  have hR₁_conv : StrictConvexOn ℝ (Ici α) R₁ :=
    strictConvexOn_exp_tail ((1 / 2 : ℝ) * μ ^ 2) (1 - μ) (1 - μ / t) (1 / t - t)
      (by positivity) (by linarith) α
  have hr₁_conv : StrictConvexOn ℝ (Ici α) r₁ := by
    refine ⟨convex_Ici α, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h := hR₁_conv.2 hx hy hxy ha hb hab
    change R₁ (a • x + b • y) < a • R₁ x + b • R₁ y at h
    dsimp only [R₁] at h
    have hcomb : a • x + b • y ∈ Ici α := (convex_Ici α) hx hy ha.le hb.le hab
    rwa [← hr₁_ge x hx, ← hr₁_ge y hy, ← hr₁_ge (a • x + b • y) hcomb] at h
  have hr₁_tendsto : Filter.Tendsto r₁ atTop atTop := by
    have hlow : ∀ᶠ x in atTop, (1 / 2 : ℝ) * μ ^ 2 * Real.exp ((1 - μ) * x) ≤ r₁ x := by
      filter_upwards [eventually_ge_atTop α] with x hx
      rw [hr₁_ge x hx]
      have hexp : 0 < Real.exp (1 / t - t + (1 - μ / t) * x) := Real.exp_pos _
      nlinarith [sq_pos_of_pos hμ_pos]
    have htend : Filter.Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * μ ^ 2 * Real.exp ((1 - μ) * x))
        atTop atTop := by
      refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
      exact Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop (by linarith))
    exact Filter.tendsto_atTop_mono' atTop hlow htend
  have hno1 : ∀ s₀ : ℝ, ¬ Real.HasWeakSignChangesOnIoi h₁ 1 s₀ :=
    fun s₀ ↦ not_hasWeakSignChanges_le_one_of_sub ⟨zero_le_one, le_rfl⟩ ⟨ht.1.le, ht.2.le⟩
      ht.2 (by
        have h1c : ContinuousOn (normTwoSidedExpAbsPDFReal 1) (Ici 0) :=
          continuousOn_normTwoSidedExpAbsPDFReal ⟨zero_lt_one, le_rfl⟩
        have htc : ContinuousOn (normTwoSidedExpAbsPDFReal t) (Ici 0) :=
          continuousOn_normTwoSidedExpAbsPDFReal ⟨ht.1, ht.2.le⟩
        exact (h1c.sub htc).mono Icc_subset_Ici_self) le_rfl s₀
  have hr₁_0 : r₁ 0 < 1 := by
    rw [hr₁_le 0 (left_mem_Icc.mpr hα_pos.le)]
    simp only [mul_zero, Real.exp_zero]
    nlinarith
  have hr₁_α : 1 < r₁ α := by
    by_contra hle
    rw [not_lt] at hle
    have hle_left : ∀ x ∈ Ioo 0 α, 0 ≤ h₁ x := by
      intro x hx
      rw [hr₁_eq_h₁ x]
      have hrx : r₁ x < 1 := lt_of_lt_of_le
        (hr₁_mono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr hα_pos.le) hx.2) hle
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
    by_cases hy_ex : ∃ y ∈ Ioi α, r₁ y < 1
    · obtain ⟨y, hy_gt, hy_lt⟩ := hy_ex
      obtain ⟨M, hM_gt, hyM⟩ :=
        ((hr₁_tendsto.eventually_gt_atTop 1).and (eventually_gt_atTop y)).exists
      obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc hyM.le
        (hr₁_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (hα_pos.trans hy_gt).le)))
        ⟨hy_lt.le, hM_gt.le⟩
      have hy_lt_x₂ : y < x₂ :=
        lt_of_le_of_ne hx₂_mem.1 (fun heq ↦ by rw [← heq] at hx₂_eq; linarith)
      have hge_right : ∀ x ∈ Ioi x₂, h₁ x ≤ 0 := by
        intro x hx
        rw [hr₁_eq_h₁ x]
        have h1x : 1 < r₁ x :=
          strictConvexOn_tail_gt_one hr₁_conv hy_gt.le hy_lt_x₂ hx hy_lt hx₂_eq
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hle_mid : ∀ x ∈ Ioo 0 x₂, 0 ≤ h₁ x := by
        intro x hx
        rcases lt_trichotomy x α with hxa | rfl | hax
        · exact hle_left x ⟨hx.1, hxa⟩
        · rw [hr₁_eq_h₁ α]
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
        · rw [hr₁_eq_h₁ x]
          have hrx : r₁ x ≤ 1 := by
            rcases lt_trichotomy x y with hxy | rfl | hyx
            · let θ : ℝ := (y - x) / (y - α)
              let φ : ℝ := (x - α) / (y - α)
              have hθ : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
              have hφ : 0 ≤ φ := div_nonneg (by linarith) (by linarith)
              have hsum : θ + φ = 1 := by
                dsimp only [θ, φ]; field_simp [show y - α ≠ 0 by linarith]; ring
              have hcomb : θ • α + φ • y = x := by
                simp only [smul_eq_mul, θ, φ]; field_simp [show y - α ≠ 0 by linarith]; ring
              have hc := hr₁_conv.convexOn.2 (mem_Ici.mpr le_rfl)
                (show y ∈ Ici α from hy_gt.le) hθ hφ hsum
              rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
              nlinarith
            · exact hy_lt.le
            · let θ : ℝ := (x₂ - x) / (x₂ - y)
              let φ : ℝ := (x - y) / (x₂ - y)
              have hθ : 0 ≤ θ := div_nonneg (by linarith [hx.2]) (by linarith)
              have hφ : 0 ≤ φ := div_nonneg (by linarith) (by linarith)
              have hsum : θ + φ = 1 := by
                dsimp only [θ, φ]; field_simp [show x₂ - y ≠ 0 by linarith]; ring
              have hcomb : θ • y + φ • x₂ = x := by
                simp only [smul_eq_mul, θ, φ]; field_simp [show x₂ - y ≠ 0 by linarith]; ring
              have hc := hr₁_conv.convexOn.2 (show y ∈ Ici α from hy_gt.le)
                (show x₂ ∈ Ici α from (hy_gt.trans hy_lt_x₂).le) hθ hφ hsum
              rw [hcomb, smul_eq_mul, smul_eq_mul, hx₂_eq] at hc
              nlinarith
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      exact hno1 1 (hasWeakSignChanges_one_of_partition (hα_pos.trans (hy_gt.trans hy_lt_x₂))
        hle_mid hge_right)
    · push Not at hy_ex
      have hge_right : ∀ x ∈ Ioi α, h₁ x ≤ 0 := fun x hx ↦ by
        rw [hr₁_eq_h₁ x]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hy_ex x hx])
      exact hno1 1 (hasWeakSignChanges_one_of_partition hα_pos hle_left hge_right)
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hα_pos.le
    (hr₁_cont.mono Icc_subset_Ici_self) ⟨hr₁_0.le, hr₁_α.le⟩
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_mem.1 (fun heq ↦ by rw [← heq] at hx₀_eq; linarith)
  have hx₀_lt_α : x₀ < α := lt_of_le_of_ne hx₀_mem.2 (fun heq ↦ by rw [heq] at hx₀_eq; linarith)
  have hy_ex : ∃ y ∈ Ioi α, r₁ y < 1 := by
    by_contra hge
    push Not at hge
    have hle_left : ∀ x ∈ Ioo 0 x₀, 0 ≤ h₁ x := fun x hx ↦ by
      rw [hr₁_eq_h₁ x]
      have hrx : r₁ x < 1 :=
        hx₀_eq ▸ hr₁_mono ⟨hx.1.le, hx.2.le.trans hx₀_mem.2⟩ hx₀_mem hx.2
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have hge_right : ∀ x ∈ Ioi x₀, h₁ x ≤ 0 := fun x hx ↦ by
      rw [hr₁_eq_h₁ x]
      have hrx : 1 ≤ r₁ x := by
        rcases le_total x α with hxa | hax
        · exact (hx₀_eq ▸ hr₁_mono hx₀_mem ⟨hx₀_mem.1.trans hx.le, hxa⟩ hx).le
        · rcases eq_or_lt_of_le hax with rfl | hlt
          · exact hr₁_α.le
          · exact hge x hlt
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    exact hno1 1 (hasWeakSignChanges_one_of_partition hx₀_pos hle_left hge_right)
  obtain ⟨y, hy_gt, hy_lt⟩ := hy_ex
  obtain ⟨M, hM_gt, hyM⟩ :=
    ((hr₁_tendsto.eventually_gt_atTop 1).and (eventually_gt_atTop y)).exists
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' hy_gt.le
    (hr₁_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hα_pos.le)))
    ⟨hy_lt.le, hr₁_α.le⟩
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc hyM.le
    (hr₁_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (hα_pos.trans hy_gt).le)))
    ⟨hy_lt.le, hM_gt.le⟩
  have hα_lt_x₁ : α < x₁ := lt_of_le_of_ne hx₁_mem.1 (fun heq ↦ by rw [← heq] at hx₁_eq; linarith)
  have hx₁_lt_y : x₁ < y := lt_of_le_of_ne hx₁_mem.2 (fun heq ↦ by rw [heq] at hx₁_eq; linarith)
  have hy_lt_x₂ : y < x₂ := lt_of_le_of_ne hx₂_mem.1 (fun heq ↦ by rw [← heq] at hx₂_eq; linarith)
  have hconv_pts := strictConvexOn_lt_of_eq_one_lt_one hr₁_conv hα_lt_x₁ hx₁_lt_y hy_lt_x₂
    hx₁_eq hy_lt hx₂_eq
  refine hasSignChangesOnIoi_three_of_intervals hx₀_pos (hx₀_lt_α.trans hα_lt_x₁)
    (hx₁_lt_y.trans hy_lt_x₂) ?_ ?_ ?_ ?_
  · intro x hx
    change 0 < h₁ x
    rw [hr₁_eq_h₁ x]
    have hrx : r₁ x < 1 := hx₀_eq ▸ hr₁_mono ⟨hx.1.le, hx.2.le.trans hx₀_mem.2⟩ hx₀_mem hx.2
    exact mul_pos (Real.exp_pos _) (by linarith)
  · intro x hx
    change h₁ x < 0
    rw [hr₁_eq_h₁ x]
    have hrx : 1 < r₁ x := by
      rcases lt_or_ge x α with hxa | hax
      · exact hx₀_eq ▸ hr₁_mono hx₀_mem ⟨hx₀_mem.1.trans hx.1.le, hxa.le⟩ hx.1
      · exact hconv_pts.1 x ⟨hax, hx.2⟩
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  · intro x hx
    change 0 < h₁ x
    rw [hr₁_eq_h₁ x]
    exact mul_pos (Real.exp_pos _) (by linarith [hconv_pts.2 x hx])
  · intro x hx
    change h₁ x < 0
    rw [hr₁_eq_h₁ x]
    have hrx : 1 < r₁ x := strictConvexOn_tail_gt_one hr₁_conv (hα_lt_x₁.trans hx₁_lt_y).le
      hy_lt_x₂ hx hy_lt hx₂_eq
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

/-- For every `0 < t < 1`, `f_t - f_0` has `3` strict sign changes on `(0, ∞)` with sign pattern
`(+, -, +, -)`. -/
theorem hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_sub_zero {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Real.HasSignChangesOnIoi
      (fun x : ℝ ↦ normTwoSidedExpAbsPDFReal t x - normTwoSidedExpAbsPDFReal 0 x) 3 1 := by
  set μ₀ := twoSidedExpNormFactor 0
  set μ := twoSidedExpNormFactor t
  have hμ₀_pos : 0 < μ₀ := twoSidedExpNormFactor_pos (by norm_num)
  have hμ_pos : 0 < μ := twoSidedExpNormFactor_pos (by linarith [ht.1])
  have hμ_gt : μ₀ < μ := strictMonoOn_twoSidedExpNormFactor
    ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  let α : ℝ := μ⁻¹ * (1 - t)
  let x₀ : ℝ := μ₀⁻¹
  have hα_pos : 0 < α := mul_pos (inv_pos.mpr hμ_pos) (sub_pos.mpr ht.2)
  have hx₀_pos : 0 < x₀ := inv_pos.mpr hμ₀_pos
  have hα_lt_x₀ : α < x₀ := by
    have hinv : μ⁻¹ < μ₀⁻¹ := inv_strictAnti₀ hμ₀_pos hμ_gt
    calc α = μ⁻¹ * (1 - t) := rfl
      _ < μ₀⁻¹ * (1 - t) := mul_lt_mul_of_pos_right hinv (sub_pos.mpr ht.2)
      _ < μ₀⁻¹ * 1 := mul_lt_mul_of_pos_left (by linarith [ht.1]) hx₀_pos
      _ = x₀ := mul_one _
  let h₀ : ℝ → ℝ := fun x ↦ normTwoSidedExpAbsPDFReal t x - normTwoSidedExpAbsPDFReal 0 x
  have hh₀_le_pos : ∀ x ∈ Icc 0 α, 0 < h₀ x := by
    intro x hx
    dsimp only [h₀]
    rw [normTwoSidedExpAbsPDFReal_of_le ⟨ht.1.le, ht.2.le⟩ hx.1 hx.2,
      normTwoSidedExpAbsPDFReal_of_le ⟨le_rfl, zero_le_one⟩ hx.1
        (by simpa [x₀] using hx.2.trans hα_lt_x₀.le)]
    have hcosh : Real.cosh (μ₀ * x) ≤ Real.cosh (μ * x) :=
      cosh_le_cosh_of_nonneg (mul_nonneg hμ₀_pos.le hx.1) (mul_le_mul_of_nonneg_right hμ_gt.le hx.1)
    have hcosh_pos : 0 < Real.cosh (μ * x) := Real.cosh_pos _
    have hsq : μ₀ ^ 2 < μ ^ 2 := by nlinarith
    nlinarith
  have hh₀_mid_cont : ContinuousOn h₀ (Icc α x₀) := by
    have htc : ContinuousOn (normTwoSidedExpAbsPDFReal t) (Icc α x₀) :=
      (continuousOn_normTwoSidedExpAbsPDFReal ⟨ht.1, ht.2.le⟩).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hα_pos.le))
    have h0c : ContinuousOn (normTwoSidedExpAbsPDFReal 0) (Icc α x₀) :=
      (by fun_prop : ContinuousOn (fun x ↦ μ₀ ^ 2 * Real.cosh (μ₀ * x)) (Icc α x₀)).congr
        fun x hx ↦ normTwoSidedExpAbsPDFReal_of_le ⟨le_rfl, zero_le_one⟩
          (hα_pos.le.trans hx.1) (by simpa [x₀] using hx.2)
    exact htc.sub h0c
  have hh₀_mid_anti : StrictAntiOn h₀ (Icc α x₀) := by
    intro x hx y hy hxy
    have hft : normTwoSidedExpAbsPDFReal t y < normTwoSidedExpAbsPDFReal t x := by
      have hfx : normTwoSidedExpAbsPDFReal t x = (1 / 2 : ℝ) * μ ^ 2 *
          (Real.exp (-(μ * x)) + Real.exp (-(μ * x) / t + 1 / t - t)) := by
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · rw [normTwoSidedExpAbsPDFReal_of_le ⟨ht.1.le, ht.2.le⟩ hα_pos.le le_rfl, Real.cosh_eq]
          have hμα : μ * α = 1 - t := by
            dsimp only [α]; rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
          have hexp : -(μ * α) / t + 1 / t - t = μ * α := by
            rw [hμα]; have ht0 : t ≠ 0 := ht.1.ne'; field_simp; ring
          rw [hexp]; ring
        · exact normTwoSidedExpAbsPDFReal_of_lt ht hgt
      have hfy : normTwoSidedExpAbsPDFReal t y = (1 / 2 : ℝ) * μ ^ 2 *
          (Real.exp (-(μ * y)) + Real.exp (-(μ * y) / t + 1 / t - t)) :=
        normTwoSidedExpAbsPDFReal_of_lt ht (hx.1.trans_lt hxy)
      rw [hfx, hfy]
      have h1 : Real.exp (-(μ * y)) < Real.exp (-(μ * x)) :=
        Real.exp_strictMono (by nlinarith)
      have h2 : Real.exp (-(μ * y) / t + 1 / t - t) < Real.exp (-(μ * x) / t + 1 / t - t) := by
        refine Real.exp_strictMono ?_
        have hdiv : -(μ * y) / t < -(μ * x) / t := div_lt_div_of_pos_right (by nlinarith) ht.1
        linarith
      nlinarith [sq_pos_of_pos hμ_pos]
    have hf0 : normTwoSidedExpAbsPDFReal 0 x < normTwoSidedExpAbsPDFReal 0 y := by
      rw [normTwoSidedExpAbsPDFReal_of_le ⟨le_rfl, zero_le_one⟩ (hα_pos.le.trans hx.1)
          (by simpa [x₀] using hx.2),
        normTwoSidedExpAbsPDFReal_of_le ⟨le_rfl, zero_le_one⟩ (hα_pos.le.trans hy.1)
          (by simpa [x₀] using hy.2)]
      exact mul_lt_mul_of_pos_left
        (cosh_lt_cosh_of_nonneg (mul_nonneg hμ₀_pos.le (hα_pos.le.trans hx.1))
          (mul_lt_mul_of_pos_left hxy hμ₀_pos))
        (sq_pos_of_pos hμ₀_pos)
    dsimp only [h₀]
    linarith
  let r₀ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * μ ^ 2 *
    (Real.exp (-(μ - μ₀) * x) + Real.exp (1 / t - t - (μ / t - μ₀) * x)) - μ₀ * Real.exp (-1)
  have hr₀_eq : ∀ x ∈ Ioi x₀, h₀ x = Real.exp (-(μ₀ * x)) * r₀ x := by
    intro x hx
    dsimp only [h₀, r₀]
    rw [normTwoSidedExpAbsPDFReal_of_lt ht (hα_lt_x₀.trans hx),
      normTwoSidedExpAbsPDFReal_zero_of_lt hx]
    have h1 : Real.exp (-(μ₀ * x)) * Real.exp (-(μ - μ₀) * x) = Real.exp (-(μ * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(μ₀ * x)) * Real.exp (1 / t - t - (μ / t - μ₀) * x) =
        Real.exp (-(μ * x) / t + 1 / t - t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / 2 : ℝ) * μ ^ 2 * (Real.exp (-(μ * x)) + Real.exp (-(μ * x) / t + 1 / t - t)) -
          μ₀ * Real.exp (-1) * Real.exp (-(μ₀ * x))
        = (1 / 2 : ℝ) * μ ^ 2 * (Real.exp (-(μ₀ * x)) * Real.exp (-(μ - μ₀) * x) +
            Real.exp (-(μ₀ * x)) * Real.exp (1 / t - t - (μ / t - μ₀) * x)) -
          μ₀ * Real.exp (-1) * Real.exp (-(μ₀ * x)) := by rw [h1, h2]
      _ = Real.exp (-(μ₀ * x)) *
            ((1 / 2 : ℝ) * μ ^ 2 *
              (Real.exp (-(μ - μ₀) * x) + Real.exp (1 / t - t - (μ / t - μ₀) * x)) -
              μ₀ * Real.exp (-1)) := by ring
  have hr₀_anti : StrictAnti r₀ := by
    intro x y hxy
    dsimp only [r₀]
    have h1 : Real.exp (-(μ - μ₀) * y) < Real.exp (-(μ - μ₀) * x) :=
      Real.exp_strictMono (by nlinarith)
    have h2 : Real.exp (1 / t - t - (μ / t - μ₀) * y) <
        Real.exp (1 / t - t - (μ / t - μ₀) * x) := by
      have hμt : μ < μ / t := by
        rw [lt_div_iff₀ ht.1]
        exact mul_lt_of_lt_one_right hμ_pos ht.2
      refine Real.exp_strictMono ?_
      nlinarith
    nlinarith [sq_pos_of_pos hμ_pos]
  have hr₀_tendsto : Filter.Tendsto r₀ atTop (nhds (-(μ₀ * Real.exp (-1)))) := by
    have ht1 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(μ - μ₀) * x)) atTop (nhds 0) := by
      have hfn : (fun x : ℝ ↦ Real.exp (-(μ - μ₀) * x)) =
          (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun x : ℝ ↦ (μ - μ₀) * x) := by
        ext x
        simp only [Function.comp_apply]
        ring_nf
      rw [hfn]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop (sub_pos.mpr hμ_gt))
    have ht2 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (1 / t - t - (μ / t - μ₀) * x))
        atTop (nhds 0) := by
      have hμt : 0 < μ / t - μ₀ := by
        have : μ < μ / t := by
          rw [lt_div_iff₀ ht.1]
          exact mul_lt_of_lt_one_right hμ_pos ht.2
        linarith
      have hfn : (fun x : ℝ ↦ Real.exp (1 / t - t - (μ / t - μ₀) * x)) =
          fun x : ℝ ↦ Real.exp (1 / t - t) *
            ((fun y : ℝ ↦ Real.exp (-y)) ∘ (fun y : ℝ ↦ (μ / t - μ₀) * y)) x := by
        ext x
        simp only [Function.comp_apply, ← Real.exp_add]
        ring_nf
      rw [hfn]
      simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop hμt)).const_mul (Real.exp (1 / t - t))
    simpa [r₀] using ((ht1.add ht2).const_mul ((1 / 2 : ℝ) * μ ^ 2)).sub_const
      (μ₀ * Real.exp (-1))
  have hno1 : ∀ s₀ : ℝ, ¬ Real.HasWeakSignChangesOnIoi h₀ 1 s₀ :=
    fun s₀ ↦ not_hasWeakSignChanges_le_one_of_sub ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩
      ht.1 (by
        have htc : ContinuousOn (normTwoSidedExpAbsPDFReal t) (Ici 0) :=
          continuousOn_normTwoSidedExpAbsPDFReal ⟨ht.1, ht.2.le⟩
        have h0c : ContinuousOn (normTwoSidedExpAbsPDFReal 0)
            (Icc 0 (min ((twoSidedExpNormFactor t)⁻¹ * (1 - t))
              ((twoSidedExpNormFactor 0)⁻¹ * (1 - 0)))) :=
          (by fun_prop : ContinuousOn (fun x ↦ μ₀ ^ 2 * Real.cosh (μ₀ * x)) _).congr
            fun x hx ↦ normTwoSidedExpAbsPDFReal_of_le ⟨le_rfl, zero_le_one⟩ hx.1
              (by simpa using hx.2.trans (min_le_right _ _))
        exact (htc.mono Icc_subset_Ici_self).sub h0c) le_rfl s₀
  have hh₀_x₀ : h₀ x₀ < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have hpos_left : ∀ x ∈ Ioo 0 x₀, 0 ≤ h₀ x := by
      intro x hx
      rcases le_total x α with hxa | hax
      · exact (hh₀_le_pos x ⟨hx.1.le, hxa⟩).le
      · exact le_trans hge (hh₀_mid_anti ⟨hax, hx.2.le⟩ (right_mem_Icc.mpr hα_lt_x₀.le) hx.2).le
    by_cases hr₀_pos : 0 < r₀ x₀
    · obtain ⟨M, hM_neg, hx₀M⟩ :=
        ((hr₀_tendsto.eventually_lt_const
          (neg_neg_of_pos (mul_pos hμ₀_pos (Real.exp_pos _)))).and
          (eventually_gt_atTop x₀)).exists
      obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := intermediate_value_Icc' hx₀M.le
        (by fun_prop : ContinuousOn r₀ (Icc x₀ M)) ⟨hM_neg.le, hr₀_pos.le⟩
      have hx₀_lt_y₂ : x₀ < y₂ :=
        lt_of_le_of_ne hy₂_mem.1 (fun heq ↦ by rw [← heq] at hy₂_eq; linarith)
      have hle_all : ∀ x ∈ Ioo 0 y₂, 0 ≤ h₀ x := by
        intro x hx
        rcases lt_trichotomy x x₀ with hxx₀ | rfl | hx₀x
        · exact hpos_left x ⟨hx.1, hxx₀⟩
        · exact hge
        · rw [hr₀_eq x hx₀x]
          exact mul_nonneg (Real.exp_pos _).le (hy₂_eq ▸ (hr₀_anti hx.2).le)
      have hge_all : ∀ x ∈ Ioi y₂, h₀ x ≤ 0 := by
        intro x hx
        rw [hr₀_eq x (hx₀_lt_y₂.trans hx)]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hy₂_eq ▸ (hr₀_anti hx).le)
      exact hno1 1 (hasWeakSignChanges_one_of_partition (hx₀_pos.trans hx₀_lt_y₂) hle_all hge_all)
    · rw [not_lt] at hr₀_pos
      have hge_all : ∀ x ∈ Ioi x₀, h₀ x ≤ 0 := by
        intro x hx
        rw [hr₀_eq x hx]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_trans (hr₀_anti hx).le hr₀_pos)
      exact hno1 1 (hasWeakSignChanges_one_of_partition hx₀_pos hpos_left hge_all)
  have hh₀_α : 0 < h₀ α := hh₀_le_pos α (right_mem_Icc.mpr hα_pos.le)
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc' hα_lt_x₀.le hh₀_mid_cont
    ⟨hh₀_x₀.le, hh₀_α.le⟩
  have hα_lt_y₀ : α < y₀ := lt_of_le_of_ne hy₀_mem.1 (fun heq ↦ by rw [← heq] at hy₀_eq; linarith)
  have hy₀_lt_x₀ : y₀ < x₀ := lt_of_le_of_ne hy₀_mem.2 (fun heq ↦ by rw [heq] at hy₀_eq; linarith)
  have hr₀_pos : 0 < r₀ x₀ := by
    by_contra hr₀_le
    rw [not_lt] at hr₀_le
    have hle_left : ∀ x ∈ Ioo 0 y₀, 0 ≤ h₀ x := by
      intro x hx
      rcases le_total x α with hxa | hax
      · exact (hh₀_le_pos x ⟨hx.1.le, hxa⟩).le
      · exact (hy₀_eq ▸ hh₀_mid_anti ⟨hax, hx.2.le.trans hy₀_mem.2⟩ hy₀_mem hx.2).le
    have hge_right : ∀ x ∈ Ioi y₀, h₀ x ≤ 0 := by
      intro x hx
      rcases lt_trichotomy x x₀ with hxx₀ | rfl | hx₀x
      · exact (hy₀_eq ▸ hh₀_mid_anti hy₀_mem ⟨hy₀_mem.1.trans hx.le, hxx₀.le⟩ hx).le
      · exact hh₀_x₀.le
      · rw [hr₀_eq x hx₀x]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (le_trans (hr₀_anti hx₀x).le hr₀_le)
    exact hno1 1 (hasWeakSignChanges_one_of_partition (hα_pos.trans hα_lt_y₀) hle_left hge_right)
  obtain ⟨M, hM_neg, hx₀M⟩ :=
    ((hr₀_tendsto.eventually_lt_const
      (neg_neg_of_pos (mul_pos hμ₀_pos (Real.exp_pos _)))).and
      (eventually_gt_atTop x₀)).exists
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := intermediate_value_Icc' hx₀M.le
    (by fun_prop : ContinuousOn r₀ (Icc x₀ M)) ⟨hM_neg.le, hr₀_pos.le⟩
  have hx₀_lt_y₂ : x₀ < y₂ :=
    lt_of_le_of_ne hy₂_mem.1 (fun heq ↦ by rw [← heq] at hy₂_eq; linarith)
  refine hasSignChangesOnIoi_three_of_intervals (hα_pos.trans hα_lt_y₀) hy₀_lt_x₀ hx₀_lt_y₂
    ?_ ?_ ?_ ?_
  · intro x hx
    rcases le_total x α with hxa | hax
    · exact hh₀_le_pos x ⟨hx.1.le, hxa⟩
    · have hlt := hh₀_mid_anti ⟨hax, hx.2.le.trans hy₀_mem.2⟩ hy₀_mem hx.2
      rw [hy₀_eq] at hlt
      exact hlt
  · intro x hx
    have hlt := hh₀_mid_anti hy₀_mem ⟨hy₀_mem.1.trans hx.1.le, hx.2.le⟩ hx.1
    rw [hy₀_eq] at hlt
    exact hlt
  · intro x hx
    change 0 < h₀ x
    rw [hr₀_eq x hx.1]
    exact mul_pos (Real.exp_pos _) (hy₂_eq ▸ hr₀_anti hx.2)
  · intro x hx
    change h₀ x < 0
    rw [hr₀_eq x (hx₀_lt_y₂.trans hx)]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hy₂_eq ▸ hr₀_anti hx)

end ProbabilityTheory

end
