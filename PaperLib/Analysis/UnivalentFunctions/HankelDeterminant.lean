module

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Third Hankel Determinants of Inverse Taylor Coefficients

This module builds on `Complex.taylorHankelDet`
(`PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel`)
to define the inverse Taylor coefficients `Complex.invTaylorCoeff` of `Complex.localInvZero f`,
prove exact closed-form formulas for `invTaylorCoeff f n` up to `n = 5`, derive the explicit
third Hankel determinant `H₃(1)(f⁻¹)`
(`Complex.IsNormalizedAnalytic.taylorHankelDet_localInvZero_three_one`), prove rotational
invariance of `‖taylorHankelDet (localInvZero f) 3 1‖`, and evaluate the exact inverse third
Hankel determinant `1` of the Koebe function `Complex.koebeFun`.

## Main declarations

- `Complex.taylorHankelDet_congr_nhds`, `Complex.taylorHankelDet_three_one_of_normalized`: germ
  invariance and explicit third Hankel determinant expansion of `taylorHankelDet f 3 1` when
  `deriv f 0 = 1`.
- `Complex.invTaylorCoeff`, `Complex.IsNormalizedAnalytic.invTaylorCoeff_two`,
  `Complex.IsNormalizedAnalytic.invTaylorCoeff_three`,
  `Complex.IsNormalizedAnalytic.invTaylorCoeff_four`,
  `Complex.IsNormalizedAnalytic.invTaylorCoeff_five`: inverse Taylor coefficients $A_2, \dots, A_5$
  for any `f ∈ Complex.IsNormalizedAnalytic`.
- `Complex.IsNormalizedAnalytic.taylorHankelDet_localInvZero_three_one`,
  `Complex.IsSchlicht.taylorHankelDet_invFunOn_three_one`: explicit third Hankel determinant of
  `f⁻¹` at `n = 1`.
- `Complex.IsNormalizedAnalytic.norm_taylorHankelDet_localInvZero_conj_unit`: rotational
  invariance of `‖taylorHankelDet (localInvZero f) 3 1‖` under `z ↦ u⁻¹ * f (u * z)`.
- `Complex.taylorCoeffZero_koebeFun_succ`,
  `Complex.taylorHankelDet_localInvZero_koebeFun_three_one`,
  `Complex.taylorHankelDet_localInvZero_id_three_one`: Koebe and identity inverse third Hankel
  determinant witnesses.

## References

* Mohsan Raza, Nikola Tuneski, *The Third Hankel determinant for inverse coefficients of bounded
  turning functions*, arXiv:2506.16212 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Germ invariance and explicit third Taylor Hankel determinant -/

section HankelIdentities

/-- Germ invariance of `Complex.taylorHankelDet` at `0`. -/
theorem taylorHankelDet_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (q n : ℕ) :
    taylorHankelDet f₁ q n = taylorHankelDet f₂ q n := by
  have hmat : coeffHankelMatrix (taylorCoeffZero f₁) q n =
      coeffHankelMatrix (taylorCoeffZero f₂) q n := by
    ext i j
    simp only [coeffHankelMatrix_apply, taylorCoeffZero_def,
      h.iteratedDeriv_eq (n + i.val + j.val)]
  rw [taylorHankelDet_def, taylorHankelDet_def, coeffHankelDet_def, coeffHankelDet_def, hmat]

/-- Explicit third Hankel determinant formula at `n = 1` for any function normalized by
`deriv f 0 = 1`:
`H₃(1)(f) = 2 a₂ a₃ a₄ - a₃³ - a₄² + a₃ a₅ - a₂² a₅`. -/
theorem taylorHankelDet_three_one_of_normalized {f : ℂ → ℂ} (hf1 : deriv f 0 = 1) :
    taylorHankelDet f 3 1 =
      2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 * taylorCoeffZero f 4 -
        taylorCoeffZero f 3 ^ 3 - taylorCoeffZero f 4 ^ 2 +
        taylorCoeffZero f 3 * taylorCoeffZero f 5 -
        taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 5 := by
  rw [taylorHankelDet_def, coeffHankelDet_def, Matrix.det_fin_three]
  simp only [coeffHankelMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show (1 + 1 + 1 : ℕ) = 3 by rfl, show (1 + 0 + 1 : ℕ) = 2 by rfl,
    show (1 + 1 + 2 : ℕ) = 4 by rfl, show (1 + 2 + 2 : ℕ) = 5 by rfl,
    taylorCoeffZero_one, hf1]
  ring

end HankelIdentities

/-! ### Inverse Taylor coefficients up to order 5 -/

section InverseCoefficients

/-- The `n`-th inverse Taylor coefficient `A_n` of `f`, defined as
`taylorCoeffZero (localInvZero f) n`. -/
noncomputable def invTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  taylorCoeffZero (localInvZero f) n

/-- Definitional formula for `Complex.invTaylorCoeff`. -/
theorem invTaylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    invTaylorCoeff f n = taylorCoeffZero (localInvZero f) n := by
  rw [invTaylorCoeff]

/-- For `f ∈ Complex.IsNormalizedAnalytic`, `invTaylorCoeff f n` equals `taylorCoeffZero g n` for
every local holomorphic inverse `g` of `f` at `0`. -/
theorem IsNormalizedAnalytic.invTaylorCoeff_eq_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) (n : ℕ) :
    invTaylorCoeff f n = taylorCoeffZero g n := by
  have heq := hf.eq_eventuallyEq_of_isLocalInverseAtZero hf.localInvZero_spec hg
  simp only [invTaylorCoeff_def, taylorCoeffZero_def, heq.iteratedDeriv_eq n]

/-- For `f ∈ Complex.IsSchlicht`, `invTaylorCoeff f n` agrees with the `n`-th Taylor coefficient of
the global inverse `Function.invFunOn f (Metric.ball 0 1)` at `0`. -/
theorem IsSchlicht.invTaylorCoeff_eq_invFunOn {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) :
    invTaylorCoeff f n = taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) n :=
  hf.isNormalizedAnalytic.invTaylorCoeff_eq_of_isLocalInverseAtZero
    hf.isLocalInverseAtZero_invFunOn n

private lemma analyticAt_localInvZero_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) : AnalyticAt ℂ (localInvZero f) 0 := by
  have han : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  have hg_an : AnalyticAt ℂ (han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd) 0 := by
    have := han.analyticAt_localInverse hd
    rwa [hf.map_zero] at this
  have hg_inv : IsLocalInverseAtZero f (han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd) :=
    isLocalInverseAtZero_iff.mpr ⟨hg_an.differentiableAt,
      by simpa [HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image
          (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd),
      by have := han.hasStrictDerivAt.eventually_right_inverse hd; rwa [hf.map_zero] at this⟩
  exact hg_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg_inv hf.localInvZero_spec)

private lemma taylorCoeffZero_pow_six_mul_eq_zero {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    {n : ℕ} (hn : n < 6) : taylorCoeffZero (fun w : ℂ ↦ w ^ 6 * K w) n = 0 := by
  have hp6 : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 6) 0 := analyticAt_id.pow 6
  rw [taylorCoeffZero_mul_of_analyticAt hp6 hK n]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k < 6 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hn
  have hpow : taylorCoeffZero (fun w : ℂ ↦ w ^ 6) k = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_fun_pow_zero]
    simp [hkn.ne]
  rw [hpow, zero_mul]

private lemma taylorCoeffZero_pow_succ {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (k n : ℕ) :
    taylorCoeffZero (fun w ↦ g w ^ (k + 1)) n =
      ∑ j ∈ Finset.range (n + 1),
        taylorCoeffZero g j * taylorCoeffZero (fun w ↦ g w ^ k) (n - j) := by
  have hgk : AnalyticAt ℂ (fun w ↦ g w ^ k) 0 := hg.pow k
  have hmul := taylorCoeffZero_mul_of_analyticAt hg hgk n
  simpa only [pow_succ'] using hmul

private lemma isNormalizedAnalytic_localInvZero_trunc_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    ∀ n : ℕ, n < 6 →
      taylorCoeffZero id n =
        taylorCoeffZero (localInvZero f) n +
          taylorCoeffZero f 2 * taylorCoeffZero (fun w ↦ localInvZero f w ^ 2) n +
          taylorCoeffZero f 3 * taylorCoeffZero (fun w ↦ localInvZero f w ^ 3) n +
          taylorCoeffZero f 4 * taylorCoeffZero (fun w ↦ localInvZero f w ^ 4) n +
          taylorCoeffZero f 5 * taylorCoeffZero (fun w ↦ localInvZero f w ^ 5) n := by
  let g : ℂ → ℂ := localInvZero f
  have hgs := hf.localInvZero_spec
  obtain ⟨_, hg0, hgs_right⟩ := isLocalInverseAtZero_iff.mp hgs
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_localInvZero_of_isNormalizedAnalytic hf
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  obtain ⟨F, hF_an, hF_eq⟩ := hf_an.exists_eq_sum_add_pow_mul 6
  let a₂ := taylorCoeffZero f 2
  let a₃ := taylorCoeffZero f 3
  let a₄ := taylorCoeffZero f 4
  let a₅ := taylorCoeffZero f 5
  have hf_poly : ∀ w : ℂ,
      f w = w + a₂ * w ^ 2 + a₃ * w ^ 3 + a₄ * w ^ 4 + a₅ * w ^ 5 + w ^ 6 * F w := fun w ↦ by
    have he := hF_eq w
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      iteratedDeriv_zero, iteratedDeriv_one, hf.map_zero, hf.deriv_zero, Nat.factorial_zero,
      Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one, mul_one] at he
    change f w = _ + a₂ * w ^ 2 + a₃ * w ^ 3 + a₄ * w ^ 4 + a₅ * w ^ 5 + w ^ 6 * F w
    rw [he]
    simp only [a₂, a₃, a₄, a₅, taylorCoeffZero_def]
    ring
  let q : ℂ → ℂ := dslope g 0
  have hq_an : AnalyticAt ℂ q 0 := by
    obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hg_an.eventually_analyticAt
    have hdiff_q : DifferentiableOn ℂ q (Metric.ball 0 r) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self hr0))).mpr
        fun _ hz ↦ (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
    exact (hdiff_q.analyticOnNhd isOpen_ball) 0 (mem_ball_self hr0)
  have hg_mul : ∀ w : ℂ, g w = w * q w := fun w ↦ by
    have hs := sub_smul_dslope g 0 w
    have hg0' : g 0 = 0 := hg0
    rw [sub_zero, smul_eq_mul, hg0', sub_zero] at hs
    exact hs.symm
  let K : ℂ → ℂ := fun w ↦ q w ^ 6 * F (g w)
  have hK_an : AnalyticAt ℂ K 0 := (hq_an.pow 6).mul (hF_an.comp_of_eq hg_an hg0)
  have hrew : (fun w ↦ g w ^ 6 * F (g w)) = fun w ↦ w ^ 6 * K w := funext fun w ↦ by
    dsimp [K]; nth_rw 1 [hg_mul w]; rw [mul_pow]; ring
  have hFg6 : AnalyticAt ℂ (fun w ↦ g w ^ 6 * F (g w)) 0 := by
    rw [hrew]; exact (analyticAt_id.pow 6).mul hK_an
  intro n hn
  have hcomp_eq : id =ᶠ[𝓝 (0 : ℂ)] fun w ↦
      g w + a₂ * g w ^ 2 + a₃ * g w ^ 3 + a₄ * g w ^ 4 + a₅ * g w ^ 5 + g w ^ 6 * F (g w) :=
    hgs_right.symm.mono fun w hw ↦ (hw : w = f (g w)).trans (hf_poly (g w))
  have htc : taylorCoeffZero id n = taylorCoeffZero (fun w ↦
      g w + a₂ * g w ^ 2 + a₃ * g w ^ 3 + a₄ * g w ^ 4 + a₅ * g w ^ 5 +
        g w ^ 6 * F (g w)) n := by
    simp only [taylorCoeffZero_def, hcomp_eq.iteratedDeriv_eq n]
  rw [htc]
  have hcd_g : ContDiffAt ℂ n g 0 := hg_an.contDiffAt
  have hA : taylorCoeffZero (fun w ↦
      (g w + a₂ * g w ^ 2 + a₃ * g w ^ 3 + a₄ * g w ^ 4 + a₅ * g w ^ 5) +
        g w ^ 6 * F (g w)) n =
      taylorCoeffZero (fun w ↦
        g w + a₂ * g w ^ 2 + a₃ * g w ^ 3 + a₄ * g w ^ 4 + a₅ * g w ^ 5) n +
        taylorCoeffZero (fun w ↦ g w ^ 6 * F (g w)) n := by
    simp only [taylorCoeffZero_def]
    rw [iteratedDeriv_fun_add (by fun_prop) hFg6.contDiffAt, add_div]
  rw [hA, hrew, taylorCoeffZero_pow_six_mul_eq_zero hK_an hn, add_zero]
  simp only [taylorCoeffZero_def]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field]
  dsimp only [a₂, a₃, a₄, a₅, g]
  simp only [taylorCoeffZero_def]
  norm_num
  ring

private lemma taylorCoeffZero_id_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    taylorCoeffZero (id : ℂ → ℂ) k = 0 := by
  rw [taylorCoeffZero_def]
  change iteratedDeriv k (fun a : ℂ ↦ a) 0 / (k.factorial : ℂ) = 0
  rw [iteratedDeriv_fun_id_zero]
  simp [show k ≠ 1 by omega]

private lemma taylorCoeffZero_pow_lt_eq_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) : ∀ m n : ℕ, n < m → taylorCoeffZero (fun w ↦ g w ^ m) n = 0
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | m + 1, n, hn => by
    rw [taylorCoeffZero_pow_succ hg m n]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [taylorCoeffZero_zero, hg0]
    · have hlt : n - j < m := by omega
      rw [taylorCoeffZero_pow_lt_eq_zero hg hg0 m (n - j) hlt, mul_zero]

private lemma taylorCoeffZero_pow_self_eq_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1) : ∀ m : ℕ, taylorCoeffZero (fun w ↦ g w ^ m) m = 1
  | 0 => by simp [taylorCoeffZero_zero]
  | m + 1 => by
    rw [taylorCoeffZero_pow_succ hg m (m + 1), Finset.sum_eq_single 1]
    · simp only [taylorCoeffZero_one, hg1, one_mul, Nat.add_sub_cancel]
      exact taylorCoeffZero_pow_self_eq_one hg hg0 hg1 m
    · intro j hj hj1
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [taylorCoeffZero_zero, hg0]
      · have hlt : m + 1 - j < m := by have := Finset.mem_range.mp hj; omega
        rw [taylorCoeffZero_pow_lt_eq_zero hg hg0 m (m + 1 - j) hlt, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma invTaylorCoeff_one_to_five_core {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 0 = 0 ∧
      invTaylorCoeff f 1 = 1 ∧
      invTaylorCoeff f 2 = -taylorCoeffZero f 2 ∧
      invTaylorCoeff f 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ∧
      invTaylorCoeff f 4 =
        5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
          5 * taylorCoeffZero f 2 ^ 3 - taylorCoeffZero f 4 ∧
      invTaylorCoeff f 5 =
        14 * taylorCoeffZero f 2 ^ 4 -
          21 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2 +
          6 * taylorCoeffZero f 2 * taylorCoeffZero f 4 +
          3 * taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 5 := by
  let g : ℂ → ℂ := localInvZero f
  have hgs := hf.localInvZero_spec
  obtain ⟨_, hg0, _⟩ := isLocalInverseAtZero_iff.mp hgs
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_localInvZero_of_isNormalizedAnalytic hf
  let a₂ := taylorCoeffZero f 2
  let a₃ := taylorCoeffZero f 3
  let a₄ := taylorCoeffZero f 4
  let a₅ := taylorCoeffZero f 5
  have hid_eq := isNormalizedAnalytic_localInvZero_trunc_eq hf
  have hA0 : taylorCoeffZero g 0 = 0 := by rw [taylorCoeffZero_zero]; exact hg0
  have hdg0 : deriv g 0 = 1 := hf.deriv_localInv_zero hgs
  have hA1 : taylorCoeffZero g 1 = 1 := by rw [taylorCoeffZero_one, hdg0]
  have hlt := taylorCoeffZero_pow_lt_eq_zero hg_an hg0
  have heq := taylorCoeffZero_pow_self_eq_one hg_an hg0 hdg0
  have hg2_coeff : ∀ n : ℕ,
      taylorCoeffZero (fun w ↦ g w ^ 2) n =
        ∑ k ∈ Finset.range (n + 1), taylorCoeffZero g k * taylorCoeffZero g (n - k) := by
    intro n; simpa using taylorCoeffZero_pow_succ hg_an 1 n
  have hg3_coeff := taylorCoeffZero_pow_succ hg_an 2
  have hg4_coeff := taylorCoeffZero_pow_succ hg_an 3
  have hid2 := hid_eq 2 (by decide)
  rw [taylorCoeffZero_id_of_two_le (by decide), heq 2, hlt 3 2 (by decide),
    hlt 4 2 (by decide), hlt 5 2 (by decide)] at hid2
  have hA2 : taylorCoeffZero g 2 = -a₂ := by linear_combination -hid2
  have hg2_3 : taylorCoeffZero (fun w ↦ g w ^ 2) 3 = 2 * taylorCoeffZero g 2 := by
    rw [hg2_coeff 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [hA0, hA1]; ring
  have hg3_4 : taylorCoeffZero (fun w ↦ g w ^ 3) 4 = 3 * taylorCoeffZero g 2 := by
    rw [hg3_coeff 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hA0, hA1, hlt 2 0 (by decide), hlt 2 1 (by decide), heq 2, hg2_3]; ring
  have hg4_5 : taylorCoeffZero (fun w ↦ g w ^ 4) 5 = 4 * taylorCoeffZero g 2 := by
    rw [hg4_coeff 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hA0, hA1, hlt 3 0 (by decide), hlt 3 1 (by decide), hlt 3 2 (by decide),
      heq 3, hg3_4]; ring
  have hid3 := hid_eq 3 (by decide)
  rw [taylorCoeffZero_id_of_two_le (by decide), hg2_3, hA2, heq 3, hlt 4 3 (by decide),
    hlt 5 3 (by decide)] at hid3
  have hA3 : taylorCoeffZero g 3 = 2 * a₂ ^ 2 - a₃ := by linear_combination -hid3
  have hg2_4 : taylorCoeffZero (fun w ↦ g w ^ 2) 4 =
      2 * taylorCoeffZero g 3 + taylorCoeffZero g 2 ^ 2 := by
    rw [hg2_coeff 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hA0, hA1]; ring
  have hg3_5 : taylorCoeffZero (fun w ↦ g w ^ 3) 5 =
      3 * taylorCoeffZero g 3 + 3 * taylorCoeffZero g 2 ^ 2 := by
    rw [hg3_coeff 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hA0, hA1, hlt 2 0 (by decide), hlt 2 1 (by decide), heq 2, hg2_3, hg2_4]; ring
  have hid4 := hid_eq 4 (by decide)
  rw [taylorCoeffZero_id_of_two_le (by decide), hg2_4, hA2, hA3, hg3_4, hA2, heq 4,
    hlt 5 4 (by decide)] at hid4
  have hA4 : taylorCoeffZero g 4 = 5 * a₂ * a₃ - 5 * a₂ ^ 3 - a₄ := by linear_combination -hid4
  have hg2_5 : taylorCoeffZero (fun w ↦ g w ^ 2) 5 =
      2 * taylorCoeffZero g 4 + 2 * taylorCoeffZero g 2 * taylorCoeffZero g 3 := by
    rw [hg2_coeff 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hA0, hA1]; ring
  have hid5 := hid_eq 5 (by decide)
  rw [taylorCoeffZero_id_of_two_le (by decide), hg2_5, hA4, hA2, hA3, hg3_5, hA3, hA2, hg4_5,
    hA2, heq 5] at hid5
  have hA5 : taylorCoeffZero g 5 =
      14 * a₂ ^ 4 - 21 * a₃ * a₂ ^ 2 + 6 * a₂ * a₄ + 3 * a₃ ^ 2 - a₅ := by
    linear_combination -hid5
  exact ⟨hA0, hA1, hA2, hA3, hA4, hA5⟩

/-- Zeroth inverse Taylor coefficient: `invTaylorCoeff f 0 = 0` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invTaylorCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 0 = 0 := (invTaylorCoeff_one_to_five_core hf).1

/-- First inverse Taylor coefficient: `invTaylorCoeff f 1 = 1` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invTaylorCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 1 = 1 := (invTaylorCoeff_one_to_five_core hf).2.1

/-- Second inverse Taylor coefficient: `A₂ = -a₂` for `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invTaylorCoeff_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 2 = -taylorCoeffZero f 2 := (invTaylorCoeff_one_to_five_core hf).2.2.1

/-- Third inverse Taylor coefficient: `A₃ = 2 a₂² - a₃` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invTaylorCoeff_three {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 :=
  (invTaylorCoeff_one_to_five_core hf).2.2.2.1

/-- Fourth inverse Taylor coefficient: `A₄ = 5 a₂ a₃ - 5 a₂³ - a₄` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invTaylorCoeff_four {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 4 =
      5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        5 * taylorCoeffZero f 2 ^ 3 - taylorCoeffZero f 4 :=
  (invTaylorCoeff_one_to_five_core hf).2.2.2.2.1

/-- Fifth inverse Taylor coefficient:
`A₅ = 14 a₂⁴ - 21 a₃ a₂² + 6 a₂ a₄ + 3 a₃² - a₅` for `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invTaylorCoeff_five {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invTaylorCoeff f 5 =
      14 * taylorCoeffZero f 2 ^ 4 - 21 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2 +
        6 * taylorCoeffZero f 2 * taylorCoeffZero f 4 + 3 * taylorCoeffZero f 3 ^ 2 -
        taylorCoeffZero f 5 :=
  (invTaylorCoeff_one_to_five_core hf).2.2.2.2.2

/-- Explicit third Hankel determinant of `localInvZero f` at `n = 1` in terms of `A₂, A₃, A₄, A₅`
for `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.taylorHankelDet_localInvZero_three_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    taylorHankelDet (localInvZero f) 3 1 =
      2 * invTaylorCoeff f 2 * invTaylorCoeff f 3 * invTaylorCoeff f 4 -
        invTaylorCoeff f 3 ^ 3 - invTaylorCoeff f 4 ^ 2 +
        invTaylorCoeff f 3 * invTaylorCoeff f 5 -
        invTaylorCoeff f 2 ^ 2 * invTaylorCoeff f 5 :=
  taylorHankelDet_three_one_of_normalized (hf.deriv_localInv_zero hf.localInvZero_spec)

/-- For `f ∈ Complex.IsSchlicht`, the third Hankel determinant of the global inverse
`Function.invFunOn f (Metric.ball 0 1)` agrees with `taylorHankelDet (localInvZero f) 3 1`. -/
theorem IsSchlicht.taylorHankelDet_invFunOn_three_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1 =
      taylorHankelDet (localInvZero f) 3 1 :=
  taylorHankelDet_congr_nhds
    (hf.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero
      hf.isLocalInverseAtZero_invFunOn hf.isNormalizedAnalytic.localInvZero_spec)
    3 1

end InverseCoefficients

/-! ### Rotational invariance of `‖H₃(1)(f⁻¹)‖` -/

section RotationInvariance

/-- Rotational invariance of the third Hankel determinant modulus `‖H₃(1)(f⁻¹)‖` under
unit-scalar conjugation `f ↦ (fun z ↦ u⁻¹ * f (u * z))` for `‖u‖ = 1`. -/
theorem IsNormalizedAnalytic.norm_taylorHankelDet_localInvZero_conj_unit {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖taylorHankelDet (localInvZero fun z ↦ u⁻¹ * f (u * z)) 3 1‖ =
      ‖taylorHankelDet (localInvZero f) 3 1‖ := by
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hfu : IsNormalizedAnalytic fu := hf.conj_unit hu
  have hc2 : taylorCoeffZero fu 2 = u * taylorCoeffZero f 2 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 1
  have hc3 : taylorCoeffZero fu 3 = u ^ 2 * taylorCoeffZero f 3 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 2
  have hc4 : taylorCoeffZero fu 4 = u ^ 3 * taylorCoeffZero f 4 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 3
  have hc5 : taylorCoeffZero fu 5 = u ^ 4 * taylorCoeffZero f 5 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 4
  have hdet_eq : taylorHankelDet (localInvZero fu) 3 1 =
      u ^ 6 * taylorHankelDet (localInvZero f) 3 1 := by
    rw [hfu.taylorHankelDet_localInvZero_three_one, hf.taylorHankelDet_localInvZero_three_one]
    rw [hfu.invTaylorCoeff_two, hfu.invTaylorCoeff_three, hfu.invTaylorCoeff_four,
      hfu.invTaylorCoeff_five, hf.invTaylorCoeff_two, hf.invTaylorCoeff_three,
      hf.invTaylorCoeff_four, hf.invTaylorCoeff_five, hc2, hc3, hc4, hc5]
    ring
  rw [hdet_eq, norm_mul, norm_pow, hu, one_pow, one_mul]

end RotationInvariance

/-! ### Koebe and identity inverse Hankel witnesses -/

section Witnesses

/-- Exact Taylor coefficients of `Complex.koebeFun` at `0`:
`taylorCoeffZero koebeFun (n + 1) = n + 1`. -/
theorem taylorCoeffZero_koebeFun_succ (n : ℕ) :
    taylorCoeffZero koebeFun (n + 1) = ((n + 1 : ℕ) : ℂ) := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℂ)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (koebeFun z) :=
    fun z hz ↦ by
      have hrot := hasSum_rotatedKoebeFun 0 hz
      simp only [rotatedKoebeFun_zero, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        mul_one] at hrot
      exact (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by
        simpa [a] using hrot)
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

/-- The inverse third Hankel determinant of the Koebe function equals `1`:
`taylorHankelDet (localInvZero koebeFun) 3 1 = 1`. -/
theorem taylorHankelDet_localInvZero_koebeFun_three_one :
    taylorHankelDet (localInvZero koebeFun) 3 1 = 1 := by
  have hk := isSchlicht_koebeFun.isNormalizedAnalytic
  have ha2 : taylorCoeffZero koebeFun 2 = 2 := by
    simpa using taylorCoeffZero_koebeFun_succ 1
  have ha3 : taylorCoeffZero koebeFun 3 = 3 := by
    simpa using taylorCoeffZero_koebeFun_succ 2
  have ha4 : taylorCoeffZero koebeFun 4 = 4 := by
    simpa using taylorCoeffZero_koebeFun_succ 3
  have ha5 : taylorCoeffZero koebeFun 5 = 5 := by
    simpa using taylorCoeffZero_koebeFun_succ 4
  rw [hk.taylorHankelDet_localInvZero_three_one, hk.invTaylorCoeff_two, hk.invTaylorCoeff_three,
    hk.invTaylorCoeff_four, hk.invTaylorCoeff_five, ha2, ha3, ha4, ha5]
  norm_num

/-- Positive benchmark witness: `taylorHankelDet (localInvZero id) 3 1 = 0`. -/
theorem taylorHankelDet_localInvZero_id_three_one :
    taylorHankelDet (localInvZero id) 3 1 = 0 := by
  have heq : localInvZero id =ᶠ[𝓝 (0 : ℂ)] id :=
    isNormalizedAnalytic_id.eq_eventuallyEq_of_isLocalInverseAtZero
      isNormalizedAnalytic_id.localInvZero_spec
      (isLocalInverseAtZero_iff.mpr ⟨differentiableAt_id, rfl, EventuallyEq.rfl⟩)
  rw [taylorHankelDet_congr_nhds heq 3 1, taylorHankelDet_three_one_of_normalized (deriv_id 0)]
  have h0 : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero (id : ℂ → ℂ) k = 0 := fun k hk ↦ by
    rw [taylorCoeffZero_def]
    change iteratedDeriv k (fun a : ℂ ↦ a) 0 / (k.factorial : ℂ) = 0
    rw [iteratedDeriv_fun_id_zero]
    simp [show k ≠ 1 by omega]
  rw [h0 2 (by decide), h0 3 (by decide), h0 4 (by decide), h0 5 (by decide)]
  norm_num

end Witnesses

end Complex
