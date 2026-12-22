module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.KearnsSaul
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Kearns–Saul and Raginsky–Sason Concentration for Bernoulli Products

Sub-Gaussian concentration for bounded-differences observables on finite heterogeneous Bernoulli
products `Measure.pi (fun i ↦ bernoulliMeasure a b (p i))`, sharpening McDiarmid's inequality
whenever marginals differ from `1 / 2`: single-coordinate oscillation reduction to
`bernoulliMeasure (1 : ℝ) 0 p` with `kearnsSaulConst p < 1 / 8` off `1 / 2`, coordinate-peeling
product MGF and `HasSubgaussianMGF` tail bounds (`≤`, `<`, and zero-oscillation degeneracy), the
homogeneous Raginsky–Sason specialization for `p ∈ (0, 1 / 2)`, and `Fin 2 → Bool` sharpness
witnesses.

## Main declarations

- `ProbabilityTheory.ae_mem_pair_bernoulliMeasure`,
  `ProbabilityTheory.integral_exp_mul_sub_bernoulliMeasure`,
  `ProbabilityTheory.kearnsSaul_oscillation_mgf_le`,
  `ProbabilityTheory.hasSubgaussianMGF_bernoulliMeasure_of_abs_sub_le`,
  `ProbabilityTheory.kearnsSaulConst_lt_one_div_eight`,
  `ProbabilityTheory.kearnsSaulConst_le_one_div_eight`.
- `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulliMeasure`,
  `ProbabilityTheory.HasBoundedDifferences.hasSubgaussianMGF_sub_integral_bernoulliMeasure`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le_bernoulliMeasure`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernoulliMeasure`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliMeasure`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_gt_le_bernoulliMeasure`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_eq_zero_bernoulliMeasure`
- `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_raginskySason`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le_raginskySason`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le_raginskySason`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_raginskySason`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_gt_le_raginskySason`.
- `ProbabilityTheory.boolHammingTwo`, `ProbabilityTheory.boolHammingTwo_apply`,
  `ProbabilityTheory.boolHammingTwo_raginskySason_witness_quarter`,
  `ProbabilityTheory.prodTwo_not_hasBoundedDifferences`.

## References

* V. Arvind Rameshwar, V. Lalitha, *An Analysis of RPA Decoding of Reed-Muller Codes Over the
  BSC*, arXiv:2412.08129 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Single-Coordinate Kearns–Saul Oscillation Bound and Constant Comparison -/

section SingleCoordinate

/-- `bernoulliMeasure a b p` is almost surely supported on `{a, b}`. -/
theorem ae_mem_pair_bernoulliMeasure {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (a b : β) (p : unitInterval) : ∀ᵐ z ∂bernoulliMeasure a b p, z ∈ ({a, b} : Set β) := by
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p
    ((measurableSet_singleton a).union (measurableSet_singleton b)).compl
    (fun h ↦ h (Or.inl rfl)) (fun h ↦ h (Or.inr rfl))

/-- Exact reduction of the centered exponential moment of `g : β → ℝ` under `bernoulliMeasure a b p`
to the canonical `bernoulliMeasure (1 : ℝ) 0 p` MGF at `t * (g a - g b)`. -/
theorem integral_exp_mul_sub_bernoulliMeasure {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (a b : β) (p : unitInterval) (g : β → ℝ) (t : ℝ) :
    ∫ z, Real.exp (t * (g z - ∫ y, g y ∂bernoulliMeasure a b p)) ∂bernoulliMeasure a b p =
      mgf (fun r ↦ r - (p : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) (t * (g a - g b)) := by
  rw [mgf, integral_bernoulliMeasure, integral_bernoulliMeasure, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  have ha : t * (g a - ((p : ℝ) * g a + (1 - (p : ℝ)) * g b)) =
      t * (g a - g b) * (1 - (p : ℝ)) := by ring
  have hb : t * (g b - ((p : ℝ) * g a + (1 - (p : ℝ)) * g b)) =
      t * (g a - g b) * (0 - (p : ℝ)) := by ring
  rw [ha, hb]

/-- **Single-coordinate Kearns–Saul oscillation MGF bound.** If `p ∈ (0, 1)` and `|g a - g b| ≤ c`,
then `∫ z, exp (t * (g z - ∫ g)) ∂bernoulliMeasure a b p ≤ exp (kearnsSaulConst p * c ^ 2 * t ^ 2)`.
-/
theorem kearnsSaul_oscillation_mgf_le {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (a b : β) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {g : β → ℝ} {c : ℝ}
    (hosc : |g a - g b| ≤ c) (t : ℝ) :
    ∫ z, Real.exp (t * (g z - ∫ y, g y ∂bernoulliMeasure a b p)) ∂bernoulliMeasure a b p ≤
      Real.exp (kearnsSaulConst p * c ^ 2 * t ^ 2) := by
  rw [integral_exp_mul_sub_bernoulliMeasure]
  refine (mgf_sub_bernoulliMeasure_le_kearnsSaul hp0 hp1 (t * (g a - g b))).trans
    (Real.exp_le_exp.mpr ?_)
  have hsq : (g a - g b) ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (g a - g b)]; exact sq_le_sq' (by linarith [abs_nonneg (g a - g b)]) hosc
  have hk : 0 ≤ kearnsSaulConst (p : ℝ) := (kearnsSaulConst_pos ⟨hp0, hp1⟩).le
  calc kearnsSaulConst (p : ℝ) * (t * (g a - g b)) ^ 2
    _ = kearnsSaulConst (p : ℝ) * (g a - g b) ^ 2 * t ^ 2 := by ring
    _ ≤ kearnsSaulConst (p : ℝ) * c ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hk) (sq_nonneg t)

/-- Single-coordinate `HasSubgaussianMGF` witness under `bernoulliMeasure a b p`. -/
theorem hasSubgaussianMGF_bernoulliMeasure_of_abs_sub_le {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (a b : β) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {g : β → ℝ} {c : ℝ} (hosc : |g a - g b| ≤ c) :
    HasSubgaussianMGF (fun z ↦ g z - ∫ y, g y ∂bernoulliMeasure a b p)
      (Real.toNNReal (2 * kearnsSaulConst p * c ^ 2)) (bernoulliMeasure a b p) where
  integrable_exp_mul _ := integrable_bernoulliMeasure a b p _
  mgf_le t := by
    rw [mgf, Real.coe_toNNReal _ (mul_nonneg (mul_nonneg two_pos.le
      (kearnsSaulConst_pos ⟨hp0, hp1⟩).le) (sq_nonneg c))]
    refine (kearnsSaul_oscillation_mgf_le a b hp0 hp1 hosc t).trans_eq ?_; congr 1; ring

/-- **Strict comparison with Hoeffding's constant**: for `p ∈ (0, 1) \ {1 / 2}`,
`kearnsSaulConst p < 1 / 8`. -/
theorem kearnsSaulConst_lt_one_div_eight {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp_ne : p ≠ 1 / 2) :
    kearnsSaulConst p < 1 / 8 := by
  have hlt_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : kearnsSaulConst q < 1 / 8 := by
    let φ : ℝ → ℝ := fun x ↦ Real.log (1 - x) - Real.log x + (-2 + 4 * x)
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt φ (-(1 - 2 * x) ^ 2 / (x * (1 - x))) x := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      refine ((((Real.hasDerivAt_log h1x).comp x ((hasDerivAt_id x).const_sub 1)).sub
        (Real.hasDerivAt_log hx.1.ne')).add
        ((hasDerivAt_const x (-2)).add ((hasDerivAt_id x).const_mul 4))).congr_deriv ?_
      field_simp [hx.1.ne', h1x]; ring
    have hanti : StrictAntiOn φ (Set.Ioc 0 (1 / 2)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x ↦ -(1 - 2 * x) ^ 2 / (x * (1 - x)))
        (convex_Ioc 0 (1 / 2))
        (fun x hx ↦ (hderiv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ioc] at hx; exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).hasDerivWithinAt
      · rw [interior_Ioc] at hx
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero (by linarith [hx.2])))
          (mul_pos hx.1 (by linarith [hx.2]))
    have hφ_pos : 0 < φ q := by
      rw [← show φ (1 / 2) = 0 by simp only [φ]; norm_num]
      exact hanti ⟨hq0, hq1.le⟩ ⟨by norm_num, le_rfl⟩ hq1
    have hlog : 2 * (1 - 2 * q) < bernoulliLogOdds q := by
      rw [bernoulliLogOdds_apply, Real.log_div (by linarith) hq0.ne']; dsimp [φ] at hφ_pos; linarith
    have hβ : 0 < bernoulliLogOdds q := bernoulliLogOdds_pos ⟨hq0, hq1⟩
    rw [kearnsSaulConst_of_ne hq1.ne, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · exact hlt_half hp.1 hlt
  · rw [← kearnsSaulConst_one_sub]; exact hlt_half (sub_pos.mpr hp.2) (by linarith)

/-- Comparison with Hoeffding's constant: `kearnsSaulConst p ≤ 1 / 8` for `p ∈ (0, 1)`. -/
theorem kearnsSaulConst_le_one_div_eight {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    kearnsSaulConst p ≤ 1 / 8 := by
  by_cases h : p = 1 / 2; · rw [h, kearnsSaulConst_half]
  exact (kearnsSaulConst_lt_one_div_eight hp h).le

end SingleCoordinate

/-! ### 2. Heterogeneous Bernoulli Product Bounded-Differences Concentration -/

section BernoulliProduct

private lemma integrable_exp_mul_sub_of_bd {ι : Type*} [Finite ι] {β : Type*}
    [MeasurableSpace β] (a : β) {ν : Measure (ι → β)} [IsFiniteMeasure ν] {f : (ι → β) → ℝ}
    (hf : AEMeasurable f ν) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) (m t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * (f x - m))) ν := by
  have : Fintype ι := Fintype.ofFinite ι
  let x₀ : ι → β := fun _ ↦ a
  let K : ℝ := (∑ i, c i) + |f x₀| + |m|
  refine integrable_exp_mul_of_mem_Icc (a := -K) (b := K) (hf.sub_const m)
    (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub (f x) m).trans ?_))
  linarith [hbd.abs_le_sum_add_abs x₀ x]

private lemma integral_exp_mul_centered_le_bernoulliPi_fin_succ {n : ℕ} {β : Type*}
    [MeasurableSpace β] [MeasurableSingletonClass β] (a b : β) (p : Fin (n + 1) → unitInterval)
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (Fin (n + 1) → β) → ℝ} (hf : Measurable f)
    {c : Fin (n + 1) → ℝ} (hbd : HasBoundedDifferences f c) (t : ℝ)
    (ih : ∀ {g : (Fin n → β) → ℝ}, Measurable g →
      HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) →
      ∫ w, Real.exp (t * (g w - ∫ w', g w' ∂Measure.pi
          (fun j ↦ bernoulliMeasure a b (p (Fin.succAbove 0 j)))))
        ∂Measure.pi (fun j ↦ bernoulliMeasure a b (p (Fin.succAbove 0 j))) ≤
      Real.exp ((∑ j : Fin n, kearnsSaulConst (p (Fin.succAbove 0 j)) *
        c (Fin.succAbove 0 j) ^ 2) * t ^ 2)) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))))
        ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i)) ≤
      Real.exp ((∑ i : Fin (n + 1), kearnsSaulConst (p i) * c i ^ 2) * t ^ 2) := by
  set μ : ∀ i : Fin (n + 1), Measure β := fun i ↦ bernoulliMeasure a b (p i)
  set μ' : ∀ j : Fin n, Measure β := fun j ↦ bernoulliMeasure a b (p (Fin.succAbove 0 j))
  set π' := Measure.pi μ'
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
  set m : ℝ := ∫ x', f x' ∂Measure.pi μ with hm_def
  have hf_prod_meas : Measurable (fun q : β × (Fin n → β) ↦ f (e.symm q)) :=
    hf.comp e.symm.measurable
  set g : (Fin n → β) → ℝ := fun w ↦ ∫ z, f (e.symm (z, w)) ∂μ 0 with hg_def
  have hg_meas : Measurable g := hf_prod_meas.stronglyMeasurable.integral_prod_left.measurable
  have hgf : m = ∫ w, g w ∂π' := by
    rw [hm_def, TauCeti.integral_pi_succ μ f,
      integral_prod_symm _ (TauCeti.integrable_pi_succ μ (hbd.integrable μ hf))]
  have hg_bd : HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) := by
    rw [hasBoundedDifferences_iff]; intro j w w' hww'
    have hpt (z : β) : |f (e.symm (z, w)) - f (e.symm (z, w'))| ≤ c (Fin.succAbove 0 j) :=
      hasBoundedDifferences_iff.mp hbd (Fin.succAbove 0 j) (e.symm (z, w)) (e.symm (z, w'))
        fun l hl ↦ by
          rcases eq_or_ne l 0 with rfl | hl0
          · simp [e, MeasurableEquiv.piFinSuccAbove]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
            simpa [e, MeasurableEquiv.piFinSuccAbove] using hww' k (fun h ↦ hl (congrArg _ h))
    have hge : g w - g w' = (p 0 : ℝ) * (f (e.symm (a, w)) - f (e.symm (a, w'))) +
        (1 - (p 0 : ℝ)) * (f (e.symm (b, w)) - f (e.symm (b, w'))) := by
      rw [hg_def]; dsimp [μ]; rw [integral_bernoulliMeasure, integral_bernoulliMeasure]
      simp only [smul_eq_mul]; ring
    rw [hge]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (p 0).property.1, abs_of_nonneg (sub_nonneg.mpr
        (p 0).property.2)]
    nlinarith [hpt a, hpt b, (p 0).property.1, sub_nonneg.mpr (p 0).property.2]
  have hpoint (w : Fin n → β) : ∫ z, Real.exp (t * (f (e.symm (z, w)) - m)) ∂μ 0 ≤
      Real.exp (kearnsSaulConst (p 0) * c 0 ^ 2 * t ^ 2) * Real.exp (t * (g w - m)) := by
    have hosc0 : |f (e.symm (a, w)) - f (e.symm (b, w))| ≤ c 0 :=
      hasBoundedDifferences_iff.mp hbd 0 (e.symm (a, w)) (e.symm (b, w)) fun l hl ↦ by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl; simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [show (fun z ↦ Real.exp (t * (f (e.symm (z, w)) - m))) =
        fun z ↦ Real.exp (t * (f (e.symm (z, w)) - g w)) * Real.exp (t * (g w - m)) from
      funext fun z ↦ by rw [← Real.exp_add]; congr 1; ring, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (kearnsSaul_oscillation_mgf_le
      (g := fun z ↦ f (e.symm (z, w))) a b (hp 0).1 (hp 0).2 hosc0 t) (Real.exp_nonneg _)
  have hR_int : Integrable (fun w ↦ Real.exp (kearnsSaulConst (p 0) * c 0 ^ 2 * t ^ 2) *
      Real.exp (t * (g w - m))) π' :=
    (integrable_exp_mul_sub_of_bd a hg_meas.aemeasurable hg_bd m t).const_mul _
  have hL_meas : Measurable (fun w ↦ ∫ z, Real.exp (t * (f (e.symm (z, w)) - m)) ∂μ 0) :=
    (((hf_prod_meas.sub_const m).const_mul t).exp).stronglyMeasurable.integral_prod_left.measurable
  have hL_int : Integrable (fun w ↦ ∫ z, Real.exp (t * (f (e.symm (z, w)) - m)) ∂μ 0) π' :=
    hR_int.mono' hL_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      exact hpoint w)
  rw [TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t * (f x - m))), integral_prod_symm _
    (TauCeti.integrable_pi_succ μ (integrable_exp_mul_sub_of_bd a hf.aemeasurable hbd m t))]
  calc ∫ w, ∫ z, Real.exp (t * (f (e.symm (z, w)) - m)) ∂μ 0 ∂π'
    _ ≤ ∫ w, Real.exp (kearnsSaulConst (p 0) * c 0 ^ 2 * t ^ 2) * Real.exp (t * (g w - m)) ∂π' :=
      integral_mono hL_int hR_int hpoint
    _ = Real.exp (kearnsSaulConst (p 0) * c 0 ^ 2 * t ^ 2) * ∫ w, Real.exp (t * (g w - m)) ∂π' :=
      integral_const_mul _ _
    _ ≤ Real.exp (kearnsSaulConst (p 0) * c 0 ^ 2 * t ^ 2) * Real.exp ((∑ j : Fin n,
        kearnsSaulConst (p (Fin.succAbove 0 j)) * c (Fin.succAbove 0 j) ^ 2) * t ^ 2) :=
      mul_le_mul_of_nonneg_left (by rw [hgf]; exact ih hg_meas hg_bd) (Real.exp_nonneg _)
    _ = Real.exp ((∑ i : Fin (n + 1), kearnsSaulConst (p i) * c i ^ 2) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1
      rw [Fin.sum_univ_succAbove (fun i ↦ kearnsSaulConst (p i) * c i ^ 2) 0]; ring

private lemma integral_exp_mul_centered_le_bernoulliPi_fin :
    ∀ {n : ℕ} {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] (a b : β)
      (p : Fin n → unitInterval), (∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ {f : (Fin n → β) → ℝ}, Measurable f → ∀ {c : Fin n → ℝ},
      HasBoundedDifferences f c → ∀ t : ℝ,
      ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))))
          ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i)) ≤
        Real.exp ((∑ i, kearnsSaulConst (p i) * c i ^ 2) * t ^ 2)
  | 0, _, _, _, a, b, p, _, f, _, _, _, t => by
      have hInt : ∀ x : Fin 0 → _,
          (∫ x', f x' ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))) = f x := fun x ↦ by
        rw [show (fun x' ↦ f x') = fun _ ↦ f x from funext fun y ↦ by rw [Subsingleton.elim y x]]
        simp
      rw [show (fun x : Fin 0 → _ ↦ Real.exp (t *
          (f x - ∫ x', f x' ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))))) = fun _ ↦ 1 from
        funext fun x ↦ by rw [hInt x]; simp]
      simp
  | n + 1, _, _, _, a, b, p, hp, f, hf, c, hbd, t =>
      integral_exp_mul_centered_le_bernoulliPi_fin_succ a b p hp hf hbd t fun hg hg_bd ↦
        integral_exp_mul_centered_le_bernoulliPi_fin a b (fun j ↦ p (Fin.succAbove 0 j))
          (fun j ↦ hp (Fin.succAbove 0 j)) hg hg_bd t

section Theorems

variable {ι : Type*} [Fintype ι] {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **Heterogeneous Bernoulli bounded-differences MGF bound.** For a measurable observable
`f : (ι → β) → ℝ` with bounded differences `c` on a finite product of Bernoulli measures
`bernoulliMeasure a b (p i)` with `p i ∈ (0, 1)`,
`∫ x, exp (t * (f x - ∫ f)) ≤ exp ((∑ i, kearnsSaulConst (p i) * c i ^ 2) * t ^ 2)`. -/
theorem HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulliMeasure (a b : β)
    {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))))
        ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i)) ≤
      Real.exp ((∑ i, kearnsSaulConst (p i) * c i ^ 2) * t ^ 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ ↦ β) e
  let μ : ∀ i, Measure β := fun i ↦ bernoulliMeasure a b (p i)
  have mp := measurePreserving_piCongrLeft μ e
  have key := integral_exp_mul_centered_le_bernoulliPi_fin a b (fun k ↦ p (e k))
    (fun k ↦ hp (e k)) (hf.comp φ.measurable) (hbd.comp_measurableEquiv_piCongrLeft e) t
  rw [← mp.integral_comp' (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ))),
    ← mp.integral_comp' f]
  rwa [e.sum_comp (fun i ↦ kearnsSaulConst (p i) * c i ^ 2)] at key

private lemma kearnsSaul_proxy_coe {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (c : ι → ℝ) :
    (((∑ i, Real.toNNReal (2 * kearnsSaulConst (p i) * c i ^ 2) : ℝ≥0) : ℝ)) =
      2 * ∑ i, kearnsSaulConst (p i) * c i ^ 2 := by
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun i _ ↦ Real.coe_toNNReal _
    (mul_nonneg (mul_nonneg two_pos.le (kearnsSaulConst_pos (hp i)).le) (sq_nonneg (c i)))]
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- **Heterogeneous Bernoulli sub-Gaussian MGF witness** with variance proxy
`∑ i, Real.toNNReal (2 * kearnsSaulConst (p i) * c i ^ 2)`. -/
theorem HasBoundedDifferences.hasSubgaussianMGF_sub_integral_bernoulliMeasure (a b : β)
    {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    HasSubgaussianMGF
      (fun x ↦ f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i)))
      (∑ i, Real.toNNReal (2 * kearnsSaulConst (p i) * c i ^ 2))
      (Measure.pi (fun i ↦ bernoulliMeasure a b (p i))) := by
  refine ⟨fun t ↦ integrable_exp_mul_sub_of_bd a hf.aemeasurable hbd _ t, fun t ↦ ?_⟩
  rw [mgf, kearnsSaul_proxy_coe hp c,
    show (2 * ∑ i, kearnsSaulConst (p i) * c i ^ 2) * t ^ 2 / 2 =
      (∑ i, kearnsSaulConst (p i) * c i ^ 2) * t ^ 2 by ring]
  exact hbd.integral_exp_mul_sub_integral_le_bernoulliMeasure a b hp hf t

/-- **One-sided upper Bernoulli bounded-differences tail bound.** -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le_bernoulliMeasure (a b : β)
    {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure a b (p i))).real
        {x | ε ≤ f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))} ≤
      Real.exp (-ε ^ 2 / (4 * ∑ i, kearnsSaulConst (p i) * c i ^ 2)) := by
  have htail := (hbd.hasSubgaussianMGF_sub_integral_bernoulliMeasure a b hp hf).measure_ge_le hε
  rwa [kearnsSaul_proxy_coe hp c, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at htail

/-- **One-sided lower Bernoulli bounded-differences tail bound.** -/
theorem HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernoulliMeasure (a b : β)
    {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure a b (p i))).real
        {x | f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i)) ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (4 * ∑ i, kearnsSaulConst (p i) * c i ^ 2)) := by
  have hset :
      {x : ι → β | f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i)) ≤ -ε} =
        {x : ι → β | ε ≤ (-f x) - ∫ y, -f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]; exact hbd.neg.measureReal_sub_integral_ge_le_bernoulliMeasure a b hp hf.neg hε

/-- **Two-sided Bernoulli bounded-differences tail bound (`≤`).** -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliMeasure (a b : β)
    {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure a b (p i))).real
        {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))|} ≤
      2 * Real.exp (-ε ^ 2 / (4 * ∑ i, kearnsSaulConst (p i) * c i ^ 2)) := by
  have hsg := hbd.hasSubgaussianMGF_sub_integral_bernoulliMeasure a b hp hf
  refine (TauCeti.measureReal_le_abs_le_add.trans
    (add_le_add (hsg.measure_ge_le hε) (hsg.neg.measure_ge_le hε))).trans_eq ?_
  rw [kearnsSaul_proxy_coe hp c, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]; ring

/-- **Two-sided strict-threshold Bernoulli bounded-differences tail bound (`<`).** -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_gt_le_bernoulliMeasure (a b : β)
    {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure a b (p i))).real
        {x | ε < |f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))|} ≤
      2 * Real.exp (-ε ^ 2 / (4 * ∑ i, kearnsSaulConst (p i) * c i ^ 2)) :=
  le_trans (measureReal_mono fun _ (hx : ε < _) ↦ hx.le)
    (hbd.measureReal_abs_sub_integral_ge_le_bernoulliMeasure a b hp hf hε)

omit [MeasurableSingletonClass β] in
/-- **Zero-oscillation degeneracy**: when `∑ i, kearnsSaulConst (p i) * c i ^ 2 = 0`, any
positive deviation `ε > 0` has probability `0`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_eq_zero_bernoulliMeasure
    (a b : β) {p : ι → unitInterval} (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : (ι → β) → ℝ}
    {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    (hsum : ∑ i, kearnsSaulConst (p i) * c i ^ 2 = 0) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure a b (p i))).real
        {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure a b (p i))|} = 0 := by
  have hc0 : ∀ i, c i = 0 := fun i ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (kearnsSaulConst_pos (hp j)).le
      (sq_nonneg _)).mp hsum i (Finset.mem_univ i))).resolve_left (kearnsSaulConst_pos (hp i)).ne')
  exact hbd.measureReal_abs_sub_integral_ge_eq_zero _
    (Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i]) hε

end Theorems

end BernoulliProduct

/-! ### 3. Homogeneous Raginsky–Sason Specialization -/

section RaginskySason

variable {ι : Type*} [Fintype ι] {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]

private lemma raginskySason_mgf_coeff_eq {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (c_f : ℝ) :
    ∑ _ : ι, kearnsSaulConst (p : ℝ) * c_f ^ 2 =
      (Fintype.card ι : ℝ) * (1 - 2 * (p : ℝ)) * c_f ^ 2 /
        (4 * Real.log ((1 - (p : ℝ)) / (p : ℝ))) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, kearnsSaulConst_of_ne hp.2.ne,
    bernoulliLogOdds_apply]; ring

private lemma raginskySason_tail_exp_eq {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (c_f ε : ℝ) :
    -ε ^ 2 / (4 * ∑ _ : ι, kearnsSaulConst (p : ℝ) * c_f ^ 2) =
      -Real.log ((1 - (p : ℝ)) / (p : ℝ)) * ε ^ 2 /
        ((Fintype.card ι : ℝ) * c_f ^ 2 * (1 - 2 * (p : ℝ))) := by
  rw [raginskySason_mgf_coeff_eq (ι := ι) hp c_f]
  have hlog : Real.log ((1 - (p : ℝ)) / (p : ℝ)) ≠ 0 := by
    rw [← bernoulliLogOdds_apply]; exact (bernoulliLogOdds_pos hp).ne'
  have h12p : 1 - 2 * (p : ℝ) ≠ 0 := by linarith [hp.2]
  by_cases hn : (Fintype.card ι : ℝ) = 0; · simp [hn]
  by_cases hc : c_f = 0; · simp [hc]
  field_simp [hlog, h12p, hn, hc]

/-- **Homogeneous Raginsky–Sason MGF inequality** for `p ∈ (0, 1 / 2)`. -/
theorem HasBoundedDifferences.integral_exp_mul_sub_integral_le_raginskySason (a b : β)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c_f : ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ c_f)) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)))
        ∂Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p) ≤
      Real.exp ((Fintype.card ι : ℝ) * (1 - 2 * (p : ℝ)) * c_f ^ 2 /
        (4 * Real.log ((1 - (p : ℝ)) / (p : ℝ))) * t ^ 2) := by
  simpa only [raginskySason_mgf_coeff_eq (ι := ι) hp c_f] using
    hbd.integral_exp_mul_sub_integral_le_bernoulliMeasure a b
      (fun _ ↦ ⟨hp.1, by linarith [hp.2]⟩) hf t

/-- **One-sided upper Raginsky–Sason tail bound** for `p ∈ (0, 1 / 2)`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le_raginskySason (a b : β)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c_f : ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ c_f)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)).real
        {x | ε ≤ f x - ∫ y, f y ∂Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)} ≤
      Real.exp (-Real.log ((1 - (p : ℝ)) / (p : ℝ)) * ε ^ 2 /
        ((Fintype.card ι : ℝ) * c_f ^ 2 * (1 - 2 * (p : ℝ)))) := by
  simpa only [raginskySason_tail_exp_eq (ι := ι) hp c_f ε] using
    hbd.measureReal_sub_integral_ge_le_bernoulliMeasure a b
      (fun _ ↦ ⟨hp.1, by linarith [hp.2]⟩) hf hε

/-- **One-sided lower Raginsky–Sason tail bound** for `p ∈ (0, 1 / 2)`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_le_neg_le_raginskySason (a b : β)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c_f : ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ c_f)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)).real
        {x | f x - ∫ y, f y ∂Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p) ≤ -ε} ≤
      Real.exp (-Real.log ((1 - (p : ℝ)) / (p : ℝ)) * ε ^ 2 /
        ((Fintype.card ι : ℝ) * c_f ^ 2 * (1 - 2 * (p : ℝ)))) := by
  simpa only [raginskySason_tail_exp_eq (ι := ι) hp c_f ε] using
    hbd.measureReal_sub_integral_le_neg_le_bernoulliMeasure a b
      (fun _ ↦ ⟨hp.1, by linarith [hp.2]⟩) hf hε

/-- **Two-sided Raginsky–Sason tail bound (`≤`)** for `p ∈ (0, 1 / 2)`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_raginskySason (a b : β)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c_f : ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ c_f)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)).real
        {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)|} ≤
      2 * Real.exp (-Real.log ((1 - (p : ℝ)) / (p : ℝ)) * ε ^ 2 /
        ((Fintype.card ι : ℝ) * c_f ^ 2 * (1 - 2 * (p : ℝ)))) := by
  simpa only [raginskySason_tail_exp_eq (ι := ι) hp c_f ε] using
    hbd.measureReal_abs_sub_integral_ge_le_bernoulliMeasure a b
      (fun _ ↦ ⟨hp.1, by linarith [hp.2]⟩) hf hε

/-- **Two-sided strict-threshold Raginsky–Sason tail bound (`<`)** for `p ∈ (0, 1 / 2)`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_gt_le_raginskySason (a b : β)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {f : (ι → β) → ℝ}
    (hf : Measurable f) {c_f : ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ c_f)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)).real
        {x | ε < |f x - ∫ y, f y ∂Measure.pi (fun _ : ι ↦ bernoulliMeasure a b p)|} ≤
      2 * Real.exp (-Real.log ((1 - (p : ℝ)) / (p : ℝ)) * ε ^ 2 /
        ((Fintype.card ι : ℝ) * c_f ^ 2 * (1 - 2 * (p : ℝ)))) :=
  le_trans (measureReal_mono fun _ (hx : ε < _) ↦ hx.le)
    (hbd.measureReal_abs_sub_integral_ge_le_raginskySason a b hp hf hε)

end RaginskySason

/-! ### 4. Concrete Non-Vacuity, Non-Tautology, and Sharpness Witnesses -/

section Witnesses

/-- Hamming weight observable on `Fin 2 → Bool`. -/
def boolHammingTwo (x : Fin 2 → Bool) : ℝ :=
  (if x 0 then (1 : ℝ) else 0) + (if x 1 then (1 : ℝ) else 0)

/-- Pointwise evaluation formula for `ProbabilityTheory.boolHammingTwo`. -/
@[simp, grind =]
theorem boolHammingTwo_apply (x : Fin 2 → Bool) :
    boolHammingTwo x = (if x 0 then (1 : ℝ) else 0) + (if x 1 then (1 : ℝ) else 0) := by rfl

/-- **Non-vacuity and sharpness witness at `p = 1 / 4` on `Fin 2 → Bool`**: `boolHammingTwo` is
non-constant with expectation `1 / 2`, concentrates at rate `2 * exp (-log 3 * ε ^ 2)`, and
strictly beats McDiarmid's bound `2 * exp (-ε ^ 2)` for every `ε > 0`. -/
theorem boolHammingTwo_raginskySason_witness_quarter :
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let μ := Measure.pi (fun _ : Fin 2 ↦ bernoulliMeasure true false p)
    (∃ x x', boolHammingTwo x ≠ boolHammingTwo x') ∧
      ∫ y, boolHammingTwo y ∂μ = 1 / 2 ∧
      ∀ {ε : ℝ}, 0 < ε →
        μ.real {x | ε ≤ |boolHammingTwo x - 1 / 2|} ≤ 2 * Real.exp (-Real.log 3 * ε ^ 2) ∧
        2 * Real.exp (-Real.log 3 * ε ^ 2) < 2 * Real.exp (-ε ^ 2) := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let μs : Fin 2 → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  let μ := Measure.pi μs
  have hbd : HasBoundedDifferences boolHammingTwo (fun _ ↦ 1) := by
    rw [hasBoundedDifferences_iff]; intro i x x' hxx'; fin_cases i
    · simp only [boolHammingTwo_apply, hxx' 1 (by decide), add_sub_add_right_eq_sub]
      cases x 0 <;> cases x' 0 <;> norm_num
    · simp only [boolHammingTwo_apply, hxx' 0 (by decide), add_sub_add_left_eq_sub]
      cases x 1 <;> cases x' 1 <;> norm_num
  have hint_coord (i : Fin 2) : ∫ y, (if y i then (1 : ℝ) else 0) ∂μ = 1 / 4 := by
    let g : Bool → ℝ := fun z ↦ if z then (1 : ℝ) else 0
    have heval : ∫ y, g (y i) ∂μ = ∫ z, g z ∂Measure.map (Function.eval i) μ :=
      (integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm
    rw [heval, (measurePreserving_eval μs i).map_eq, integral_bernoulliMeasure]; norm_num [g, p]
  have hI : ∫ y, boolHammingTwo y ∂μ = 1 / 2 := by
    rw [funext boolHammingTwo_apply, integral_add Integrable.of_finite Integrable.of_finite,
      hint_coord 0, hint_coord 1]; norm_num
  have hlog_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  refine ⟨⟨fun _ ↦ false, fun _ ↦ true, by simp [boolHammingTwo_apply]; norm_num⟩, hI,
    fun {ε} hε ↦ ⟨?_, ?_⟩⟩
  · have hbound := hbd.measureReal_abs_sub_integral_ge_le_raginskySason true false (p := p)
      (by norm_num [p]) (measurable_of_finite _) hε.le
    rw [hI] at hbound; refine hbound.trans_eq ?_
    rw [show (1 - (p : ℝ)) / (p : ℝ) = 3 by norm_num [p], Fintype.card_fin]; norm_num [p]
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos hε])) two_pos

/-- **Non-tautology witness**: the product observable `x ↦ x 0 * x 1` on `Fin 2 → ℝ` fails
`HasBoundedDifferences` for every constant tuple `c : Fin 2 → ℝ`. -/
theorem prodTwo_not_hasBoundedDifferences (c : Fin 2 → ℝ) :
    ¬ HasBoundedDifferences (fun x : Fin 2 → ℝ ↦ x 0 * x 1) c := by
  rw [hasBoundedDifferences_iff]; intro hbd
  let x : Fin 2 → ℝ := ![|c 0| + 1, 1]; let x' : Fin 2 → ℝ := ![0, 1]
  have h0 := hbd 0 x x' fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; rfl]
  simp only [x, x', Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, sub_zero,
    abs_of_pos (by positivity : 0 < |c 0| + 1)] at h0
  linarith [le_abs_self (c 0)]

end Witnesses

end ProbabilityTheory
