module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.GaussianTail.LogConcavity
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Maxima and Finite Sudakov Minoration

Explicit lower bounds on the expected maximum of finitely many i.i.d. standard Gaussian random
variables and the finite Sudakov minoration inequality (with metric-entropy / packing-cardinality
corollaries, `Finset` subset forms, and `EuclideanSpace` inner-product forms).

The i.i.d. lower bound avoids layer-cake integration via single-coordinate decoupling and Markov's
inequality on `Z g - g i₀ ≥ 0`, evaluating the cylinder difference
`{g | g i₀ ≤ 0} \ {g | g i₀ ≤ 0 ∧ ∀ j ≠ i₀, g j ≤ t}` via `Measure.pi_pi` and `gaussianQ`.
Setting `t = √(log |I|)` with `half_mul_exp_neg_inv_pi_mul_exp_neg_sq_le_gaussianQ` yields
`sudakovMaxConst = (1 - exp (-exp (-π⁻¹) / 4)) / 2 ≥ 1 / 14 > 1 / 20`; combining with
`TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal` yields finite Sudakov
minoration with `sudakovConst = sudakovMaxConst / √2 ≥ 1 / 21 > 1 / 30`.

## Main declarations

- Explicit constants `sudakovMaxConst` and `sudakovConst` with positivity and rational bounds.
- Decoupled Markov lower bounds and `√(log |I|)` lower bound for i.i.d. standard Gaussian maxima
  (`integral_sup'_pi_gaussianReal_ge`, `integral_sup'_fin_pi_gaussianReal_ge`).
- Finite Sudakov minoration and metric-entropy / packing-cardinality bounds on `ι → ℝ`,
  `Finset (ι → ℝ)`, and `EuclideanSpace ℝ ι` under `stdGaussian`.
- Nontrivial positive (`1 : Matrix (Fin 2) (Fin 2) ℝ`) and negative/sharpness (`0`) witnesses.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators InnerProductSpace

namespace ProbabilityTheory

/-! ### Explicit universal constants -/

/-- Explicit universal constant `(1 - exp (-exp (-π⁻¹) / 4)) / 2` for Gaussian maxima. -/
def sudakovMaxConst : ℝ := (1 - Real.exp (-Real.exp (-Real.pi⁻¹) / 4)) / 2

/-- Defining formula for `ProbabilityTheory.sudakovMaxConst`. -/
theorem sudakovMaxConst_def :
    sudakovMaxConst = (1 - Real.exp (-Real.exp (-Real.pi⁻¹) / 4)) / 2 := by rfl

/-- `ProbabilityTheory.sudakovMaxConst` is strictly positive. -/
theorem sudakovMaxConst_pos : 0 < sudakovMaxConst := by
  rw [sudakovMaxConst_def]
  linarith [Real.exp_lt_one_iff.mpr
    (by linarith [Real.exp_pos (-Real.pi⁻¹)] : -Real.exp (-Real.pi⁻¹) / 4 < 0)]

/-- `ProbabilityTheory.sudakovMaxConst` is strictly less than `1 / 2`. -/
theorem sudakovMaxConst_lt_half : sudakovMaxConst < 1 / 2 := by
  rw [sudakovMaxConst_def]; linarith [Real.exp_pos (-Real.exp (-Real.pi⁻¹) / 4)]

/-- Explicit rational lower bound `1 / 14 ≤ sudakovMaxConst` via `π > 3` and `1 + x ≤ exp x`. -/
theorem one_div_fourteen_le_sudakovMaxConst : (1 / 14 : ℝ) ≤ sudakovMaxConst := by
  have hinv : Real.pi⁻¹ < 1 / 3 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) Real.pi_gt_three
  have hexp1 : (2 / 3 : ℝ) ≤ Real.exp (-Real.pi⁻¹) :=
    (by linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))] : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ))).trans
      (Real.exp_le_exp.mpr (by linarith))
  have h2 : Real.exp (-(1 / 6 : ℝ)) ≤ 6 / 7 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
  have hexp2 : Real.exp (-Real.exp (-Real.pi⁻¹) / 4) ≤ 6 / 7 :=
    (Real.exp_le_exp.mpr (by linarith)).trans h2
  rw [sudakovMaxConst_def]; linarith

/-- Explicit rational lower bound `1 / 20 ≤ sudakovMaxConst`. -/
theorem one_div_twenty_le_sudakovMaxConst : (1 / 20 : ℝ) ≤ sudakovMaxConst := by
  linarith [one_div_fourteen_le_sudakovMaxConst]

/-- Explicit universal constant `sudakovMaxConst / √2` for finite Sudakov minoration. -/
def sudakovConst : ℝ := sudakovMaxConst / Real.sqrt 2

/-- Defining formula for `ProbabilityTheory.sudakovConst`. -/
theorem sudakovConst_def : sudakovConst = sudakovMaxConst / Real.sqrt 2 := by rfl

/-- `ProbabilityTheory.sudakovConst` is strictly positive. -/
theorem sudakovConst_pos : 0 < sudakovConst :=
  div_pos sudakovMaxConst_pos (Real.sqrt_pos.mpr two_pos)

/-- Explicit rational lower bound `1 / 21 ≤ sudakovConst`. -/
theorem one_div_twenty_one_le_sudakovConst : (1 / 21 : ℝ) ≤ sudakovConst := by
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [sudakovConst_def, le_div_iff₀ (Real.sqrt_pos.mpr two_pos)]
  nlinarith [one_div_fourteen_le_sudakovMaxConst]

/-- Explicit rational lower bound `1 / 30 ≤ sudakovConst`. -/
theorem one_div_thirty_le_sudakovConst : (1 / 30 : ℝ) ≤ sudakovConst := by
  linarith [one_div_twenty_one_le_sudakovConst]

/-! ### Expected maximum of i.i.d. standard Gaussians -/

private lemma integrable_eval_pi_gaussianReal {I : Type*} [Fintype I] (i : I) :
    Integrable (fun g : I → ℝ ↦ g i) (Measure.pi fun _ : I ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i).integrable_comp
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).aestronglyMeasurable).mpr
    IsGaussian.integrable_id

private lemma integral_eval_pi_gaussianReal {I : Type*} [Fintype I] (i : I) :
    ∫ g, g i ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) = 0 := by
  have hmp := measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i
  have h := integral_map (μ := Measure.pi fun _ : I ↦ gaussianReal 0 1)
    hmp.measurable.aemeasurable (f := (id : ℝ → ℝ)) continuous_id.aestronglyMeasurable
  rw [hmp.map_eq] at h; simpa [integral_id_gaussianReal] using h.symm

private lemma integrable_sup'_of_continuous {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    {F : I → (ι → ℝ) → ℝ} (hcont : ∀ i, Continuous (F i))
    (hint : ∀ i, Integrable (F i) (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    Integrable (fun g : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ F i g)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (hint i).abs).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ hcont i).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ F i g)
  rw [Real.norm_eq_abs, hi₀]
  exact Finset.single_le_sum (f := fun i ↦ |F i g|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)

private lemma gaussianReal_measureReal_Iic (t : ℝ) :
    (gaussianReal 0 1).real (Set.Iic t) = 1 - gaussianQ t := by
  rw [gaussianQ_eq_measureReal_Ioi, ← Set.compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ]; ring

private lemma measureReal_pi_ite_Iic {I : Type*} [Fintype I] [DecidableEq I]
    (i₀ : I) (s : Set ℝ) :
    (Measure.pi fun _ : I ↦ gaussianReal 0 1).real
        (Set.univ.pi fun j : I ↦ if j = i₀ then Set.Iic (0 : ℝ) else s) =
      (1 / 2) * ((gaussianReal 0 1).real s) ^ (Fintype.card I - 1) := by
  rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]; simp_rw [← Measure.real_def]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hcongr : ∏ j ∈ Finset.univ.erase i₀,
      (gaussianReal 0 1).real (if j = i₀ then Set.Iic (0 : ℝ) else s) =
      ∏ _j ∈ Finset.univ.erase i₀, (gaussianReal 0 1).real s :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  simp only [↓reduceIte, gaussianReal_measureReal_Iic, gaussianQ_zero]; ring

section GaussianMax

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The coordinatewise maximum `g ↦ sup_i g i` is integrable under the product Gaussian law. -/
theorem integrable_sup'_pi_gaussianReal :
    Integrable (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty g)
      (Measure.pi fun _ : I ↦ gaussianReal 0 1) :=
  integrable_sup'_of_continuous (F := fun i g ↦ g i) continuous_apply
    integrable_eval_pi_gaussianReal

/-- On a singleton index type (`Subsingleton I`), the expected Gaussian maximum is zero. -/
theorem integral_sup'_pi_gaussianReal_eq_zero_of_subsingleton [Subsingleton I] :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
      ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) = 0 := by
  let i₀ : I := Classical.arbitrary I
  rw [show (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty g) = fun g ↦ g i₀ from
    funext fun g ↦ le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [Subsingleton.elim j i₀])
      (Finset.le_sup' g (Finset.mem_univ i₀))]
  exact integral_eval_pi_gaussianReal i₀

/-- For any finite nonempty `I`, the expected maximum of i.i.d. standard Gaussians is `≥ 0`. -/
theorem integral_sup'_pi_gaussianReal_nonneg :
    0 ≤ ∫ g, Finset.univ.sup' Finset.univ_nonempty g
      ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) :=
  let i₀ : I := Classical.arbitrary I
  (integral_eval_pi_gaussianReal i₀).ge.trans
    (integral_mono (integrable_eval_pi_gaussianReal i₀) integrable_sup'_pi_gaussianReal
      fun g ↦ Finset.le_sup' g (Finset.mem_univ i₀))

/-- **Decoupled Markov lower bound for Gaussian maxima (exact binomial form).** For every finite
nonempty `I` and `t : ℝ`, `(t / 2) * (1 - (1 - Q(t)) ^ (|I| - 1)) ≤ 𝔼[max_{i ∈ I} g_i]`. -/
theorem half_mul_one_sub_pow_le_integral_sup'_pi_gaussianReal (t : ℝ) :
    (t / 2) * (1 - (1 - gaussianQ t) ^ (Fintype.card I - 1)) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  classical
  set μ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  let i₀ : I := Classical.arbitrary I
  let cyl (s : Set ℝ) : Set (I → ℝ) :=
    Set.univ.pi fun j : I ↦ if j = i₀ then Set.Iic (0 : ℝ) else s
  have hmeas (s : Set ℝ) (hs : MeasurableSet s) : MeasurableSet (cyl s) :=
    MeasurableSet.univ_pi fun j ↦ by by_cases hji : j = i₀ <;> simp [hji, measurableSet_Iic, hs]
  have hsub : cyl (Set.Iic t) ⊆ cyl Set.univ :=
    Set.pi_mono fun j _ ↦ by by_cases hji : j = i₀ <;> simp [hji]
  let A : Set (I → ℝ) := cyl Set.univ \ cyl (Set.Iic t)
  have hμA : μ.real A = (1 / 2) * (1 - (1 - gaussianQ t) ^ (Fintype.card I - 1)) := by
    rw [measureReal_sdiff hsub (hmeas _ measurableSet_Iic), measureReal_pi_ite_Iic i₀ Set.univ,
      measureReal_pi_ite_Iic i₀ (Set.Iic t), probReal_univ, one_pow, mul_one,
      gaussianReal_measureReal_Iic]; ring
  let Z : (I → ℝ) → ℝ := fun g ↦ Finset.univ.sup' Finset.univ_nonempty g - g i₀
  have hZ_int : Integrable Z μ :=
    integrable_sup'_pi_gaussianReal.sub (integrable_eval_pi_gaussianReal i₀)
  have hZ_on_A : ∀ g ∈ A, t ≤ Z g := by
    intro g ⟨hg0, hg1⟩
    have hi₀ : g i₀ ≤ 0 := by simpa [cyl] using hg0 i₀ (Set.mem_univ i₀)
    have hex : ∃ j : I, j ≠ i₀ ∧ t < g j := by
      by_contra hno; push Not at hno
      exact hg1 fun j _ ↦ by
        by_cases hji : j = i₀ <;> [simpa [hji] using hi₀; simpa [hji] using hno j hji]
    obtain ⟨j, _, hj⟩ := hex; dsimp only [Z]; linarith [Finset.le_sup' g (Finset.mem_univ j)]
  have hmarkov : t * μ.real A ≤ ∫ g, Z g ∂μ :=
    calc t * μ.real A = ∫ _ in A, t ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ g in A, Z g ∂μ := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
          hZ_int.integrableOn ((hmeas _ MeasurableSet.univ).diff (hmeas _ measurableSet_Iic))
          hZ_on_A
      _ ≤ ∫ g, Z g ∂μ := setIntegral_le_integral hZ_int
          (ae_of_all _ fun g ↦ sub_nonneg.mpr (Finset.le_sup' g (Finset.mem_univ i₀)))
  have hZ_eq : ∫ g, Z g ∂μ = ∫ g, Finset.univ.sup' Finset.univ_nonempty g ∂μ := by
    dsimp only [Z]; rw [integral_sub integrable_sup'_pi_gaussianReal
      (integrable_eval_pi_gaussianReal i₀), integral_eval_pi_gaussianReal i₀, sub_zero]
  rw [hZ_eq, hμA] at hmarkov; linarith

/-- **Decoupled Markov lower bound for Gaussian maxima (exponential form).** For every finite
nonempty `I` and `t ≥ 0`, `(t / 2) * (1 - exp (-((|I| - 1 : ℕ) : ℝ) * Q(t))) ≤ 𝔼[max_i g_i]`. -/
theorem half_mul_one_sub_exp_le_integral_sup'_pi_gaussianReal {t : ℝ} (ht : 0 ≤ t) :
    (t / 2) * (1 - Real.exp (-((Fintype.card I - 1 : ℕ) : ℝ) * gaussianQ t)) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  have hpow : (1 - gaussianQ t) ^ (Fintype.card I - 1) ≤
      Real.exp (-((Fintype.card I - 1 : ℕ) : ℝ) * gaussianQ t) :=
    (pow_le_pow_left₀ (by linarith [gaussianQ_lt_one t])
      (Real.one_sub_le_exp_neg (gaussianQ t)) _).trans_eq <| by
        rw [← exp_natCast_mul]; congr 1; ring
  exact (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
    (half_mul_one_sub_pow_le_integral_sup'_pi_gaussianReal t)

/-- **Expected maximum of i.i.d. standard Gaussians (general finite type).** For every finite
nonempty `I`, `sudakovMaxConst * √(log |I|) ≤ 𝔼[max_{i ∈ I} g_i]`. -/
theorem integral_sup'_pi_gaussianReal_ge :
    sudakovMaxConst * Real.sqrt (Real.log (Fintype.card I)) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  by_cases hI : 2 ≤ Fintype.card I
  · set N : ℕ := Fintype.card I
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hI
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    set t : ℝ := Real.sqrt (Real.log (N : ℝ))
    have hQ : (1 / 2) * Real.exp (-Real.pi⁻¹) * (N : ℝ)⁻¹ ≤ gaussianQ t := by
      have hc := half_mul_exp_neg_inv_pi_mul_exp_neg_sq_le_gaussianQ t
      rwa [show -(1 / Real.pi) = -Real.pi⁻¹ by ring, show Real.exp (-t ^ 2) = (N : ℝ)⁻¹ by
        rw [Real.sq_sqrt (Real.log_nonneg (by linarith)), Real.exp_neg, Real.exp_log hN_pos]] at hc
    have hratio : (1 / 2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ hN_pos]
      linarith
    have hexp_arg : Real.exp (-Real.pi⁻¹) / 4 ≤ ((N - 1 : ℕ) : ℝ) * gaussianQ t :=
      calc Real.exp (-Real.pi⁻¹) / 4 = (1 / 2) * Real.exp (-Real.pi⁻¹) * (1 / 2) := by ring
        _ ≤ (1 / 2) * Real.exp (-Real.pi⁻¹) * (((N - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = ((N - 1 : ℕ) : ℝ) * ((1 / 2) * Real.exp (-Real.pi⁻¹) * (N : ℝ)⁻¹) := by ring
        _ ≤ ((N - 1 : ℕ) : ℝ) * gaussianQ t := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)
    have hconst : sudakovMaxConst ≤ (1 - Real.exp (-((N - 1 : ℕ) : ℝ) * gaussianQ t)) / 2 := by
      rw [sudakovMaxConst_def]
      linarith [Real.exp_le_exp.mpr (by linarith :
        -((N - 1 : ℕ) : ℝ) * gaussianQ t ≤ -Real.exp (-Real.pi⁻¹) / 4)]
    exact (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)).trans <| by
      rw [show ((1 - Real.exp (-((N - 1 : ℕ) : ℝ) * gaussianQ t)) / 2) * t =
        (t / 2) * (1 - Real.exp (-((N - 1 : ℕ) : ℝ) * gaussianQ t)) by ring]
      exact half_mul_one_sub_exp_le_integral_sup'_pi_gaussianReal (Real.sqrt_nonneg _)
  · have hcard : Fintype.card I = 1 := by have := Fintype.card_pos (α := I); omega
    rw [hcard, Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero]
    exact integral_sup'_pi_gaussianReal_nonneg

/-- For every finite `I` with `2 ≤ Fintype.card I`, the expected Gaussian maximum is `> 0`. -/
theorem integral_sup'_pi_gaussianReal_pos (hI : 2 ≤ Fintype.card I) :
    0 < ∫ g, Finset.univ.sup' Finset.univ_nonempty g ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) :=
  (mul_pos sudakovMaxConst_pos (Real.sqrt_pos.mpr
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card I))))).trans_le
    integral_sup'_pi_gaussianReal_ge

end GaussianMax

/-- **Expected maximum of i.i.d. standard Gaussians (`Fin M` specialization).** For `M ≠ 0`,
`sudakovMaxConst * √(log M) ≤ 𝔼[max_{i : Fin M} g_i]`. -/
theorem integral_sup'_fin_pi_gaussianReal_ge (M : ℕ) [NeZero M] :
    sudakovMaxConst * Real.sqrt (Real.log M) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  simpa [Fintype.card_fin] using (integral_sup'_pi_gaussianReal_ge (I := Fin M))

/-! ### Finite Sudakov minoration and metric-entropy bounds -/

private lemma finset_sup'_const_mul {I : Type*} {s : Finset I} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : I → ℝ) : s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  refine le_antisymm
    (Finset.sup'_le hs _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]; exact Finset.le_sup' (fun i ↦ c * f i) hi₀

private lemma integrable_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ ∑ a : ι, c a * g a) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  integrable_finsetSum Finset.univ fun a _ ↦ (integrable_eval_pi_gaussianReal a).const_mul (c a)

private lemma integral_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ g, (∑ a : ι, c a * g a) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  rw [integral_finsetSum Finset.univ fun a _ ↦ (integrable_eval_pi_gaussianReal a).const_mul (c a)]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [integral_const_mul, integral_eval_pi_gaussianReal a, mul_zero]

section SudakovPi

variable {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]

/-- The Gaussian width `𝔼[max_i ∑_a A i a g_a]` of any finite nonempty family `A` is `≥ 0`. -/
theorem integral_sup'_linear_pi_gaussianReal_nonneg (A : I → ι → ℝ) :
    0 ≤ ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, A i a * g a)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  let i₀ : I := Classical.arbitrary I
  (integral_linear_pi_gaussianReal (A i₀)).ge.trans
    (integral_mono (integrable_linear_pi_gaussianReal (A i₀))
      (integrable_sup'_of_continuous (fun i ↦ by fun_prop)
        fun i ↦ integrable_linear_pi_gaussianReal (A i))
      fun g ↦ Finset.le_sup' (fun i ↦ ∑ a : ι, A i a * g a) (Finset.mem_univ i₀))

/-- **Finite Sudakov minoration (`|ε|` form).** If `ε ^ 2 ≤ ∑ a, (A i a - A j a) ^ 2` for `i ≠ j`,
then `sudakovConst * |ε| * √(log |I|) ≤ 𝔼[max_i ∑_a A i a g_a]`. -/
theorem sudakov_minoration_abs_pi_gaussianReal (A : I → ι → ℝ) {ε : ℝ}
    (hsep : ∀ i j : I, i ≠ j → ε ^ 2 ≤ ∑ a : ι, (A i a - A j a) ^ 2) :
    sudakovConst * |ε| * Real.sqrt (Real.log (Fintype.card I)) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, A i a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  set c : ℝ := |ε| / Real.sqrt 2
  have hc_nonneg : 0 ≤ c := by positivity
  let B : I → I → ℝ := fun i j ↦ if i = j then c else 0
  have hcomp : ∀ i j : I, ∑ k : I, (B i k - B j k) ^ 2 ≤ ∑ a : ι, (A i a - A j a) ^ 2 := by
    intro i j; by_cases hij : i = j
    · subst hij; simp
    · have hsum : ∑ k : I, (B i k - B j k) ^ 2 = c ^ 2 + c ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (B i k - B j k) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [B, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm,
              (Finset.mem_erase.mp hk).1.symm]
        rw [hrest, add_zero]; simp [B, hij, Ne.symm hij]
      rw [hsum, show c ^ 2 + c ^ 2 = ε ^ 2 by
        dsimp only [c]; rw [div_pow, sq_abs, Real.sq_sqrt zero_le_two]; ring]
      exact hsep i j hij
  have hsf := TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal B A hcomp
  have hB_eq : (fun h : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ∑ k : I, B i k * h k) =
      fun h : I → ℝ ↦ c * Finset.univ.sup' Finset.univ_nonempty h := by
    funext h; simp_rw [show ∀ i : I, ∑ k : I, B i k * h k = c * h i from fun i ↦ by simp [B]]
    exact finset_sup'_const_mul Finset.univ_nonempty hc_nonneg h
  rw [hB_eq, integral_const_mul] at hsf
  calc sudakovConst * |ε| * Real.sqrt (Real.log (Fintype.card I))
      = c * (sudakovMaxConst * Real.sqrt (Real.log (Fintype.card I))) := by
        rw [sudakovConst_def]; dsimp only [c]; ring
    _ ≤ c * ∫ h, Finset.univ.sup' Finset.univ_nonempty h
          ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) :=
        mul_le_mul_of_nonneg_left integral_sup'_pi_gaussianReal_ge hc_nonneg
    _ ≤ _ := hsf

/-- **Finite Sudakov minoration.** For any nonempty finite `I`, `ε : ℝ`, and `ε`-separated family
`A : I → ι → ℝ`, `sudakovConst * ε * √(log |I|) ≤ 𝔼[max_i ∑_a A i a g_a]`. -/
theorem sudakov_minoration_pi_gaussianReal (A : I → ι → ℝ) {ε : ℝ}
    (hsep : ∀ i j : I, i ≠ j → ε ^ 2 ≤ ∑ a : ι, (A i a - A j a) ^ 2) :
    sudakovConst * ε * Real.sqrt (Real.log (Fintype.card I)) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, A i a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self ε) sudakovConst_pos.le)
    (Real.sqrt_nonneg _)).trans (sudakov_minoration_abs_pi_gaussianReal A hsep)

/-- Strict positivity of the Gaussian width when `2 ≤ Fintype.card I` and `0 < ε`. -/
theorem sudakov_minoration_pi_gaussianReal_pos (hI : 2 ≤ Fintype.card I) (A : I → ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ i j : I, i ≠ j → ε ^ 2 ≤ ∑ a : ι, (A i a - A j a) ^ 2) :
    0 < ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, A i a * g a)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (mul_pos (mul_pos sudakovConst_pos hε) (Real.sqrt_pos.mpr
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card I))))).trans_le
    (sudakov_minoration_pi_gaussianReal A hsep)

/-- **Metric-entropy upper bound (Sudakov).** For any nonempty finite `I` and `0 < ε`,
`log |I| ≤ (𝔼[max_i ∑_a A i a g_a] / (sudakovConst * ε)) ^ 2`. -/
theorem log_card_le_div_sq_of_separated_pi_gaussianReal (A : I → ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i j : I, i ≠ j → ε ^ 2 ≤ ∑ a : ι, (A i a - A j a) ^ 2) :
    Real.log (Fintype.card I) ≤
      ((∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, A i a * g a)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) / (sudakovConst * ε)) ^ 2 := by
  have hsqrt : Real.sqrt (Real.log (Fintype.card I)) ≤
      (∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, A i a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) / (sudakovConst * ε) := by
    rw [le_div_iff₀ (mul_pos sudakovConst_pos hε)]
    linarith [sudakov_minoration_pi_gaussianReal A hsep]
  rw [← Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- **Packing-cardinality upper bound (Sudakov).** Under the hypotheses of
`log_card_le_div_sq_of_separated_pi_gaussianReal`,
`|I| ≤ exp ((𝔼[max_i ∑_a A i a g_a] / (sudakovConst * ε)) ^ 2)`. -/
theorem card_le_exp_div_sq_of_separated_pi_gaussianReal (A : I → ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i j : I, i ≠ j → ε ^ 2 ≤ ∑ a : ι, (A i a - A j a) ^ 2) :
    (Fintype.card I : ℝ) ≤
      Real.exp (((∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, A i a * g a)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) / (sudakovConst * ε)) ^ 2) := by
  rw [← Real.exp_log (Nat.cast_pos.mpr (Fintype.card_pos (α := I)))]
  exact Real.exp_le_exp.mpr (log_card_le_div_sq_of_separated_pi_gaussianReal A hε hsep)

end SudakovPi

/-! ### `Finset` subset and `EuclideanSpace` inner-product forms -/

private lemma integral_sup'_subtype_eq {ι : Type*} [Fintype ι] (T : Finset (ι → ℝ))
    (hT : T.Nonempty) [Nonempty {x // x ∈ T}] :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun x : {x // x ∈ T} ↦ ∑ a : ι, x.val a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ g, (T.sup' hT fun x ↦ ∑ a : ι, x a * g a) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  integral_congr_ae <| ae_of_all _ fun g ↦
    le_antisymm (Finset.sup'_le _ _ fun x _ ↦ Finset.le_sup' (fun y ↦ ∑ a, y a * g a) x.property)
      (Finset.sup'_le _ _ fun x hx ↦ Finset.le_sup'
        (fun y : {y // y ∈ T} ↦ ∑ a, y.val a * g a) (Finset.mem_univ ⟨x, hx⟩))

/-- **Finite Sudakov minoration (`Finset` subset form).** For any nonempty `T : Finset (ι → ℝ)`
that is `ε`-separated in `ℓ²`, `sudakovConst * ε * √(log T.card) ≤ 𝔼[max_{x ∈ T} ∑_a x a g_a]`. -/
theorem sudakov_minoration_finset_pi_gaussianReal
    {ι : Type*} [Fintype ι] (T : Finset (ι → ℝ)) (hT : T.Nonempty) {ε : ℝ}
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ^ 2 ≤ ∑ a : ι, (x a - y a) ^ 2) :
    sudakovConst * ε * Real.sqrt (Real.log T.card) ≤
      ∫ g, (T.sup' hT fun x ↦ ∑ a : ι, x a * g a) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have : Nonempty {x // x ∈ T} := hT.coe_sort
  have hsub := sudakov_minoration_pi_gaussianReal (I := {x // x ∈ T}) (fun x ↦ x.val) (ε := ε)
    fun x y hxy ↦ hsep x.val x.property y.val y.property (fun h ↦ hxy (Subtype.ext h))
  rwa [Fintype.card_coe, integral_sup'_subtype_eq T hT] at hsub

/-- **Metric-entropy upper bound (`Finset` subset form).** For any nonempty `ε`-separated
`T : Finset (ι → ℝ)` (`0 < ε`),
`log T.card ≤ (𝔼[max_{x ∈ T} ∑_a x a g_a] / (sudakovConst * ε)) ^ 2`. -/
theorem log_card_finset_le_of_separated_pi_gaussianReal
    {ι : Type*} [Fintype ι] (T : Finset (ι → ℝ)) (hT : T.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ^ 2 ≤ ∑ a : ι, (x a - y a) ^ 2) :
    Real.log T.card ≤
      ((∫ g, (T.sup' hT fun x ↦ ∑ a : ι, x a * g a)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) / (sudakovConst * ε)) ^ 2 := by
  have : Nonempty {x // x ∈ T} := hT.coe_sort
  have hsub := log_card_le_div_sq_of_separated_pi_gaussianReal (I := {x // x ∈ T})
    (fun x ↦ x.val) hε fun x y hxy ↦ hsep x.val x.property y.val y.property (fun h ↦ hxy
        (Subtype.ext h))
  rwa [Fintype.card_coe, integral_sup'_subtype_eq T hT] at hsub

section EuclideanSpace

variable {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]

private lemma sq_le_sum_sq_sub_of_le_norm {u v : EuclideanSpace ℝ ι} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε ≤ ‖u - v‖) : ε ^ 2 ≤ ∑ a : ι, (u a - v a) ^ 2 := by
  have hsq : ε ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ hε h 2
  rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma integral_sup'_inner_stdGaussian_eq_pi (x : I → EuclideanSpace ℝ ι) :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪x i, g⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, x i a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun g : EuclideanSpace ℝ ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪x i, g⟫_ℝ) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_const.inner continuous_id
  have hmeas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  rw [← map_pi_eq_stdGaussian (ι := ι), integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g ↦ congrArg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun i ↦ ?_))
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]

/-- **Finite Sudakov minoration (`EuclideanSpace` inner-product form).** For any nonempty finite
family `x : I → EuclideanSpace ℝ ι` with `ε ≤ ‖x i - x j‖` for `i ≠ j`,
`sudakovConst * ε * √(log |I|) ≤ 𝔼_{g ~ stdGaussian}[max_i ⟪x i, g⟫_ℝ]`. -/
theorem sudakov_minoration_euclideanSpace (x : I → EuclideanSpace ℝ ι) {ε : ℝ}
    (hsep : ∀ i j : I, i ≠ j → ε ≤ ‖x i - x j‖) :
    sudakovConst * ε * Real.sqrt (Real.log (Fintype.card I)) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪x i, g⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [integral_sup'_inner_stdGaussian_eq_pi x]
  by_cases hε : 0 ≤ ε
  · exact sudakov_minoration_pi_gaussianReal (fun i a ↦ x i a) fun i j hij ↦
      sq_le_sum_sq_sub_of_le_norm hε (hsep i j hij)
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos sudakovConst_pos.le
      (by linarith)) (Real.sqrt_nonneg _)).trans
      (integral_sup'_linear_pi_gaussianReal_nonneg fun i a ↦ x i a)

/-- **Metric-entropy upper bound (`EuclideanSpace` form).** For any nonempty finite `ε`-separated
family `x : I → EuclideanSpace ℝ ι` (`0 < ε`),
`log |I| ≤ (𝔼_{g ~ stdGaussian}[max_i ⟪x i, g⟫_ℝ] / (sudakovConst * ε)) ^ 2`. -/
theorem log_card_le_div_sq_euclideanSpace (x : I → EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i j : I, i ≠ j → ε ≤ ‖x i - x j‖) :
    Real.log (Fintype.card I) ≤
      ((∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪x i, g⟫_ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ ι))) / (sudakovConst * ε)) ^ 2 := by
  rw [integral_sup'_inner_stdGaussian_eq_pi x]
  exact log_card_le_div_sq_of_separated_pi_gaussianReal (fun i a ↦ x i a) hε fun i j hij ↦
    sq_le_sum_sq_sub_of_le_norm hε.le (hsep i j hij)

end EuclideanSpace

/-! ### Nontrivial positive and sharpness witnesses -/

/-- **Positive witness**: for `A = (1 : Matrix (Fin 2) (Fin 2) ℝ)` (`ε = √2`), Sudakov minoration
bounds the Gaussian width below by `sudakovConst * √2 * √(log 2)`. -/
theorem sudakov_minoration_fin_two_one_le :
    sudakovConst * Real.sqrt 2 * Real.sqrt (Real.log 2) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
          ∑ a : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i a * g a)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  have hsep : ∀ i j : Fin 2, i ≠ j → (Real.sqrt 2) ^ 2 ≤
      ∑ a : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) i a -
        (1 : Matrix (Fin 2) (Fin 2) ℝ) j a) ^ 2 := by
    intro i j hij; rw [Real.sq_sqrt zero_le_two]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, Matrix.one_apply]
    all_goals norm_num
  simpa [Fintype.card_fin] using
    sudakov_minoration_pi_gaussianReal (1 : Matrix (Fin 2) (Fin 2) ℝ) hsep

/-- The Gaussian width of `1 : Matrix (Fin 2) (Fin 2) ℝ` is strictly positive. -/
theorem integral_sup'_fin_two_one_pos :
    0 < ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
        ∑ a : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i a * g a)
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) :=
  (mul_pos (mul_pos sudakovConst_pos (Real.sqrt_pos.mpr two_pos))
    (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))).trans_le sudakov_minoration_fin_two_one_le

/-- For any constant family `i ↦ c` on a nonempty finite `I`, the Gaussian width is zero. -/
theorem integral_sup'_const_pi_gaussianReal_eq_zero
    {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι] (c : ι → ℝ) :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun _ : I ↦ ∑ a : ι, c a * g a)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  rw [show (fun g : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun _ : I ↦ ∑ a : ι, c a * g a) = fun g ↦ ∑ a : ι, c a * g a from
      funext fun g ↦ Finset.sup'_const Finset.univ_nonempty (∑ a : ι, c a * g a)]
  exact integral_linear_pi_gaussianReal c

/-- **Negative / sharpness witness**: when `A` is identically zero on `Fin 2` (violating
`ε`-separation for every `ε > 0`), the Gaussian width is `0`, strictly below
`sudakovConst * ε * √(log 2)`. -/
theorem not_sudakov_minoration_of_const_zero {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ¬ (sudakovConst * ε * Real.sqrt (Real.log (Fintype.card (Fin 2))) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 2 ↦ ∑ a : ι, (0 : ℝ) * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) := by
  rw [integral_sup'_const_pi_gaussianReal_eq_zero (fun _ : ι ↦ (0 : ℝ)),
    Fintype.card_fin, Nat.cast_ofNat]
  linarith [mul_pos (mul_pos sudakovConst_pos hε) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))]

end ProbabilityTheory

end
