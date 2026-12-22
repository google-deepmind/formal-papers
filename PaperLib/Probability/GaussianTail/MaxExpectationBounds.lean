module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.GaussianTail.SudakovMinoration
import PaperLib.Probability.GenericChaining.FerniqueTalagrand
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sharp Bounds and Perturbation Estimates for Expected Gaussian Maxima

Exact small-sample expectations, product superadditivity, sharp non-asymptotic universal lower and
upper bounds for the expected maximum of finitely many independent Gaussian random variables, and
quantitative Sudakov--Fernique covariance-perturbation bounds, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.integral_sup'_fin_two_pi_gaussianReal`,
  `ProbabilityTheory.integral_sup'_fin_three_pi_gaussianReal`,
  `ProbabilityTheory.integral_sup'_fin_five_pi_gaussianReal_ge`: exact expectations at $k = 2, 3$
  and order-statistic lower bound $5 / (3 \sqrt{\pi})$ at $k = 5$.
- `ProbabilityTheory.integral_sup'_pi_gaussianReal_mono_of_embedding`,
  `ProbabilityTheory.integral_sup'_pi_gaussianReal_congr`,
  `ProbabilityTheory.integral_sup'_fin_pi_gaussianReal_mono`,
  `ProbabilityTheory.linear_combination_integral_sup'_pi_gaussianReal_le_prod`,
  `ProbabilityTheory.add_sq_integral_sup'_pi_gaussianReal_le`,
  `ProbabilityTheory.mul_sq_integral_sup'_fin_pi_gaussianReal_le_pow`: embedding monotonicity and
  product superadditivity $\varphi(I)^2 + \varphi(J)^2 \le \varphi(I \times J)^2$.
- `ProbabilityTheory.sharp_lower_integral_sup'_pi_gaussianReal`,
  `ProbabilityTheory.sharp_lower_integral_sup'_fin_pi_gaussianReal`,
  `ProbabilityTheory.sharp_lower_integral_sup'_fin_two_eq`,
  `ProbabilityTheory.integral_sup'_pi_gaussianReal_le_sqrt_two_log`,
  `ProbabilityTheory.integral_sup'_fin_pi_gaussianReal_le_sqrt_two_log`,
  `ProbabilityTheory.integrable_sup'_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integral_sup'_iIndepFun_gaussianReal_eq`,
  `ProbabilityTheory.integral_sup'_iIndepFun_gaussianReal_bounds`: sharp universal two-sided
  bounds $(\sqrt{\pi \log 2})^{-1} \sqrt{\log |I|} \le \varphi(I) \le \sqrt{2 \log |I|}$ and
  general i.i.d. $\mathcal{N}(\mu, \sigma^2)$ extensions.
- `ProbabilityTheory.sudakov_fernique_pi_gaussianReal_le`,
  `ProbabilityTheory.integral_sup'_inner_stdGaussian_le_add_sqrt`,
  `ProbabilityTheory.abs_sub_integral_sup'_inner_stdGaussian_le`,
  `ProbabilityTheory.abs_sub_integral_sup'_inner_stdGaussian_le_sqrt_two`,
  `ProbabilityTheory.integral_sup'_iIndepFun_gaussianReal_le_of_add_var_le`,
  `ProbabilityTheory.abs_sub_integral_sup'_iIndepFun_gaussianReal_le`,
  `ProbabilityTheory.abs_sub_integral_sup'_iIndepFun_gaussianReal_le_sqrt_two`: Gaussian
  comparison and $\sqrt{\Delta \log m}$ covariance-perturbation bounds.

## References

* Leif Döring, Benedikt Wille, Maximilian Birr, Mihail Bîrsan, Martin Slowik, *ADDQ: Adaptive
  Distributional Double Q-Learning*, arXiv:2506.19478 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### Internal helpers -/

private lemma sup'_comp_equiv {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (e : I ≃ J) (f : J → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ f (e i)) =
      Finset.univ.sup' Finset.univ_nonempty f :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' f (Finset.mem_univ (e i)))
    (Finset.sup'_le _ _ fun j _ ↦ by
      have hj := Finset.le_sup' (fun i ↦ f (e i)) (Finset.mem_univ (e.symm j))
      rwa [Equiv.apply_symm_apply] at hj)

private lemma sum_sq_ite_sub_ite {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (c d : ℝ) :
    ∑ t : α, ((if t = a then c else 0) - (if t = b then d else 0)) ^ 2 = c ^ 2 + d ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have h0 : ∑ t ∈ (Finset.univ.erase a).erase b,
      ((if t = a then c else 0) - (if t = b then d else 0)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      simp [(Finset.mem_erase.mp ht).1, (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1]
  rw [h0, add_zero]; simp [hab, hab.symm]

private lemma hasLaw_precomp_pi_gaussianReal {I J : Type*} [Fintype I] [Fintype J] (f : I ↪ J) :
    HasLaw (fun (g : J → ℝ) (i : I) ↦ g (f i)) (Measure.pi fun _ : I ↦ gaussianReal 0 1)
      (Measure.pi fun _ : J ↦ gaussianReal 0 1) := by
  set μJ : Measure (J → ℝ) := Measure.pi fun _ : J ↦ gaussianReal 0 1
  have hlawJ : ∀ j : J, HasLaw (fun g : J → ℝ ↦ g j) (gaussianReal 0 1) μJ :=
    fun j ↦ (measurePreserving_eval (fun _ : J ↦ gaussianReal 0 1) j).hasLaw
  exact (((iIndepFun_iff_hasLaw_pi_pi hlawJ).mpr HasLaw.id).precomp f.injective).hasLaw_pi
    fun i ↦ hlawJ (f i)

private lemma map_neg_pi_gaussianReal {I : Type*} [Fintype I] :
    (Measure.pi fun _ : I ↦ gaussianReal 0 1).map (fun g : I → ℝ ↦ -g) =
      Measure.pi fun _ : I ↦ gaussianReal 0 1 := by
  simpa [Pi.neg_def, gaussianReal_map_neg] using
    Measure.pi_map_pi (μ := fun _ : I ↦ gaussianReal 0 1) (f := fun _ : I ↦ fun x : ℝ ↦ -x)
      (fun _ ↦ measurable_neg.aemeasurable)

private lemma integrable_sup'_neg_pi_gaussianReal {I : Type*} [Fintype I] [Nonempty I] :
    Integrable (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (-g))
      (Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  have h := integrable_sup'_pi_gaussianReal (I := I)
  rwa [← map_neg_pi_gaussianReal, integrable_map_measure
    (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun i _ ↦ continuous_apply i).aestronglyMeasurable measurable_neg.aemeasurable] at h

private lemma integral_sup'_neg_pi_gaussianReal {I : Type*} [Fintype I] [Nonempty I] :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty (-g)
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) =
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty g) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  have h := integral_map (μ := Measure.pi fun _ : I ↦ gaussianReal 0 1)
    measurable_neg.aemeasurable hcont.aestronglyMeasurable
  rw [map_neg_pi_gaussianReal] at h
  exact h.symm

private lemma integral_abs_sub_pi_gaussianReal {I : Type*} [Fintype I] {i j : I} (hij : i ≠ j) :
    ∫ g, |g i - g j| ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) =
      2 / Real.sqrt Real.pi := by
  classical
  let E := EuclideanSpace ℝ I
  let u : E := WithLp.toLp 2 fun k ↦ (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)
  have hu_sq : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [u, Real.norm_eq_abs, sq_abs] using (sum_sq_ite_sub_ite hij 1 1).trans (by norm_num)
  let L : StrongDual ℝ E := innerSL ℝ u
  have hmapL : (stdGaussian E).map L = gaussianReal 0 2 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]; congr 1; ext; simp [hu_sq]
  have h1 := integral_map (μ := stdGaussian E) L.continuous.measurable.aemeasurable
    (f := fun r : ℝ ↦ |r|) continuous_abs.aestronglyMeasurable
  rw [hmapL, TauCeti.Probability.integral_abs_gaussianReal] at h1
  have h2 := integral_map (μ := Measure.pi fun _ : I ↦ gaussianReal 0 1)
    (WithLp.measurable_toLp 2 _).aemeasurable
    (f := fun x : E ↦ |L x|) (continuous_abs.comp L.continuous).aestronglyMeasurable
  rw [map_pi_eq_stdGaussian, ← h1] at h2
  have hcongr : (fun g : I → ℝ ↦ |L (WithLp.toLp 2 g)|) = fun g ↦ |g i - g j| := funext fun g ↦ by
    change |⟪u, WithLp.toLp 2 g⟫_ℝ| = _
    rw [PiLp.inner_apply]
    simp [u, mul_sub, mul_ite, Finset.sum_sub_distrib]
  rw [hcongr] at h2
  rw [← h2, show (2 * (2 : ℝ≥0) / Real.pi : ℝ) = (2 : ℝ) ^ 2 / Real.pi by norm_num,
    Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]

private lemma integral_sum_abs_sub_fin_pi_gaussianReal (n : ℕ) :
    ∫ g, (∑ i : Fin n, ∑ j : Fin n, |g i - g j|)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      (n * (n - 1) : ℕ) * (2 / Real.sqrt Real.pi) := by
  set μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hint_ij : ∀ i j : Fin n, Integrable (fun g : Fin n → ℝ ↦ |g i - g j|) μ := fun i j ↦
    ((((measurePreserving_eval _ i).hasLaw).integrable IsGaussian.integrable_id).sub
      (((measurePreserving_eval _ j).hasLaw).integrable IsGaussian.integrable_id)).abs
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint_ij i j]
  have hinner : ∀ i : Fin n, ∫ g, (∑ j : Fin n, |g i - g j|) ∂μ =
      ((n - 1 : ℕ) : ℝ) * (2 / Real.sqrt Real.pi) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, ∫ g, |g i - g j| ∂μ =
        ∑ _j ∈ Finset.univ.erase i, (2 / Real.sqrt Real.pi) :=
      Finset.sum_congr rfl fun j hj ↦
        integral_abs_sub_pi_gaussianReal (Finset.ne_of_mem_erase hj).symm
    simp [hoff, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp_rw [hinner]
  simp [mul_assoc]

private lemma abs_sub_of_monotone {n : ℕ} {w : Fin n → ℝ} (hw : Monotone w) (i j : Fin n) :
    |w i - w j| = if i ≤ j then w j - w i else w i - w j := by
  split_ifs with hij
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hw hij))]
  · exact abs_of_nonneg (sub_nonneg.mpr (hw (le_of_not_ge hij)))

private lemma sort_last_sub_first_eq_sup'_add_sup'_neg {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (g ∘ Tuple.sort g) (Fin.last n) - (g ∘ Tuple.sort g) 0 =
      Finset.univ.sup' Finset.univ_nonempty g + Finset.univ.sup' Finset.univ_nonempty (-g) := by
  let σ := Tuple.sort g
  have hw : Monotone (g ∘ σ) := Tuple.monotone_sort g
  have hmax : (g ∘ σ) (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty g :=
    le_antisymm (Finset.le_sup' g (Finset.mem_univ (σ (Fin.last n)))) <|
      Finset.sup'_le _ _ fun k _ ↦ by
        simpa [σ] using hw (Fin.le_last (σ.symm k))
  have hmin : -(g ∘ σ) 0 = Finset.univ.sup' Finset.univ_nonempty (-g) :=
    le_antisymm (Finset.le_sup' (-g) (Finset.mem_univ (σ 0))) <|
      Finset.sup'_le _ _ fun k _ ↦ by
        simpa [σ] using neg_le_neg (hw (Fin.zero_le (σ.symm k)))
  linarith

private lemma sum_abs_sub_eq_sort {n : ℕ} (g : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, |g i - g j|) =
      ∑ i : Fin n, ∑ j : Fin n, |(g ∘ Tuple.sort g) i - (g ∘ Tuple.sort g) j| :=
  (Equiv.sum_comp (Tuple.sort g) fun i ↦ ∑ j : Fin n, |g i - g j|).symm.trans <|
    Finset.sum_congr rfl fun i _ ↦
      (Equiv.sum_comp (Tuple.sort g) fun j ↦ |g (Tuple.sort g i) - g j|).symm

/-! ### Exact and small-sample expectations -/

/-- Exact expected maximum of two independent standard Gaussian random variables:
$\mathbb{E}[\max(g_0, g_1)] = (\sqrt{\pi})^{-1}$. -/
theorem integral_sup'_fin_two_pi_gaussianReal :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      (Real.sqrt Real.pi)⁻¹ := by
  have hpt : ∀ g : Fin 2 → ℝ, (∑ i : Fin 2, ∑ j : Fin 2, |g i - g j|) =
      2 * (Finset.univ.sup' Finset.univ_nonempty g +
        Finset.univ.sup' Finset.univ_nonempty (-g)) := fun g ↦ by
    rw [sum_abs_sub_eq_sort g, ← sort_last_sub_first_eq_sup'_add_sup'_neg g,
      show Fin.last 1 = (1 : Fin 2) from rfl]
    simp_rw [abs_sub_of_monotone (Tuple.monotone_sort g), Fin.sum_univ_two]
    simp only [le_refl, ↓reduceIte, Fin.zero_le, show ¬((1 : Fin 2) ≤ 0) by decide]; ring
  have hint := integral_sum_abs_sub_fin_pi_gaussianReal 2
  simp_rw [hpt] at hint
  rw [integral_const_mul, integral_add integrable_sup'_pi_gaussianReal
    integrable_sup'_neg_pi_gaussianReal, integral_sup'_neg_pi_gaussianReal] at hint
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat, div_eq_mul_inv] at hint; linarith

/-- Exact expected maximum of three independent standard Gaussian random variables:
$\mathbb{E}[\max(g_0, g_1, g_2)] = 3 / (2 \sqrt{\pi})$. -/
theorem integral_sup'_fin_three_pi_gaussianReal :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) =
      3 / (2 * Real.sqrt Real.pi) := by
  have hpt : ∀ g : Fin 3 → ℝ, (∑ i : Fin 3, ∑ j : Fin 3, |g i - g j|) =
      4 * (Finset.univ.sup' Finset.univ_nonempty g +
        Finset.univ.sup' Finset.univ_nonempty (-g)) := fun g ↦ by
    rw [sum_abs_sub_eq_sort g, ← sort_last_sub_first_eq_sup'_add_sup'_neg g,
      show Fin.last 2 = (2 : Fin 3) from rfl]
    simp_rw [abs_sub_of_monotone (Tuple.monotone_sort g), Fin.sum_univ_three]
    simp only [le_refl, ↓reduceIte, Fin.zero_le, show (1 : Fin 3) ≤ 2 by decide,
      show ¬((1 : Fin 3) ≤ 0) by decide, show ¬((2 : Fin 3) ≤ 0) by decide,
      show ¬((2 : Fin 3) ≤ 1) by decide]; ring
  have hint := integral_sum_abs_sub_fin_pi_gaussianReal 3
  simp_rw [hpt] at hint
  rw [integral_const_mul, integral_add integrable_sup'_pi_gaussianReal
    integrable_sup'_neg_pi_gaussianReal, integral_sup'_neg_pi_gaussianReal] at hint
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat] at hint
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'] at hint ⊢; linarith

/-- Order-statistic lower bound for the expected maximum of five independent standard Gaussian
random variables: $5 / (3 \sqrt{\pi}) \le \mathbb{E}[\max_{i \in \mathrm{Fin}\,5} g_i]$. -/
theorem integral_sup'_fin_five_pi_gaussianReal_ge :
    5 / (3 * Real.sqrt Real.pi) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin 5 ↦ gaussianReal 0 1) := by
  set μ : Measure (Fin 5 → ℝ) := Measure.pi fun _ : Fin 5 ↦ gaussianReal 0 1
  have hpt : ∀ g : Fin 5 → ℝ, (∑ i : Fin 5, ∑ j : Fin 5, |g i - g j|) ≤
      12 * (Finset.univ.sup' Finset.univ_nonempty g +
        Finset.univ.sup' Finset.univ_nonempty (-g)) := fun g ↦ by
    rw [sum_abs_sub_eq_sort g, ← sort_last_sub_first_eq_sup'_add_sup'_neg g,
      show Fin.last 4 = (4 : Fin 5) from rfl]
    set w := g ∘ Tuple.sort g
    have hw : Monotone w := Tuple.monotone_sort g
    have hsum : (∑ i : Fin 5, ∑ j : Fin 5, |w i - w j|) =
        8 * (w 4 - w 0) + 4 * (w 3 - w 1) := by
      simp_rw [abs_sub_of_monotone hw, Fin.sum_univ_five]
      simp only [le_refl, ↓reduceIte, Fin.zero_le,
        show (1 : Fin 5) ≤ 2 by decide, show (1 : Fin 5) ≤ 3 by decide,
        show (1 : Fin 5) ≤ 4 by decide, show (2 : Fin 5) ≤ 3 by decide,
        show (2 : Fin 5) ≤ 4 by decide, show (3 : Fin 5) ≤ 4 by decide,
        show ¬((1 : Fin 5) ≤ 0) by decide, show ¬((2 : Fin 5) ≤ 0) by decide,
        show ¬((2 : Fin 5) ≤ 1) by decide, show ¬((3 : Fin 5) ≤ 0) by decide,
        show ¬((3 : Fin 5) ≤ 1) by decide, show ¬((3 : Fin 5) ≤ 2) by decide,
        show ¬((4 : Fin 5) ≤ 0) by decide, show ¬((4 : Fin 5) ≤ 1) by decide,
        show ¬((4 : Fin 5) ≤ 2) by decide, show ¬((4 : Fin 5) ≤ 3) by decide]; ring
    rw [hsum]; linarith [hw (show (0 : Fin 5) ≤ 1 by decide), hw (show (3 : Fin 5) ≤ 4 by decide)]
  have hint_ij : ∀ i j : Fin 5, Integrable (fun g : Fin 5 → ℝ ↦ |g i - g j|) μ := fun i j ↦
    ((((measurePreserving_eval _ i).hasLaw).integrable IsGaussian.integrable_id).sub
      (((measurePreserving_eval _ j).hasLaw).integrable IsGaussian.integrable_id)).abs
  have hint_rhs : Integrable (fun g : Fin 5 → ℝ ↦
      12 * (Finset.univ.sup' Finset.univ_nonempty g +
        Finset.univ.sup' Finset.univ_nonempty (-g))) μ :=
    (integrable_sup'_pi_gaussianReal.add integrable_sup'_neg_pi_gaussianReal).const_mul 12
  have hle := integral_mono (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j) hint_rhs hpt
  rw [integral_sum_abs_sub_fin_pi_gaussianReal 5, integral_const_mul,
    integral_add integrable_sup'_pi_gaussianReal integrable_sup'_neg_pi_gaussianReal,
    integral_sup'_neg_pi_gaussianReal] at hle
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat] at hle
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'] at hle ⊢; linarith

/-! ### Monotonicity and product superadditivity via Sudakov--Fernique -/

/-- **Embedding monotonicity for i.i.d. Gaussian maxima.** If $f : I \hookrightarrow J$ is an
injection between finite nonempty index types, then
$\mathbb{E}[\max_{i \in I} g_i] \le \mathbb{E}[\max_{j \in J} g_j]$. -/
theorem integral_sup'_pi_gaussianReal_mono_of_embedding {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (f : I ↪ J) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : J ↦ gaussianReal 0 1) := by
  have hlaw := hasLaw_precomp_pi_gaussianReal f
  rw [← hlaw.integral_comp (Continuous.finset_sup'_apply Finset.univ_nonempty
    fun i _ ↦ continuous_apply i).aestronglyMeasurable]
  refine integral_mono (hlaw.integrable_comp integrable_sup'_pi_gaussianReal)
    integrable_sup'_pi_gaussianReal fun g ↦ ?_
  exact Finset.sup'_le Finset.univ_nonempty (fun i ↦ g (f i)) fun i _ ↦
    Finset.le_sup' g (Finset.mem_univ (f i))

/-- **Equivalence invariance for i.i.d. Gaussian maxima.** Bijective index sets yield equal
expected maxima under the product standard Gaussian law. -/
theorem integral_sup'_pi_gaussianReal_congr {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (e : I ≃ J) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) =
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : J ↦ gaussianReal 0 1) :=
  le_antisymm (integral_sup'_pi_gaussianReal_mono_of_embedding e.toEmbedding)
    (integral_sup'_pi_gaussianReal_mono_of_embedding e.symm.toEmbedding)

/-- Monotonicity of $\mathbb{E}[\max_{i \in \mathrm{Fin}\,k} g_i]$ in $k \ge 1$. -/
theorem integral_sup'_fin_pi_gaussianReal_mono {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
  integral_sup'_pi_gaussianReal_mono_of_embedding (Fin.castLEEmb hmn)

/-- **Unit-circle bilinear inequality for product Gaussian maxima.** For any finite nonempty index
types $I, J$ and $c_1, c_2 \ge 0$ with $c_1^2 + c_2^2 = 1$,
$c_1 \mathbb{E}[\max_{i \in I} g_i] + c_2 \mathbb{E}[\max_{j \in J} g_j] \le
\mathbb{E}[\max_{p \in I \times J} g_p]$. -/
theorem linear_combination_integral_sup'_pi_gaussianReal_le_prod {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
    c₁ * ∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) +
        c₂ * ∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : J ↦ gaussianReal 0 1) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I × J ↦ gaussianReal 0 1) := by
  classical
  set m : ℕ := Fintype.card (I × J)
  let _ : NeZero m := ⟨Fintype.card_pos.ne'⟩
  let e : Fin m ≃ I × J := (Fintype.equivFin (I × J)).symm
  let x : Fin m → EuclideanSpace ℝ (I ⊕ J) := fun k ↦ WithLp.toLp 2 (Sum.elim
    (fun i ↦ if i = (e k).1 then c₁ else 0) (fun j ↦ if j = (e k).2 then c₂ else 0))
  let y : Fin m → EuclideanSpace ℝ (I × J) :=
    fun k ↦ WithLp.toLp 2 fun p ↦ if p = e k then 1 else 0
  have hcomp : ∀ k l : Fin m, ‖x k - x l‖ ≤ ‖y k - y l‖ := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; simp
    · have h1 : ∑ i : I, ((if i = (e k).1 then c₁ else 0) -
          (if i = (e l).1 then c₁ else 0)) ^ 2 ≤ 2 * c₁ ^ 2 := by
        by_cases hi : (e k).1 = (e l).1
        · rw [hi]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero]; positivity
        · rw [sum_sq_ite_sub_ite hi]; linarith
      have h2 : ∑ j : J, ((if j = (e k).2 then c₂ else 0) -
          (if j = (e l).2 then c₂ else 0)) ^ 2 ≤ 2 * c₂ ^ 2 := by
        by_cases hj : (e k).2 = (e l).2
        · rw [hj]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero]; positivity
        · rw [sum_sq_ite_sub_ite hj]; linarith
      have hsq1 : ‖x k - x l‖ ^ 2 ≤ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        have hx_eq : (∑ i : I, ‖(x k - x l) (Sum.inl i)‖ ^ 2) +
            (∑ j : J, ‖(x k - x l) (Sum.inr j)‖ ^ 2) =
            (∑ i : I, ((if i = (e k).1 then c₁ else 0) - (if i = (e l).1 then c₁ else 0)) ^ 2) +
            (∑ j : J, ((if j = (e k).2 then c₂ else 0) - (if j = (e l).2 then c₂ else 0)) ^ 2) :=
          congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun i _ ↦ by simp [x, Real.norm_eq_abs, sq_abs])
            (Finset.sum_congr rfl fun j _ ↦ by simp [x, Real.norm_eq_abs, sq_abs])
        rw [hx_eq]; linarith
      have hsq2 : ‖y k - y l‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hy_eq : (∑ p : I × J, ‖(y k - y l) p‖ ^ 2) =
            ∑ p : I × J, ((if p = e k then (1 : ℝ) else 0) - (if p = e l then 1 else 0)) ^ 2 :=
          Finset.sum_congr rfl fun p _ ↦ by simp [y, Real.norm_eq_abs, sq_abs]
        rw [hy_eq, sum_sq_ite_sub_ite (e.injective.ne hkl)]; norm_num
      exact (abs_le_of_sq_le_sq' (hsq1.trans_eq hsq2.symm) (norm_nonneg _)).2
  have hsf := sudakov_fernique_le x y hcomp
  have hrhs : ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ⟪y k, g⟫_ℝ)
        ∂stdGaussian (EuclideanSpace ℝ (I × J)) =
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I × J ↦ gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian (ι := I × J),
      integral_map (WithLp.measurable_toLp 2 _).aemeasurable
        (Continuous.finset_sup'_apply Finset.univ_nonempty
          fun k _ ↦ continuous_const.inner continuous_id).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hin : ∀ k : Fin m, ⟪y k, WithLp.toLp 2 g⟫_ℝ = g (e k) := fun k ↦ by
      rw [PiLp.inner_apply]; simp [y]
    simp_rw [hin]; exact sup'_comp_equiv e g
  have hlhs : ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ⟪x k, g⟫_ℝ)
        ∂stdGaussian (EuclideanSpace ℝ (I ⊕ J)) =
      c₁ * ∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) +
        c₂ * ∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : J ↦ gaussianReal 0 1) := by
    rw [← map_pi_eq_stdGaussian (ι := I ⊕ J),
      integral_map (WithLp.measurable_toLp 2 _).aemeasurable
        (Continuous.finset_sup'_apply Finset.univ_nonempty
          fun k _ ↦ continuous_const.inner continuous_id).aestronglyMeasurable]
    have hpt : (fun w : I ⊕ J → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun k ↦ ⟪x k, WithLp.toLp 2 w⟫_ℝ) =
        fun w ↦ c₁ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w (Sum.inl i)) +
          c₂ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w (Sum.inr j)) := funext fun w ↦ by
      have hxk : ∀ k : Fin m, ⟪x k, WithLp.toLp 2 w⟫_ℝ =
          c₁ * w (Sum.inl (e k).1) + c₂ * w (Sum.inr (e k).2) := fun k ↦ by
        rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp [x, mul_comm]
      simp_rw [hxk]
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ add_le_add
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun i ↦ w (Sum.inl i)) (Finset.mem_univ (e k).1)) hc₁)
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ w (Sum.inr j)) (Finset.mem_univ (e k).2)) hc₂)) ?_
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : I ↦ w (Sum.inl i))
      obtain ⟨j₀, _, hj₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : J ↦ w (Sum.inr j))
      rw [hi₀, hj₀]
      have hk := Finset.le_sup'
        (fun k : Fin m ↦ c₁ * w (Sum.inl (e k).1) + c₂ * w (Sum.inr (e k).2))
        (Finset.mem_univ (e.symm (i₀, j₀)))
      rwa [Equiv.apply_symm_apply] at hk
    have hlawI := hasLaw_precomp_pi_gaussianReal (Function.Embedding.inl : I ↪ I ⊕ J)
    have hlawJ := hasLaw_precomp_pi_gaussianReal (Function.Embedding.inr : J ↪ I ⊕ J)
    have hintI : Integrable (fun w : I ⊕ J → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ w (Sum.inl i)))
        (Measure.pi fun _ : I ⊕ J ↦ gaussianReal 0 1) :=
      hlawI.integrable_comp integrable_sup'_pi_gaussianReal
    have hintJ : Integrable (fun w : I ⊕ J → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun j : J ↦ w (Sum.inr j)))
        (Measure.pi fun _ : I ⊕ J ↦ gaussianReal 0 1) :=
      hlawJ.integrable_comp integrable_sup'_pi_gaussianReal
    rw [hpt, integral_add (hintI.const_mul c₁) (hintJ.const_mul c₂),
      integral_const_mul, integral_const_mul]
    exact congrArg₂ (· + ·)
      (congrArg (c₁ * ·) (hlawI.integral_comp (Continuous.finset_sup'_apply Finset.univ_nonempty
        fun i _ ↦ continuous_apply i).aestronglyMeasurable))
      (congrArg (c₂ * ·) (hlawJ.integral_comp (Continuous.finset_sup'_apply Finset.univ_nonempty
        fun j _ ↦ continuous_apply j).aestronglyMeasurable))
  rwa [hlhs, hrhs] at hsf

/-- **Product superadditivity of squared expected Gaussian maxima.** For any finite nonempty index
types $I$ and $J$,
$(\mathbb{E}[\max_{i \in I} g_i])^2 + (\mathbb{E}[\max_{j \in J} g_j])^2 \le
(\mathbb{E}[\max_{p \in I \times J} g_p])^2$. -/
theorem add_sq_integral_sup'_pi_gaussianReal_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] :
    (∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1)) ^ 2 +
        (∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : J ↦ gaussianReal 0 1)) ^ 2 ≤
      (∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I × J ↦ gaussianReal 0 1)) ^ 2 := by
  set a := ∫ g, Finset.univ.sup' Finset.univ_nonempty g ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1)
  set b := ∫ g, Finset.univ.sup' Finset.univ_nonempty g ∂(Measure.pi fun _ : J ↦ gaussianReal 0 1)
  have ha : 0 ≤ a := integral_sup'_pi_gaussianReal_nonneg
  have hb : 0 ≤ b := integral_sup'_pi_gaussianReal_nonneg
  set s := Real.sqrt (a ^ 2 + b ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (a ^ 2 + b ^ 2)) with hs0 | hs_pos
  · have hab0 : a ^ 2 + b ^ 2 = 0 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2), ← hs0]; ring
    rw [hab0]; positivity
  · have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hc : (a / s) ^ 2 + (b / s) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hs_sq, div_self (by nlinarith)]
    have hlin := linear_combination_integral_sup'_pi_gaussianReal_le_prod (I := I) (J := J)
      (div_nonneg ha hs_pos.le) (div_nonneg hb hs_pos.le) hc
    have hsum : (a / s) * a + (b / s) * b = s := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sq, ← sq, ← add_div, div_eq_iff hs_pos.ne',
        ← sq, hs_sq]
    rw [hsum] at hlin
    exact hs_sq ▸ pow_le_pow_left₀ hs_pos.le hlin 2

/-- Iterated product superadditivity: for $k \ge 1$ and $b \in \mathbb{N}$,
$b \cdot (\mathbb{E}[\max_{i \in \mathrm{Fin}\,k} g_i])^2 \le
(\mathbb{E}[\max_{i \in \mathrm{Fin}\,(k^b)} g_i])^2$. -/
theorem mul_sq_integral_sup'_fin_pi_gaussianReal_le_pow (k b : ℕ) [NeZero k] :
    (b : ℝ) * (∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) ^ 2 ≤
      (∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin (k ^ b) ↦ gaussianReal 0 1)) ^ 2 := by
  induction b with
  | zero => simp only [CharP.cast_eq_zero, zero_mul]; positivity
  | succ b ih =>
    have : NeZero (k ^ b) := ⟨pow_ne_zero b (NeZero.ne k)⟩
    have : NeZero (k ^ (b + 1)) := ⟨pow_ne_zero (b + 1) (NeZero.ne k)⟩
    have hequiv : Fin (k ^ b) × Fin k ≃ Fin (k ^ (b + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ k b).symm)
    rw [← integral_sup'_pi_gaussianReal_congr hequiv, Nat.cast_add, Nat.cast_one]
    linarith [add_sq_integral_sup'_pi_gaussianReal_le (I := Fin (k ^ b)) (J := Fin k)]

/-! ### Sharp universal lower and upper bounds for i.i.d. Gaussian maxima -/

private lemma log_three_le_thirteen_div_eight_log_two :
    Real.log 3 ≤ (13 / 8 : ℝ) * Real.log 2 := by
  have hlog := Real.log_le_log (by positivity) (by norm_num : (3 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 13)
  rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog; linarith

private lemma sq_sharp_lower_fin_pi_gaussianReal (k : ℕ) [NeZero k] :
    Real.log k ≤ Real.pi * Real.log 2 *
      (∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) ^ 2 := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.lt_or_ge k 6 with hk6 | hk6
  · interval_cases k
    · simp only [Nat.cast_one, Real.log_one]; positivity
    · rw [integral_sup'_fin_two_pi_gaussianReal, inv_pow, Real.sq_sqrt hpi_pos.le, Nat.cast_ofNat]
      field_simp [hpi_pos.ne']; rfl
    · rw [integral_sup'_fin_three_pi_gaussianReal, div_pow, mul_pow, Real.sq_sqrt hpi_pos.le,
        Nat.cast_ofNat]
      have hrhs : Real.pi * Real.log 2 * (3 ^ 2 / (2 ^ 2 * Real.pi)) =
          (9 / 4 : ℝ) * Real.log 2 := by field_simp [hpi_pos.ne']; ring
      linarith [log_three_le_thirteen_div_eight_log_two]
    · have hmono := integral_sup'_fin_pi_gaussianReal_mono (m := 3) (n := 4) (by decide)
      have hsq : (3 / (2 * Real.sqrt Real.pi)) ^ 2 ≤
          (∫ g, Finset.univ.sup' Finset.univ_nonempty g
            ∂(Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1)) ^ 2 := by
        rw [← integral_sup'_fin_three_pi_gaussianReal]
        exact pow_le_pow_left₀ integral_sup'_pi_gaussianReal_nonneg hmono 2
      have hlog4 : Real.log (4 : ℕ) = 2 * Real.log 2 := by
        rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
      have hrhs : Real.pi * Real.log 2 * (3 / (2 * Real.sqrt Real.pi)) ^ 2 =
          (9 / 4 : ℝ) * Real.log 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hpi_pos.le]; field_simp [hpi_pos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_pos hpi_pos hlog2_pos).le]
    · have h5 := pow_le_pow_left₀ (by positivity) integral_sup'_fin_five_pi_gaussianReal_ge 2
      have hrhs : Real.pi * Real.log 2 * (5 / (3 * Real.sqrt Real.pi)) ^ 2 =
          (25 / 9 : ℝ) * Real.log 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hpi_pos.le]; field_simp [hpi_pos.ne']; ring
      have hlog5 : 9 * Real.log (5 : ℕ) ≤ 25 * Real.log 2 := by
        have hl := Real.log_le_log (by positivity) (by norm_num : (5 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 25)
        rw [Real.log_pow, Real.log_pow] at hl; norm_num at hl; simpa using hl
      nlinarith [mul_le_mul_of_nonneg_left h5 (mul_pos hpi_pos hlog2_pos).le]
  · set b : ℕ := Nat.log 3 k
    have hb_low : 3 ^ b ≤ k := Nat.pow_log_le_self 3 hk_pos.ne'
    have hb_high : k < 3 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have hlog3 := log_three_le_thirteen_div_eight_log_two
    have hpow3_sq : ((9 / 4 : ℝ) * b) / Real.pi ≤
        (∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : Fin (3 ^ b) ↦ gaussianReal 0 1)) ^ 2 := by
      have hm := mul_sq_integral_sup'_fin_pi_gaussianReal_le_pow 3 b
      rw [integral_sup'_fin_three_pi_gaussianReal, div_pow, mul_pow,
        Real.sq_sqrt hpi_pos.le] at hm
      exact (by field_simp [hpi_pos.ne']; ring :
        ((9 / 4 : ℝ) * b) / Real.pi = b * (3 ^ 2 / (2 ^ 2 * Real.pi))).le.trans hm
    have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by decide)⟩
    by_cases hmid : 2 * 3 ^ b ≤ k
    · have hb1 : 1 ≤ b := by rcases b with _ | b' <;> [simp at hb_high; skip] <;> omega
      have : NeZero (2 * 3 ^ b) := ⟨by positivity⟩
      have hemb := pow_le_pow_left₀ integral_sup'_pi_gaussianReal_nonneg
        (integral_sup'_fin_pi_gaussianReal_mono hmid) 2
      have hprod := add_sq_integral_sup'_pi_gaussianReal_le (I := Fin 2) (J := Fin (3 ^ b))
      rw [integral_sup'_pi_gaussianReal_congr finProdFinEquiv,
        integral_sup'_fin_two_pi_gaussianReal, inv_pow, Real.sq_sqrt hpi_pos.le] at hprod
      have hfk_sq : (1 + (9 / 4 : ℝ) * b) / Real.pi ≤
          (∫ g, Finset.univ.sup' Finset.univ_nonempty g
            ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) ^ 2 := by
        have hsum : (1 + (9 / 4 : ℝ) * b) / Real.pi =
            Real.pi⁻¹ + ((9 / 4 : ℝ) * b) / Real.pi := by field_simp [hpi_pos.ne']
        linarith
      have hlogk : Real.log (k : ℝ) ≤ ((b : ℝ) + 1) * Real.log 3 := by
        have hkle : (k : ℝ) ≤ (3 : ℝ) ^ (b + 1) := by exact_mod_cast hb_high.le
        simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hk_pos) hkle
      have hb1R : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      have hmul := mul_le_mul_of_nonneg_left hfk_sq (mul_pos hpi_pos hlog2_pos).le
      have hrhs : Real.pi * Real.log 2 * ((1 + (9 / 4 : ℝ) * b) / Real.pi) =
          (1 + (9 / 4 : ℝ) * b) * Real.log 2 := by field_simp [hpi_pos.ne']
      rw [hrhs] at hmul; nlinarith
    · have hb2 : 2 ≤ b := by
        rcases b with _ | _ | b'
        · simp at hb_high; omega
        · simp at hmid; omega
        · omega
      have hfk_sq : ((9 / 4 : ℝ) * b) / Real.pi ≤
          (∫ g, Finset.univ.sup' Finset.univ_nonempty g
            ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) ^ 2 :=
        hpow3_sq.trans (pow_le_pow_left₀ integral_sup'_pi_gaussianReal_nonneg
          (integral_sup'_fin_pi_gaussianReal_mono hb_low) 2)
      have hlogk : Real.log (k : ℝ) ≤ Real.log 2 + (b : ℝ) * Real.log 3 := by
        have hkle : (k : ℝ) ≤ 2 * (3 : ℝ) ^ b := by exact_mod_cast (Nat.lt_of_not_ge hmid).le
        have hl := Real.log_le_log (by exact_mod_cast hk_pos) hkle
        rwa [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at hl
      have hb2R : (2 : ℝ) ≤ b := by exact_mod_cast hb2
      have hmul := mul_le_mul_of_nonneg_left hfk_sq (mul_pos hpi_pos hlog2_pos).le
      have hrhs : Real.pi * Real.log 2 * (((9 / 4 : ℝ) * b) / Real.pi) =
          ((9 / 4 : ℝ) * b) * Real.log 2 := by field_simp [hpi_pos.ne']
      rw [hrhs] at hmul; nlinarith

/-- **Sharp universal lower bound for i.i.d. standard Gaussian maxima.** For every finite nonempty
index type $I$,
$(\sqrt{\pi \log 2})^{-1} \sqrt{\log |I|} \le \mathbb{E}[\max_{i \in I} g_i]$. -/
theorem sharp_lower_integral_sup'_pi_gaussianReal {I : Type*} [Fintype I] [Nonempty I] :
    (Real.sqrt (Real.pi * Real.log 2))⁻¹ * Real.sqrt (Real.log (Fintype.card I)) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  set k : ℕ := Fintype.card I
  have hk_pos : 0 < k := Fintype.card_pos
  let _ : NeZero k := ⟨hk_pos.ne'⟩
  rw [integral_sup'_pi_gaussianReal_congr (Fintype.equivFin I)]
  have hpi_log2 : 0 < Real.pi * Real.log 2 := mul_pos Real.pi_pos (Real.log_pos one_lt_two)
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk_pos)
  have hsq : ((Real.sqrt (Real.pi * Real.log 2))⁻¹ * Real.sqrt (Real.log (k : ℝ))) ^ 2 ≤
      (∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hpi_log2.le, Real.sq_sqrt hlog_nn,
      inv_mul_le_iff₀ hpi_log2]
    exact sq_sharp_lower_fin_pi_gaussianReal k
  exact (abs_le_of_sq_le_sq' hsq integral_sup'_pi_gaussianReal_nonneg).2

/-- Specialization of `sharp_lower_integral_sup'_pi_gaussianReal` to `Fin k` ($k \ne 0$). -/
theorem sharp_lower_integral_sup'_fin_pi_gaussianReal (k : ℕ) [NeZero k] :
    (Real.sqrt (Real.pi * Real.log 2))⁻¹ * Real.sqrt (Real.log k) ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  simpa [Fintype.card_fin] using sharp_lower_integral_sup'_pi_gaussianReal (I := Fin k)

/-- **Sharpness witness at $k = 2$**: the universal lower bound constant
$(\sqrt{\pi \log 2})^{-1}$ is attained with exact equality on `Fin 2`. -/
theorem sharp_lower_integral_sup'_fin_two_eq :
    (Real.sqrt (Real.pi * Real.log 2))⁻¹ * Real.sqrt (Real.log (Fintype.card (Fin 2))) =
      ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  rw [integral_sup'_fin_two_pi_gaussianReal, Fintype.card_fin, Nat.cast_ofNat,
    Real.sqrt_mul Real.pi_pos.le, mul_inv]
  field_simp [(Real.sqrt_pos.mpr (Real.log_pos one_lt_two)).ne']

/-- **Universal upper bound for i.i.d. standard Gaussian maxima.** For every finite nonempty index
type $I$, $\mathbb{E}[\max_{i \in I} g_i] \le \sqrt{2 \log |I|}$. -/
theorem integral_sup'_pi_gaussianReal_le_sqrt_two_log {I : Type*} [Fintype I] [Nonempty I] :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) ≤
      Real.sqrt (2 * Real.log (Fintype.card I)) := by
  by_cases hI : 2 ≤ Fintype.card I
  · set μ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
    set k : ℕ := Fintype.card I
    set m : ℝ := ∫ g, Finset.univ.sup' Finset.univ_nonempty g ∂μ
    set t : ℝ := Real.sqrt (2 * Real.log (k : ℝ))
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = 2 * Real.log (k : ℝ) := Real.sq_sqrt (by positivity)
    have hexp_i : ∀ i : I, Integrable (fun g : I → ℝ ↦ Real.exp (t * g i)) μ := fun i ↦
      ((measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i).hasLaw).integrable_comp
        (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
    have hmgf_i : ∀ i : I, ∫ g, Real.exp (t * g i) ∂μ = Real.exp (t ^ 2 / 2) := fun i ↦ by
      simpa [mgf] using
        mgf_gaussianReal ((measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i).hasLaw) t
    let Z : (I → ℝ) → ℝ := fun g ↦ Finset.univ.sup' Finset.univ_nonempty g
    have hZ_cont : Continuous Z :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
    have hexp_dom : ∀ g : I → ℝ, Real.exp (t * Z g) ≤ ∑ i : I, Real.exp (t * g i) := fun g ↦ by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
      change Real.exp (t * Finset.univ.sup' Finset.univ_nonempty g) ≤ _
      rw [hi₀]
      exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * g i))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have hexpZ_int : Integrable (fun g ↦ Real.exp (t * Z g)) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hexp_i i).mono'
        (Real.continuous_exp.comp (continuous_const.mul hZ_cont)).aestronglyMeasurable
        (ae_of_all _ fun g ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_dom g)
    have hjensen : 1 ≤ Real.exp (-t * m) * ∫ g, Real.exp (t * Z g) ∂μ := by
      have hZ_sub : Integrable (fun g ↦ Z g - m) μ :=
        integrable_sup'_pi_gaussianReal.sub (integrable_const m)
      have hint_lhs : Integrable (fun g ↦ t * (Z g - m) + 1) μ :=
        (hZ_sub.const_mul t).add (integrable_const 1)
      have hle := integral_mono hint_lhs (hexpZ_int.const_mul (Real.exp (-t * m))) fun g ↦
        (Real.add_one_le_exp (t * (Z g - m))).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      have hlhs : ∫ g, (t * (Z g - m) + 1) ∂μ = 1 := by
        rw [integral_add (hZ_sub.const_mul t) (integrable_const 1), integral_const_mul,
          integral_sub integrable_sup'_pi_gaussianReal (integrable_const m)]
        simp [m, μ]
      rwa [hlhs, integral_const_mul] at hle
    have hsum_bd : ∫ g, Real.exp (t * Z g) ∂μ ≤ (k : ℝ) * Real.exp (t ^ 2 / 2) := by
      refine (integral_mono hexpZ_int
        (integrable_finsetSum Finset.univ fun i _ ↦ hexp_i i) hexp_dom).trans_eq ?_
      rw [integral_finsetSum Finset.univ fun i _ ↦ hexp_i i]
      simp_rw [hmgf_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    have hexp_tm : Real.exp (t * m) ≤ (k : ℝ) * Real.exp (t ^ 2 / 2) := by
      have h1 := le_mul_of_one_le_right (Real.exp_pos (t * m)).le hjensen
      rw [← mul_assoc, ← Real.exp_add, show t * m + -t * m = 0 by ring, Real.exp_zero,
        one_mul] at h1
      exact h1.trans hsum_bd
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlog_ineq := Real.log_le_log (Real.exp_pos _) hexp_tm
    rw [Real.log_exp, Real.log_mul hk_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp, ht_sq] at hlog_ineq
    exact le_of_mul_le_mul_left ((by rw [ht_sq]; linarith : t * m ≤ t ^ 2).trans_eq (sq t)) ht_pos
  · have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hcard : Fintype.card I = 1 := by have := Fintype.card_pos (α := I); omega
    rw [integral_sup'_pi_gaussianReal_eq_zero_of_subsingleton, hcard, Nat.cast_one, Real.log_one,
      mul_zero, Real.sqrt_zero]

/-- Specialization of `integral_sup'_pi_gaussianReal_le_sqrt_two_log` to `Fin k` ($k \ne 0$). -/
theorem integral_sup'_fin_pi_gaussianReal_le_sqrt_two_log (k : ℕ) [NeZero k] :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) ≤
      Real.sqrt (2 * Real.log k) := by
  simpa [Fintype.card_fin] using integral_sup'_pi_gaussianReal_le_sqrt_two_log (I := Fin k)

/-! ### General i.i.d. Gaussian families on arbitrary probability spaces -/

/-- The pointwise maximum of finitely many real Gaussian random variables (regardless of joint
dependence) is integrable. -/
theorem integrable_sup'_of_hasLaw_gaussianReal {I Ω : Type*} [Fintype I] [Nonempty I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ} {μ : I → ℝ} {v : I → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (gaussianReal (μ i) (v i)) P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) P := by
  have hint_i : ∀ i : I, Integrable (X i) P := fun i ↦
    (hX i).integrable IsGaussian.integrable_id
  have hcont : Continuous (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty g) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  have haem : AEMeasurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) P :=
    hcont.measurable.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (hint_i i).abs).mono'
    haem.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ X i ω)
  rw [Real.norm_eq_abs, hi₀]
  exact Finset.single_le_sum (f := fun i ↦ |X i ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)

private lemma gaussianReal_eq_map_std_sqrt (μ : ℝ) (v : ℝ≥0) :
    gaussianReal μ v = (gaussianReal 0 1).map (fun x : ℝ ↦ μ + Real.sqrt (v : ℝ) * x) := by
  have hcomp : (fun x : ℝ ↦ μ + Real.sqrt (v : ℝ) * x) =
      (μ + ·) ∘ (Real.sqrt (v : ℝ) * ·) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]

/-- **Exact affine scaling of expected i.i.d. Gaussian maxima.** If $(X_i)_{i \in I}$ are
independent with common law $\mathcal{N}(\mu, \sigma^2)$ ($\sigma \ge 0$), then
$\mathbb{E}[\max_{i \in I} X_i] = \mu + \sigma \mathbb{E}[\max_{i \in I} g_i]$. -/
theorem integral_sup'_iIndepFun_gaussianReal_eq {I Ω : Type*} [Fintype I] [Nonempty I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ∂P =
      μ + σ * ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure P :=
    HasLaw.isProbabilityMeasure (μ := gaussianReal μ v) (hlaw (Classical.arbitrary I))
  have hpi := hindep.hasLaw_pi hlaw
  have hcont : Continuous (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty g) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  have hsqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ
  have haff_meas : Measurable (fun g : I → ℝ ↦ fun i : I ↦ μ + σ * g i) :=
    Measurable.of_eval fun i ↦ (measurable_const_add μ).comp
      ((measurable_const_mul σ).comp (measurable_pi_apply i))
  have hmap_i : gaussianReal μ v = (gaussianReal 0 1).map (fun x : ℝ ↦ μ + σ * x) := by
    rw [gaussianReal_eq_map_std_sqrt μ v, hsqrt]
  have hmap_pi : (Measure.pi fun _ : I ↦ gaussianReal μ v) =
      (Measure.pi fun _ : I ↦ gaussianReal 0 1).map (fun g i ↦ μ + σ * g i) := by
    simpa [← hmap_i] using (Measure.pi_map_pi (μ := fun _ : I ↦ gaussianReal 0 1)
      (f := fun _ : I ↦ fun x : ℝ ↦ μ + σ * x)
      (fun _ ↦ ((measurable_const_add μ).comp (measurable_const_mul σ)).aemeasurable)).symm
  have heq1 := hpi.integral_comp hcont.aestronglyMeasurable
  change ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ∂P = _ at heq1
  rw [heq1, hmap_pi, integral_map haff_meas.aemeasurable hcont.aestronglyMeasurable]
  have hpt : (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ μ + σ * g i) =
      fun g ↦ μ + σ * Finset.univ.sup' Finset.univ_nonempty g := funext fun g ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ by
      linarith [mul_le_mul_of_nonneg_left (Finset.le_sup' g hi) hσ]) ?_
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [heq]; exact Finset.le_sup' (fun i ↦ μ + σ * g i) hi₀
  rw [hpt, integral_add (integrable_const μ) (integrable_sup'_pi_gaussianReal.const_mul σ),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- **Sharp universal two-sided bounds for i.i.d. $\mathcal{N}(\mu, \sigma^2)$ maxima.** If
$(X_i)_{i \in I}$ are independent with law $\mathcal{N}(\mu, \sigma^2)$ ($\sigma \ge 0$), then
$\mu + (\sqrt{\pi \log 2})^{-1} \sigma \sqrt{\log |I|} \le \mathbb{E}[\max_{i \in I} X_i] \le
\mu + \sigma \sqrt{2 \log |I|}$. -/
theorem integral_sup'_iIndepFun_gaussianReal_bounds {I Ω : Type*} [Fintype I] [Nonempty I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    μ + (Real.sqrt (Real.pi * Real.log 2))⁻¹ * σ * Real.sqrt (Real.log (Fintype.card I)) ≤
        ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ∂P ∧
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ∂P ≤
        μ + σ * Real.sqrt (2 * Real.log (Fintype.card I)) := by
  rw [integral_sup'_iIndepFun_gaussianReal_eq hσ hindep hlaw]
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (sharp_lower_integral_sup'_pi_gaussianReal (I := I)) hσ]
  · linarith [mul_le_mul_of_nonneg_left
      (integral_sup'_pi_gaussianReal_le_sqrt_two_log (I := I)) hσ]

/-! ### Gaussian comparison and covariance perturbation bounds -/

private lemma integrable_sup'_inner_stdGaussian_univ {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [Nonempty I] (x : I → E) :
    Integrable (fun g : E ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪x i, g⟫_ℝ)
      (stdGaussian E) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      ((innerSL ℝ (x i)).integrable_comp IsGaussian.integrable_id).abs).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun i _ ↦ continuous_const.inner continuous_id).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫_ℝ)
  rw [Real.norm_eq_abs, hi₀]
  exact Finset.single_le_sum (f := fun i ↦ |⟪x i, g⟫_ℝ|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i₀)

private lemma integral_sup'_toLp_stdGaussian_eq {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] {m : ℕ} [NeZero m] (e : Fin m ≃ I) (C : I → ι → ℝ) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin m ↦ ⟪(WithLp.toLp 2 (C (e k)) : EuclideanSpace ℝ ι), g⟫_ℝ)
        ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ a : ι, C i a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian, integral_map (WithLp.measurable_toLp 2 _).aemeasurable
    (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun k _ ↦ continuous_const.inner continuous_id).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  have hin : ∀ k : Fin m, ⟪(WithLp.toLp 2 (C (e k)) : EuclideanSpace ℝ ι), WithLp.toLp 2 g⟫_ℝ =
      ∑ a : ι, C (e k) a * g a := fun k ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  simp_rw [hin]; exact sup'_comp_equiv e fun i ↦ ∑ a, C i a * g a

/-- **Sudakov--Fernique comparison on product Gaussian spaces.** If
$\sum_a (A_{ia} - A_{ja})^2 \le \sum_b (B_{ib} - B_{jb})^2$ for all $i, j \in I$, then
$\mathbb{E}[\max_i \sum_a A_{ia} g_a] \le \mathbb{E}[\max_i \sum_b B_{ib} h_b]$. -/
theorem sudakov_fernique_pi_gaussianReal_le {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I]
    [Fintype ι₁] [Fintype ι₂] (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hcomp : ∀ i j : I, ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ b : ι₂, (B i b - B j b) ^ 2) :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * g b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  set m : ℕ := Fintype.card I
  let _ : NeZero m := ⟨Fintype.card_pos.ne'⟩
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  have hsf := sudakov_fernique_le (E₁ := EuclideanSpace ℝ ι₁) (E₂ := EuclideanSpace ℝ ι₂)
    (fun k : Fin m ↦ WithLp.toLp 2 (A (e k)))
    (fun k : Fin m ↦ WithLp.toLp 2 (B (e k))) fun k l ↦
      (abs_le_of_sq_le_sq' (by
        simp only [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq_abs]).trans_le
          ((hcomp (e k) (e l)).trans_eq
            (Finset.sum_congr rfl fun b _ ↦ by simp [Real.norm_eq_abs, sq_abs]).symm))
        (norm_nonneg _)).2
  rwa [integral_sup'_toLp_stdGaussian_eq e A, integral_sup'_toLp_stdGaussian_eq e B] at hsf

private lemma integrable_sup'_linear_pi {κ : Type*} [Fintype κ] {m : ℕ} [NeZero m]
    (C : Fin m → κ → ℝ) :
    Integrable (fun g : κ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a, C i a * g a)
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (integrable_finsetSum Finset.univ fun a _ ↦
      ((((measurePreserving_eval _ a).hasLaw).integrable IsGaussian.integrable_id).const_mul
        (C i a))).abs).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_finsetSum _ fun a _ ↦
        continuous_const.mul (continuous_apply a)).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ ∑ a, C i a * g a)
  rw [Real.norm_eq_abs, hi₀]
  exact Finset.single_le_sum (f := fun i ↦ |∑ a, C i a * g a|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i₀)

private lemma integral_sup'_linear_pi_le_add_sqrt {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {m : ℕ} [NeZero m] (A : Fin m → ι₁ → ℝ) (B : Fin m → ι₂ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hcomp : ∀ i j : Fin m,
      ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ (∑ b : ι₂, (B i b - B j b) ^ 2) + Δ) :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * g b)
          ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) +
        Real.sqrt (Δ * Real.log m) := by
  set c : ℝ := Real.sqrt (Δ / 2)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 + c ^ 2 = Δ := by rw [Real.sq_sqrt (div_nonneg hΔ zero_le_two)]; ring
  let B' : Fin m → ι₂ ⊕ Fin m → ℝ :=
    fun i ↦ Sum.elim (B i) (fun k : Fin m ↦ if k = i then c else 0)
  have hAB' : ∀ i j : Fin m,
      ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ s : ι₂ ⊕ Fin m, (B' i s - B' j s) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [Fintype.sum_sum_type]
      simp only [B', Sum.elim_inl, Sum.elim_inr]
      rw [sum_sq_ite_sub_ite hij c c, hc_sq]
      exact hcomp i j
  have hsf := sudakov_fernique_pi_gaussianReal_le A B' hAB'
  have hlawL := hasLaw_precomp_pi_gaussianReal (Function.Embedding.inl : ι₂ ↪ ι₂ ⊕ Fin m)
  have hlawR := hasLaw_precomp_pi_gaussianReal (Function.Embedding.inr : Fin m ↪ ι₂ ⊕ Fin m)
  let G₁ : (ι₂ → ℝ) → ℝ := fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b, B i b * u b
  have hG₁_cont : Continuous G₁ := Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    continuous_finsetSum _ fun b _ ↦ continuous_const.mul (continuous_apply b)
  have hL_int : Integrable (fun w : ι₂ ⊕ Fin m → ℝ ↦ G₁ (fun b ↦ w (Sum.inl b)))
      (Measure.pi fun _ : ι₂ ⊕ Fin m ↦ gaussianReal 0 1) :=
    hlawL.integrable_comp (integrable_sup'_linear_pi B)
  have hR_int : Integrable (fun w : ι₂ ⊕ Fin m → ℝ ↦
      c * Finset.univ.sup' Finset.univ_nonempty fun k ↦ w (Sum.inr k))
      (Measure.pi fun _ : ι₂ ⊕ Fin m ↦ gaussianReal 0 1) :=
    (hlawR.integrable_comp integrable_sup'_pi_gaussianReal).const_mul c
  have hpt : ∀ w : ι₂ ⊕ Fin m → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ s, B' i s * w s) ≤
        G₁ (fun b ↦ w (Sum.inl b)) +
          c * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ w (Sum.inr k)) := fun w ↦
    Finset.sup'_le _ _ fun i _ ↦ by
      rw [Fintype.sum_sum_type]
      simp only [B', Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact add_le_add
        (Finset.le_sup' (fun j ↦ ∑ b, B j b * w (Sum.inl b)) (Finset.mem_univ i))
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k ↦ w (Sum.inr k)) (Finset.mem_univ i)) hc_nn)
  have hrhs_eq : ∫ w, (G₁ (fun b ↦ w (Sum.inl b)) +
        c * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ w (Sum.inr k)))
        ∂(Measure.pi fun _ : ι₂ ⊕ Fin m ↦ gaussianReal 0 1) =
      (∫ u, G₁ u ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) +
        c * ∫ g, Finset.univ.sup' Finset.univ_nonempty g
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    (integral_add hL_int hR_int).trans <| congrArg₂ (· + ·)
      (hlawL.integral_comp hG₁_cont.aestronglyMeasurable)
      ((integral_const_mul c _).trans <| congrArg (c * ·) <|
        hlawR.integral_comp (Continuous.finset_sup'_apply Finset.univ_nonempty
          fun k _ ↦ continuous_apply k).aestronglyMeasurable)
  have hcm : c * ∫ g, Finset.univ.sup' Finset.univ_nonempty g
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤ Real.sqrt (Δ * Real.log m) :=
    (mul_le_mul_of_nonneg_left (integral_sup'_fin_pi_gaussianReal_le_sqrt_two_log m)
      hc_nn).trans_eq <| by
        dsimp only [c]; rw [← Real.sqrt_mul (div_nonneg hΔ zero_le_two)]; congr 1; ring
  exact ((hsf.trans (integral_mono (integrable_sup'_linear_pi B')
    (hL_int.add hR_int) hpt)).trans_eq hrhs_eq).trans (add_le_add le_rfl hcm)

private lemma integral_sup'_inner_stdGaussian_eq_pi_basis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {m : ℕ} [NeZero m] (b : OrthonormalBasis ι ℝ E) (z : Fin m → E) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪z i, g⟫_ℝ) ∂stdGaussian E =
      ∫ u, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, ⟪z i, b a⟫_ℝ * u a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hφ_cont : Continuous (fun u : ι → ℝ ↦ ∑ a : ι, u a • b a) :=
    continuous_finsetSum _ fun a _ ↦ (continuous_apply a).smul continuous_const
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map hφ_cont.measurable.aemeasurable
    (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun i _ ↦ continuous_const.inner continuous_id).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun u ↦ congrArg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun i ↦ ?_))
  rw [inner_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [inner_smul_right, mul_comm]

/-- **One-sided quantitative Sudakov--Fernique perturbation inequality.** If
$\|x_i - x_j\|^2 \le \|y_i - y_j\|^2 + \Delta$ ($\Delta \ge 0$) for all
$i, j \in \mathrm{Fin}\,m$, then $\mathbb{E}[\max_i \langle x_i, g \rangle] \le
\mathbb{E}[\max_i \langle y_i, h \rangle] + \sqrt{\Delta \log m}$. -/
theorem integral_sup'_inner_stdGaussian_le_add_sqrt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {m : ℕ} [NeZero m] (x : Fin m → E₁) (y : Fin m → E₂) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hcomp : ∀ i j : Fin m, ‖x i - x j‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + Δ) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫_ℝ) ∂stdGaussian E₁ ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫_ℝ) ∂stdGaussian E₂ +
        Real.sqrt (Δ * Real.log m) := by
  have ⟨b₁⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E₁)) ℝ E₁) :=
    ⟨stdOrthonormalBasis ℝ E₁⟩
  have ⟨b₂⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E₂)) ℝ E₂) :=
    ⟨stdOrthonormalBasis ℝ E₂⟩
  rw [integral_sup'_inner_stdGaussian_eq_pi_basis b₁ x,
    integral_sup'_inner_stdGaussian_eq_pi_basis b₂ y]
  refine integral_sup'_linear_pi_le_add_sqrt (fun i a ↦ ⟪x i, b₁ a⟫_ℝ)
    (fun i a ↦ ⟪y i, b₂ a⟫_ℝ) hΔ fun i j ↦ ?_
  simp_rw [← inner_sub_left, b₁.sum_sq_inner_left, b₂.sum_sq_inner_left]
  exact hcomp i j

/-- **Two-sided covariance-perturbation bound for expected Gaussian maxima (`stdGaussian`).** If
$\bigl|\|x_i - x_j\|^2 - \|y_i - y_j\|^2\bigr| \le \Delta$ ($\Delta \ge 0$) for all
$i, j \in \mathrm{Fin}\,m$, then
$\bigl|\mathbb{E}[\max_i \langle x_i, g \rangle] - \mathbb{E}[\max_i \langle y_i, h \rangle]\bigr|
\le \sqrt{\Delta \log m}$. -/
theorem abs_sub_integral_sup'_inner_stdGaussian_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {m : ℕ} [NeZero m] (x : Fin m → E₁) (y : Fin m → E₂) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hpert : ∀ i j : Fin m, |‖x i - x j‖ ^ 2 - ‖y i - y j‖ ^ 2| ≤ Δ) :
    |∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫_ℝ) ∂stdGaussian E₁ -
        ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫_ℝ) ∂stdGaussian E₂| ≤
      Real.sqrt (Δ * Real.log m) := by
  have hxy := integral_sup'_inner_stdGaussian_le_add_sqrt x y hΔ fun i j ↦ by
    linarith [(abs_le.mp (hpert i j)).2]
  have hyx := integral_sup'_inner_stdGaussian_le_add_sqrt y x hΔ fun i j ↦ by
    linarith [(abs_le.mp (hpert i j)).1]
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hxy, sub_le_iff_le_add'.mpr hyx⟩

/-- Corollary of `abs_sub_integral_sup'_inner_stdGaussian_le` with $\sqrt{2 \Delta \log m}$. -/
theorem abs_sub_integral_sup'_inner_stdGaussian_le_sqrt_two {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {m : ℕ} [NeZero m] (x : Fin m → E₁) (y : Fin m → E₂) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hpert : ∀ i j : Fin m, |‖x i - x j‖ ^ 2 - ‖y i - y j‖ ^ 2| ≤ Δ) :
    |∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫_ℝ) ∂stdGaussian E₁ -
        ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫_ℝ) ∂stdGaussian E₂| ≤
      Real.sqrt (2 * Δ * Real.log m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  exact (abs_sub_integral_sup'_inner_stdGaussian_le x y hΔ hpert).trans
    (Real.sqrt_le_sqrt (by nlinarith [Real.log_nonneg hm1]))

/-! ### Comparison and perturbation for independent heterogeneous Gaussian vectors -/

private lemma integral_sup'_iIndepFun_hetero_eq {I Ω : Type*} [Fintype I] [Nonempty I]
    [DecidableEq I] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : I → Ω → ℝ} {μ : ℝ}
    {v : I → ℝ≥0} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (gaussianReal μ (v i)) P) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Y i ω) ∂P =
      μ + ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ⟪Real.sqrt (v i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ)
        ∂stdGaussian (EuclideanSpace ℝ I) := by
  let i₀ : I := Classical.arbitrary I
  have : IsProbabilityMeasure P :=
    HasLaw.isProbabilityMeasure (μ := gaussianReal μ (v i₀)) (hlaw i₀)
  have hpi := hindep.hasLaw_pi hlaw
  have hcont : Continuous (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty g) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  have haff_meas : Measurable (fun g : I → ℝ ↦ fun i : I ↦ μ + Real.sqrt (v i : ℝ) * g i) :=
    Measurable.of_eval fun i ↦ (measurable_const_add μ).comp
      ((measurable_const_mul _).comp (measurable_pi_apply i))
  have hmap_pi : (Measure.pi fun i : I ↦ gaussianReal μ (v i)) =
      (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
        (fun g i ↦ μ + Real.sqrt (v i : ℝ) * g i) := by
    simpa [← gaussianReal_eq_map_std_sqrt] using
      (Measure.pi_map_pi (μ := fun _ : I ↦ gaussianReal 0 1)
        (f := fun i : I ↦ fun x : ℝ ↦ μ + Real.sqrt (v i : ℝ) * x)
        (fun _ ↦ ((measurable_const_add μ).comp (measurable_const_mul _)).aemeasurable)).symm
  have heq1 := hpi.integral_comp hcont.aestronglyMeasurable
  change ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Y i ω) ∂P = _ at heq1
  rw [heq1, hmap_pi, integral_map haff_meas.aemeasurable hcont.aestronglyMeasurable]
  have hpt : (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ μ + Real.sqrt (v i : ℝ) * g i) =
      fun g ↦ μ + Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.sqrt (v i : ℝ) * g i :=
    funext fun g ↦ le_antisymm (Finset.sup'_le _ _ fun i hi ↦ by
        linarith [Finset.le_sup' (fun j ↦ Real.sqrt (v j : ℝ) * g j) hi]) <| by
      obtain ⟨j₀, hj₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ Real.sqrt (v j : ℝ) * g j)
      rw [heq]; exact Finset.le_sup' (fun i ↦ μ + Real.sqrt (v i : ℝ) * g i) hj₀
  have hint_scaled : Integrable (fun g : I → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.sqrt (v i : ℝ) * g i)
      (Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
    have h := integrable_sup'_inner_stdGaussian_univ
      (fun i : I ↦ Real.sqrt (v i : ℝ) • EuclideanSpace.single i (1 : ℝ))
    rw [← map_pi_eq_stdGaussian (ι := I)] at h
    have h1 := (integrable_map_measure (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun i _ ↦ continuous_const.inner continuous_id).aestronglyMeasurable
      (WithLp.measurable_toLp 2 _).aemeasurable).mp h
    exact h1.congr (ae_of_all _ fun g ↦ congrArg (Finset.univ.sup' Finset.univ_nonempty)
      (funext fun i ↦ by simp [inner_smul_left, EuclideanSpace.inner_single_left]))
  rw [hpt, integral_add (integrable_const μ) hint_scaled, integral_const, probReal_univ, one_smul]
  congr 1
  rw [← map_pi_eq_stdGaussian (ι := I), integral_map (WithLp.measurable_toLp 2 _).aemeasurable
    (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun i _ ↦ continuous_const.inner continuous_id).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun g ↦ congrArg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun i ↦ by simp [inner_smul_left, EuclideanSpace.inner_single_left]))

private lemma norm_sq_sub_sqrt_single {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ≥0)
    {i j : I} (hij : i ≠ j) :
    ‖Real.sqrt (v i : ℝ) • EuclideanSpace.single i (1 : ℝ) -
      Real.sqrt (v j : ℝ) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = (v i : ℝ) + v j := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : (∑ k : I, ‖(Real.sqrt (v i : ℝ) • EuclideanSpace.single i (1 : ℝ) -
      Real.sqrt (v j : ℝ) • EuclideanSpace.single j (1 : ℝ)) k‖ ^ 2) =
      ∑ k : I, ((if k = i then Real.sqrt (v i : ℝ) else 0) -
        (if k = j then Real.sqrt (v j : ℝ) else 0)) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [PiLp.single_apply, Real.norm_eq_abs, sq_abs]
  rw [hsum, sum_sq_ite_sub_ite hij, Real.sq_sqrt (NNReal.coe_nonneg _),
    Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- **Variance-sum comparison for independent Gaussian maxima.** Let $(Y_i)_{i \in I}$ and
$(Z_i)_{i \in I}$ be independent families with $Y_i \sim \mathcal{N}(\mu, v_{Y,i})$ and
$Z_i \sim \mathcal{N}(\mu, v_{Z,i})$. If $v_{Y,i} + v_{Y,j} \le v_{Z,i} + v_{Z,j}$ for all
$i \ne j$, then $\mathbb{E}[\max_{i \in I} Y_i] \le \mathbb{E}[\max_{i \in I} Z_i]$. -/
theorem integral_sup'_iIndepFun_gaussianReal_le_of_add_var_le {I Ω₁ Ω₂ : Type*}
    [Fintype I] [Nonempty I] {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Y : I → Ω₁ → ℝ} {Z : I → Ω₂ → ℝ} {μ : ℝ}
    {vY vZ : I → ℝ≥0} (hY_indep : iIndepFun Y P₁) (hZ_indep : iIndepFun Z P₂)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal μ (vY i)) P₁)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal μ (vZ i)) P₂)
    (hvar : ∀ i j : I, i ≠ j → vY i + vY j ≤ vZ i + vZ j) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Y i ω) ∂P₁ ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Z i ω) ∂P₂ := by
  classical
  rw [integral_sup'_iIndepFun_hetero_eq hY_indep hY_law,
    integral_sup'_iIndepFun_hetero_eq hZ_indep hZ_law]
  set m : ℕ := Fintype.card I
  let _ : NeZero m := ⟨Fintype.card_pos.ne'⟩
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  have hsf := sudakov_fernique_le
    (fun k : Fin m ↦ Real.sqrt (vY (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ))
    (fun k : Fin m ↦ Real.sqrt (vZ (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ)) fun k l ↦ by
      by_cases hkl : k = l
      · subst hkl; simp
      · exact (abs_le_of_sq_le_sq' (by
          rw [norm_sq_sub_sqrt_single vY (e.injective.ne hkl),
            norm_sq_sub_sqrt_single vZ (e.injective.ne hkl)]
          exact_mod_cast hvar (e k) (e l) (e.injective.ne hkl)) (norm_nonneg _)).2
  have hreY : ∀ g : EuclideanSpace ℝ I,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦
        ⟪Real.sqrt (vY (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ), g⟫_ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        ⟪Real.sqrt (vY i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ := fun g ↦
    sup'_comp_equiv e fun i ↦ ⟪Real.sqrt (vY i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ
  have hreZ : ∀ g : EuclideanSpace ℝ I,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦
        ⟪Real.sqrt (vZ (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ), g⟫_ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        ⟪Real.sqrt (vZ i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ := fun g ↦
    sup'_comp_equiv e fun i ↦ ⟪Real.sqrt (vZ i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ
  simp_rw [hreY, hreZ] at hsf
  exact add_le_add le_rfl hsf

/-- **Variance-perturbation bound for independent Gaussian maxima.** Let $(Y_i)_{i \in I}$ and
$(Z_i)_{i \in I}$ be independent families with $Y_i \sim \mathcal{N}(\mu, v_{Y,i})$ and
$Z_i \sim \mathcal{N}(\mu, v_{Z,i})$. If
$\bigl|(v_{Z,i} + v_{Z,j}) - (v_{Y,i} + v_{Y,j})\bigr| \le \Delta$ ($\Delta \ge 0$) for all
$i \ne j$, then
$\bigl|\mathbb{E}[\max_{i \in I} Z_i] - \mathbb{E}[\max_{i \in I} Y_i]\bigr| \le
\sqrt{\Delta \log |I|}$. -/
theorem abs_sub_integral_sup'_iIndepFun_gaussianReal_le {I Ω₁ Ω₂ : Type*}
    [Fintype I] [Nonempty I] {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Y : I → Ω₁ → ℝ} {Z : I → Ω₂ → ℝ} {μ : ℝ}
    {vY vZ : I → ℝ≥0} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hY_indep : iIndepFun Y P₁) (hZ_indep : iIndepFun Z P₂)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal μ (vY i)) P₁)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal μ (vZ i)) P₂)
    (hpert : ∀ i j : I, i ≠ j → |(vZ i : ℝ) + vZ j - ((vY i : ℝ) + vY j)| ≤ Δ) :
    |∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Z i ω) ∂P₂ -
        ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Y i ω) ∂P₁| ≤
      Real.sqrt (Δ * Real.log (Fintype.card I)) := by
  classical
  rw [integral_sup'_iIndepFun_hetero_eq hZ_indep hZ_law,
    integral_sup'_iIndepFun_hetero_eq hY_indep hY_law, add_sub_add_left_eq_sub]
  set m : ℕ := Fintype.card I
  let _ : NeZero m := ⟨Fintype.card_pos.ne'⟩
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  have hbd := abs_sub_integral_sup'_inner_stdGaussian_le
    (fun k : Fin m ↦ Real.sqrt (vZ (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ))
    (fun k : Fin m ↦ Real.sqrt (vY (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ)) hΔ
    fun k l ↦ by
      by_cases hkl : k = l
      · subst hkl; simpa using hΔ
      · rw [norm_sq_sub_sqrt_single vZ (e.injective.ne hkl),
          norm_sq_sub_sqrt_single vY (e.injective.ne hkl)]
        exact hpert (e k) (e l) (e.injective.ne hkl)
  have hreY : ∀ g : EuclideanSpace ℝ I,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦
        ⟪Real.sqrt (vY (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ), g⟫_ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        ⟪Real.sqrt (vY i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ := fun g ↦
    sup'_comp_equiv e fun i ↦ ⟪Real.sqrt (vY i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ
  have hreZ : ∀ g : EuclideanSpace ℝ I,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦
        ⟪Real.sqrt (vZ (e k) : ℝ) • EuclideanSpace.single (e k) (1 : ℝ), g⟫_ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        ⟪Real.sqrt (vZ i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ := fun g ↦
    sup'_comp_equiv e fun i ↦ ⟪Real.sqrt (vZ i : ℝ) • EuclideanSpace.single i (1 : ℝ), g⟫_ℝ
  simp_rw [hreY, hreZ] at hbd
  exact hbd

/-- Corollary of `abs_sub_integral_sup'_iIndepFun_gaussianReal_le` with
$\sqrt{2 \Delta \log |I|}$. -/
theorem abs_sub_integral_sup'_iIndepFun_gaussianReal_le_sqrt_two {I Ω₁ Ω₂ : Type*}
    [Fintype I] [Nonempty I] {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Y : I → Ω₁ → ℝ} {Z : I → Ω₂ → ℝ} {μ : ℝ}
    {vY vZ : I → ℝ≥0} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hY_indep : iIndepFun Y P₁) (hZ_indep : iIndepFun Z P₂)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal μ (vY i)) P₁)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal μ (vZ i)) P₂)
    (hpert : ∀ i j : I, i ≠ j → |(vZ i : ℝ) + vZ j - ((vY i : ℝ) + vY j)| ≤ Δ) :
    |∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Z i ω) ∂P₂ -
        ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Y i ω) ∂P₁| ≤
      Real.sqrt (2 * Δ * Real.log (Fintype.card I)) := by
  have hI1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  exact (abs_sub_integral_sup'_iIndepFun_gaussianReal_le hΔ hY_indep hZ_indep hY_law hZ_law
    hpert).trans (Real.sqrt_le_sqrt (by nlinarith [Real.log_nonneg hI1]))

end ProbabilityTheory

end
