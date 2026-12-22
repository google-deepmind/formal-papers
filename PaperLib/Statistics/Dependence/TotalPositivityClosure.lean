module

public import PaperLib.Statistics.Dependence.AhlswedeDaykin
public import PaperLib.Statistics.Dependence.TotalPositivity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Closure Properties of Multivariate Total Positivity of Order Two ($\mathrm{MTP}_2$)

Closure theorems for $\mathrm{MTP}_2$ and pairwise $\mathrm{TP}_2$ derived from the continuous
Ahlswede–Daykin four-functions inequality (`PaperLib.Statistics.Dependence.AhlswedeDaykin`):

* `ProbabilityTheory.IsMultivariateTP2.lintegral_drop`,
  `ProbabilityTheory.IsMultivariateTP2.integral_drop`: coordinate marginalization preserves
  $\mathrm{MTP}_2$ with respect to any $\sigma$-finite measure on $\mathbb{R}$.
* `ProbabilityTheory.IsMultivariateTP2.jointSurvival_pi`: upper-orthant joint survival function
  $x \mapsto \int_{\prod_i (x_i, \infty)} f(z)\,dz$ of an integrable nonnegative $\mathrm{MTP}_2$
  density is $\mathrm{MTP}_2$.
* `ProbabilityTheory.isMultivariateTP2_append_mul`, `ProbabilityTheory.isPairwiseTP2_append_mul`:
  independent concatenation of nonnegative $\mathrm{MTP}_2$ / pairwise $\mathrm{TP}_2$ functions.
* `ProbabilityTheory.IsMultivariateTP2.kernelMixture`,
  `ProbabilityTheory.IsPairwiseTP2.kernelMixture`: conditional-independence mixtures
  $\int \prod_i q_i(x_i, y)\,d\nu(y)$ of measurable bivariate $\mathrm{TP}_2$ kernels are
  $\mathrm{MTP}_2$ and pairwise $\mathrm{TP}_2$.

## References

* Enrique de Amo, José Juan Quesada-Molina, Manuel Úbeda-Flores, *Total positivity and
  dependence of order statistics*, arXiv:2501.08939 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal

section ClosureTheorems

/-- **Marginalization closure (`ℝ≥0∞` form)**: integrating out coordinate $i \in \mathrm{Fin}(d+1)$
of a measurable $\mathrm{MTP}_2$ density against a $\sigma$-finite measure $\nu$ on $\mathbb{R}$
preserves the $\mathrm{MTP}_2$ inequality. -/
theorem IsMultivariateTP2.lintegral_drop {d : ℕ} (i : Fin (d + 1)) (ν : Measure ℝ) [SigmaFinite ν]
    {f : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hf_meas : Measurable f)
    (hf : ∀ x y : Fin (d + 1) → ℝ, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)) :
    ∀ x' y' : Fin d → ℝ,
      (∫⁻ t, f (i.insertNth t x') ∂ν) * (∫⁻ t, f (i.insertNth t y') ∂ν) ≤
        (∫⁻ t, f (i.insertNth t (x' ⊔ y')) ∂ν) * (∫⁻ t, f (i.insertNth t (x' ⊓ y')) ∂ν) := by
  intro x' y'
  have hm (z' : Fin d → ℝ) : Measurable fun t : ℝ ↦ f (i.insertNth t z') := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i
    exact (hf_meas.comp e.symm.measurable).comp (measurable_id.prodMk measurable_const)
  refine lintegral_mul_le_of_four_functions_one ν (hm x') (hm y') (hm (x' ⊔ y')) (hm (x' ⊓ y')) ?_
  intro s t
  have hsup : (i.insertNth s x' : Fin (d + 1) → ℝ) ⊔ i.insertNth t y' =
      i.insertNth (max s t) (x' ⊔ y') := by
    ext k; refine Fin.succAboveCases i ?_ ?_ k <;> simp
  have hinf : (i.insertNth s x' : Fin (d + 1) → ℝ) ⊓ i.insertNth t y' =
      i.insertNth (min s t) (x' ⊓ y') := by
    ext k; refine Fin.succAboveCases i ?_ ?_ k <;> simp
  rw [← hsup, ← hinf]; exact hf (i.insertNth s x') (i.insertNth t y')

/-- **Marginalization closure (`ℝ` Bochner integral form)**: integrating out coordinate
$i \in \mathrm{Fin}(d+1)$ of a nonnegative measurable $\mathrm{MTP}_2$ density against a
$\sigma$-finite measure $\nu$ on $\mathbb{R}$ preserves $\mathrm{MTP}_2$. -/
theorem IsMultivariateTP2.integral_drop {d : ℕ} (i : Fin (d + 1)) (ν : Measure ℝ) [SigmaFinite ν]
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : IsMultivariateTP2 f)
    (hf_int : ∀ x' : Fin d → ℝ, Integrable (fun t ↦ f (i.insertNth t x')) ν) :
    IsMultivariateTP2 (fun x' : Fin d → ℝ ↦ ∫ t, f (i.insertNth t x') ∂ν) := by
  intro x' y'
  let F : (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp hf_meas
  have hF_mtp2 : ∀ x y : Fin (d + 1) → ℝ, F x * F y ≤ F (x ⊔ y) * F (x ⊓ y) := by
    intro x y; dsimp [F]
    rw [← ENNReal.ofReal_mul (hf_nonneg x), ← ENNReal.ofReal_mul (hf_nonneg (x ⊔ y))]
    exact ENNReal.ofReal_le_ofReal (hf x y)
  have hdrop := IsMultivariateTP2.lintegral_drop i ν hF_meas hF_mtp2 x' y'
  have heq (z' : Fin d → ℝ) :
      ENNReal.ofReal (∫ t, f (i.insertNth t z') ∂ν) = ∫⁻ t, F (i.insertNth t z') ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hf_int z')
      (Filter.Eventually.of_forall fun _ ↦ hf_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (integral_nonneg fun _ ↦ hf_nonneg _) (integral_nonneg fun _ ↦ hf_nonneg _)),
    ENNReal.ofReal_mul (integral_nonneg fun _ ↦ hf_nonneg _),
    ENNReal.ofReal_mul (integral_nonneg fun _ ↦ hf_nonneg _),
    heq x', heq y', heq (x' ⊔ y'), heq (x' ⊓ y')]
  exact hdrop

/-- **Joint upper-orthant survival closure**: for any nonnegative, measurable, integrable
$\mathrm{MTP}_2$ density $f : \mathbb{R}^d \to \mathbb{R}$, the upper-orthant survival function
$x \mapsto \int_{\{z \mid \forall i,\, x_i < z_i\}} f(z) \, dz$ is $\mathrm{MTP}_2$. -/
theorem IsMultivariateTP2.jointSurvival_pi {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf : IsMultivariateTP2 f) (hf_int : Integrable f volume) :
    IsMultivariateTP2 (fun x : Fin d → ℝ ↦ ∫ z in Set.pi univ fun i ↦ Ioi (x i), f z) := by
  intro x y
  dsimp only
  let U : (Fin d → ℝ) → Set (Fin d → ℝ) := fun w ↦ Set.pi univ fun i ↦ Ioi (w i)
  have hU_meas (w : Fin d → ℝ) : MeasurableSet (U w) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  let F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞ := fun w ↦
    (U w).indicator (fun z ↦ ENNReal.ofReal (f z))
  have hF_meas (w : Fin d → ℝ) : Measurable (F w) :=
    (ENNReal.measurable_ofReal.comp hf_meas).indicator (hU_meas w)
  have hF_four : ∀ z w : Fin d → ℝ, F x z * F y w ≤ F (x ⊔ y) (z ⊔ w) * F (x ⊓ y) (z ⊓ w) := by
    intro z w
    by_cases hz : z ∈ U x
    · by_cases hw : w ∈ U y
      · have hsup : z ⊔ w ∈ U (x ⊔ y) := by
          simp only [U, mem_univ_pi, mem_Ioi, Pi.sup_apply] at hz hw ⊢
          intro i; exact max_lt_max (hz i) (hw i)
        have hinf : z ⊓ w ∈ U (x ⊓ y) := by
          simp only [U, mem_univ_pi, mem_Ioi, Pi.inf_apply] at hz hw ⊢
          intro i; exact min_lt_min (hz i) (hw i)
        dsimp [F]
        rw [indicator_of_mem hz, indicator_of_mem hw, indicator_of_mem hsup, indicator_of_mem hinf,
          ← ENNReal.ofReal_mul (hf_nonneg z), ← ENNReal.ofReal_mul (hf_nonneg (z ⊔ w))]
        exact ENNReal.ofReal_le_ofReal (hf z w)
      · dsimp [F]; rw [indicator_of_notMem hw, mul_zero]; exact zero_le
    · dsimp [F]; rw [indicator_of_notMem hz, zero_mul]; exact zero_le
  have hpi := lintegral_pi_mul_le_of_four_functions (fun _ : Fin d ↦ (volume : Measure ℝ))
    (hF_meas x) (hF_meas y) (hF_meas (x ⊔ y)) (hF_meas (x ⊓ y)) hF_four
  have hvol :
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) = (volume : Measure (Fin d → ℝ)) :=
    rfl
  rw [hvol] at hpi
  have heq (w : Fin d → ℝ) :
      ENNReal.ofReal (∫ z in U w, f z) = ∫⁻ z, F w z ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ hf_nonneg _), ← lintegral_indicator (hU_meas w)]
  rw [← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (setIntegral_nonneg (hU_meas (x ⊔ y)) fun _ _ ↦ hf_nonneg _)
      (setIntegral_nonneg (hU_meas (x ⊓ y)) fun _ _ ↦ hf_nonneg _)),
    ENNReal.ofReal_mul (setIntegral_nonneg (hU_meas x) fun _ _ ↦ hf_nonneg _),
    ENNReal.ofReal_mul (setIntegral_nonneg (hU_meas (x ⊔ y)) fun _ _ ↦ hf_nonneg _),
    heq x, heq y, heq (x ⊔ y), heq (x ⊓ y)]
  exact hpi

/-- **Independent concatenation closure for $\mathrm{MTP}_2$**: the product of two nonnegative
$\mathrm{MTP}_2$ functions on disjoint blocks of coordinates `Fin d₁` and `Fin d₂` is
$\mathrm{MTP}_2$ on `Fin (d₁ + d₂)`. -/
theorem isMultivariateTP2_append_mul {d₁ d₂ : ℕ} {α : Type*} [LinearOrder α]
    {f : (Fin d₁ → α) → ℝ} {g : (Fin d₂ → α) → ℝ}
    (hf : IsMultivariateTP2 f) (hg : IsMultivariateTP2 g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    IsMultivariateTP2 (fun z : Fin (d₁ + d₂) → α ↦
      f (fun i ↦ z (Fin.castAdd d₂ i)) * g (fun j ↦ z (Fin.natAdd d₁ j))) := by
  have hf' : IsMultivariateTP2 (fun z : Fin (d₁ + d₂) → α ↦ f (fun i ↦ z (Fin.castAdd d₂ i))) :=
    fun z₁ z₂ ↦ hf (fun i ↦ z₁ (Fin.castAdd d₂ i)) (fun i ↦ z₂ (Fin.castAdd d₂ i))
  have hg' : IsMultivariateTP2 (fun z : Fin (d₁ + d₂) → α ↦ g (fun j ↦ z (Fin.natAdd d₁ j))) :=
    fun z₁ z₂ ↦ hg (fun j ↦ z₁ (Fin.natAdd d₁ j)) (fun j ↦ z₂ (Fin.natAdd d₁ j))
  exact hf'.mul hg' (fun _ ↦ hf₀ _) (fun _ ↦ hg₀ _)

/-- **Independent concatenation closure for pairwise $\mathrm{TP}_2$**: the product of two
nonnegative pairwise $\mathrm{TP}_2$ functions on disjoint blocks of coordinates `Fin d₁` and
`Fin d₂` is pairwise $\mathrm{TP}_2$ on `Fin (d₁ + d₂)`. -/
theorem isPairwiseTP2_append_mul {d₁ d₂ : ℕ} {α : Type*} [LinearOrder α]
    {f : (Fin d₁ → α) → ℝ} {g : (Fin d₂ → α) → ℝ}
    (hf : IsPairwiseTP2 f) (hg : IsPairwiseTP2 g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    IsPairwiseTP2 (fun z : Fin (d₁ + d₂) → α ↦
      f (fun i ↦ z (Fin.castAdd d₂ i)) * g (fun j ↦ z (Fin.natAdd d₁ j))) := by
  let hsum : (Fin d₁ ⊕ Fin d₂ → α) → ℝ :=
    fun w ↦ f (fun i ↦ w (.inl i)) * g (fun j ↦ w (.inr j))
  have hsum_pw : IsPairwiseTP2 hsum := by
    intro i j hij w u u' v v' hu hv
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · have hij' : i₁ ≠ j₁ := fun h ↦ hij (congrArg Sum.inl h)
      have h1 := hf i₁ j₁ hij' (fun k ↦ w (.inl k)) hu hv
      have h2 := hg₀ (fun k ↦ w (.inr k))
      have hupd (a b : α) :
          Function.update (Function.update (fun k ↦ w (.inl k)) i₁ a) j₁ b =
            fun k ↦ if k = j₁ then b else if k = i₁ then a else w (.inl k) := by
        ext k; simp [Function.update_apply]
      rw [hupd u' v, hupd u v', hupd u v, hupd u' v'] at h1
      dsimp [hsum]
      simp only [Function.update_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      nlinarith [sq_nonneg (g (fun k ↦ w (.inr k)))]
    · dsimp [hsum]
      simp only [Function.update_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact le_of_eq (by ring)
    · dsimp [hsum]
      simp only [Function.update_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact le_of_eq (by ring)
    · have hij' : i₂ ≠ j₂ := fun h ↦ hij (congrArg Sum.inr h)
      have h1 := hg i₂ j₂ hij' (fun k ↦ w (.inr k)) hu hv
      have h2 := hf₀ (fun k ↦ w (.inl k))
      have hupd (a b : α) :
          Function.update (Function.update (fun k ↦ w (.inr k)) i₂ a) j₂ b =
            fun k ↦ if k = j₂ then b else if k = i₂ then a else w (.inr k) := by
        ext k; simp [Function.update_apply]
      rw [hupd u' v, hupd u v', hupd u v, hupd u' v'] at h1
      dsimp [hsum]
      simp only [Function.update_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      nlinarith [sq_nonneg (f (fun k ↦ w (.inl k)))]
  convert hsum_pw.comp_equiv finSumFinEquiv.symm using 2 with z
  simp [hsum, finSumFinEquiv]

/-- **Conditional-independence $\mathrm{TP}_2$ mixture closure ($\mathrm{MTP}_2$)**: if
$q_0, \dots, q_{d-1} : \mathbb{R} \times \mathbb{R} \to [0, \infty)$ are Borel-measurable
bivariate $\mathrm{TP}_2$ kernels and $\nu$ is a $\sigma$-finite mixing measure on $\mathbb{R}$
such that $y \mapsto \prod_{i=0}^{d-1} q_i(x_i, y)$ is $\nu$-integrable for every
$x \in \mathbb{R}^d$, then the mixture density $x \mapsto \int_{\mathbb{R}} \prod_{i=0}^{d-1}
q_i(x_i, y) \, d\nu(y)$ is $\mathrm{MTP}_2$. -/
theorem IsMultivariateTP2.kernelMixture {d : ℕ} {q : Fin d → ℝ → ℝ → ℝ}
    (hq_nonneg : ∀ i u y, 0 ≤ q i u y)
    (hq_meas : ∀ i, Measurable (Function.uncurry (q i)))
    (hq_tp2 : ∀ i, IsTotallyPositiveTwo (q i))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hq_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, q i (x i) y) ν) :
    IsMultivariateTP2 (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, q i (x i) y) ∂ν) := by
  intro x x'
  dsimp only
  let F : (Fin d → ℝ) → ℝ → ℝ≥0∞ := fun w y ↦ ENNReal.ofReal (∏ i, q i (w i) y)
  have hF_meas (w : Fin d → ℝ) : Measurable (F w) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦ ?_)
    exact (hq_meas i).comp (measurable_const.prodMk measurable_id)
  have hF_four : ∀ y y' : ℝ,
      F x y * F x' y' ≤ F (x ⊔ x') (max y y') * F (x ⊓ x') (min y y') := by
    intro y y'
    dsimp [F]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hq_nonneg i (x i) y),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hq_nonneg i (max (x i) (x' i)) (max y y'))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (hq_nonneg i (x i) y) (hq_nonneg i (x' i) y'))
      fun i _ ↦ ?_
    rcases le_total (x i) (x' i) with hx | hx <;> rcases le_total y y' with hy | hy
    · simp [sup_eq_right.mpr hx, inf_eq_left.mpr hx, max_eq_right hy, min_eq_left hy, mul_comm]
    · simp only [sup_eq_right.mpr hx, inf_eq_left.mpr hx, max_eq_left hy, min_eq_right hy]
      simpa only [mul_comm (q i (x i) y)] using hq_tp2 i hx hy
    · simp only [sup_eq_left.mpr hx, inf_eq_right.mpr hx, max_eq_right hy, min_eq_left hy]
      simpa only [mul_comm (q i (x' i) y)] using hq_tp2 i hx hy
    · simp [sup_eq_left.mpr hx, inf_eq_right.mpr hx, max_eq_left hy, min_eq_right hy]
  have h1d := lintegral_mul_le_of_four_functions_one ν
    (hF_meas x) (hF_meas x') (hF_meas (x ⊔ x')) (hF_meas (x ⊓ x')) hF_four
  have heq (w : Fin d → ℝ) :
      ENNReal.ofReal (∫ y, (∏ i, q i (w i) y) ∂ν) = ∫⁻ y, F w y ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hq_int w)
      (Filter.Eventually.of_forall fun y ↦ Finset.prod_nonneg fun i _ ↦ hq_nonneg i (w i) y)
  have hint_nn (w : Fin d → ℝ) : 0 ≤ ∫ y, (∏ i, q i (w i) y) ∂ν :=
    integral_nonneg fun y ↦ Finset.prod_nonneg fun i _ ↦ hq_nonneg i (w i) y
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hint_nn (x ⊔ x')) (hint_nn (x ⊓ x'))),
    ENNReal.ofReal_mul (hint_nn x), ENNReal.ofReal_mul (hint_nn (x ⊔ x')),
    heq x, heq x', heq (x ⊔ x'), heq (x ⊓ x')]
  exact h1d

/-- **Conditional-independence $\mathrm{TP}_2$ mixture closure (pairwise $\mathrm{TP}_2$)**: under
the hypotheses of `IsMultivariateTP2.kernelMixture`, the mixture density
$x \mapsto \int_{\mathbb{R}} \prod_{i=0}^{d-1} q_i(x_i, y) \, d\nu(y)$ is pairwise
$\mathrm{TP}_2$. -/
theorem IsPairwiseTP2.kernelMixture {d : ℕ} {q : Fin d → ℝ → ℝ → ℝ}
    (hq_nonneg : ∀ i u y, 0 ≤ q i u y)
    (hq_meas : ∀ i, Measurable (Function.uncurry (q i)))
    (hq_tp2 : ∀ i, IsTotallyPositiveTwo (q i))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hq_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, q i (x i) y) ν) :
    IsPairwiseTP2 (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, q i (x i) y) ∂ν) :=
  (IsMultivariateTP2.kernelMixture hq_nonneg hq_meas hq_tp2 ν hq_int).isPairwiseTP2

end ClosureTheorems

end ProbabilityTheory
