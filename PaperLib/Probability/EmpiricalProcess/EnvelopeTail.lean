module

public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.Concentration.BoundedMomentsMGF

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.McDiarmid.Basic

/-!
# Enveloped Empirical Processes: Efron--Stein Variance and Lederer--van de Geer Tails

Variance bounds, Chebyshev concentration, one-sided symmetrization under $L^1$ envelopes, and
Lederer--van de Geer polynomial moment and tail inequalities for the empirical supremum excess
under $L^2$, empirical-$L^2$, and population-$L^p$ envelopes.

## Main declarations

- `ProbabilityTheory.variance_empiricalSupExcess_le_of_envelope`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_ge_add_le_of_envelope`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_le_add_ge_of_envelope`,
  `ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_envelope`: Efron--Stein variance,
  Chebyshev tails, and $L^1$-envelope symmetrization for `empiricalSupExcess`.
- `ProbabilityTheory.integral_abs_rpow_empiricalSupExcess_sub_le_of_empiricalL2`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_ge_four_mul_add_le_of_empiricalL2`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_ge_four_mul_add_le_of_memLp`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_le_four_mul_add_ge_of_memLp`:
  Lederer--van de Geer empirical-$L^2$ and population-$L^p$ polynomial moment and tail bounds.
- `ProbabilityTheory.variance_empiricalSupExcess_pair_rademacherMeasure`: two-point Rademacher
  variance example.

## References

* Ho Yun, Byeong U. Park, *Exponential concentration for geometric-median-of-means in
  non-positive curvature spaces*, arXiv:2211.17155 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Enveloped Empirical Supremum Excess, Efron--Stein Variance, and Chebyshev Tails -/

section EnvelopeEfronStein

private lemma abs_csSup_image_sub_le {ι : Type*} {S : Set ι} {u v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : BddAbove (u '' S)) (hv : BddAbove (v '' S)) (hdiff : ∀ f ∈ S, |u f - v f| ≤ c) :
    |sSup (u '' S) - sSup (v '' S)| ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  · refine abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (csSup_le (hne.image u) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸
        (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).1] : u f ≤ c + v f).trans
          (add_le_add_right (le_csSup hv ⟨f, hf, rfl⟩) c)),
       sub_le_iff_le_add.mpr (csSup_le (hne.image v) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸
        (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).2] : v f ≤ c + u f).trans
          (add_le_add_right (le_csSup hu ⟨f, hf, rfl⟩) c))⟩

private lemma integrable_of_envelope {α : Type*} [MeasurableSpace α] {P : Measure α}
    {f H : α → ℝ} (hf : Measurable f) (hH : Integrable H P) (henv : ∀ a, |f a| ≤ H a) :
    Integrable f P :=
  hH.mono' hf.aestronglyMeasurable (Eventually.of_forall fun a ↦
    (Real.norm_eq_abs (f a)).trans_le (henv a))

private lemma abs_empiricalExpectation_le_of_envelope {α κ : Type*} [Fintype κ] (x : κ → α)
    {f H : α → ℝ} (henv : ∀ a, |f a| ≤ H a) :
    |empiricalExpectation x f| ≤ empiricalExpectation x H := by
  rw [empiricalExpectation_def, empiricalExpectation_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ henv (x i)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma abs_empiricalExpectation_sub_integral_le_of_envelope {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] (P : Measure α) (x : κ → α) {f H : α → ℝ}
    (hf : Measurable f) (hH : Integrable H P) (henv : ∀ a, |f a| ≤ H a) :
    |empiricalExpectation x f - ∫ a, f a ∂P| ≤ empiricalExpectation x H + ∫ a, H a ∂P := by
  have hf_int : Integrable f P := integrable_of_envelope hf hH henv
  have hint_le : |∫ a, f a ∂P| ≤ ∫ a, H a ∂P :=
    (abs_integral_le_integral_abs).trans (integral_mono hf_int.abs hH henv)
  exact (abs_sub _ _).trans
    (add_le_add (abs_empiricalExpectation_le_of_envelope x henv) hint_le)

private lemma absEmpiricalRademacherComplexity_le_of_envelope {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {H : α → ℝ} (hH_nn : ∀ a, 0 ≤ H a) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a)
    (x : κ → α) :
    absEmpiricalRademacherComplexity ℱ x ≤ empiricalExpectation x H := by
  let _ := Classical.decEq κ
  rw [absEmpiricalRademacherComplexity_def]
  have hB : 0 ≤ empiricalExpectation x H := by
    simpa only [empiricalExpectation_zero] using
      empiricalExpectation_mono (x := x) (f := (0 : α → ℝ)) fun i ↦ hH_nn (x i)
  refine Finset.expect_le Finset.univ_nonempty fun ε _ ↦ ?_
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simpa using hB
  · refine csSup_le (hne.image _) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ ?_
    dsimp only
    rw [empiricalExpectation_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, henv f hf (x i)]

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]

/-- An $L^1(P)$ envelope $H$ bounds the centered empirical evaluations over $\mathcal{F}$. -/
theorem bddAbove_empiricalSupExcess_of_envelope (P : Measure α) {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_int : Integrable H P)
    (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) (x : κ → α) :
    BddAbove ((fun f ↦ empiricalExpectation x f - ∫ a, f a ∂P) '' ℱ) :=
  ⟨empiricalExpectation x H + ∫ a, H a ∂P, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
    (abs_empiricalExpectation_sub_integral_le_of_envelope P x (hmeas f hf) hH_int (henv f hf))⟩

/-- Pointwise magnitude bound on `empiricalSupExcess` under a nonnegative $L^1(P)$ envelope. -/
theorem abs_empiricalSupExcess_le_of_envelope (P : Measure α) {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_nonneg : ∀ a, 0 ≤ H a)
    (hH_int : Integrable H P) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) (x : κ → α) :
    |empiricalSupExcess P ℱ x| ≤ empiricalExpectation x H + ∫ a, H a ∂P := by
  have hB_nn : 0 ≤ empiricalExpectation x H + ∫ a, H a ∂P := add_nonneg
    (by simpa only [empiricalExpectation_zero] using
      empiricalExpectation_mono (x := x) (f := (0 : α → ℝ)) fun i ↦ hH_nonneg (x i))
    (integral_nonneg hH_nonneg)
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simpa using hB_nn
  · have hbdd := bddAbove_empiricalSupExcess_of_envelope P hmeas hH_int henv x
    refine abs_le.mpr ⟨?_, csSup_le (Set.Nonempty.image _ ⟨f₀, hf₀⟩) fun _ ⟨f, hf, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans
        (abs_empiricalExpectation_sub_integral_le_of_envelope P x (hmeas f hf) hH_int (henv f hf))⟩
    exact (abs_le.mp (abs_empiricalExpectation_sub_integral_le_of_envelope P x (hmeas f₀ hf₀)
      hH_int (henv f₀ hf₀))).1.trans (le_empiricalSupExcess hbdd hf₀)

/-- Single-coordinate perturbation bound for `empiricalSupExcess` under an $L^1(P)$ envelope. -/
theorem abs_empiricalSupExcess_sub_le_of_envelope (P : Measure α) {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_nonneg : ∀ a, 0 ≤ H a)
    (hH_int : Integrable H P) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) {i : κ} {x x' : κ → α}
    (hxx' : ∀ l, l ≠ i → x l = x' l) :
    |empiricalSupExcess P ℱ x - empiricalSupExcess P ℱ x'| ≤
      (Fintype.card κ : ℝ)⁻¹ * (H (x i) + H (x' i)) := by
  classical
  refine abs_csSup_image_sub_le
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (add_nonneg (hH_nonneg _) (hH_nonneg _)))
    (bddAbove_empiricalSupExcess_of_envelope P hmeas hH_int henv x)
    (bddAbove_empiricalSupExcess_of_envelope P hmeas hH_int henv x') fun f hf ↦ ?_
  rw [show (empiricalExpectation x f - ∫ a, f a ∂P) - (empiricalExpectation x' f - ∫ a, f a ∂P) =
    empiricalExpectation x f - empiricalExpectation x' f by ring,
    empiricalExpectation_def, empiricalExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun l _ hli ↦ by rw [hxx' l hli, sub_self]) (by simp), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (henv f hf (x i)) (henv f hf (x' i))))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Coordinate `Function.update` perturbation bound for `empiricalSupExcess` under an envelope. -/
theorem abs_empiricalSupExcess_update_sub_le_of_envelope [DecidableEq κ] (P : Measure α)
    {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_nonneg : ∀ a, 0 ≤ H a)
    (hH_int : Integrable H P) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) (x : κ → α) (i : κ)
    (y y' : α) :
    |empiricalSupExcess P ℱ (Function.update x i y) -
        empiricalSupExcess P ℱ (Function.update x i y')| ≤
      (Fintype.card κ : ℝ)⁻¹ * (H y + H y') := by
  simpa using abs_empiricalSupExcess_sub_le_of_envelope P hmeas hH_nonneg hH_int henv
    (i := i) (x := Function.update x i y) (x' := Function.update x i y')
    (fun l hli ↦ by simp [hli])

/-- Membership of `empiricalSupExcess P ℱ` in $L^p(P^{\otimes \kappa})$ ($p \ge 1$) under an
$L^p(P)$ envelope. -/
theorem memLp_empiricalSupExcess_of_envelope (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {H : α → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hH_Lp : MemLp H p P)
    (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) :
    MemLp (empiricalSupExcess P ℱ) p (Measure.pi fun _ : κ ↦ P) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [show empiricalSupExcess P (∅ : Set (α → ℝ)) = (0 : (κ → α) → ℝ) from
      funext (empiricalSupExcess_empty P)]
  · have hH_nn : ∀ a, 0 ≤ H a := fun a ↦ (abs_nonneg (f₀ a)).trans (henv f₀ hf₀ a)
    have hH_int : Integrable H P := hH_Lp.integrable hp
    have hmaj : MemLp (fun x : κ → α ↦ empiricalExpectation x H + ∫ a, H a ∂P) p
        (Measure.pi fun _ : κ ↦ P) :=
      (memLp_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hH_Lp).add (memLp_const _)
    exact hmaj.mono' (measurable_empiricalSupExcess P hcount hmeas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_empiricalSupExcess_le_of_envelope P hmeas hH_nn hH_int henv x))

/-- Integrability of `empiricalSupExcess P ℱ` on $P^{\otimes \kappa}$ under an $L^1(P)$ envelope. -/
theorem integrable_empiricalSupExcess_of_envelope (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {H : α → ℝ} (hH_int : Integrable H P) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) :
    Integrable (empiricalSupExcess P ℱ) (Measure.pi fun _ : κ ↦ P) :=
  memLp_one_iff_integrable.mp (memLp_empiricalSupExcess_of_envelope P hcount hmeas le_rfl
    (memLp_one_iff_integrable.mpr hH_int) henv)

/-- Nonnegativity of $\mathbb{E}[Z]$ for `empiricalSupExcess` under an $L^1(P)$ envelope. -/
theorem integral_empiricalSupExcess_nonneg [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {H : α → ℝ} (hH_int : Integrable H P) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) :
    0 ≤ ∫ x : κ → α, empiricalSupExcess P ℱ x ∂Measure.pi (fun _ : κ ↦ P) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  · have hf₀_int : Integrable f₀ P := integrable_of_envelope (hmeas f₀ hf₀) hH_int (henv f₀ hf₀)
    have hlow_int : Integrable (fun x : κ → α ↦ empiricalExpectation x f₀ - ∫ a, f₀ a ∂P)
        (Measure.pi fun _ : κ ↦ P) :=
      (integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hf₀_int).sub
        (integrable_const _)
    have hmean0 : ∫ x : κ → α, (empiricalExpectation x f₀ - ∫ a, f₀ a ∂P)
        ∂Measure.pi (fun _ : κ ↦ P) = 0 := by
      rw [integral_sub (integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hf₀_int) (integrable_const _),
        integral_empiricalExpectation_pi hf₀_int, integral_const, probReal_univ, one_smul, sub_self]
    exact hmean0.symm.trans_le (integral_mono hlow_int
      (integrable_empiricalSupExcess_of_envelope P hcount hmeas hH_int henv) fun x ↦
        le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_envelope P hmeas hH_int henv x) hf₀)

/-- Product integrability of `empiricalRademacherComplexity` under an $L^1(P)$ envelope. -/
theorem integrable_empiricalRademacherComplexity_of_envelope (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_int : Integrable H P)
    (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) :
    Integrable (empiricalRademacherComplexity ℱ) (Measure.pi fun _ : κ ↦ P) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [show (empiricalRademacherComplexity (∅ : Set (α → ℝ)) : (κ → α) → ℝ) = 0 from
      funext empiricalRademacherComplexity_empty]
  · have hH_nn : ∀ a, 0 ≤ H a := fun a ↦ (abs_nonneg (f₀ a)).trans (henv f₀ hf₀ a)
    have hmaj : Integrable (fun x : κ → α ↦ empiricalExpectation x H)
        (Measure.pi fun _ : κ ↦ P) :=
      integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hH_int
    refine hmaj.mono' (measurable_empiricalRademacherComplexity hcount hmeas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hb_x : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C := by
      rcases isEmpty_or_nonempty κ with hκ | hκ
      · exact ⟨0, fun _ _ i ↦ hκ.elim i⟩
      · exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun j ↦ H (x j)), fun f hf i ↦
          (henv f hf (x i)).trans (Finset.le_sup' (fun j ↦ H (x j)) (Finset.mem_univ i))⟩
    exact (Real.norm_of_nonneg (empiricalRademacherComplexity_nonneg hb_x)).trans_le
      ((empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hb_x).trans
        (absEmpiricalRademacherComplexity_le_of_envelope hH_nn henv x))

/-- **One-sided symmetrization under an $L^1(P)$ envelope**:
$\mathbb{E}[\sup_{f \in \mathcal{F}} (\hat{P}_X f - P f)] \le
2\,\mathfrak{R}_{\kappa, P}(\mathcal{F})$. -/
theorem integral_empiricalSupExcess_le_two_mul_of_envelope [Nonempty κ] (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_int : Integrable H P)
    (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) :
    ∫ x : κ → α, empiricalSupExcess P ℱ x ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * populationRademacherComplexity κ P ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  classical
  obtain ⟨g, rfl⟩ := hcount.exists_eq_range hne
  have hH_nn : ∀ a, 0 ≤ H a := fun a ↦ (abs_nonneg (g 0 a)).trans (henv (g 0) ⟨0, rfl⟩ a)
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let S : ℕ → Finset (α → ℝ) := fun m ↦ (Finset.range (m + 1)).image g
  have hS_ne : ∀ m, (S m).Nonempty := fun _ ↦ Finset.nonempty_range_add_one.image g
  have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ range g := fun _ _ hf ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hf; hk ▸ mem_range_self k
  have hmS (m) : ∀ f ∈ S m, Measurable f := fun f hf ↦ hmeas f (hS_sub m hf)
  have hiS (m) : ∀ f ∈ S m, Integrable f P := fun f hf ↦
    integrable_of_envelope (hmS m f hf) hH_int (henv f (hS_sub m hf))
  have hint_rad := integrable_empiricalRademacherComplexity_of_envelope (κ := κ) P hcount hmeas
    hH_int henv
  have hstep : ∀ m : ℕ, ∫ x, empiricalSupExcess P (S m : Set (α → ℝ)) x ∂μ_n ≤
      2 * populationRademacherComplexity κ P (range g) := fun m ↦ by
    refine (integral_empiricalSupExcess_finset_le P (hS_ne m) (hmS m) (hiS m)).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [populationRademacherComplexity_def, populationRademacherComplexity_def]
    refine integral_mono (integrable_empiricalRademacherComplexity_finset P (hmS m) (hiS m))
      hint_rad fun x ↦ empiricalRademacherComplexity_mono (hS_sub m)
        ⟨Finset.univ.sup' Finset.univ_nonempty (fun j ↦ H (x j)), fun f hf i ↦
          (henv f hf (x i)).trans (Finset.le_sup' (fun j ↦ H (x j)) (Finset.mem_univ i))⟩
  have hmaj : Integrable (fun x : κ → α ↦ empiricalExpectation x H + ∫ a, H a ∂P) μ_n :=
    (integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hH_int).add (integrable_const _)
  have htend : ∀ x : κ → α, Tendsto (fun m ↦ empiricalSupExcess P (S m : Set (α → ℝ)) x) atTop
      (𝓝 (empiricalSupExcess P (range g) x)) := fun x ↦ by
    let φ : (α → ℝ) → ℝ := fun f ↦ empiricalExpectation x f - ∫ a, f a ∂P
    have hbdd := bddAbove_empiricalSupExcess_of_envelope P hmeas hH_int henv x
    have hisLUB : IsLUB (range fun m : ℕ ↦ empiricalSupExcess P (S m : Set (α → ℝ)) x)
        (empiricalSupExcess P (range g) x) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨m, rfl⟩
        exact empiricalSupExcess_mono (Finset.coe_nonempty.mpr (hS_ne m)) (hS_sub m) hbdd
      · intro b hb
        refine csSup_le ((range_nonempty g).image φ) ?_
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        have hk : g k ∈ (S k : Set (α → ℝ)) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self k)))
        exact (le_empiricalSupExcess
          (bddAbove_empiricalSupExcess_of_envelope P (fun f hf ↦ hmeas f (hS_sub k hf)) hH_int
            (fun f hf ↦ henv f (hS_sub k hf)) x) hk).trans (hb ⟨k, rfl⟩)
    exact tendsto_atTop_isLUB (fun m₁ m₂ hle ↦ empiricalSupExcess_mono
      (Finset.coe_nonempty.mpr (hS_ne m₁))
      (Finset.coe_subset.mpr (Finset.image_subset_image
        (Finset.range_mono (Nat.add_le_add_right hle 1))))
      (bddAbove_empiricalSupExcess_of_envelope P (fun f hf ↦ hmeas f (hS_sub m₂ hf)) hH_int
        (fun f hf ↦ henv f (hS_sub m₂ hf)) x)) hisLUB
  have hint_lim := tendsto_integral_of_dominated_convergence
    (fun x ↦ empiricalExpectation x H + ∫ a, H a ∂P)
    (fun m ↦ (measurable_empiricalSupExcess P (Finset.countable_toSet _)
      (fun f hf ↦ hmeas f (hS_sub m hf))).aestronglyMeasurable)
    hmaj
    (fun m ↦ Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
      (abs_empiricalSupExcess_le_of_envelope P (fun f hf ↦ hmeas f (hS_sub m hf)) hH_nn hH_int
        (fun f hf ↦ henv f (hS_sub m hf)) x))
    (Eventually.of_forall htend)
  exact le_of_tendsto hint_lim (Eventually.of_forall hstep)

private lemma evariance_le_two_mul_sq_of_envelope (P : Measure α) [IsProbabilityMeasure P]
    {g H : α → ℝ} (hg_meas : Measurable g) (hH_L2 : MemLp H 2 P) {c : ℝ}
    (hdiff : ∀ y y' : α, |g y - g y'| ≤ c * (H y + H y')) :
    evariance g P ≤ ENNReal.ofReal (2 * c ^ 2 * ∫ a, H a ^ 2 ∂P) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure P
  let y₀ : α := Classical.arbitrary α
  have hg_L2 : MemLp g 2 P :=
    ((hH_L2.const_mul c).add (memLp_const (c * H y₀ + |g y₀|))).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (g y) (g y₀), hdiff y y₀])
  have hH_sq : Integrable (fun a ↦ H a ^ 2) P := hH_L2.integrable_sq
  have hprod_id := TauCeti.integral_norm_sub_sq_prod (μ := P) hg_L2
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hprod_id
  have hvar_eq := variance_eq_sub hg_L2
  simp only [Pi.pow_apply] at hvar_eq
  rw [← hvar_eq] at hprod_id
  have hmaj_int : Integrable (fun z : α × α ↦ 2 * c ^ 2 * (H z.1 ^ 2 + H z.2 ^ 2)) (P.prod P) :=
    ((hH_sq.comp_fst P).add (hH_sq.comp_snd P)).const_mul (2 * c ^ 2)
  have hsub_int : Integrable (fun z : α × α ↦ (g z.1 - g z.2) ^ 2) (P.prod P) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg_L2.integrable_norm_sub_sq_prod
  have hpt : ∀ z : α × α, (g z.1 - g z.2) ^ 2 ≤ 2 * c ^ 2 * (H z.1 ^ 2 + H z.2 ^ 2) := fun z ↦ by
    have h1 : (g z.1 - g z.2) ^ 2 ≤ (c * (H z.1 + H z.2)) ^ 2 := by
      rw [← sq_abs (g z.1 - g z.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdiff z.1 z.2) 2
    have h2 : (H z.1 + H z.2) ^ 2 ≤ 2 * (H z.1 ^ 2 + H z.2 ^ 2) := by
      nlinarith [sq_nonneg (H z.1 - H z.2)]
    exact h1.trans (by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg c)).trans_eq (by ring))
  have hint_maj : ∫ z : α × α, 2 * c ^ 2 * (H z.1 ^ 2 + H z.2 ^ 2) ∂(P.prod P) =
      4 * c ^ 2 * ∫ a, H a ^ 2 ∂P := by
    rw [integral_const_mul, integral_add (hH_sq.comp_fst P) (hH_sq.comp_snd P),
      integral_prod _ (hH_sq.comp_fst P), integral_prod_symm _ (hH_sq.comp_snd P)]
    simp [probReal_univ]; ring
  have hvar_le : Var[g; P] ≤ 2 * c ^ 2 * ∫ a, H a ^ 2 ∂P := by
    have hle := (hprod_id.symm.trans_le (integral_mono hsub_int hmaj_int hpt)).trans_eq hint_maj
    linarith
  rw [← ofReal_variance hg_L2]
  exact ENNReal.ofReal_le_ofReal hvar_le

/-- **Efron--Stein variance inequality for enveloped empirical supremum excess**:
$\mathrm{Var}_{P^{\otimes \kappa}}(Z) \le \frac{2}{|\kappa|} \int H^2\,\mathrm{d}P$. -/
theorem variance_empiricalSupExcess_le_of_envelope [Nonempty κ] (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_L2 : MemLp H 2 P)
    (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) :
    Var[empiricalSupExcess P ℱ; Measure.pi (fun _ : κ ↦ P)] ≤
      2 * (∫ a, H a ^ 2 ∂P) / (Fintype.card κ : ℝ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · rw [show empiricalSupExcess P (∅ : Set (α → ℝ)) = (0 : (κ → α) → ℝ) from
      funext (empiricalSupExcess_empty P), variance_zero]
    exact div_nonneg (mul_nonneg zero_le_two (integral_nonneg fun a ↦ sq_nonneg (H a)))
      (Nat.cast_nonneg _)
  classical
  have hH_nn : ∀ a, 0 ≤ H a := fun a ↦ (abs_nonneg (f₀ a)).trans (henv f₀ hf₀ a)
  have hH_int : Integrable H P := hH_L2.integrable one_le_two
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let Z : (κ → α) → ℝ := empiricalSupExcess P ℱ
  have hZ_meas : Measurable Z := measurable_empiricalSupExcess P hcount hmeas
  have hZ_L2 : MemLp Z 2 μ_n :=
    memLp_empiricalSupExcess_of_envelope P hcount hmeas one_le_two hH_L2 henv
  have hes := TauCeti.Probability.efronStein (fun _ : κ ↦ P) hZ_meas hZ_L2
  let c : ℝ := (Fintype.card κ : ℝ)⁻¹
  let B : ℝ := 2 * c ^ 2 * ∫ a, H a ^ 2 ∂P
  have hcoord : ∀ (i : κ) (x : κ → α),
      evariance (fun y ↦ Z (Function.update x i y)) P ≤ ENNReal.ofReal B := fun i x ↦ by
    have hm_upd : Measurable (fun y : α ↦ Function.update x i y) :=
      measurable_pi_iff.mpr fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [measurable_id']
        · simp [hji]
    exact evariance_le_two_mul_sq_of_envelope P (hZ_meas.comp hm_upd) hH_L2 fun y y' ↦
      abs_empiricalSupExcess_update_sub_le_of_envelope P hmeas hH_nn hH_int henv x i y y'
  have hev_le :
      evariance Z μ_n ≤ ENNReal.ofReal (2 * (∫ a, H a ^ 2 ∂P) / (Fintype.card κ : ℝ)) := by
    refine hes.trans ((Finset.sum_le_sum (g := fun _ : κ ↦ ENNReal.ofReal B) fun i _ ↦ ?_).trans_eq
      ?_)
    · exact (lintegral_mono fun x ↦ hcoord i x).trans_eq (by simp)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg c))
        (integral_nonneg fun a ↦ sq_nonneg (H a))
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      dsimp only [B, c]; field_simp
  rw [← ofReal_variance hZ_L2] at hev_le
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg zero_le_two
    (integral_nonneg fun a ↦ sq_nonneg (H a))) (Nat.cast_nonneg _))).mp hev_le

/-- **Chebyshev upper tail inequality** for enveloped `empiricalSupExcess`. -/
theorem measureReal_empiricalSupExcess_ge_add_le_of_envelope [Nonempty κ] (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_L2 : MemLp H 2 P)
    (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) {M ε : ℝ} (hHM : ∫ a, H a ^ 2 ∂P ≤ M ^ 2)
    (hε : 0 < ε) :
    (Measure.pi fun _ : κ ↦ P).real
      {x | ∫ y, empiricalSupExcess P ℱ y ∂Measure.pi (fun _ : κ ↦ P) + ε ≤
        empiricalSupExcess P ℱ x} ≤
      2 * M ^ 2 / ((Fintype.card κ : ℝ) * ε ^ 2) := by
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let Z : (κ → α) → ℝ := empiricalSupExcess P ℱ
  have hZ_L2 : MemLp Z 2 μ_n :=
    memLp_empiricalSupExcess_of_envelope P hcount hmeas one_le_two hH_L2 henv
  have hsub : {x | ∫ y, Z y ∂μ_n + ε ≤ Z x} ⊆ {x | ε ≤ |Z x - ∫ y, Z y ∂μ_n|} := fun x hx ↦
    (by linarith [show ∫ y, Z y ∂μ_n + ε ≤ Z x from hx] :
      ε ≤ Z x - ∫ y, Z y ∂μ_n).trans (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hZ_L2 hε
  have hreal : μ_n.real {x | ε ≤ |Z x - ∫ y, Z y ∂μ_n|} ≤ Var[Z; μ_n] / ε ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg ε)))
  have hvar := (variance_empiricalSupExcess_le_of_envelope (κ := κ) P hcount hmeas hH_L2 henv).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHM zero_le_two) (Nat.cast_nonneg _))
  exact ((measureReal_mono hsub).trans hreal).trans
    ((div_le_div_of_nonneg_right hvar (sq_nonneg ε)).trans_eq (div_div _ _ _))

private lemma measureReal_gt_integral_eq_zero_of_variance_le_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_L2 : MemLp Z 2 μ) (hvar0 : Var[Z; μ] ≤ 0) :
    μ.real {ω | ∫ y, Z y ∂μ < Z ω} = 0 := by
  have hv_eq : Var[Z; μ] = 0 := le_antisymm hvar0 (variance_nonneg _ _)
  rw [variance_eq_integral hZ_L2.aemeasurable] at hv_eq
  have hsq_int : Integrable (fun ω ↦ (Z ω - ∫ y, Z y ∂μ) ^ 2) μ :=
    (hZ_L2.sub (memLp_const _)).integrable_sq
  have hae0 : (fun ω ↦ (Z ω - ∫ y, Z y ∂μ) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hsq_int).mp hv_eq
  have hnull : μ {ω | ∫ y, Z y ∂μ < Z ω} = 0 := measure_mono_null (fun ω hω ↦ by
    have hlt : ∫ y, Z y ∂μ < Z ω := hω
    exact pow_ne_zero 2 (sub_ne_zero.mpr hlt.ne')) (ae_iff.mp hae0)
  simp [measureReal_def, hnull]

/-- **Chebyshev high-probability confidence bound** for enveloped `empiricalSupExcess`. -/
theorem measureReal_empiricalSupExcess_le_add_ge_of_envelope [Nonempty κ] (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_L2 : MemLp H 2 P)
    (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) {M Δ : ℝ} (hM : 0 ≤ M) (hHM : ∫ a, H a ^ 2 ∂P ≤ M ^ 2)
    (hΔ : 0 < Δ) :
    1 - Δ ≤ (Measure.pi fun _ : κ ↦ P).real
      {x | empiricalSupExcess P ℱ x ≤
        ∫ y, empiricalSupExcess P ℱ y ∂Measure.pi (fun _ : κ ↦ P) +
          √(2 / ((Fintype.card κ : ℝ) * Δ)) * M} := by
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let Z : (κ → α) → ℝ := empiricalSupExcess P ℱ
  let ε : ℝ := √(2 / ((Fintype.card κ : ℝ) * Δ)) * M
  have hZ_meas : Measurable Z := measurable_empiricalSupExcess P hcount hmeas
  have hmeas_set : MeasurableSet {x | Z x ≤ ∫ y, Z y ∂μ_n + ε} :=
    measurableSet_le hZ_meas measurable_const
  have hcompl : {x | Z x ≤ ∫ y, Z y ∂μ_n + ε}ᶜ = {x | ∫ y, Z y ∂μ_n + ε < Z x} := by
    ext x; simp [not_le]
  suffices htail : μ_n.real {x | ∫ y, Z y ∂μ_n + ε < Z x} ≤ Δ by
    have hprob := measureReal_compl hmeas_set (μ := μ_n)
    rw [hcompl, probReal_univ] at hprob
    change 1 - Δ ≤ μ_n.real {x | Z x ≤ ∫ y, Z y ∂μ_n + ε}
    linarith
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hε0 : ε = 0 := by simp [ε]
    rw [hε0, add_zero]
    have hZ_L2 : MemLp Z 2 μ_n :=
      memLp_empiricalSupExcess_of_envelope P hcount hmeas one_le_two hH_L2 henv
    have hvar0 : Var[Z; μ_n] ≤ 0 :=
      (variance_empiricalSupExcess_le_of_envelope P hcount hmeas hH_L2 henv).trans
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two
          (hHM.trans_eq (by ring))) (Nat.cast_nonneg _))
    rw [measureReal_gt_integral_eq_zero_of_variance_le_zero hZ_L2 hvar0]
    exact hΔ.le
  · have hn_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
    have hε_pos : 0 < ε := mul_pos (Real.sqrt_pos.mpr (by positivity)) hM_pos
    have hmono : μ_n.real {x | ∫ y, Z y ∂μ_n + ε < Z x} ≤
        μ_n.real {x | ∫ y, Z y ∂μ_n + ε ≤ Z x} :=
      measureReal_mono fun x (hx : ∫ y, Z y ∂μ_n + ε < Z x) ↦ hx.le
    refine (hmono.trans
      (measureReal_empiricalSupExcess_ge_add_le_of_envelope P hcount hmeas hH_L2 henv hHM
        hε_pos)).trans_eq ?_
    dsimp only [ε]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
    have hΔ_ne : Δ ≠ 0 := hΔ.ne'
    field_simp

end EnvelopeEfronStein

/-! ### 2. Lederer--van de Geer Moment and Polynomial Tail Inequalities -/

section LedererVanDeGeer

private def boolUnif : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_boolUnif : IsProbabilityMeasure boolUnif := by
  refine ⟨?_⟩
  simp only [boolUnif, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma measurePreserving_not_boolUnif :
    MeasurePreserving Bool.not boolUnif boolUnif := by
  refine ⟨measurable_of_countable _, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) hs]
  simp only [boolUnif, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage (measurable_of_countable _))]
  have h1 : Set.indicator s (1 : Bool → ℝ≥0∞) false =
      Set.indicator (Bool.not ⁻¹' s) 1 true := by
    by_cases h : false ∈ s <;> simp [h]
  have h2 : Set.indicator s (1 : Bool → ℝ≥0∞) true =
      Set.indicator (Bool.not ⁻¹' s) 1 false := by
    by_cases h : true ∈ s <;> simp [h]
  rw [h1, h2, add_comm]

private def swapSample {α κ : Type*} (x x' : κ → α) (σ : κ → Bool) (i : κ) : α :=
  if σ i then x i else x' i

private lemma swapSample_not {α κ : Type*} (x x' : κ → α) (σ : κ → Bool) :
    swapSample x' x (fun i ↦ !(σ i)) = swapSample x x' σ := by
  ext i; dsimp only [swapSample]; by_cases h : σ i <;> simp [h]

private lemma measurePreserving_swapPair {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (σ : κ → Bool) :
    MeasurePreserving (fun p : (κ → α) × (κ → α) ↦ (swapSample p.1 p.2 σ, swapSample p.2 p.1 σ))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f : κ → α × α → α × α := fun i ↦ if σ i then id else Prod.swap
  have mp_f : ∀ i : κ, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    cases hσ : σ i <;> simp [f, hσ, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ (fun _ ↦ P) (fun _ ↦ P)
  have heq : (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) =
      fun p : (κ → α) × (κ → α) ↦ (swapSample p.1 p.2 σ, swapSample p.2 p.1 σ) := by
    ext p i
    · change (f i (p.1 i, p.2 i)).1 = swapSample p.1 p.2 σ i
      dsimp only [f, swapSample]; cases σ i <;> rfl
    · change (f i (p.1 i, p.2 i)).2 = swapSample p.2 p.1 σ i
      dsimp only [f, swapSample]; cases σ i <;> rfl
  rw [← heq]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma empiricalExpectation_le_empiricalL2Dist {α κ : Type*} [Fintype κ] (x : κ → α)
    {H : α → ℝ} (hH_nn : ∀ a, 0 ≤ H a) :
    empiricalExpectation x H ≤ empiricalL2Dist x H 0 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  · have hpos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
    have hnn_lhs : 0 ≤ empiricalExpectation x H := by
      simpa only [empiricalExpectation_zero] using
        empiricalExpectation_mono (x := x) (f := (0 : α → ℝ)) fun i ↦ hH_nn (x i)
    rw [← Real.sqrt_sq hnn_lhs, empiricalL2Dist_def]
    refine Real.sqrt_le_sqrt ?_
    have hj := ConvexOn.map_sum_le (convexOn_pow 2)
      (t := Finset.univ) (w := fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹) (p := fun i : κ ↦ H (x i))
      (fun _ _ ↦ inv_nonneg.mpr hpos.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
      (fun i _ ↦ hH_nn (x i))
    simp only [Pi.zero_apply, sub_zero, empiricalExpectation_def]
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj

private lemma rpow_le_one_add_rpow_of_le {u l p : ℝ} (hu : 0 ≤ u) (hl0 : 0 ≤ l) (hlp : l ≤ p) :
    u ^ l ≤ 1 + u ^ p := by
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (Real.rpow_le_one hu hu1 hl0).trans (le_add_of_nonneg_right (Real.rpow_nonneg hu p))
  · exact (Real.rpow_le_rpow_of_exponent_le hu1.le hlp).trans (le_add_of_nonneg_left zero_le_one)

private lemma add_rpow_le_two_rpow_mul_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ q ≤ 2 ^ q * (max a b) ^ q :=
    (Real.rpow_le_rpow (add_nonneg ha hb) h1 hq).trans_eq
      (Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b)))
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q))
  rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (Real.rpow_nonneg hb q)
  · exact le_add_of_nonneg_left (Real.rpow_nonneg ha q)

private lemma integral_rpow_le_of_le_m {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ} (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω)
    {l p M : ℝ} (hl : 0 < l) (hlp : l ≤ p) (hM : 0 ≤ M)
    (hWp_int : Integrable (fun ω ↦ W ω ^ p) μ) (hWM : ∫ ω, W ω ^ p ∂μ ≤ M ^ p) :
    Integrable (fun ω ↦ W ω ^ l) μ ∧ ∫ ω, W ω ^ l ∂μ ≤ M ^ l := by
  have hWl_meas : Measurable (fun ω ↦ W ω ^ l) := hW_meas.pow_const l
  have hWl_int : Integrable (fun ω ↦ W ω ^ l) μ :=
    ((integrable_const (1 : ℝ)).add hWp_int).mono' hWl_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (hW_nn ω) l)).trans_le
        (rpow_le_one_add_rpow_of_le (hW_nn ω) hl.le hlp))
  refine ⟨hWl_int, ?_⟩
  have hq1 : 1 ≤ p / l := (one_le_div hl).mpr hlp
  have hq0 : 0 < p / l := lt_of_lt_of_le zero_lt_one hq1
  have hcomp : (fun ω ↦ (W ω ^ l) ^ (p / l)) = fun ω ↦ W ω ^ p := by
    ext ω; rw [← Real.rpow_mul (hW_nn ω), mul_div_cancel₀ _ hl.ne']
  have hj := ConvexOn.map_integral_le (convexOn_rpow hq1)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hW_nn ω) l) hWl_int
  have hj' : (∫ ω, W ω ^ l ∂μ) ^ (p / l) ≤ ∫ ω, W ω ^ p ∂μ := by
    have hcomp_int : Integrable ((fun x ↦ x ^ (p / l)) ∘ fun ω ↦ W ω ^ l) μ :=
      hWp_int.congr (Eventually.of_forall fun ω ↦ (congrFun hcomp ω).symm)
    simpa only [Function.comp_apply, hcomp] using hj hcomp_int
  have hle_pow : (∫ ω, W ω ^ l ∂μ) ^ (p / l) ≤ (M ^ l) ^ (p / l) :=
    hj'.trans (hWM.trans_eq (by rw [← Real.rpow_mul hM, mul_div_cancel₀ _ hl.ne']))
  have hint_nn : 0 ≤ ∫ ω, W ω ^ l ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hW_nn ω) l
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hle_pow
    (div_nonneg hl.le (hl.trans_le hlp).le)
  rwa [← Real.rpow_mul hint_nn, ← Real.rpow_mul (Real.rpow_nonneg hM l),
    div_mul_div_cancel₀ hl.ne', div_self (hl.trans_le hlp).ne', Real.rpow_one, Real.rpow_one]
    at hinv

private lemma integrable_envelope_of_empiricalL2_rpow {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {H : α → ℝ}
    (hH_meas : Measurable H) (hH_nn : ∀ a, 0 ≤ H a) {l : ℝ} (hl : 1 ≤ l)
    (hH_emp : Integrable (fun x : κ → α ↦ empiricalL2Dist x H 0 ^ l)
      (Measure.pi fun _ : κ ↦ P)) :
    Integrable H P := by
  let i₀ : κ := Classical.arbitrary κ
  have hn_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
  have hc_pos : 0 < ((√(Fintype.card κ : ℝ))⁻¹) ^ l :=
    Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)) l
  have hcoord_le : ∀ x : κ → α,
      ((√(Fintype.card κ : ℝ))⁻¹) ^ l * H (x i₀) ^ l ≤ empiricalL2Dist x H 0 ^ l := fun x ↦ by
    have h1 : (√(Fintype.card κ : ℝ))⁻¹ * H (x i₀) ≤ empiricalL2Dist x H 0 := by
      rw [← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hH_nn (x i₀))),
        empiricalL2Dist_def, empiricalExpectation_def]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
      exact mul_le_mul_of_nonneg_left
        ((by simp : H (x i₀) ^ 2 = (H (x i₀) - 0) ^ 2).trans_le
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (H (x j) - 0)) (Finset.mem_univ i₀)))
        (inv_nonneg.mpr hn_pos.le)
    calc ((√(Fintype.card κ : ℝ))⁻¹) ^ l * H (x i₀) ^ l
      _ = ((√(Fintype.card κ : ℝ))⁻¹ * H (x i₀)) ^ l :=
          (Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hH_nn _)).symm
      _ ≤ empiricalL2Dist x H 0 ^ l :=
          Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hH_nn _)) h1
            (zero_le_one.trans hl)
  have hHl_comp : Integrable (fun x : κ → α ↦ H (x i₀) ^ l) (Measure.pi fun _ : κ ↦ P) := by
    have hmul : Integrable (fun x : κ → α ↦ ((√(Fintype.card κ : ℝ))⁻¹) ^ l * H (x i₀) ^ l)
        (Measure.pi fun _ : κ ↦ P) :=
      hH_emp.mono' (((hH_meas.comp (measurable_pi_apply i₀)).pow_const l).const_mul
        _).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg
          (mul_nonneg hc_pos.le (Real.rpow_nonneg (hH_nn _) l))).trans_le (hcoord_le x))
    exact (hmul.const_mul ((((√(Fintype.card κ : ℝ))⁻¹) ^ l)⁻¹)).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [inv_mul_cancel_left₀ hc_pos.ne'])
  have hmap := (measurePreserving_eval (fun _ : κ ↦ P) i₀).map_eq
  have hHl_P : Integrable (fun a ↦ H a ^ l) P := by
    rw [← hmap]
    exact (integrable_map_measure (hH_meas.pow_const l).aestronglyMeasurable
      (measurable_pi_apply i₀).aemeasurable).mpr hHl_comp
  exact ((integrable_const (1 : ℝ)).add hHl_P).mono' hH_meas.aestronglyMeasurable
    (Eventually.of_forall fun a ↦ (Real.norm_of_nonneg (hH_nn a)).trans_le
      ((Real.rpow_one (H a)).symm.trans_le (rpow_le_one_add_rpow_of_le (hH_nn a) zero_le_one hl)))

private lemma swapSample_update_eq {α κ : Type*} (x x' : κ → α) (σ σ' : κ → Bool) {i : κ}
    (hσσ' : ∀ j, j ≠ i → σ j = σ' j) (j : κ) (hji : j ≠ i) :
    swapSample x x' σ j = swapSample x x' σ' j := by
  dsimp only [swapSample]; rw [hσσ' j hji]

private lemma integrable_swapPair_fubini {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {Z : (κ → α) → ℝ} {l : ℝ}
    (hZ_meas : Measurable Z)
    (hdiff_int : Integrable (fun p : (κ → α) × (κ → α) ↦ |Z p.1 - Z p.2| ^ l)
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))) :
    let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
    let ν_pi : Measure (κ → Bool) := Measure.pi fun _ : κ ↦ boolUnif
    let F : (κ → Bool) × ((κ → α) × (κ → α)) → ℝ := fun q ↦
      |Z (swapSample q.2.1 q.2.2 q.1) - Z (swapSample q.2.2 q.2.1 q.1)| ^ l
    Integrable F (ν_pi.prod (μ_n.prod μ_n)) ∧
      (∀ σ : κ → Bool, ∫ p, F (σ, p) ∂(μ_n.prod μ_n) =
        ∫ p, |Z p.1 - Z p.2| ^ l ∂(μ_n.prod μ_n)) := by
  intro μ_n ν_pi F
  have : IsProbabilityMeasure boolUnif := isProbabilityMeasure_boolUnif
  have hdiff_meas : Measurable (fun p : (κ → α) × (κ → α) ↦ |Z p.1 - Z p.2| ^ l) :=
    (continuous_abs.measurable.comp ((hZ_meas.comp measurable_fst).sub
      (hZ_meas.comp measurable_snd))).pow_const l
  have hF_slice_meas : ∀ σ : κ → Bool, Measurable (fun p : (κ → α) × (κ → α) ↦ F (σ, p)) :=
    fun σ ↦ hdiff_meas.comp (measurePreserving_swapPair P σ).measurable
  have hF_meas : Measurable F := fun s hs ↦ by
    have : Countable (κ → Bool) := Finite.to_countable
    have hunion : F ⁻¹' s =
        ⋃ σ : κ → Bool, ({σ} : Set (κ → Bool)) ×ˢ ((fun p ↦ F (σ, p)) ⁻¹' s) := by
      ext ⟨σ, p⟩; simp
    rw [hunion]
    exact MeasurableSet.iUnion fun σ ↦ (MeasurableSet.singleton σ).prod (hF_slice_meas σ hs)
  have hF_slice_int : ∀ σ : κ → Bool, Integrable (fun p ↦ F (σ, p)) (μ_n.prod μ_n) := fun σ ↦
    (measurePreserving_swapPair P σ).integrable_comp_of_integrable hdiff_int
  have hF_slice_eq : ∀ σ : κ → Bool,
      ∫ p, F (σ, p) ∂(μ_n.prod μ_n) = ∫ p, |Z p.1 - Z p.2| ^ l ∂(μ_n.prod μ_n) := fun σ ↦ by
    have hmp := measurePreserving_swapPair P σ
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable hdiff_meas.aestronglyMeasurable).symm
  refine ⟨(integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hF_slice_int, ?_⟩, hF_slice_eq⟩
  have hconst : (fun σ : κ → Bool ↦ ∫ p, ‖F (σ, p)‖ ∂(μ_n.prod μ_n)) =
      fun _ ↦ ∫ p, |Z p.1 - Z p.2| ^ l ∂(μ_n.prod μ_n) := by
    ext σ
    simp_rw [F, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
    exact hF_slice_eq σ
  rw [hconst]
  exact integrable_const _

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]

/-- **Lederer--van de Geer empirical-$L^2$ central moment inequality** ($l \ge 1$):
$\mathbb{E}|Z - \mathbb{E}Z|^l \le l\,\Gamma(l/2)\,(32/|\kappa|)^{l/2}\,\mathbb{E}\|H\|_{2,X}^l$. -/
theorem integral_abs_rpow_empiricalSupExcess_sub_le_of_empiricalL2 (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_meas : Measurable H)
    (hH_nonneg : ∀ a, 0 ≤ H a) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) {l : ℝ} (hl : 1 ≤ l)
    (hH_emp : Integrable (fun x : κ → α ↦ empiricalL2Dist x H 0 ^ l)
      (Measure.pi fun _ : κ ↦ P)) :
    ∫ x, |empiricalSupExcess P ℱ x -
        ∫ y, empiricalSupExcess P ℱ y ∂Measure.pi (fun _ : κ ↦ P)| ^ l
      ∂Measure.pi (fun _ : κ ↦ P) ≤
      l * Real.Gamma (l / 2) * (32 / (Fintype.card κ : ℝ)) ^ (l / 2) *
        ∫ x, empiricalL2Dist x H 0 ^ l ∂Measure.pi (fun _ : κ ↦ P) := by
  classical
  have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hn_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
  have hH_int : Integrable H P :=
    integrable_envelope_of_empiricalL2_rpow P hH_meas hH_nonneg hl hH_emp
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let Z : (κ → α) → ℝ := empiricalSupExcess P ℱ
  have hZ_meas : Measurable Z := measurable_empiricalSupExcess P hcount hmeas
  have hZ_int : Integrable Z μ_n :=
    integrable_empiricalSupExcess_of_envelope P hcount hmeas hH_int henv
  -- Step 1: Integrability of `|Z|^l` and `|Z(x) - Z(x')|^l`.
  have hZl_int : Integrable (fun x ↦ |Z x| ^ l) μ_n := by
    have hmaj : Integrable (fun x ↦ 2 ^ l * (empiricalL2Dist x H 0 ^ l + (∫ a, H a ∂P) ^ l))
        μ_n := (hH_emp.add (integrable_const _)).const_mul (2 ^ l)
    refine hmaj.mono' ((continuous_abs.measurable.comp hZ_meas).pow_const l).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
    have hle : |Z x| ≤ empiricalL2Dist x H 0 + ∫ a, H a ∂P := by
      calc |Z x| ≤ empiricalExpectation x H + ∫ a, H a ∂P :=
            abs_empiricalSupExcess_le_of_envelope P hmeas hH_nonneg hH_int henv x
        _ ≤ empiricalL2Dist x H 0 + ∫ a, H a ∂P := by
            linarith [empiricalExpectation_le_empiricalL2Dist x hH_nonneg]
    exact (Real.rpow_le_rpow (abs_nonneg _) hle hl_pos.le).trans
      (add_rpow_le_two_rpow_mul_add (empiricalL2Dist_nonneg x H 0)
        (integral_nonneg hH_nonneg) hl_pos.le)
  have hdiff_meas : Measurable (fun p : (κ → α) × (κ → α) ↦ |Z p.1 - Z p.2| ^ l) :=
    (continuous_abs.measurable.comp
      ((hZ_meas.comp measurable_fst).sub (hZ_meas.comp measurable_snd))).pow_const l
  have hdiff_int : Integrable (fun p : (κ → α) × (κ → α) ↦ |Z p.1 - Z p.2| ^ l)
      (μ_n.prod μ_n) := by
    refine (((hZl_int.comp_fst μ_n).add (hZl_int.comp_snd μ_n)).const_mul (2 ^ l)).mono'
      hdiff_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub (Z p.1) (Z p.2)) hl_pos.le).trans
      (add_rpow_le_two_rpow_mul_add (abs_nonneg _) (abs_nonneg _) hl_pos.le)
  -- Step 2: Jensen desymmetrization `E_x |Z(x) - E Z|^l ≤ E_{x,x'} |Z(x) - Z(x')|^l`.
  have hdesym : ∫ x, |Z x - ∫ y, Z y ∂μ_n| ^ l ∂μ_n ≤
      ∫ p : (κ → α) × (κ → α), |Z p.1 - Z p.2| ^ l ∂(μ_n.prod μ_n) := by
    have hcenter_int : Integrable (fun x ↦ |Z x - ∫ y, Z y ∂μ_n| ^ l) μ_n := by
      refine ((hZl_int.add (integrable_const (|∫ y, Z y ∂μ_n| ^ l))).const_mul (2 ^ l)).mono'
        ((continuous_abs.measurable.comp
          (hZ_meas.sub measurable_const)).pow_const l).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hl_pos.le).trans
        (add_rpow_le_two_rpow_mul_add (abs_nonneg _) (abs_nonneg _) hl_pos.le)
    refine (integral_mono_ae hcenter_int hdiff_int.integral_prod_left ?_).trans_eq
      (integral_prod _ hdiff_int).symm
    filter_upwards with x
    have hsub_int : Integrable (fun y ↦ Z x - Z y) μ_n := (integrable_const (Z x)).sub hZ_int
    have hid : Z x - ∫ y, Z y ∂μ_n = ∫ y, (Z x - Z y) ∂μ_n := by
      rw [integral_sub (integrable_const _) hZ_int, integral_const, probReal_univ, one_smul]
    have habs_le : |Z x - ∫ y, Z y ∂μ_n| ≤ ∫ y, |Z x - Z y| ∂μ_n := by
      rw [hid]; exact abs_integral_le_integral_abs
    have hxy_int : Integrable (fun y ↦ |Z x - Z y| ^ l) μ_n := by
      refine (((integrable_const (|Z x| ^ l)).add hZl_int).const_mul (2 ^ l)).mono'
        ((continuous_abs.measurable.comp
          (measurable_const.sub hZ_meas)).pow_const l).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hl_pos.le).trans
        (add_rpow_le_two_rpow_mul_add (abs_nonneg (Z x)) (abs_nonneg (Z y)) hl_pos.le)
    have hj := ConvexOn.map_integral_le (convexOn_rpow hl)
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hl_pos.le) isClosed_Ici
      (Eventually.of_forall fun y ↦ abs_nonneg (Z x - Z y)) hsub_int.abs
    have hj' : (∫ y, |Z x - Z y| ∂μ_n) ^ l ≤ ∫ y, |Z x - Z y| ^ l ∂μ_n := by
      simpa only [Function.comp_apply] using hj hxy_int
    exact (Real.rpow_le_rpow (abs_nonneg _) habs_le hl_pos.le).trans hj'
  -- Step 3: Conditional McDiarmid sub-Gaussian moment bound over `σ ~ boolUnif^κ`.
  have : IsProbabilityMeasure boolUnif := isProbabilityMeasure_boolUnif
  let ν_pi : Measure (κ → Bool) := Measure.pi fun _ : κ ↦ boolUnif
  let G : (κ → α) → (κ → α) → (κ → Bool) → ℝ :=
    fun x x' σ ↦ Z (swapSample x x' σ) - Z (swapSample x' x σ)
  have hcond_le : ∀ p : (κ → α) × (κ → α), ∫ σ, |G p.1 p.2 σ| ^ l ∂ν_pi ≤
      l * Real.Gamma (l / 2) * (4 / (Fintype.card κ : ℝ)) ^ (l / 2) *
        (empiricalL2Dist p.1 H 0 ^ 2 + empiricalL2Dist p.2 H 0 ^ 2) ^ (l / 2) := fun p ↦ by
    let x := p.1; let x' := p.2
    have hG_meas : Measurable (G x x') := by
      have : Countable (κ → Bool) := Finite.to_countable
      exact measurable_of_countable _
    have hG_mean0 : ∫ σ, G x x' σ ∂ν_pi = 0 := by
      let notEquiv : Bool ≃ Bool :=
        { toFun := Bool.not, invFun := Bool.not,
          left_inv := Bool.not_not, right_inv := Bool.not_not }
      let notPi : (κ → Bool) ≃ᵐ (κ → Bool) :=
        MeasurableEquiv.piCongrRight fun _ ↦
          { toEquiv := notEquiv, measurable_toFun := measurable_of_countable _,
            measurable_invFun := measurable_of_countable _ }
      have hmp_not : MeasurePreserving notPi ν_pi ν_pi :=
        measurePreserving_pi _ _ fun _ ↦ measurePreserving_not_boolUnif
      have hcomp := hmp_not.integral_comp notPi.measurableEmbedding (G x x')
      have hanti : ∀ σ : κ → Bool, G x x' (notPi σ) = -G x x' σ := fun σ ↦ by
        change Z (swapSample x x' fun i ↦ !(σ i)) - Z (swapSample x' x fun i ↦ !(σ i)) = _
        rw [swapSample_not x' x σ, swapSample_not x x' σ]; ring
      change ∫ σ, (G x x' ∘ notPi) σ ∂ν_pi = ∫ σ, G x x' σ ∂ν_pi at hcomp
      simp_rw [Function.comp_apply, hanti, integral_neg] at hcomp
      linarith
    let c : κ → ℝ := fun i ↦ 2 * (Fintype.card κ : ℝ)⁻¹ * (H (x i) + H (x' i))
    have hc_nn : ∀ i : κ, 0 ≤ c i := fun i ↦
      mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (add_nonneg (hH_nonneg _) (hH_nonneg _))
    have hbd : ∀ (i : κ) (σ σ' : κ → Bool), (∀ j, j ≠ i → σ j = σ' j) →
        |G x x' σ - G x x' σ'| ≤ c i := fun i σ σ' hσσ' ↦ by
      have h1 : |Z (swapSample x x' σ) - Z (swapSample x x' σ')| ≤
          (Fintype.card κ : ℝ)⁻¹ * (H (x i) + H (x' i)) := by
        by_cases hσ_eq : σ i = σ' i
        · have heq : swapSample x x' σ = swapSample x x' σ' := by
            funext j
            by_cases hji : j = i
            · subst hji; dsimp only [swapSample]; rw [hσ_eq]
            · dsimp only [swapSample]; rw [hσσ' j hji]
          rw [heq, sub_self, abs_zero]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (add_nonneg (hH_nonneg _) (hH_nonneg _))
        · have hstep := abs_empiricalSupExcess_sub_le_of_envelope P hmeas hH_nonneg hH_int henv
            (i := i) (x := swapSample x x' σ) (x' := swapSample x x' σ')
            (swapSample_update_eq x x' σ σ' hσσ')
          refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _)))
          cases hσ : σ i <;> cases hσ' : σ' i
          · exact False.elim (hσ_eq (hσ.trans hσ'.symm))
          · dsimp only [swapSample]; rw [hσ, hσ']; simp [add_comm]
          · dsimp only [swapSample]; rw [hσ, hσ']; simp
          · exact False.elim (hσ_eq (hσ.trans hσ'.symm))
      have h2 : |Z (swapSample x' x σ) - Z (swapSample x' x σ')| ≤
          (Fintype.card κ : ℝ)⁻¹ * (H (x i) + H (x' i)) := by
        by_cases hσ_eq : σ i = σ' i
        · have heq : swapSample x' x σ = swapSample x' x σ' := by
            funext j
            by_cases hji : j = i
            · subst hji; dsimp only [swapSample]; rw [hσ_eq]
            · dsimp only [swapSample]; rw [hσσ' j hji]
          rw [heq, sub_self, abs_zero]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (add_nonneg (hH_nonneg _) (hH_nonneg _))
        · have hstep := abs_empiricalSupExcess_sub_le_of_envelope P hmeas hH_nonneg hH_int henv
            (i := i) (x := swapSample x' x σ) (x' := swapSample x' x σ')
            (swapSample_update_eq x' x σ σ' hσσ')
          refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _)))
          cases hσ : σ i <;> cases hσ' : σ' i
          · exact False.elim (hσ_eq (hσ.trans hσ'.symm))
          · dsimp only [swapSample]; rw [hσ, hσ']; simp
          · dsimp only [swapSample]; rw [hσ, hσ']; simp [add_comm]
          · exact False.elim (hσ_eq (hσ.trans hσ'.symm))
      rw [show G x x' σ - G x x' σ' =
        (Z (swapSample x x' σ) - Z (swapSample x x' σ')) -
          (Z (swapSample x' x σ) - Z (swapSample x' x σ')) by dsimp [G]; ring]
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [c]; ring))
    have hsubg0 := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
      (fun _ : κ ↦ boolUnif) (G x x') hG_meas c hbd
    rw [hG_mean0] at hsubg0
    simp only [sub_zero] at hsubg0
    let A : ℝ := empiricalL2Dist x H 0 ^ 2 + empiricalL2Dist x' H 0 ^ 2
    have hA_nn : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
    let s : ℝ := √((8 / (Fintype.card κ : ℝ)) * A)
    have hproxy_le : (∑ i : κ, (c i).toNNReal ^ 2 / 4 : ℝ≥0) ≤ Real.toNNReal (s ^ 2 / 4) := by
      rw [← NNReal.coe_le_coe, TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc_nn,
        Real.coe_toNNReal _ (by positivity)]
      have hs2 :
          s ^ 2 / 4 = 2 / (Fintype.card κ : ℝ) ^ 2 * ∑ i : κ, (H (x i) ^ 2 + H (x' i) ^ 2) := by
        dsimp only [s, A]
        rw [Real.sq_sqrt (by positivity), empiricalL2Dist_sq, empiricalL2Dist_sq,
          empiricalExpectation_def, empiricalExpectation_def]
        simp only [Pi.zero_apply, sub_zero, ← mul_add, ← Finset.sum_add_distrib]
        have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
        field_simp; ring
      rw [hs2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [c]
      have hsq : (H (x i) + H (x' i)) ^ 2 ≤ 2 * (H (x i) ^ 2 + H (x' i) ^ 2) := by
        nlinarith [sq_nonneg (H (x i) - H (x' i))]
      have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
      calc (2 * (Fintype.card κ : ℝ)⁻¹ * (H (x i) + H (x' i)) / 2) ^ 2
        _ = (1 / (Fintype.card κ : ℝ) ^ 2) * (H (x i) + H (x' i)) ^ 2 := by field_simp
        _ ≤ (1 / (Fintype.card κ : ℝ) ^ 2) * (2 * (H (x i) ^ 2 + H (x' i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 / (Fintype.card κ : ℝ) ^ 2 * (H (x i) ^ 2 + H (x' i) ^ 2) := by ring
    have hmom := (hsubg0.mono hproxy_le).integral_abs_rpow_le (Real.sqrt_nonneg _) hl_pos
    refine hmom.trans_eq ?_
    have hs_rpow : s ^ l = (8 / (Fintype.card κ : ℝ)) ^ (l / 2) * A ^ (l / 2) := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show 1 / 2 * l = l / 2 by ring,
        Real.mul_rpow (by positivity) hA_nn]
    have h2_8 : (2 : ℝ) ^ (-l / 2) * (8 / (Fintype.card κ : ℝ)) ^ (l / 2) =
        (4 / (Fintype.card κ : ℝ)) ^ (l / 2) := by
      rw [show -l / 2 = -(l / 2) by ring, Real.rpow_neg zero_le_two,
        ← Real.inv_rpow zero_le_two, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    rw [hs_rpow]
    calc 2 ^ (-l / 2) * l * Real.Gamma (l / 2) *
          ((8 / (Fintype.card κ : ℝ)) ^ (l / 2) * A ^ (l / 2))
      _ = l * Real.Gamma (l / 2) *
          (2 ^ (-l / 2) * (8 / (Fintype.card κ : ℝ)) ^ (l / 2)) * A ^ (l / 2) := by ring
      _ = l * Real.Gamma (l / 2) * (4 / (Fintype.card κ : ℝ)) ^ (l / 2) * A ^ (l / 2) := by
          rw [h2_8]
  -- Step 4: Fubini swap over `(σ, (x, x')) ~ ν_pi ⊗ (μ_n ⊗ μ_n)`.
  obtain ⟨hF_int, hF_slice_eq⟩ := integrable_swapPair_fubini P hZ_meas hdiff_int
  have hswap_eq : ∫ p : (κ → α) × (κ → α), |Z p.1 - Z p.2| ^ l ∂(μ_n.prod μ_n) =
      ∫ p : (κ → α) × (κ → α), (∫ σ, |G p.1 p.2 σ| ^ l ∂ν_pi) ∂(μ_n.prod μ_n) := by
    calc ∫ p, |Z p.1 - Z p.2| ^ l ∂(μ_n.prod μ_n)
      _ = ∫ _σ, (∫ p, |Z p.1 - Z p.2| ^ l ∂(μ_n.prod μ_n)) ∂ν_pi := by
          rw [integral_const, probReal_univ, one_smul]
      _ = ∫ σ, (∫ p, |G p.1 p.2 σ| ^ l ∂(μ_n.prod μ_n)) ∂ν_pi :=
          integral_congr_ae (Eventually.of_forall fun σ ↦ (hF_slice_eq σ).symm)
      _ = ∫ p, (∫ σ, |G p.1 p.2 σ| ^ l ∂ν_pi) ∂(μ_n.prod μ_n) := by
          rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  -- Step 5: Integrate the conditional bound over `(x, x')` and combine powers of `2`.
  have hA_maj : Integrable (fun p : (κ → α) × (κ → α) ↦
      2 ^ (l / 2) * (empiricalL2Dist p.1 H 0 ^ l + empiricalL2Dist p.2 H 0 ^ l))
      (μ_n.prod μ_n) :=
    ((hH_emp.comp_fst μ_n).add (hH_emp.comp_snd μ_n)).const_mul (2 ^ (l / 2))
  have hA_pt : ∀ p : (κ → α) × (κ → α),
      (empiricalL2Dist p.1 H 0 ^ 2 + empiricalL2Dist p.2 H 0 ^ 2) ^ (l / 2) ≤
        2 ^ (l / 2) * (empiricalL2Dist p.1 H 0 ^ l + empiricalL2Dist p.2 H 0 ^ l) := fun p ↦ by
    refine (add_rpow_le_two_rpow_mul_add (sq_nonneg _) (sq_nonneg _) (by positivity)).trans_eq ?_
    have hsq_l : ∀ u : ℝ, 0 ≤ u → (u ^ 2) ^ (l / 2) = u ^ l := fun u hu ↦ by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu, show ((2 : ℕ) : ℝ) * (l / 2) = l by ring]
    rw [hsq_l _ (empiricalL2Dist_nonneg p.1 H 0), hsq_l _ (empiricalL2Dist_nonneg p.2 H 0)]
  let C_l : ℝ := l * Real.Gamma (l / 2) * (4 / (Fintype.card κ : ℝ)) ^ (l / 2)
  have hC_nn : 0 ≤ C_l :=
    mul_nonneg (mul_nonneg hl_pos.le (Real.Gamma_nonneg_of_nonneg (by positivity))) (by positivity)
  have hprod_bound : ∫ p : (κ → α) × (κ → α), (∫ σ, |G p.1 p.2 σ| ^ l ∂ν_pi) ∂(μ_n.prod μ_n) ≤
      C_l * (2 ^ (l / 2) * (2 * ∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n)) := by
    have hcond_int : Integrable (fun p : (κ → α) × (κ → α) ↦ ∫ σ, |G p.1 p.2 σ| ^ l ∂ν_pi)
        (μ_n.prod μ_n) := hF_int.swap.integral_prod_left
    refine (integral_mono hcond_int (hA_maj.const_mul C_l) fun p ↦
      (hcond_le p).trans (mul_le_mul_of_nonneg_left (hA_pt p) hC_nn)).trans_eq ?_
    rw [integral_const_mul, integral_const_mul,
      integral_add (hH_emp.comp_fst μ_n) (hH_emp.comp_snd μ_n),
      integral_prod _ (hH_emp.comp_fst μ_n), integral_prod_symm _ (hH_emp.comp_snd μ_n)]
    simp only [probReal_univ, integral_const, smul_eq_mul, one_mul]
    change C_l * (2 ^ (l / 2) * ((∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n) +
      ∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n)) = _
    ring
  refine (hdesym.trans (hswap_eq.trans_le hprod_bound)).trans ?_
  have hconst_le : (4 / (Fintype.card κ : ℝ)) ^ (l / 2) * 2 ^ (l / 2) * 2 ≤
      (32 / (Fintype.card κ : ℝ)) ^ (l / 2) := by
    have h2l : (2 : ℝ) ≤ 4 ^ (l / 2) := by
      have h1 : (4 : ℝ) ^ (l / 2) = 2 ^ l := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
          show (2 : ℝ) * (l / 2) = l by ring]
      rw [h1]
      exact (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hl)
    calc (4 / (Fintype.card κ : ℝ)) ^ (l / 2) * 2 ^ (l / 2) * 2
      _ = (8 / (Fintype.card κ : ℝ)) ^ (l / 2) * 2 := by
          rw [← Real.mul_rpow (by positivity) zero_le_two]; congr 2; ring
      _ ≤ (8 / (Fintype.card κ : ℝ)) ^ (l / 2) * 4 ^ (l / 2) :=
          mul_le_mul_of_nonneg_left h2l (by positivity)
      _ = (32 / (Fintype.card κ : ℝ)) ^ (l / 2) := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            show (8 / (Fintype.card κ : ℝ)) * 4 = 32 / (Fintype.card κ : ℝ) by ring]
  have hint_nn : 0 ≤ ∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (empiricalL2Dist_nonneg x H 0) l
  have hgam_nn : 0 ≤ l * Real.Gamma (l / 2) :=
    mul_nonneg hl_pos.le (Real.Gamma_nonneg_of_nonneg (by positivity))
  dsimp only [C_l]
  calc l * Real.Gamma (l / 2) * (4 / (Fintype.card κ : ℝ)) ^ (l / 2) *
        (2 ^ (l / 2) * (2 * ∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n))
    _ = l * Real.Gamma (l / 2) * ((4 / (Fintype.card κ : ℝ)) ^ (l / 2) * 2 ^ (l / 2) * 2) *
        ∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n := by ring
    _ ≤ l * Real.Gamma (l / 2) * (32 / (Fintype.card κ : ℝ)) ^ (l / 2) *
        ∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst_le hgam_nn) hint_nn

/-- **Lederer--van de Geer empirical-$L^2$ polynomial tail inequality** ($1 \le l \le p$). -/
theorem measureReal_empiricalSupExcess_ge_four_mul_add_le_of_empiricalL2 (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_meas : Measurable H)
    (hH_nonneg : ∀ a, 0 ≤ H a) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) {l p M ε : ℝ}
    (hl1 : 1 ≤ l) (hlp : l ≤ p) (hM : 0 ≤ M)
    (hH_emp : Integrable (fun x : κ → α ↦ empiricalL2Dist x H 0 ^ p)
      (Measure.pi fun _ : κ ↦ P))
    (hHM : ∫ x, empiricalL2Dist x H 0 ^ p ∂Measure.pi (fun _ : κ ↦ P) ≤ M ^ p) (hε : 0 < ε) :
    (Measure.pi fun _ : κ ↦ P).real
      {x | 4 * ∫ y, empiricalSupExcess P ℱ y ∂Measure.pi (fun _ : κ ↦ P) + ε ≤
        empiricalSupExcess P ℱ x} ≤
      l * Real.Gamma (l / 2) * (√(32 / (Fintype.card κ : ℝ)) * M / ε) ^ l := by
  have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl1
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  have hW_meas : Measurable (fun x : κ → α ↦ empiricalL2Dist x H 0) := by
    simp_rw [empiricalL2Dist_def]
    exact Real.continuous_sqrt.measurable.comp
      (measurable_empiricalExpectation ((hH_meas.sub measurable_const).pow_const 2))
  obtain ⟨hHl_int, hHl_le⟩ := integral_rpow_le_of_le_m hW_meas
    (fun x ↦ empiricalL2Dist_nonneg x H 0) hl_pos hlp hM hH_emp hHM
  have hH_int : Integrable H P :=
    integrable_envelope_of_empiricalL2_rpow P hH_meas hH_nonneg hl1 hHl_int
  let Z : (κ → α) → ℝ := empiricalSupExcess P ℱ
  have hZ_meas : Measurable Z := measurable_empiricalSupExcess P hcount hmeas
  have hEZ_nn : 0 ≤ ∫ y, Z y ∂μ_n :=
    integral_empiricalSupExcess_nonneg P hcount hmeas hH_int henv
  have hsub : {x | 4 * ∫ y, Z y ∂μ_n + ε ≤ Z x} ⊆ {x | ε ^ l ≤ |Z x - ∫ y, Z y ∂μ_n| ^ l} :=
    fun x hx ↦ by
      have h1 : ε ≤ |Z x - ∫ y, Z y ∂μ_n| :=
        (by linarith [Set.mem_ofPred_eq ▸ hx] : ε ≤ Z x - ∫ y, Z y ∂μ_n).trans (le_abs_self _)
      exact Real.rpow_le_rpow hε.le h1 hl_pos.le
  -- Integrability of `|Z - EZ|^l` for Markov.
  have hcenter_int : Integrable (fun x ↦ |Z x - ∫ y, Z y ∂μ_n| ^ l) μ_n := by
    have hZl_int : Integrable (fun x ↦ |Z x| ^ l) μ_n := by
      refine ((hHl_int.add (integrable_const ((∫ a, H a ∂P) ^ l))).const_mul (2 ^ l)).mono'
        ((continuous_abs.measurable.comp hZ_meas).pow_const l).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
      have hle : |Z x| ≤ empiricalL2Dist x H 0 + ∫ a, H a ∂P := by
        calc |Z x| ≤ empiricalExpectation x H + ∫ a, H a ∂P :=
              abs_empiricalSupExcess_le_of_envelope P hmeas hH_nonneg hH_int henv x
          _ ≤ empiricalL2Dist x H 0 + ∫ a, H a ∂P := by
              linarith [empiricalExpectation_le_empiricalL2Dist x hH_nonneg]
      exact (Real.rpow_le_rpow (abs_nonneg _) hle hl_pos.le).trans
        (add_rpow_le_two_rpow_mul_add (empiricalL2Dist_nonneg x H 0)
          (integral_nonneg hH_nonneg) hl_pos.le)
    refine ((hZl_int.add (integrable_const (|∫ y, Z y ∂μ_n| ^ l))).const_mul (2 ^ l)).mono'
      ((continuous_abs.measurable.comp
        (hZ_meas.sub measurable_const)).pow_const l).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hl_pos.le).trans
      (add_rpow_le_two_rpow_mul_add (abs_nonneg _) (abs_nonneg _) hl_pos.le)
  have hεl_pos : 0 < ε ^ l := Real.rpow_pos_of_pos hε l
  have hmarkov : μ_n.real {x | ε ^ l ≤ |Z x - ∫ y, Z y ∂μ_n| ^ l} ≤
      (∫ x, |Z x - ∫ y, Z y ∂μ_n| ^ l ∂μ_n) / ε ^ l := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg (Z x - ∫ y, Z y ∂μ_n)) l)
      hcenter_int (ε ^ l)
    exact (le_div_iff₀' hεl_pos).mpr hm
  have hmom := (integral_abs_rpow_empiricalSupExcess_sub_le_of_empiricalL2 P hcount hmeas hH_meas
    hH_nonneg henv hl1 hHl_int).trans (mul_le_mul_of_nonneg_left hHl_le
      (mul_nonneg (mul_nonneg hl_pos.le (Real.Gamma_nonneg_of_nonneg (by positivity)))
        (by positivity)))
  refine ((measureReal_mono hsub).trans (hmarkov.trans
    (div_le_div_of_nonneg_right hmom hεl_pos.le))).trans_eq ?_
  rw [Real.div_rpow (mul_nonneg (Real.sqrt_nonneg _) hM) hε.le,
    Real.mul_rpow (Real.sqrt_nonneg _) hM, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show 1 / 2 * l = l / 2 by ring]
  ring

/-- **Lederer--van de Geer population-$L^p$ polynomial tail inequality** ($1 \le l \le p$,
$p \ge 2$). -/
theorem measureReal_empiricalSupExcess_ge_four_mul_add_le_of_memLp (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_meas : Measurable H)
    (hH_nonneg : ∀ a, 0 ≤ H a) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a) {l p M ε : ℝ}
    (hl1 : 1 ≤ l) (hlp : l ≤ p) (hp2 : 2 ≤ p) (hM : 0 ≤ M)
    (hH_Lp : MemLp H (ENNReal.ofReal p) P) (hHM : ∫ a, H a ^ p ∂P ≤ M ^ p) (hε : 0 < ε) :
    (Measure.pi fun _ : κ ↦ P).real
      {x | 4 * ∫ y, empiricalSupExcess P ℱ y ∂Measure.pi (fun _ : κ ↦ P) + ε ≤
        empiricalSupExcess P ℱ x} ≤
      l * Real.Gamma (l / 2) * (√(32 / (Fintype.card κ : ℝ)) * M / ε) ^ l := by
  have hp_pos : 0 < p := by linarith
  have hHp_int : Integrable (fun a ↦ H a ^ p) P := by
    have hnorm := hH_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top
    refine hnorm.congr (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hH_nonneg a), ENNReal.toReal_ofReal hp_pos.le]
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  have hn_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
  by_cases hl2 : 2 ≤ l
  · obtain ⟨hHl_int, hHl_le⟩ := integral_rpow_le_of_le_m hH_meas hH_nonneg (by linarith) hlp hM
      hHp_int hHM
    have hpt : ∀ x : κ → α,
        empiricalL2Dist x H 0 ^ l ≤ empiricalExpectation x (fun a ↦ H a ^ l) :=
      fun x ↦ by
        have hj := ConvexOn.map_sum_le (convexOn_rpow (by linarith : (1 : ℝ) ≤ l / 2))
          (t := Finset.univ) (w := fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹)
          (p := fun i : κ ↦ H (x i) ^ 2) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
          (fun i _ ↦ sq_nonneg (H (x i)))
        have h1 : (empiricalL2Dist x H 0 ^ 2) ^ (l / 2) = empiricalL2Dist x H 0 ^ l := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (empiricalL2Dist_nonneg x H 0),
            show ((2 : ℕ) : ℝ) * (l / 2) = l by ring]
        have h2 : ∀ i : κ, (H (x i) ^ 2) ^ (l / 2) = H (x i) ^ l := fun i ↦ by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hH_nonneg (x i)),
            show ((2 : ℕ) : ℝ) * (l / 2) = l by ring]
        simp only [smul_eq_mul, ← Finset.mul_sum, h2] at hj
        rw [← h1, empiricalL2Dist_sq, empiricalExpectation_def, empiricalExpectation_def]
        simpa only [Pi.zero_apply, sub_zero] using hj
    have hmaj_int : Integrable (fun x : κ → α ↦ empiricalExpectation x (fun a ↦ H a ^ l)) μ_n :=
      integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hHl_int
    have hW_meas : Measurable (fun x : κ → α ↦ empiricalL2Dist x H 0 ^ l) := by
      simp_rw [empiricalL2Dist_def]
      exact (Real.continuous_sqrt.measurable.comp
        (measurable_empiricalExpectation ((hH_meas.sub measurable_const).pow_const 2))).pow_const l
    have hW_int : Integrable (fun x : κ → α ↦ empiricalL2Dist x H 0 ^ l) μ_n :=
      hmaj_int.mono' hW_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg (empiricalL2Dist_nonneg x H 0) l)).trans_le (hpt x))
    have hW_le : ∫ x, empiricalL2Dist x H 0 ^ l ∂μ_n ≤ M ^ l :=
      ((integral_mono hW_int hmaj_int hpt).trans_eq
        (integral_empiricalExpectation_pi hHl_int)).trans hHl_le
    exact measureReal_empiricalSupExcess_ge_four_mul_add_le_of_empiricalL2 P hcount hmeas hH_meas
      hH_nonneg henv hl1 le_rfl hM hW_int hW_le hε
  · obtain ⟨hH2_int, hH2_le⟩ := integral_rpow_le_of_le_m hH_meas hH_nonneg zero_lt_two hp2 hM
      hHp_int hHM
    have heq : (fun x : κ → α ↦ empiricalL2Dist x H 0 ^ (2 : ℝ)) =
        fun x : κ → α ↦ empiricalExpectation x (fun a ↦ H a ^ (2 : ℝ)) := by
      funext x
      rw [Real.rpow_two, empiricalL2Dist_sq, empiricalExpectation_def, empiricalExpectation_def]
      simp
    have hW2_int : Integrable (fun x : κ → α ↦ empiricalL2Dist x H 0 ^ (2 : ℝ)) μ_n := by
      rw [heq]
      exact integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hH2_int
    have hW2_le : ∫ x, empiricalL2Dist x H 0 ^ (2 : ℝ) ∂μ_n ≤ M ^ (2 : ℝ) := by
      rw [heq, integral_empiricalExpectation_pi hH2_int]
      exact hH2_le
    exact measureReal_empiricalSupExcess_ge_four_mul_add_le_of_empiricalL2 P hcount hmeas hH_meas
      hH_nonneg henv hl1 (by linarith) hM hW2_int hW2_le hε

/-- **Lederer--van de Geer $L^2(P)$ high-probability confidence bound**:
$1 - \Delta \le \mathbb{P}(Z \le 4\,\mathbb{E}Z + 8 M / \sqrt{|\kappa| \Delta})$. -/
theorem measureReal_empiricalSupExcess_le_four_mul_add_ge_of_memLp (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H : α → ℝ} (hH_meas : Measurable H)
    (hH_nonneg : ∀ a, 0 ≤ H a) (hH_L2 : MemLp H 2 P) (henv : ∀ f ∈ ℱ, ∀ a, |f a| ≤ H a)
    {M Δ : ℝ} (hM : 0 ≤ M) (hHM : ∫ a, H a ^ 2 ∂P ≤ M ^ 2) (hΔ : 0 < Δ) :
    1 - Δ ≤ (Measure.pi fun _ : κ ↦ P).real
      {x | empiricalSupExcess P ℱ x ≤
        4 * ∫ y, empiricalSupExcess P ℱ y ∂Measure.pi (fun _ : κ ↦ P) +
          8 * M / √((Fintype.card κ : ℝ) * Δ)} := by
  let μ_n : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let Z : (κ → α) → ℝ := empiricalSupExcess P ℱ
  let ε : ℝ := 8 * M / √((Fintype.card κ : ℝ) * Δ)
  have hZ_meas : Measurable Z := measurable_empiricalSupExcess P hcount hmeas
  have hmeas_set : MeasurableSet {x | Z x ≤ 4 * ∫ y, Z y ∂μ_n + ε} :=
    measurableSet_le hZ_meas measurable_const
  have hcompl : {x | Z x ≤ 4 * ∫ y, Z y ∂μ_n + ε}ᶜ = {x | 4 * ∫ y, Z y ∂μ_n + ε < Z x} := by
    ext x; simp [not_le]
  suffices htail : μ_n.real {x | 4 * ∫ y, Z y ∂μ_n + ε < Z x} ≤ Δ by
    have hprob := measureReal_compl hmeas_set (μ := μ_n)
    rw [hcompl, probReal_univ] at hprob
    change 1 - Δ ≤ μ_n.real {x | Z x ≤ 4 * ∫ y, Z y ∂μ_n + ε}
    linarith
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hε0 : ε = 0 := by simp [ε]
    rw [hε0, add_zero]
    have hEZ_nn : 0 ≤ ∫ y, Z y ∂μ_n :=
      integral_empiricalSupExcess_nonneg P hcount hmeas (hH_L2.integrable one_le_two) henv
    have hsub : {x | 4 * ∫ y, Z y ∂μ_n < Z x} ⊆ {x | ∫ y, Z y ∂μ_n < Z x} := fun x hx ↦ by
      change 4 * ∫ y, Z y ∂μ_n < Z x at hx
      change ∫ y, Z y ∂μ_n < Z x
      linarith
    have hZ_L2 : MemLp Z 2 μ_n :=
      memLp_empiricalSupExcess_of_envelope P hcount hmeas one_le_two hH_L2 henv
    have hvar0 : Var[Z; μ_n] ≤ 0 :=
      (variance_empiricalSupExcess_le_of_envelope P hcount hmeas hH_L2 henv).trans
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two
          (hHM.trans_eq (by ring))) (Nat.cast_nonneg _))
    exact ((measureReal_mono hsub).trans_eq
      (measureReal_gt_integral_eq_zero_of_variance_le_zero hZ_L2 hvar0)).trans hΔ.le
  · have hn_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
    have hε_pos : 0 < ε := div_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    have hH_Lp' : MemLp H (ENNReal.ofReal 2) P := by simpa using hH_L2
    have hHM' : ∫ a, H a ^ (2 : ℝ) ∂P ≤ M ^ (2 : ℝ) := by
      simpa [Real.rpow_two] using hHM
    have hmono : μ_n.real {x | 4 * ∫ y, Z y ∂μ_n + ε < Z x} ≤
        μ_n.real {x | 4 * ∫ y, Z y ∂μ_n + ε ≤ Z x} :=
      measureReal_mono fun x (hx : 4 * ∫ y, Z y ∂μ_n + ε < Z x) ↦ hx.le
    refine (hmono.trans
      (measureReal_empiricalSupExcess_ge_four_mul_add_le_of_memLp P hcount hmeas hH_meas
        hH_nonneg henv one_le_two le_rfl le_rfl hM hH_Lp' hHM' hε_pos)).trans_eq ?_
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one, Real.rpow_two]
    dsimp only [ε]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
    have hΔ_ne : Δ ≠ 0 := hΔ.ne'
    have hs1 : √(32 / (Fintype.card κ : ℝ)) ^ 2 = 32 / (Fintype.card κ : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hs2 : √((Fintype.card κ : ℝ) * Δ) ^ 2 = (Fintype.card κ : ℝ) * Δ :=
      Real.sq_sqrt (by positivity)
    have hs2_ne : √((Fintype.card κ : ℝ) * Δ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [div_div_eq_mul_div, div_pow, mul_pow, mul_pow, hs1, hs2]
    field_simp
    ring

end LedererVanDeGeer

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witnesses

/-- **Concrete non-vacuity witness**: on a Rademacher law with $\mathcal{F} = \{f_1, f_2\}$ clipped
to $[-1, 1]$ and constant unit envelope $H \equiv 1$ ($n = 2$), the hypotheses of
`variance_empiricalSupExcess_le_of_envelope` and
`integrable_empiricalSupExcess_of_envelope` hold jointly and yield $\mathrm{Var}(Z) \le 1$ and
$\mathbb{E}[Z] \le 2$. -/
theorem variance_empiricalSupExcess_pair_rademacherMeasure :
    let P := TauCeti.Probability.rademacherMeasure
    let f₁ : ℝ → ℝ := fun a ↦ max (-1) (min 1 a)
    let f₂ : ℝ → ℝ := fun a ↦ -max (-1) (min 1 a)
    let ℱ : Set (ℝ → ℝ) := {f₁, f₂}
    Var[empiricalSupExcess P ℱ; Measure.pi fun _ : Fin 2 ↦ P] ≤ 1 ∧
      ∫ x, empiricalSupExcess P ℱ x ∂Measure.pi (fun _ : Fin 2 ↦ P) ≤ 2 := by
  intro P f₁ f₂ ℱ
  have hcount : ℱ.Countable := (Set.countable_singleton f₂).insert f₁
  have hf1_meas : Measurable f₁ := measurable_const.max (measurable_const.min measurable_id)
  have hf2_meas : Measurable f₂ := hf1_meas.neg
  have hmeas : ∀ f ∈ ℱ, Measurable f := by
    intro f hf
    rcases hf with rfl | rfl
    · exact hf1_meas
    · exact hf2_meas
  have hH_L2 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 P := memLp_const 1
  have henv : ∀ f ∈ ℱ, ∀ a : ℝ, |f a| ≤ (1 : ℝ) := by
    intro f hf a
    rcases hf with rfl | rfl
    · exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · rw [abs_neg]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hH_nn : ∀ a : ℝ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hvar := variance_empiricalSupExcess_le_of_envelope (κ := Fin 2) P hcount hmeas hH_L2 henv
  simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, one_mul, Fintype.card_fin] at hvar
  have hmean := integral_mono
    (integrable_empiricalSupExcess_of_envelope (κ := Fin 2) P hcount hmeas
      (hH_L2.integrable one_le_two) henv)
    (integrable_const (2 : ℝ))
    fun x ↦ (le_abs_self _).trans
      ((abs_empiricalSupExcess_le_of_envelope P hmeas hH_nn (hH_L2.integrable one_le_two) henv
        x).trans (by
          simp [empiricalExpectation_const, integral_const, probReal_univ]; norm_num))
  refine ⟨hvar.trans (by norm_num), hmean.trans ?_⟩
  simp [probReal_univ]

end Witnesses

end ProbabilityTheory
