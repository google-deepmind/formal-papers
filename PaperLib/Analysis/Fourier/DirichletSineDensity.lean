module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Dirichlet Sine Approximation and Measure Density Uniqueness on Bounded Intervals

This module develops uniform approximation by finite combinations of Dirichlet sine modes
$$\phi_k^{(a, b)}(y) = \sin\!\left(\frac{(k + 1)\pi (y - a)}{b - a}\right)$$
for continuous functions vanishing at the endpoints of a bounded interval $[a, b]$, and deduces
uniqueness of continuous functions and finite Borel measures concentrated on the open interval
$(a, b)$ from their Dirichlet sine moments.

## Main declarations

* `Real.dirichletSineMode`, `Real.dirichletSineMode_def`, `Real.dirichletSineMode_left`,
  `Real.dirichletSineMode_right`, `Real.abs_dirichletSineMode_le_one`,
  `Real.continuous_dirichletSineMode`, `Real.dirichletSineMode_neg_one_one`: Dirichlet sine
  eigenmodes on $(a, b)$ and their endpoint vanishing, boundedness, continuity, and symmetric
  specialization on $(-1, 1)$.
* `Real.exists_dirichletSineMode_approx_Icc`: uniform approximation on $[a, b]$ of any continuous
  function vanishing outside $(a, b)$ by finite linear combinations of Dirichlet sine modes.
* `Real.integral_eq_and_nonneg_of_dirichletSineMode_integral_eq`: test-function integral identity
  and nonnegativity on $(a, b)$ for a continuous candidate density matching the Dirichlet sine
  moments of a finite measure concentrated on $(a, b)$.
* `Real.eq_zero_on_Icc_of_dirichletSineMode_integral_eq_zero`: uniqueness (vanishing on $[a, b]$)
  for a continuous function whose Dirichlet sine moments vanish on $(a, b)$.
* `Real.measure_eq_withDensity_of_dirichletSineMode_integral_eq`: measure density identification
  $\mu = (\mathrm{volume}\rvert_{(a, b)}).\mathrm{withDensity}(g)$ from Dirichlet sine moments.
* `Real.dirac_left_dirichletSineMode_integral_eq_zero`: boundary-atom sharpness witness showing
  that $\delta_a$ has vanishing Dirichlet sine moments on $(a, b)$ yet is nonzero, so the open
  support condition $\mu((a, b)^c) = 0$ cannot be weakened to closed support $\mu([a, b]^c) = 0$.

## References

* Paavo Salminen, Christophe Vignat, *Probabilistic aspects of Jacobi theta functions*,
  arXiv:2303.05942 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Real

/-- The `k`-th Dirichlet sine mode on the interval `[a, b]`, given by
`sin (((k + 1) * π * (y - a)) / (b - a))`. -/
def dirichletSineMode (a b : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  Real.sin (((k : ℝ) + 1) * Real.pi * (y - a) / (b - a))

/-- Explicit formula for `Real.dirichletSineMode`. -/
theorem dirichletSineMode_def (a b : ℝ) (k : ℕ) (y : ℝ) :
    dirichletSineMode a b k y = Real.sin (((k : ℝ) + 1) * Real.pi * (y - a) / (b - a)) := by
  rfl

/-- Every Dirichlet sine mode vanishes at the left endpoint `a`. -/
@[simp]
theorem dirichletSineMode_left (a b : ℝ) (k : ℕ) : dirichletSineMode a b k a = 0 := by
  simp [dirichletSineMode]

/-- Every Dirichlet sine mode vanishes at the right endpoint `b` when `a < b`. -/
theorem dirichletSineMode_right {a b : ℝ} (hab : a < b) (k : ℕ) :
    dirichletSineMode a b k b = 0 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [dirichletSineMode, mul_div_assoc, div_self hne, mul_one]
  have hcast : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [hcast, Real.sin_nat_mul_pi]

/-- Every Dirichlet sine mode is bounded by `1` in absolute value. -/
theorem abs_dirichletSineMode_le_one (a b : ℝ) (k : ℕ) (y : ℝ) :
    |dirichletSineMode a b k y| ≤ 1 :=
  Real.abs_sin_le_one _

/-- Every Dirichlet sine mode is continuous on `ℝ`. -/
theorem continuous_dirichletSineMode (a b : ℝ) (k : ℕ) :
    Continuous (dirichletSineMode a b k) := by
  unfold dirichletSineMode
  fun_prop

/-- On `[-1, 1]`, `Real.dirichletSineMode (-1) 1 k y` equals `sin ((k + 1) * π * (y + 1) / 2)`. -/
theorem dirichletSineMode_neg_one_one (k : ℕ) (y : ℝ) :
    dirichletSineMode (-1) 1 k y = Real.sin (((k : ℝ) + 1) * Real.pi * (y + 1) / 2) := by
  rw [dirichletSineMode]
  congr 1
  ring

private lemma exists_sin_poly_approx_unit {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_out : ∀ y ∉ Set.Ioo (-1 : ℝ) 1, φ y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |φ y - ∑ k ∈ Finset.range N, c k * dirichletSineMode (-1) 1 k y| < ε := by
  have hφ_neg1 : φ (-1) = 0 := hφ_out (-1) (by simp)
  have hφ_1 : φ 1 = 0 := hφ_out 1 (by simp)
  let Φ₀ : ℝ → ℂ := fun y ↦ if y ≤ 1 then (φ y : ℂ) else -(φ (2 - y) : ℂ)
  have hΦ₀_per : Φ₀ (-1) = Φ₀ (-1 + (4 : ℝ)) := by
    have hle : ¬ (-1 + (4 : ℝ) ≤ 1) := by norm_num
    simp only [Φ₀, hle, ↓reduceIte, show (-1 : ℝ) ≤ 1 by norm_num, hφ_neg1, Complex.ofReal_zero]
    norm_num [hφ_neg1]
  have hΦ₀_cont : ContinuousOn Φ₀ (Set.Icc (-1 : ℝ) (-1 + (4 : ℝ))) := by
    have hunion : Set.Icc (-1 : ℝ) (-1 + (4 : ℝ)) = Set.Icc (-1 : ℝ) 1 ∪ Set.Icc 1 3 := by
      ext y; simp only [Set.mem_Icc, Set.mem_union]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases le_or_gt y 1 with hy | hy
        · exact Or.inl ⟨h1, hy⟩
        · exact Or.inr ⟨hy.le, by linarith⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hsub : Continuous fun y : ℝ ↦ 2 - y := by fun_prop
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      ((Complex.continuous_ofReal.comp hφ_cont).continuousOn.congr fun y hy ↦ by simp [Φ₀, hy.2])
      ((Complex.continuous_ofReal.comp (hφ_cont.comp hsub)).neg.continuousOn.congr fun y hy ↦ ?_)
      isClosed_Icc isClosed_Icc
    rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · simp only [Φ₀, le_refl, ↓reduceIte]; norm_num [hφ_1]
    · simp [Φ₀, not_le.mpr hgt]
  have h4 : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  let Ψ : C(AddCircle (4 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc (4 : ℝ) (-1) Φ₀, AddCircle.liftIoc_continuous hΦ₀_per hΦ₀_cont⟩
  have hΨ_pos : ∀ y ∈ Set.Icc (-1 : ℝ) 1, Ψ (y : AddCircle (4 : ℝ)) = (φ y : ℂ) := by
    intro y hy; rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · have hcoe : ((-1 : ℝ) : AddCircle (4 : ℝ)) =
          (((-1 : ℝ) + (4 : ℝ) : ℝ) : AddCircle (4 : ℝ)) :=
        (AddCircle.coe_add_period (4 : ℝ) (-1)).symm
      change AddCircle.liftIoc (4 : ℝ) (-1) Φ₀ ((-1 : ℝ) : AddCircle (4 : ℝ)) = _
      rw [hcoe, AddCircle.liftIoc_coe_apply (by norm_num), ← hΦ₀_per]; simp [Φ₀, hφ_neg1]
    · change AddCircle.liftIoc (4 : ℝ) (-1) Φ₀ (y : AddCircle (4 : ℝ)) = _
      rw [AddCircle.liftIoc_coe_apply ⟨hgt, by linarith [hy.2]⟩]; simp [Φ₀, hy.2]
  have hΨ_neg : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Ψ ((-2 - y : ℝ) : AddCircle (4 : ℝ)) = -(φ y : ℂ) := by
    intro y hy
    have hcoe : ((-2 - y : ℝ) : AddCircle (4 : ℝ)) =
        (((-2 - y) + (4 : ℝ) : ℝ) : AddCircle (4 : ℝ)) :=
      (AddCircle.coe_add_period (4 : ℝ) (-2 - y)).symm
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · change AddCircle.liftIoc (4 : ℝ) (-1) Φ₀ ((-2 - (1 : ℝ) : ℝ) : AddCircle (4 : ℝ)) = _
      rw [hcoe, AddCircle.liftIoc_coe_apply (by norm_num)]
      have heq1 : (-2 - (1 : ℝ)) + (4 : ℝ) = 1 := by norm_num
      simp [heq1, Φ₀, hφ_1]
    · have hgt1 : ¬ ((-2 - y) + (4 : ℝ) ≤ 1) := by linarith
      change AddCircle.liftIoc (4 : ℝ) (-1) Φ₀ ((-2 - y : ℝ) : AddCircle (4 : ℝ)) = _
      rw [hcoe, AddCircle.liftIoc_coe_apply ⟨by linarith [hy.1], by linarith [hy.1]⟩]
      simp only [Φ₀, hgt1, ite_false, show 2 - ((-2 - y) + 4) = y by ring]
  have hdense : Ψ ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier
    (4 : ℝ)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hdense ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_mem
  let coeff : ℤ → ℝ := fun m ↦
    if m ∈ c.support then
      (c m * (Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 2) * Complex.I)).re
    else 0
  have hmode : ∀ (m : ℤ) (y : ℝ),
      ((c m * (AddCircle.fourier (T := (4 : ℝ)) m (y : AddCircle (4 : ℝ)) -
        AddCircle.fourier (T := (4 : ℝ)) m ((-2 - y : ℝ) : AddCircle (4 : ℝ)))) / 2).re =
        (c m * (Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 2) * Complex.I)).re *
          Real.sin ((m : ℝ) * Real.pi * (y + 1) / 2) := by
    intro m y; rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
    set α : ℝ := (m : ℝ) * Real.pi / 2
    set β : ℝ := (m : ℝ) * Real.pi * (y + 1) / 2
    have h1 : 2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ) / (4 : ℝ) =
        ((-α + β : ℝ) : ℂ) * Complex.I := by simp only [α, β]; push_cast; ring
    have h2 : 2 * Real.pi * Complex.I * (m : ℂ) * ((-2 - y : ℝ) : ℂ) / (4 : ℝ) =
        ((-α - β : ℝ) : ℂ) * Complex.I := by simp only [α, β]; push_cast; ring
    have hdiff : Complex.exp (((-α + β : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-α - β : ℝ) : ℂ) * Complex.I) =
        2 * Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 2) * Complex.I *
          (Real.sin β : ℂ) := by
      rw [show -Complex.I * (m : ℂ) * Real.pi / 2 = ((-α : ℝ) : ℂ) * Complex.I by
          simp only [α]; push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      push_cast
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-2 * Complex.sin (-↑α) * Complex.sin ↑β) * hi2
    rw [h1, h2, hdiff, show c m * (2 * Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 2) *
        Complex.I * (Real.sin β : ℂ)) / 2 =
      (c m * (Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 2) * Complex.I)) *
        (Real.sin β : ℂ) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  let N : ℕ := c.support.sup Int.natAbs + 1
  let d : ℕ → ℝ := fun k ↦ coeff (k + 1 : ℤ) - coeff (-(k + 1 : ℤ))
  let Q : C(AddCircle (4 : ℝ), ℂ) := c.sum fun m z ↦ z • AddCircle.fourier (T := (4 : ℝ)) m
  refine ⟨N, d, fun y hy ↦ ?_⟩
  simp only [dirichletSineMode_neg_one_one]
  have hIcc_ind : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, d k * Real.sin (((k : ℝ) + 1) * Real.pi * (y + 1) / 2)) =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          coeff m * Real.sin ((m : ℝ) * Real.pi * (y + 1) / 2) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hIcc_succ : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ)
            (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_succ, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      simp only [d, sub_mul, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
        Int.cast_one, Int.cast_neg]
      rw [show -((M : ℝ) + 1) * Real.pi * (y + 1) / 2 =
        -(((M : ℝ) + 1) * Real.pi * (y + 1) / 2) by ring, Real.sin_neg]
      ring
  have hsupp_sub : c.support ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun m hm ↦ by
    have hle : m.natAbs ≤ c.support.sup Int.natAbs := Finset.le_sup hm
    simp only [Finset.mem_Icc, N]; omega
  have hsum_eq :
      (∑ k ∈ Finset.range N, d k * Real.sin (((k : ℝ) + 1) * Real.pi * (y + 1) / 2)) =
        ((Q (y : AddCircle (4 : ℝ)) - Q ((-2 - y : ℝ) : AddCircle (4 : ℝ))) / 2).re := by
    rw [hIcc_ind N, ← Finset.sum_subset hsupp_sub (fun m _ hm ↦ by
      simp only [coeff, hm, ↓reduceIte, zero_mul])]
    simp only [Q, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [coeff, hm, ↓reduceIte]; rw [← mul_sub]; exact (hmode m y).symm
  rw [hsum_eq]
  have hdiff_re : φ y - ((Q (y : AddCircle (4 : ℝ)) -
      Q ((-2 - y : ℝ) : AddCircle (4 : ℝ))) / 2).re =
      (((Ψ - Q) (y : AddCircle (4 : ℝ)) -
        (Ψ - Q) ((-2 - y : ℝ) : AddCircle (4 : ℝ))) / 2).re := by
    simp only [sub_apply, hΨ_pos y hy, hΨ_neg y hy, Complex.sub_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.neg_re]
    ring
  rw [hdiff_re]
  have hb1 : ‖(Ψ - Q) (y : AddCircle (4 : ℝ))‖ ≤ dist Ψ Q :=
    (ContinuousMap.norm_coe_le_norm (Ψ - Q) _).trans_eq (dist_eq_norm Ψ Q).symm
  have hb2 : ‖(Ψ - Q) ((-2 - y : ℝ) : AddCircle (4 : ℝ))‖ ≤ dist Ψ Q :=
    (ContinuousMap.norm_coe_le_norm (Ψ - Q) _).trans_eq (dist_eq_norm Ψ Q).symm
  have hsub_le : ‖(Ψ - Q) (y : AddCircle (4 : ℝ)) -
      (Ψ - Q) ((-2 - y : ℝ) : AddCircle (4 : ℝ))‖ ≤ 2 * dist Ψ Q := by
    linarith [norm_sub_le ((Ψ - Q) (y : AddCircle (4 : ℝ)))
      ((Ψ - Q) ((-2 - y : ℝ) : AddCircle (4 : ℝ)))]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  simp only [norm_div, Complex.norm_ofNat] at *
  linarith

/-- Any continuous function `φ : ℝ → ℝ` vanishing outside `(a, b)` can be uniformly approximated on
`[a, b]` by finite linear combinations of Dirichlet sine modes `dirichletSineMode a b k`. -/
theorem exists_dirichletSineMode_approx_Icc {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_out : ∀ y ∉ Set.Ioo a b, φ y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ y ∈ Set.Icc a b,
      |φ y - ∑ k ∈ Finset.range N, c k * dirichletSineMode a b k y| < ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let T : ℝ → ℝ := fun u ↦ (b - a) / 2 * u + (a + b) / 2
  have hT_cont : Continuous T := by fun_prop
  have hφT_out : ∀ u ∉ Set.Ioo (-1 : ℝ) 1, φ (T u) = 0 := by
    intro u hu
    apply hφ_out (T u)
    intro hTu
    apply hu
    simp only [Set.mem_Ioo, T] at hTu ⊢
    constructor <;> nlinarith
  obtain ⟨N, c, hc⟩ := exists_sin_poly_approx_unit (hφ_cont.comp hT_cont) hφT_out hε
  refine ⟨N, c, fun y hy ↦ ?_⟩
  let u : ℝ := (2 * y - (a + b)) / (b - a)
  have hu_Icc : u ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [Set.mem_Icc, u]
    rw [le_div_iff₀ hba, div_le_iff₀ hba]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hTu : T u = y := by
    simp only [T, u]
    field_simp [hba.ne']
    ring
  have hmode_eq : ∀ k : ℕ, dirichletSineMode (-1) 1 k u = dirichletSineMode a b k y := by
    intro k
    rw [dirichletSineMode_neg_one_one, dirichletSineMode]
    congr 1
    simp only [u]
    field_simp [hba.ne']
    ring
  simpa [hTu, hmode_eq] using hc u hu_Icc

private lemma integrable_dirichletSine_poly (a b : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : ℕ → ℝ) (N : ℕ) :
    Integrable (fun y ↦ ∑ k ∈ Finset.range N, c k * dirichletSineMode a b k y) μ := by
  induction N with
  | zero => simp
  | succ m ihm =>
    simp only [Finset.sum_range_succ]
    refine ihm.add (Integrable.of_bound ?_ |c m| (ae_of_all _ fun y ↦ ?_))
    · exact (continuous_const.mul (continuous_dirichletSineMode a b m)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_dirichletSineMode_le_one a b m y)

private lemma integrableOn_Ioo_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IntegrableOn f (Set.Ioo a b) :=
  hf.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- If a finite measure `μ` concentrated on `(a, b)` agrees with a continuous function `g` on all
Dirichlet sine moments on `(a, b)`, then `∫ φ ∂μ = ∫ y in (a, b), g y * φ y` for all continuous `φ`
vanishing outside `(a, b)`, and `0 ≤ g y` for all `y ∈ (a, b)`. -/
theorem integral_eq_and_nonneg_of_dirichletSineMode_integral_eq
    {a b : ℝ} (hab : a < b) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ioo a b)ᶜ = 0) (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hsin : ∀ k : ℕ, ∫ y, dirichletSineMode a b k y ∂μ =
      ∫ y in Set.Ioo a b, g y * dirichletSineMode a b k y) :
    (∀ {φ : ℝ → ℝ}, Continuous φ → (∀ y ∉ Set.Ioo a b, φ y = 0) →
      ∫ y, φ y ∂μ = ∫ y in Set.Ioo a b, g y * φ y) ∧
    (∀ y ∈ Set.Ioo a b, 0 ≤ g y) := by
  have hg_abs_int : IntegrableOn (fun y ↦ |g y|) (Set.Ioo a b) :=
    (integrableOn_Ioo_of_continuousOn hg_cont.continuousOn).norm
  have hpoly : ∀ (N : ℕ) (c : ℕ → ℝ),
      ∫ y, (∑ k ∈ Finset.range N, c k * dirichletSineMode a b k y) ∂μ =
        ∫ y in Set.Ioo a b,
          g y * ∑ k ∈ Finset.range N, c k * dirichletSineMode a b k y := by
    intro N c; induction N with
    | zero => simp
    | succ M ih =>
      have hμ_step : Integrable (fun y ↦ c M * dirichletSineMode a b M y) μ :=
        Integrable.of_bound
          (continuous_const.mul (continuous_dirichletSineMode a b M)).aestronglyMeasurable |c M|
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_dirichletSineMode_le_one a b M y))
      have hsum_cont : Continuous (fun y ↦ ∑ k ∈ Finset.range M,
          c k * dirichletSineMode a b k y) := by
        have := fun k : ℕ ↦ continuous_dirichletSineMode a b k
        fun_prop
      have hv1 : IntegrableOn
          (fun y ↦ g y * ∑ k ∈ Finset.range M, c k * dirichletSineMode a b k y) (Set.Ioo a b) :=
        integrableOn_Ioo_of_continuousOn (hg_cont.mul hsum_cont).continuousOn
      have hv2 : IntegrableOn
          (fun y ↦ g y * (c M * dirichletSineMode a b M y)) (Set.Ioo a b) :=
        integrableOn_Ioo_of_continuousOn
          (hg_cont.mul (continuous_const.mul (continuous_dirichletSineMode a b M))).continuousOn
      have hrhs : (fun y ↦ g y * ∑ k ∈ Finset.range (M + 1), c k * dirichletSineMode a b k y) =
          (fun y ↦ (g y * ∑ k ∈ Finset.range M, c k * dirichletSineMode a b k y) +
            g y * (c M * dirichletSineMode a b M y)) :=
        funext fun y ↦ by rw [Finset.sum_range_succ, mul_add]
      have hlhs : (fun y ↦ ∑ k ∈ Finset.range (M + 1), c k * dirichletSineMode a b k y) =
          (fun y ↦ (∑ k ∈ Finset.range M, c k * dirichletSineMode a b k y) +
            c M * dirichletSineMode a b M y) :=
        funext fun y ↦ Finset.sum_range_succ _ _
      have hterm : (fun y ↦ g y * (c M * dirichletSineMode a b M y)) =
          fun y ↦ c M * (g y * dirichletSineMode a b M y) :=
        funext fun y ↦ by ring
      rw [hlhs, hrhs, integral_add (integrable_dirichletSine_poly a b μ c M) hμ_step,
        integral_add hv1 hv2, ih, hterm, integral_const_mul, integral_const_mul, hsin M]
  have hcont_eq : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ y ∉ Set.Ioo a b, φ y = 0) →
      ∫ y, φ y ∂μ = ∫ y in Set.Ioo a b, g y * φ y := by
    intro φ hφ_cont hφ_out
    have hφ_int : Integrable φ μ := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b)
        hφ_cont.continuousOn
      refine Integrable.of_bound hφ_cont.aestronglyMeasurable (max M 0) (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ Set.Icc a b
      · exact (hM y hy).trans (le_max_left _ _)
      · simp [hφ_out y (fun h ↦ hy (Set.Ioo_subset_Icc_self h))]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let C : ℝ := μ.real Set.univ + ∫ y in Set.Ioo a b, |g y|
    have hC_pos : 0 < C + 1 := by
      have h1 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
      have h2 : 0 ≤ ∫ y in Set.Ioo a b, |g y| := integral_nonneg fun _ ↦ abs_nonneg _
      linarith
    obtain ⟨N, c, hc⟩ := exists_dirichletSineMode_approx_Icc hab hφ_cont hφ_out (div_pos hε hC_pos)
    let S : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range N, c k * dirichletSineMode a b k y
    have hS_cont : Continuous S := by
      have := fun k : ℕ ↦ continuous_dirichletSineMode a b k
      fun_prop
    have hb1 : |∫ y, φ y ∂μ - ∫ y, S y ∂μ| ≤ (ε / (C + 1)) * μ.real Set.univ := by
      rw [← integral_sub hφ_int (integrable_dirichletSine_poly a b μ c N)]
      have hae : ∀ᵐ y ∂μ, ‖φ y - S y‖ ≤ ε / (C + 1) := by
        rw [ae_iff]
        exact measure_mono_null (fun y (hy : ¬ ‖φ y - S y‖ ≤ ε / (C + 1)) ↦
          show y ∈ (Set.Ioo a b)ᶜ from
            fun hy_in ↦ hy (hc y (Set.Ioo_subset_Icc_self hy_in)).le) hsupp
      exact (norm_integral_le_of_norm_le_const hae).trans_eq (by ring)
    have hb2 : |(∫ y in Set.Ioo a b, g y * φ y) - (∫ y in Set.Ioo a b, g y * S y)| ≤
        (ε / (C + 1)) * ∫ y in Set.Ioo a b, |g y| := by
      have hgφ : IntegrableOn (fun y ↦ g y * φ y) (Set.Ioo a b) :=
        integrableOn_Ioo_of_continuousOn (hg_cont.mul hφ_cont).continuousOn
      have hgS : IntegrableOn (fun y ↦ g y * S y) (Set.Ioo a b) :=
        integrableOn_Ioo_of_continuousOn (hg_cont.mul hS_cont).continuousOn
      rw [← integral_sub hgφ hgS, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun y ↦ norm_nonneg (g y * φ y - g y * S y)) (hg_abs_int.const_mul _) ?_)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun y hy ↦ ?_
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hc y (Set.Ioo_subset_Icc_self hy)).le (abs_nonneg _)
    rw [hpoly N c] at hb1
    rw [Real.dist_eq]
    calc
      |∫ y, φ y ∂μ - ∫ y in Set.Ioo a b, g y * φ y|
        ≤ |∫ y, φ y ∂μ - ∫ y in Set.Ioo a b, g y * S y| +
            |(∫ y in Set.Ioo a b, g y * φ y) - (∫ y in Set.Ioo a b, g y * S y)| := by
          have htri := abs_add_le (∫ y, φ y ∂μ - ∫ y in Set.Ioo a b, g y * S y)
            ((∫ y in Set.Ioo a b, g y * S y) - (∫ y in Set.Ioo a b, g y * φ y))
          rw [abs_sub_comm (∫ y in Set.Ioo a b, g y * S y)] at htri
          simpa using htri
      _ ≤ (ε / (C + 1)) * C := by
          have : (ε / (C + 1)) * μ.real Set.univ +
              (ε / (C + 1)) * ∫ y in Set.Ioo a b, |g y| = (ε / (C + 1)) * C := by
            simp only [C]; ring
          linarith
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]; nlinarith
  refine ⟨hcont_eq, fun y₀ hy₀ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (-g y₀ / 2)
    (by linarith)
  let δ : ℝ := min (δ₀ / 2) (min ((y₀ - a) / 2) ((b - y₀) / 2))
  have hδ_pos : 0 < δ := by
    simp only [δ, lt_min_iff]; exact ⟨by linarith, by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have hδ1 : δ ≤ (y₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (b - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let bump : ℝ → ℝ := fun y ↦ max 0 (1 - |y - y₀| / δ)
  have hbump_cont : Continuous bump := by fun_prop
  have hbump_out : ∀ y ∉ Set.Ioo a b, bump y = 0 := by
    intro y hy; simp only [bump, max_eq_left_iff, sub_nonpos, one_le_div hδ_pos]
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
    rcases hy with hle | hge
    · rw [abs_of_nonpos (by linarith [hy₀.1])]; linarith
    · rw [abs_of_nonneg (by linarith [hy₀.2])]; linarith
  have hμ_nonneg : 0 ≤ ∫ y, bump y ∂μ := integral_nonneg fun _ ↦ le_max_left 0 _
  rw [hcont_eq hbump_cont hbump_out] at hμ_nonneg
  have hgb_nonpos : ∀ y ∈ Set.Ioo a b, g y * bump y ≤ 0 := by
    intro y _
    by_cases hdist : |y - y₀| < δ
    · have hdist₀ : dist y y₀ < δ₀ := by
        rw [Real.dist_eq]; linarith [show δ ≤ δ₀ / 2 from min_le_left _ _]
      have hgy : g y < 0 := by
        have := Real.dist_eq (g y) (g y₀) ▸ hδ₀ hdist₀; linarith [(abs_lt.mp this).2]
      exact mul_nonpos_of_nonpos_of_nonneg hgy.le (le_max_left 0 _)
    · push Not at hdist
      simp [bump, max_eq_left (sub_nonpos.mpr ((one_le_div hδ_pos).mpr hdist))]
  have hpos_int : 0 < ∫ y in Set.Ioo a b, -(g y * bump y) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ neg_nonneg.mpr (hgb_nonpos y hy))
      (integrableOn_Ioo_of_continuousOn (hg_cont.mul hbump_cont).neg.continuousOn)]
    have hsub_Ioo : Set.Ioo (y₀ - δ / 2) (y₀ + δ / 2) ⊆
        Function.support (fun y ↦ -(g y * bump y)) ∩ Set.Ioo a b := by
      intro z hz
      refine ⟨?_, by constructor <;> linarith [hz.1, hz.2, hy₀.1, hy₀.2]⟩
      simp only [Function.mem_support, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
      have hdist₀ : dist z y₀ < δ₀ := by
        rw [Real.dist_eq, abs_lt]; have hδ' : δ ≤ δ₀ / 2 := min_le_left _ _
        constructor <;> linarith [hz.1, hz.2]
      have hgz : g z < 0 := by
        have := Real.dist_eq (g z) (g y₀) ▸ hδ₀ hdist₀; linarith [(abs_lt.mp this).2]
      have hbz : 0 < bump z := by
        simp only [bump, lt_max_iff]; right
        rw [sub_pos, div_lt_one hδ_pos, abs_lt]; constructor <;> linarith [hz.1, hz.2]
      exact ⟨hgz.ne, hbz.ne'⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]; linarith) (measure_mono hsub_Ioo)
  rw [integral_neg] at hpos_int; linarith

/-- A function continuous on `[a, b]` (`a < b`) whose Dirichlet sine moments vanish on `(a, b)`
is identically zero on `[a, b]`. -/
theorem eq_zero_on_Icc_of_dirichletSineMode_integral_eq_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hsin : ∀ k : ℕ, ∫ y in Set.Ioo a b, g y * dirichletSineMode a b k y = 0) :
    ∀ y ∈ Set.Icc a b, g y = 0 := by
  let gExt : ℝ → ℝ := fun y ↦ g (max a (min b y))
  have hgExt_cont : Continuous gExt := by
    have hclamp_cont : Continuous (fun y : ℝ ↦ max a (min b y)) := by fun_prop
    have hclamp_mem : ∀ y : ℝ, max a (min b y) ∈ Set.Icc a b := fun y ↦
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    exact hg_cont.comp_continuous hclamp_cont hclamp_mem
  have hgExt_eq : ∀ y ∈ Set.Icc a b, gExt y = g y := fun y hy ↦ by
    simp [gExt, min_eq_right hy.2, max_eq_right hy.1]
  have hsin_ext : ∀ k : ℕ,
      ∫ y, dirichletSineMode a b k y ∂(0 : Measure ℝ) =
        ∫ y in Set.Ioo a b, gExt y * dirichletSineMode a b k y := by
    intro k
    rw [integral_zero_measure]
    have hcongr : Set.EqOn (fun y ↦ gExt y * dirichletSineMode a b k y)
        (fun y ↦ g y * dirichletSineMode a b k y) (Set.Ioo a b) := fun y hy ↦ by
      dsimp only
      rw [hgExt_eq y (Set.Ioo_subset_Icc_self hy)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, hsin k]
  have hsin_neg : ∀ k : ℕ,
      ∫ y, dirichletSineMode a b k y ∂(0 : Measure ℝ) =
        ∫ y in Set.Ioo a b, (-gExt y) * dirichletSineMode a b k y := by
    intro k
    have := hsin_ext k
    rw [integral_zero_measure] at this ⊢
    simp_rw [neg_mul]
    rw [integral_neg, ← this, neg_zero]
  have hnonneg := (integral_eq_and_nonneg_of_dirichletSineMode_integral_eq hab 0 (by simp)
    gExt hgExt_cont hsin_ext).2
  have hnonpos := (integral_eq_and_nonneg_of_dirichletSineMode_integral_eq hab 0 (by simp)
    (fun y ↦ -gExt y) hgExt_cont.neg hsin_neg).2
  have hzero_Ioo : ∀ y ∈ Set.Ioo a b, gExt y = 0 := fun y hy ↦
    le_antisymm (neg_nonneg.mp (hnonpos y hy)) (hnonneg y hy)
  have hzero_Icc : ∀ y ∈ Set.Icc a b, gExt y = 0 := by
    have hcl : closure (Set.Ioo a b) = Set.Icc a b := closure_Ioo hab.ne
    intro y hy
    rw [← hcl] at hy
    exact mem_closure_iff_seq_limit.mp hy |>.elim fun u ⟨hu_mem, hu_lim⟩ ↦
      tendsto_nhds_unique (hgExt_cont.continuousAt.tendsto.comp hu_lim)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hzero_Ioo (u n) (hu_mem n)).symm))
  intro y hy
  rw [← hgExt_eq y hy]
  exact hzero_Icc y hy

/-- If a finite measure `μ` concentrated on `(a, b)` (`a < b`) has the same Dirichlet sine moments
as a continuous function `g : ℝ → ℝ`, then `μ` is the density measure of `g` with respect to
Lebesgue measure restricted to `(a, b)`. -/
theorem measure_eq_withDensity_of_dirichletSineMode_integral_eq
    {a b : ℝ} (hab : a < b) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ioo a b)ᶜ = 0) (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hsin : ∀ k : ℕ, ∫ y, dirichletSineMode a b k y ∂μ =
      ∫ y in Set.Ioo a b, g y * dirichletSineMode a b k y) :
    μ = (volume.restrict (Set.Ioo a b)).withDensity fun y ↦ ENNReal.ofReal (g y) := by
  obtain ⟨hcont_eq, hg_nonneg_Ioo⟩ :=
    integral_eq_and_nonneg_of_dirichletSineMode_integral_eq hab μ hsupp g hg_cont hsin
  have hg_int : IntegrableOn g (Set.Ioo a b) :=
    integrableOn_Ioo_of_continuousOn hg_cont.continuousOn
  let ν : Measure ℝ :=
    (volume.restrict (Set.Ioo a b)).withDensity fun y ↦ ENNReal.ofReal (g y)
  have hν_supp : ν (Set.Ioo a b)ᶜ = 0 := by
    simp [ν, withDensity_apply _ measurableSet_Ioo.compl]
  have hIoo_eq : ∀ {c d : ℝ}, a ≤ c → c < d → d ≤ b → μ (Set.Ioo c d) = ν (Set.Ioo c d) := by
    intro c d hc hcd hd
    let tent : ℕ → ℝ → ℝ := fun m y ↦
      max 0 (min 1 (min ((m : ℝ) * (y - c)) ((m : ℝ) * (d - y))))
    have htent_cont : ∀ m : ℕ, Continuous (tent m) := fun _ ↦ by fun_prop
    have htent_out : ∀ (m : ℕ) (y : ℝ), y ∉ Set.Ioo a b → tent m y = 0 := by
      intro m y hy; simp only [tent, max_eq_left_iff, min_le_iff]
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
      rcases hy with hle | hge
      · right; left; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      · right; right; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    have htent_lim : ∀ y : ℝ,
        Tendsto (fun m : ℕ ↦ tent m y) atTop
          (𝓝 ((Set.Ioo c d).indicator (1 : ℝ → ℝ) y)) := by
      intro y; by_cases hy : y ∈ Set.Ioo c d
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
        have hyc : 0 < y - c := sub_pos.mpr hy.1
        have hyd : 0 < d - y := sub_pos.mpr hy.2
        obtain ⟨N, hN⟩ := exists_nat_gt (max ((y - c)⁻¹) ((d - y)⁻¹))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
        have hm' : max ((y - c)⁻¹) ((d - y)⁻¹) ≤ (m : ℝ) := hN.le.trans (Nat.cast_le.mpr hm)
        have h1 : 1 ≤ (m : ℝ) * (y - c) := by
          rw [← inv_le_iff_one_le_mul₀ hyc]; exact (le_max_left _ _).trans hm'
        have h2 : 1 ≤ (m : ℝ) * (d - y) := by
          rw [← inv_le_iff_one_le_mul₀ hyd]; exact (le_max_right _ _).trans hm'
        simp [tent, le_min h1 h2]
      · rw [Set.indicator_of_notMem hy]
        have heq : (fun m : ℕ ↦ tent m y) = fun _ ↦ 0 := by
          ext m; simp only [tent, max_eq_left_iff, min_le_iff]
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
          rcases hy with hle | hge
          · right; left; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
          · right; right; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        rw [heq]; exact tendsto_const_nhds
    have htent_bound : ∀ (m : ℕ) (y : ℝ), ‖tent m y‖ ≤ 1 := fun m y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left _ _)
    have hlim_μ : Tendsto (fun m : ℕ ↦ ∫ y, tent m y ∂μ) atTop (𝓝 (μ.real (Set.Ioo c d))) := by
      have h := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
        (fun m ↦ (htent_cont m).aestronglyMeasurable) (integrable_const (1 : ℝ) (μ := μ))
        (fun m ↦ ae_of_all _ (htent_bound m)) (ae_of_all _ htent_lim)
      simpa [integral_indicator measurableSet_Ioo] using h
    have hlim_g : Tendsto (fun m : ℕ ↦ ∫ y in Set.Ioo a b, g y * tent m y) atTop
        (𝓝 (∫ y in Set.Ioo c d, g y)) := by
      have h := tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ |g y|)
        (fun m ↦ (hg_cont.mul (htent_cont m)).aestronglyMeasurable) hg_int.norm
        (fun m ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; simp only [Pi.mul_apply, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (htent_bound m y))
        (ae_of_all _ fun y ↦ (tendsto_const_nhds.mul (htent_lim y)))
      have hind : (fun y ↦ g y * (Set.Ioo c d).indicator (1 : ℝ → ℝ) y) =
          (Set.Ioo c d).indicator g := by ext y; by_cases hy : y ∈ Set.Ioo c d <;> simp [hy]
      rw [hind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo hc hd)] at h
      exact h
    rw [show (fun m : ℕ ↦ ∫ y, tent m y ∂μ) =
        fun m : ℕ ↦ ∫ y in Set.Ioo a b, g y * tent m y from
      funext fun m ↦ hcont_eq (htent_cont m) (htent_out m)] at hlim_μ
    have hreal_eq : μ.real (Set.Ioo c d) = ∫ y in Set.Ioo c d, g y :=
      tendsto_nhds_unique hlim_μ hlim_g
    have hν_apply : ν (Set.Ioo c d) = ENNReal.ofReal (∫ y in Set.Ioo c d, g y) := by
      have hsub_Ioo : Set.Ioo c d ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hc hd
      rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_Ioo,
        ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set hsub_Ioo)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ hg_nonneg_Ioo y (hsub_Ioo hy))]
    rw [hν_apply, ← hreal_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (μ := μ) _)]
  have huniv_eq : μ Set.univ = ν Set.univ := by
    rw [← measure_add_measure_compl measurableSet_Ioo (μ := μ), hsupp, add_zero,
      ← measure_add_measure_compl measurableSet_Ioo (μ := ν), hν_supp, add_zero,
      hIoo_eq le_rfl hab le_rfl]
  refine MeasureTheory.ext_of_generate_finite
    (⋃ (q₁ : ℚ) (q₂ : ℚ) (_ : q₁ < q₂), {Set.Ioo (q₁ : ℝ) (q₂ : ℝ)})
    Real.borel_eq_generateFrom_Ioo_rat Real.isPiSystem_Ioo_rat (fun s hs ↦ ?_) huniv_eq
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨q₁, q₂, _, rfl⟩ := hs
  have hμs : μ (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) =
      μ (Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ∩ Set.Ioo a b) := by
    rw [← measure_inter_add_sdiff (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) measurableSet_Ioo,
      measure_mono_null (Set.sdiff_subset_compl _ _) hsupp, add_zero]
  have hνs : ν (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) =
      ν (Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ∩ Set.Ioo a b) := by
    rw [← measure_inter_add_sdiff (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) measurableSet_Ioo,
      measure_mono_null (Set.sdiff_subset_compl _ _) hν_supp, add_zero]
  rw [hμs, hνs, Set.Ioo_inter_Ioo]
  by_cases hlt : max (q₁ : ℝ) a < min (q₂ : ℝ) b
  · exact hIoo_eq (le_max_right _ _) hlt (min_le_right _ _)
  · rw [Set.Ioo_eq_empty hlt, measure_empty, measure_empty]

/-- Sharpness witness for open-interval support: the Dirac mass `Measure.dirac a` at the left
endpoint is supported on `[a, b]` and has zero Dirichlet sine moments for all `k : ℕ`, yet does
not coincide with the zero density measure on `(a, b)`. -/
theorem dirac_left_dirichletSineMode_integral_eq_zero {a b : ℝ} (_hab : a < b) :
    (∀ k : ℕ, ∫ y, dirichletSineMode a b k y ∂Measure.dirac a =
      ∫ y in Set.Ioo a b, (0 : ℝ) * dirichletSineMode a b k y) ∧
    Measure.dirac a ≠ (volume.restrict (Set.Ioo a b)).withDensity fun _ ↦ 0 := by
  refine ⟨fun k ↦ ?_, fun h ↦ ?_⟩
  · simp [integral_dirac]
  · have heval := congrArg (fun m : Measure ℝ ↦ m {a}) h
    simp at heval

end Real

end
end
