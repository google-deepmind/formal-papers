module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Equispaced Lagrange Interpolation, Inverse Inequalities, and Taylor Error Bounds

Reusable 1D Lagrange finite element infrastructure on `[a, b]` for degree `k : ℕ` equispaced bases:
1. Interval $L^2$, $L^\infty$, and $H^1$ seminorms, affine rescaling, and the 1D Agmon inequality.
2. Equispaced degree-$k$ Lagrange basis and nodal interpolant on `[a, b]`, partition of unity for
   all `k : ℕ`, affine covariance, reflection symmetry (`1 ≤ k`), and polynomial reproduction.
3. Explicit positive $k$-only reference bounds, scale-free $C^1$ derivative stability, and nodal
   $L^\infty$ and $L^2$ Ciarlet–Markov inverse inequalities.
4. Taylor $L^2$ and $H^1$ interpolation error bounds ($1 \le m \le k + 1$) and quadratic witness.

## Main declarations

* Seminorms and Agmon inequality: `l2NormSq1D`, `l2Norm1D`, `linfNorm1D`, `h1SeminormSq1D`,
  `l2NormSq1D_comp_affine`, `l2NormSq1D_deriv_comp_affine`, `sq_abs_le_l2NormSq1D_add_deriv`.
* Equispaced Lagrange basis and interpolant: `refNode`, `localNode`, `refBasisPoly`, `refBasis`,
  `scaledBasis`, `lagrangeInterp1D`, `sum_refBasis_eq_one`, `sum_scaledBasis_eq_one`,
  `lagrangeInterp1D_comp_affine`, `lagrangeInterp1D_comp_sub`, `lagrangeInterp1D_eval_poly`.
* Stability and inverse bounds: `refBasisLinfConst`, `refBasisDerivLinfConst`, `ciarletInv1DConst`,
  `abs_scaledBasis_le`, `abs_deriv_scaledBasis_le`, `abs_lagrangeInterp1D_le`,
  `abs_deriv_lagrangeInterp1D_le_of_deriv_le`, `l2NormSq1D_deriv_lagrangeInterp1D_le_linf`,
  `l2NormSq1D_deriv_lagrangeInterp1D_le_l2NormSq1D`.
* Taylor error bounds and witness: `lagrangeL2Const1D`, `lagrangeH1Const1D`,
  `l2NormSq1D_sub_lagrangeInterp1D_le`, `l2NormSq1D_deriv_sub_lagrangeInterp1D_le`,
  `l2NormSq1D_quad_sub_lagrangeInterp1D_one`, `l2NormSq1D_quad_sub_lagrangeInterp1D_one_pos`.

## References

* Jin Zhang, Yanhui Lv, *Finite element method for singularly perturbed problems with two
  parameters on a Bakhvalov-type mesh in 2D*, arXiv:2011.12718 (2020) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace FiniteElement.AnisotropicLagrange

open MeasureTheory Polynomial Set

/-! ### 1. 1D $L^2$, $L^\infty$, and $H^1$ Seminorms and Agmon Trace Inequality -/

section NormsAndAgmon

/-- Squared $L^2$ seminorm `∫ x in a..b, (f x) ^ 2` of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def l2NormSq1D (a b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in a..b, (f x) ^ 2

theorem l2NormSq1D_def (a b : ℝ) (f : ℝ → ℝ) : l2NormSq1D a b f = ∫ x in a..b, (f x) ^ 2 := rfl

/-- $L^2$ seminorm `Real.sqrt (l2NormSq1D a b f)` of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def l2Norm1D (a b : ℝ) (f : ℝ → ℝ) : ℝ := Real.sqrt (l2NormSq1D a b f)

theorem l2Norm1D_def (a b : ℝ) (f : ℝ → ℝ) : l2Norm1D a b f = Real.sqrt (l2NormSq1D a b f) := rfl

/-- Supremum seminorm `sSup ((fun x ↦ |f x|) '' Set.Icc a b)` of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def linfNorm1D (a b : ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |f x|) '' Set.Icc a b)

theorem linfNorm1D_def (a b : ℝ) (f : ℝ → ℝ) :
    linfNorm1D a b f = sSup ((fun x ↦ |f x|) '' Set.Icc a b) := rfl

/-- Squared $H^1$ seminorm `l2NormSq1D a b (deriv f)` of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def h1SeminormSq1D (a b : ℝ) (f : ℝ → ℝ) : ℝ := l2NormSq1D a b (deriv f)

theorem h1SeminormSq1D_def (a b : ℝ) (f : ℝ → ℝ) :
    h1SeminormSq1D a b f = l2NormSq1D a b (deriv f) := rfl

@[simp] theorem l2NormSq1D_zero (a b : ℝ) : l2NormSq1D a b (fun _ ↦ 0) = 0 := by
  simp [l2NormSq1D_def]

@[simp] theorem l2Norm1D_zero (a b : ℝ) : l2Norm1D a b (fun _ ↦ 0) = 0 := by simp [l2Norm1D_def]

@[simp] theorem l2NormSq1D_neg (a b : ℝ) (f : ℝ → ℝ) :
    l2NormSq1D a b (fun x ↦ -f x) = l2NormSq1D a b f := by simp [l2NormSq1D_def]

/-- For `a ≤ b`, the squared $L^2$ seminorm `l2NormSq1D a b f` is nonnegative. -/
theorem l2NormSq1D_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) : 0 ≤ l2NormSq1D a b f :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- The $L^2$ seminorm `l2Norm1D a b f` is nonnegative. -/
theorem l2Norm1D_nonneg (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ l2Norm1D a b f := Real.sqrt_nonneg _

/-- The supremum seminorm `linfNorm1D a b f` is nonnegative. -/
theorem linfNorm1D_nonneg (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ linfNorm1D a b f :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg (f x))

/-- For `a ≤ b`, the squared $H^1$ seminorm `h1SeminormSq1D a b f` is nonnegative. -/
theorem h1SeminormSq1D_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) : 0 ≤ h1SeminormSq1D a b f :=
  l2NormSq1D_nonneg hab (deriv f)

@[simp, grind =] theorem sq_l2Norm1D {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (l2Norm1D a b f) ^ 2 = l2NormSq1D a b f := Real.sq_sqrt (l2NormSq1D_nonneg hab f)

@[simp] theorem l2NormSq1D_const_mul (a b c : ℝ) (f : ℝ → ℝ) :
    l2NormSq1D a b (fun x ↦ c * f x) = c ^ 2 * l2NormSq1D a b f := by
  simp only [l2NormSq1D_def, mul_pow, intervalIntegral.integral_const_mul]

/-- Pointwise bound `|f x| ≤ linfNorm1D a b f` for continuous `f` on `Set.Icc a b`. -/
theorem abs_le_linfNorm1D {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : |f x| ≤ linfNorm1D a b f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Least-upper-bound property `linfNorm1D a b f ≤ M` from a pointwise bound on `Set.Icc a b`. -/
theorem linfNorm1D_le_of_forall_le {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : linfNorm1D a b f ≤ M :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Pointwise bound `|f x| ≤ M` on `Set.Icc a b` implies `l2NormSq1D a b f ≤ M ^ 2 * (b - a)`. -/
theorem l2NormSq1D_le_of_forall_abs_le {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : l2NormSq1D a b f ≤ M ^ 2 * (b - a) := by
  by_cases hint : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b
  · calc l2NormSq1D a b f ≤ ∫ _ in a..b, M ^ 2 :=
          intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun x hx ↦ by
            rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg (f x)) (hM x hx) 2
      _ = M ^ 2 * (b - a) := by simp [mul_comm]
  · rw [l2NormSq1D_def, intervalIntegral.integral_undef hint]
    exact mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hab)

/-- Young's inequality for `l2NormSq1D` of a sum of two square-integrable functions on `[a, b]`. -/
theorem l2NormSq1D_add_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b) :
    l2NormSq1D a b (fun x ↦ f x + g x) ≤ 2 * l2NormSq1D a b f + 2 * l2NormSq1D a b g := by
  by_cases hfg : IntervalIntegrable (fun x ↦ (f x + g x) ^ 2) volume a b
  · refine (intervalIntegral.integral_mono_on hab hfg ((hf.const_mul 2).add (hg.const_mul 2))
      fun x _ ↦ by nlinarith [sq_nonneg (f x - g x)]).trans_eq ?_
    rw [intervalIntegral.integral_add (hf.const_mul 2) (hg.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      l2NormSq1D_def, l2NormSq1D_def]
  · rw [l2NormSq1D_def, intervalIntegral.integral_undef hfg]
    linarith [l2NormSq1D_nonneg hab f, l2NormSq1D_nonneg hab g]

/-- Young's inequality for `l2NormSq1D` of a difference of two square-integrable functions. -/
theorem l2NormSq1D_sub_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b) :
    l2NormSq1D a b (fun x ↦ f x - g x) ≤ 2 * l2NormSq1D a b f + 2 * l2NormSq1D a b g := by
  simpa only [sub_eq_add_neg, l2NormSq1D_neg] using
    l2NormSq1D_add_le hab hf (by simpa using hg : IntervalIntegrable (fun x ↦ (-g x) ^ 2) _ a b)

/-- Finite Cauchy–Schwarz inequality for `l2NormSq1D` of a finset sum on `[a, b]`. -/
theorem l2NormSq1D_sum_le {ι : Type*} (s : Finset ι) {a b : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (fun x ↦ (f i x) ^ 2) volume a b) :
    l2NormSq1D a b (fun x ↦ ∑ i ∈ s, f i x) ≤ (s.card : ℝ) * ∑ i ∈ s, l2NormSq1D a b (f i) := by
  by_cases hsum : IntervalIntegrable (fun x ↦ (∑ i ∈ s, f i x) ^ 2) volume a b
  · have hsum_sq : IntervalIntegrable (fun x ↦ ∑ i ∈ s, (f i x) ^ 2) volume a b :=
      (IntervalIntegrable.sum s fun i hi ↦ hf i hi).congr fun x _ ↦ Finset.sum_apply x s _
    refine (intervalIntegral.integral_mono_on hab hsum (hsum_sq.const_mul _)
      fun _ _ ↦ sq_sum_le_card_mul_sum_sq).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hf]; rfl
  · rw [l2NormSq1D_def, intervalIntegral.integral_undef hsum]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ l2NormSq1D_nonneg hab (f i))

private lemma deriv_comp_affine_aux (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun u ↦ f (a + u * (b - a))) t = (b - a) * deriv f (a + t * (b - a)) := by
  have hfun : (fun u ↦ f (a + u * (b - a))) = ((fun y ↦ f (y + a)) <| (b - a) * ·) := by
    ext u; dsimp; ring_nf
  rw [hfun, deriv_comp_mul_left (b - a) (fun y ↦ f (y + a)) t, smul_eq_mul, deriv_comp_add_const]
  ring_nf

private lemma iteratedDeriv_comp_affine_aux (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv m (fun u ↦ f (a + u * (b - a))) t =
      (b - a) ^ m * iteratedDeriv m f (a + t * (b - a)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field, deriv_comp_affine_aux,
      ← iteratedDeriv_succ]; ring

/-- Affine rescaling of `l2NormSq1D` from `[a, b]` (`a ≠ b`) to the unit interval `[0, 1]`. -/
theorem l2NormSq1D_comp_affine {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ) :
    l2NormSq1D 0 1 (fun t ↦ f (a + t * (b - a))) = (b - a)⁻¹ * l2NormSq1D a b f := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hfun : (fun t ↦ (f (a + t * (b - a))) ^ 2) =
      fun t ↦ (fun x ↦ (f x) ^ 2) (a + (b - a) * t) := by ext t; ring_nf
  rw [l2NormSq1D_def, hfun, intervalIntegral.integral_comp_add_mul (fun x ↦ (f x) ^ 2) hba a,
    smul_eq_mul]; simp [l2NormSq1D_def]

/-- Affine rescaling of `l2NormSq1D` of `deriv` from `[a, b]` (`a ≠ b`) to `[0, 1]`. -/
theorem l2NormSq1D_deriv_comp_affine {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ) :
    l2NormSq1D 0 1 (deriv (fun t ↦ f (a + t * (b - a)))) = (b - a) * l2NormSq1D a b (deriv f) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [funext (deriv_comp_affine_aux a b f), l2NormSq1D_const_mul, l2NormSq1D_comp_affine hab]
  field_simp [hba]

private lemma l2NormSq1D_iteratedDeriv_comp_affine {a b : ℝ} (hab : a ≠ b) (m : ℕ) (f : ℝ → ℝ) :
    l2NormSq1D 0 1 (iteratedDeriv m (fun t ↦ f (a + t * (b - a)))) =
      (b - a) ^ (2 * m) * ((b - a)⁻¹ * l2NormSq1D a b (iteratedDeriv m f)) := by
  rw [funext (iteratedDeriv_comp_affine_aux a b m f), l2NormSq1D_const_mul,
    l2NormSq1D_comp_affine hab, ← pow_mul, mul_comm m 2]

private lemma sq_integral_abs_zero_one_le {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    (∫ τ in (0 : ℝ)..1, |h τ|) ^ 2 ≤ l2NormSq1D 0 1 h := by
  set I : ℝ := ∫ τ in (0 : ℝ)..1, |h τ|
  have habs_int : IntervalIntegrable (fun τ ↦ |h τ|) volume 0 1 :=
    hh.abs.intervalIntegrable_of_Icc zero_le_one
  have hsq_int : IntervalIntegrable (fun τ ↦ (h τ) ^ 2) volume 0 1 :=
    (hh.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..1, (|h τ| - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun τ _ ↦ sq_nonneg _
  have hexp : (fun τ ↦ (|h τ| - I) ^ 2) = fun τ ↦ ((h τ) ^ 2 - 2 * I * |h τ|) + I ^ 2 := by
    ext τ; have := sq_abs (h τ); ring_nf; linarith
  rw [hexp, intervalIntegral.integral_add (hsq_int.sub (habs_int.const_mul (2 * I)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hsq_int (habs_int.const_mul (2 * I)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, smul_eq_mul, one_mul] at hnonneg; rw [l2NormSq1D_def]; nlinarith

private lemma sq_le_l2NormSq1D_zero_one_add_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ (1 : ℕ) u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (u t) ^ 2 ≤ 2 * l2NormSq1D 0 1 u + 2 * l2NormSq1D 0 1 (deriv u) := by
  have hdu_cont : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hdu_abs_int : IntervalIntegrable (fun τ ↦ |deriv u τ|) volume 0 1 :=
    hdu_cont.abs.intervalIntegrable 0 1
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (u t) ^ 2 ≤ 2 * (u s) ^ 2 + 2 * l2NormSq1D 0 1 (deriv u) := fun s hs ↦ by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun τ _ ↦ hu.differentiable one_ne_zero τ) (hdu_cont.intervalIntegrable s t)
    have hsub : Set.uIoc s t ⊆ Set.uIoc 0 1 := by
      rw [Set.uIoc_of_le zero_le_one]; intro τ hτ; rcases le_total s t with hst | hts
      · rw [Set.uIoc_of_le hst] at hτ; exact ⟨hs.1.trans_lt hτ.1, hτ.2.trans ht.2⟩
      · rw [Set.uIoc_of_ge hts] at hτ; exact ⟨ht.1.trans_lt hτ.1, hτ.2.trans hs.2⟩
    have h1 : |∫ τ in s..t, deriv u τ| ≤ abs (∫ τ in s..t, |deriv u τ|) := by
      rcases le_total s t with hst | hts
      · exact (intervalIntegral.abs_integral_le_integral_abs hst).trans (le_abs_self _)
      · rw [intervalIntegral.integral_symm t s, abs_neg, intervalIntegral.integral_symm t s,
          abs_neg]; exact (intervalIntegral.abs_integral_le_integral_abs hts).trans (le_abs_self _)
    have h2 := (h1.trans (intervalIntegral.abs_integral_mono_interval hsub
      (ae_of_all _ fun τ ↦ abs_nonneg (deriv u τ)) hdu_abs_int)).trans_eq
      (abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _))
    have hsq_ftc : (u t - u s) ^ 2 ≤ l2NormSq1D 0 1 (deriv u) := by
      rw [← hftc, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans
        (sq_integral_abs_zero_one_le hdu_cont.continuousOn)
    nlinarith [sq_nonneg (u s - (u t - u s))]
  have hu_sq_int : IntervalIntegrable (fun s ↦ (u s) ^ 2) volume 0 1 :=
    (hu.continuous.pow 2).intervalIntegrable 0 1
  have hint_le := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    ((hu_sq_int.const_mul 2).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hu_sq_int.const_mul 2)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hint_le
  simp only [sub_zero, smul_eq_mul, one_mul] at hint_le; rwa [l2NormSq1D_def]

/-- **1D Agmon / trace inequality**: for `a < b`, `g ∈ C^1(ℝ)`, and `x ∈ [a, b]`,
`(g x) ^ 2 ≤ 2 * (b - a)⁻¹ * l2NormSq1D a b g + 2 * (b - a) * l2NormSq1D a b (deriv g)`. -/
theorem sq_abs_le_l2NormSq1D_add_deriv {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (1 : ℕ) g) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (g x) ^ 2 ≤ 2 * (b - a)⁻¹ * l2NormSq1D a b g + 2 * (b - a) * l2NormSq1D a b (deriv g) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu : ContDiff ℝ (1 : ℕ) (fun t ↦ g (a + t * (b - a))) :=
    hg.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have ht : (x - a) / (b - a) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have h01 := sq_le_l2NormSq1D_zero_one_add_deriv hu ht
  rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel, l2NormSq1D_comp_affine hab.ne,
    l2NormSq1D_deriv_comp_affine hab.ne] at h01; linarith

end NormsAndAgmon

/-! ### 2. Equispaced Degree-$k$ Lagrange Basis and Nodal Interpolant on `[a, b]` -/

section LagrangeBasisAndInterpolant

/-- Reference equispaced node `s / k` on `[0, 1]` for `s : Fin (k + 1)`. -/
noncomputable def refNode (k : ℕ) (s : Fin (k + 1)) : ℝ := (s : ℝ) / (k : ℝ)

theorem refNode_def (k : ℕ) (s : Fin (k + 1)) : refNode k s = (s : ℝ) / (k : ℝ) := rfl

/-- Physical equispaced node `a + refNode k s * (b - a)` on `[a, b]` for `s : Fin (k + 1)`. -/
noncomputable def localNode (k : ℕ) (a b : ℝ) (s : Fin (k + 1)) : ℝ := a + refNode k s * (b - a)

theorem localNode_def (k : ℕ) (a b : ℝ) (s : Fin (k + 1)) :
    localNode k a b s = a + refNode k s * (b - a) := rfl

/-- Reference degree-$k$ Lagrange cardinal basis polynomial at node `s : Fin (k + 1)`. -/
noncomputable def refBasisPoly (k : ℕ) (s : Fin (k + 1)) : Polynomial ℝ :=
  Lagrange.basis Finset.univ (refNode k) s

theorem refBasisPoly_def (k : ℕ) (s : Fin (k + 1)) :
    refBasisPoly k s = Lagrange.basis Finset.univ (refNode k) s := rfl

/-- Reference degree-$k$ Lagrange basis function `t ↦ (refBasisPoly k s).eval t`. -/
noncomputable def refBasis (k : ℕ) (s : Fin (k + 1)) (t : ℝ) : ℝ := (refBasisPoly k s).eval t

theorem refBasis_def (k : ℕ) (s : Fin (k + 1)) (t : ℝ) :
    refBasis k s t = (refBasisPoly k s).eval t := rfl

/-- Affine-scaled degree-$k$ Lagrange basis function `x ↦ refBasis k s ((x - a) / (b - a))`. -/
noncomputable def scaledBasis (k : ℕ) (a b : ℝ) (s : Fin (k + 1)) (x : ℝ) : ℝ :=
  refBasis k s ((x - a) / (b - a))

theorem scaledBasis_def (k : ℕ) (a b : ℝ) (s : Fin (k + 1)) (x : ℝ) :
    scaledBasis k a b s x = refBasis k s ((x - a) / (b - a)) := rfl

/-- Equispaced degree-$k$ 1D Lagrange nodal interpolant on `[a, b]`. -/
noncomputable def lagrangeInterp1D (k : ℕ) (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ s : Fin (k + 1), f (localNode k a b s) * scaledBasis k a b s x

theorem lagrangeInterp1D_def (k : ℕ) (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lagrangeInterp1D k a b f x =
      ∑ s : Fin (k + 1), f (localNode k a b s) * scaledBasis k a b s x := rfl

@[simp, grind =] theorem refNode_zero (k : ℕ) : refNode k 0 = 0 := by simp [refNode_def]

@[simp, grind =] theorem refNode_last {k : ℕ} (hk : 1 ≤ k) : refNode k (Fin.last k) = 1 := by
  simp [refNode_def, (Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0)]

@[simp, grind =] theorem localNode_zero (k : ℕ) (a b : ℝ) : localNode k a b 0 = a := by
  simp [localNode_def]

@[simp, grind =] theorem localNode_last {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    localNode k a b (Fin.last k) = b := by rw [localNode_def, refNode_last hk]; ring

/-- Every reference node `refNode k s` belongs to `[0, 1]`. -/
theorem refNode_mem_Icc (k : ℕ) (s : Fin (k + 1)) : refNode k s ∈ Set.Icc 0 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [refNode_def]
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact ⟨div_nonneg (Nat.cast_nonneg s) hkpos.le,
      (div_le_one hkpos).mpr (by exact_mod_cast Nat.le_of_lt_succ s.isLt)⟩

/-- Whenever `a ≤ b`, every equispaced local node `localNode k a b s` belongs to `[a, b]`. -/
theorem localNode_mem_Icc (k : ℕ) {a b : ℝ} (hab : a ≤ b) (s : Fin (k + 1)) :
    localNode k a b s ∈ Set.Icc a b := by
  obtain ⟨ht0, ht1⟩ := refNode_mem_Icc k s; have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [localNode_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- For `1 ≤ k`, the reference node map `refNode k` is strictly increasing. -/
theorem strictMono_refNode {k : ℕ} (hk : 1 ≤ k) : StrictMono (refNode k) := fun _ _ hsr ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hsr) (Nat.cast_pos.mpr hk)

/-- For every `k : ℕ`, the reference node map `refNode k : Fin (k + 1) → ℝ` is injective. -/
theorem injective_refNode (k : ℕ) : Function.Injective (refNode k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro s r _; rw [Fin.eq_zero s, Fin.eq_zero r]
  · exact (strictMono_refNode hk).injective

/-- For `1 ≤ k` and `a < b`, the physical node map `localNode k a b` is strictly increasing. -/
theorem strictMono_localNode {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b) :
    StrictMono (localNode k a b) := fun _ _ hsr ↦ by
  rw [localNode_def, localNode_def]
  linarith [mul_lt_mul_of_pos_right (strictMono_refNode hk hsr) (sub_pos.mpr hab)]

private lemma refNode_rev {k : ℕ} (hk : 1 ≤ k) (s : Fin (k + 1)) :
    refNode k (Fin.rev s) = 1 - refNode k s := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [refNode_def, refNode_def, Fin.val_rev, show k + 1 - (s + 1) = k - s by omega,
    Nat.cast_sub (Nat.le_of_lt_succ s.isLt)]; field_simp [hk0]

private lemma refBasisPoly_mem_degreeLE (k : ℕ) (s : Fin (k + 1)) :
    refBasisPoly k s ∈ Polynomial.degreeLE ℝ k := by
  rw [Polynomial.mem_degreeLE, refBasisPoly_def,
    Lagrange.degree_basis (injective_refNode k).injOn (Finset.mem_univ s)]; simp

@[simp, grind =] theorem refBasis_eval_refNode (k : ℕ) (s r : Fin (k + 1)) :
    refBasis k s (refNode k r) = if s = r then 1 else 0 := by
  rw [refBasis_def, refBasisPoly_def]; split_ifs with hsr
  · subst hsr; exact Lagrange.eval_basis_self (injective_refNode k).injOn (Finset.mem_univ s)
  · exact Lagrange.eval_basis_of_ne hsr (Finset.mem_univ r)

@[simp, grind =] theorem scaledBasis_eval_localNode (k : ℕ) {a b : ℝ} (hab : a ≠ b)
    (s r : Fin (k + 1)) : scaledBasis k a b s (localNode k a b r) = if s = r then 1 else 0 := by
  rw [scaledBasis_def, localNode_def, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.symm), refBasis_eval_refNode]

@[simp, grind =] theorem lagrangeInterp1D_eval_localNode (k : ℕ) {a b : ℝ} (hab : a ≠ b)
    (f : ℝ → ℝ) (s : Fin (k + 1)) :
    lagrangeInterp1D k a b f (localNode k a b s) = f (localNode k a b s) := by
  simp [lagrangeInterp1D_def, scaledBasis_eval_localNode k hab]

/-- Partition of unity for the reference Lagrange basis `refBasis k` for every `k : ℕ`. -/
@[simp] theorem sum_refBasis_eq_one (k : ℕ) (t : ℝ) : ∑ s : Fin (k + 1), refBasis k s t = 1 := by
  simp_rw [refBasis_def, refBasisPoly_def, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (injective_refNode k).injOn Finset.univ_nonempty, Polynomial.eval_one]

/-- Partition of unity for the scaled Lagrange basis `scaledBasis k a b` for every `k : ℕ`. -/
@[simp] theorem sum_scaledBasis_eq_one (k : ℕ) (a b x : ℝ) :
    ∑ s : Fin (k + 1), scaledBasis k a b s x = 1 := by
  simp_rw [scaledBasis_def]; exact sum_refBasis_eq_one k _

/-- Smoothness (`ContDiff ℝ n`) of each reference Lagrange basis function `refBasis k s`. -/
theorem contDiff_refBasis {n : WithTop ℕ∞} (k : ℕ) (s : Fin (k + 1)) :
    ContDiff ℝ n (refBasis k s) := by
  rw [show refBasis k s = fun t : ℝ ↦ (refBasisPoly k s).aeval t by ext t; simp [refBasis_def]]
  exact (refBasisPoly k s).contDiff_aeval n

/-- Smoothness (`ContDiff ℝ n`) of each scaled Lagrange basis function `scaledBasis k a b s`. -/
theorem contDiff_scaledBasis {n : WithTop ℕ∞} (k : ℕ) (a b : ℝ) (s : Fin (k + 1)) :
    ContDiff ℝ n (scaledBasis k a b s) := by
  rw [show scaledBasis k a b s = fun x ↦ refBasis k s ((x - a) * (b - a)⁻¹) by
    ext x; simp [scaledBasis_def, div_eq_mul_inv]]
  exact (contDiff_refBasis k s).comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

/-- Smoothness (`ContDiff ℝ n`) of the nodal Lagrange interpolant `lagrangeInterp1D k a b f`. -/
theorem contDiff_lagrangeInterp1D {n : WithTop ℕ∞} (k : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    ContDiff ℝ n (lagrangeInterp1D k a b f) :=
  ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_scaledBasis k a b s)

/-- Additivity of `lagrangeInterp1D` in the interpolated function. -/
theorem lagrangeInterp1D_add (k : ℕ) (a b : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    lagrangeInterp1D k a b (fun t ↦ f t + g t) x =
      lagrangeInterp1D k a b f x + lagrangeInterp1D k a b g x := by
  simp only [lagrangeInterp1D_def, add_mul, Finset.sum_add_distrib]

/-- Subtraction linearity of `lagrangeInterp1D` in the interpolated function. -/
theorem lagrangeInterp1D_sub (k : ℕ) (a b : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    lagrangeInterp1D k a b (fun t ↦ f t - g t) x =
      lagrangeInterp1D k a b f x - lagrangeInterp1D k a b g x := by
  simp only [lagrangeInterp1D_def, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `lagrangeInterp1D` in the interpolated function. -/
theorem lagrangeInterp1D_const_mul (k : ℕ) (a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lagrangeInterp1D k a b (fun t ↦ c * f t) x = c * lagrangeInterp1D k a b f x := by
  simp only [lagrangeInterp1D_def, mul_assoc, ← Finset.mul_sum]

@[simp] theorem lagrangeInterp1D_const (k : ℕ) (a b c x : ℝ) :
    lagrangeInterp1D k a b (fun _ ↦ c) x = c := by
  rw [lagrangeInterp1D_def, ← Finset.mul_sum, sum_scaledBasis_eq_one, mul_one]

/-- `lagrangeInterp1D` maps the zero function to `0`. -/
theorem lagrangeInterp1D_zero (k : ℕ) (a b x : ℝ) :
    lagrangeInterp1D k a b (fun _ ↦ 0) x = 0 := lagrangeInterp1D_const k a b 0 x

/-- Reference-to-element affine covariance of `lagrangeInterp1D` when `a ≠ b`. -/
theorem lagrangeInterp1D_comp_affine (k : ℕ) {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ) (t : ℝ) :
    lagrangeInterp1D k 0 1 (fun u ↦ f (a + u * (b - a))) t =
      lagrangeInterp1D k a b f (a + t * (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [lagrangeInterp1D_def, localNode_def, scaledBasis_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have harg : (a + t * (b - a) - a) / (b - a) = (t - 0) / (1 - 0) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hba]; ring
  rw [harg]; ring_nf

private lemma comp_affine_degree_lt_card (k : ℕ) (c d : ℝ) {P : Polynomial ℝ}
    (hP : P ∈ Polynomial.degreeLE ℝ k) :
    (P.comp (Polynomial.C c + Polynomial.X * Polynomial.C d)).degree <
      (Finset.univ : Finset (Fin (k + 1))).card := by
  have hlin : (Polynomial.C c + Polynomial.X * Polynomial.C d).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hnd : (P.comp (Polynomial.C c + Polynomial.X * Polynomial.C d)).natDegree ≤ k :=
    Polynomial.natDegree_comp_le.trans <|
      (Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP))
        hlin).trans (by simp)
  rw [Finset.card_univ, Fintype.card_fin]
  exact (Polynomial.degree_le_of_natDegree_le hnd).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k))

private lemma refBasis_rev {k : ℕ} (hk : 1 ≤ k) (s : Fin (k + 1)) (t : ℝ) :
    refBasis k (Fin.rev s) (1 - t) = refBasis k s t := by
  let Q : Polynomial ℝ :=
    (refBasisPoly k (Fin.rev s)).comp (Polynomial.C 1 + Polynomial.X * Polynomial.C (-1))
  have hdegQ := comp_affine_degree_lt_card k 1 (-1) (refBasisPoly_mem_degreeLE k (Fin.rev s))
  have hdegB : (refBasisPoly k s).degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLE.mp (refBasisPoly_mem_degreeLE k s)).trans_lt
      (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  have hpoly : Q = refBasisPoly k s := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
      (injective_refNode k).injOn hdegQ hdegB fun r _ ↦ ?_
    have hevalQ : Q.eval (refNode k r) = refBasis k (Fin.rev s) (refNode k (Fin.rev r)) := by
      simp [Q, refBasis_def, refNode_rev hk r, sub_eq_add_neg]
    rw [hevalQ, refBasis_eval_refNode, ← refBasis_def, refBasis_eval_refNode]; simp [Fin.rev_inj]
  simpa [Q, refBasis_def, sub_eq_add_neg] using congrArg (fun p ↦ p.eval t) hpoly

/-- Reflection symmetry of `lagrangeInterp1D` under `t ↦ a + b - t` for `1 ≤ k` and `a ≠ b`. -/
theorem lagrangeInterp1D_comp_sub {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≠ b)
    (f : ℝ → ℝ) (x : ℝ) :
    lagrangeInterp1D k a b (fun t ↦ f (a + b - t)) x = lagrangeInterp1D k a b f (a + b - x) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [lagrangeInterp1D_def, lagrangeInterp1D_def,
    ← Equiv.sum_comp (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩)
      (fun r ↦ f (localNode k a b r) * scaledBasis k a b r (a + b - x))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hnode : a + b - localNode k a b s = localNode k a b (Fin.rev s) := by
    rw [localNode_def, localNode_def, refNode_rev hk]; ring
  have harg : (a + b - x - a) / (b - a) = 1 - (x - a) / (b - a) := by field_simp [hba]; ring
  change f (a + b - localNode k a b s) * scaledBasis k a b s x =
    f (localNode k a b (Fin.rev s)) * scaledBasis k a b (Fin.rev s) (a + b - x)
  rw [hnode, scaledBasis_def, scaledBasis_def, harg, refBasis_rev hk]

/-- **Polynomial reproduction**: for any `k : ℕ`, `a ≠ b`, and `P ∈ Polynomial.degreeLE ℝ k`,
`lagrangeInterp1D k a b P.eval` reproduces `P.eval` identically on `ℝ`. -/
theorem lagrangeInterp1D_eval_poly (k : ℕ) {a b : ℝ} (hab : a ≠ b)
    (P : Polynomial ℝ) (hP : P ∈ Polynomial.degreeLE ℝ k) (x : ℝ) :
    lagrangeInterp1D k a b P.eval x = P.eval x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let L : Polynomial ℝ := Polynomial.C a + Polynomial.X * Polynomial.C (b - a)
  let t : ℝ := (x - a) / (b - a)
  have heval := congrArg (fun R ↦ R.eval t) (Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin (k + 1)))) (injective_refNode k).injOn
    (comp_affine_degree_lt_card k a (b - a) hP))
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at heval
  have hQt : (P.comp L).eval t = P.eval x := by
    simp only [L, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, t]; rw [div_mul_cancel₀ _ hba, add_sub_cancel]
  rw [← hQt, heval, lagrangeInterp1D_def]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp [localNode_def, scaledBasis_def, refBasis_def, refBasisPoly_def, t]

end LagrangeBasisAndInterpolant

/-! ### 3. Reference Bounds, $C^1$ Derivative Stability, and Ciarlet–Markov Inverse Inequalities -/

section ReferenceBoundsAndInverse

/-- Explicit positive $k$-only $L^\infty$ bound for the reference degree-$k$ Lagrange basis. -/
noncomputable def refBasisLinfConst (k : ℕ) : ℝ :=
  1 + ∑ s : Fin (k + 1), linfNorm1D 0 1 (refBasis k s)

theorem refBasisLinfConst_def (k : ℕ) :
    refBasisLinfConst k = 1 + ∑ s : Fin (k + 1), linfNorm1D 0 1 (refBasis k s) := rfl

/-- `refBasisLinfConst k` is strictly positive for every `k : ℕ`. -/
theorem refBasisLinfConst_pos (k : ℕ) : 0 < refBasisLinfConst k := by
  rw [refBasisLinfConst_def]
  linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ linfNorm1D_nonneg 0 1 (refBasis k s)]

/-- Explicit positive $k$-only $L^\infty$ bound for derivatives of `refBasis k` on `[0, 1]`. -/
noncomputable def refBasisDerivLinfConst (k : ℕ) : ℝ :=
  1 + ∑ s : Fin (k + 1), linfNorm1D 0 1 (deriv (refBasis k s))

theorem refBasisDerivLinfConst_def (k : ℕ) :
    refBasisDerivLinfConst k = 1 + ∑ s : Fin (k + 1), linfNorm1D 0 1 (deriv (refBasis k s)) := rfl

/-- `refBasisDerivLinfConst k` is strictly positive for every `k : ℕ`. -/
theorem refBasisDerivLinfConst_pos (k : ℕ) : 0 < refBasisDerivLinfConst k := by
  rw [refBasisDerivLinfConst_def]
  linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦
    linfNorm1D_nonneg 0 1 (deriv (refBasis k s))]

private lemma abs_refBasis_le (k : ℕ) (s : Fin (k + 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |refBasis k s t| ≤ refBasisLinfConst k := by
  have h1 := abs_le_linfNorm1D ((contDiff_refBasis (n := 0) k s).continuous.continuousOn) ht
  have h2 := Finset.single_le_sum (fun r _ ↦ linfNorm1D_nonneg 0 1 (refBasis k r))
    (Finset.mem_univ s)
  rw [refBasisLinfConst_def]; linarith

private lemma abs_deriv_refBasis_le (k : ℕ) (s : Fin (k + 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |deriv (refBasis k s) t| ≤ refBasisDerivLinfConst k := by
  have h1 := abs_le_linfNorm1D
    (((contDiff_refBasis (n := (1 : ℕ)) k s).continuous_deriv le_rfl).continuousOn) ht
  have h2 := Finset.single_le_sum (fun r _ ↦ linfNorm1D_nonneg 0 1 (deriv (refBasis k r)))
    (Finset.mem_univ s)
  rw [refBasisDerivLinfConst_def]; linarith

/-- Pointwise $L^\infty$ bound `|scaledBasis k a b s x| ≤ refBasisLinfConst k` on `[a, b]`. -/
theorem abs_scaledBasis_le {k : ℕ} {a b : ℝ} (hab : a < b) (s : Fin (k + 1))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : |scaledBasis k a b s x| ≤ refBasisLinfConst k := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [scaledBasis_def]; exact abs_refBasis_le k s
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩

/-- Pointwise derivative bound
`|deriv (scaledBasis k a b s) x| ≤ refBasisDerivLinfConst k * (b - a)⁻¹` on `[a, b]`. -/
theorem abs_deriv_scaledBasis_le {k : ℕ} {a b : ℝ} (hab : a < b) (s : Fin (k + 1))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |deriv (scaledBasis k a b s) x| ≤ refBasisDerivLinfConst k * (b - a)⁻¹ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht : (x - a) / (b - a) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  let g : ℝ → ℝ := fun z ↦ refBasis k s ((b - a)⁻¹ * z)
  have hfun : scaledBasis k a b s = fun y ↦ g (y + -a) := by
    ext y; dsimp [g]; rw [scaledBasis_def]; ring_nf
  have hd : deriv (scaledBasis k a b s) x =
      deriv (refBasis k s) ((x - a) / (b - a)) * (b - a)⁻¹ := by
    rw [hfun, deriv_comp_add_const]; dsimp [g]
    rw [deriv_comp_mul_left (b - a)⁻¹ (refBasis k s) (x + -a), smul_eq_mul]; ring_nf
  rw [hd, abs_mul, abs_of_pos (inv_pos.mpr hba)]
  exact mul_le_mul_of_nonneg_right (abs_deriv_refBasis_le k s ht) (inv_nonneg.mpr hba.le)

/-- Pointwise $L^\infty$ stability of `lagrangeInterp1D` from nodal bounds on `[a, b]`. -/
theorem abs_lagrangeInterp1D_le {k : ℕ} {a b M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hv : ∀ s : Fin (k + 1), |f (localNode k a b s)| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |lagrangeInterp1D k a b f x| ≤ (k + 1 : ℝ) * refBasisLinfConst k * M := by
  rw [lagrangeInterp1D_def]
  calc |∑ s : Fin (k + 1), f (localNode k a b s) * scaledBasis k a b s x|
      ≤ ∑ s : Fin (k + 1), |f (localNode k a b s) * scaledBasis k a b s x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin (k + 1), refBasisLinfConst k * M := Finset.sum_le_sum fun s _ ↦ by
        rw [abs_mul, mul_comm]; exact mul_le_mul (abs_scaledBasis_le hab s hx) (hv s)
          (abs_nonneg _) (refBasisLinfConst_pos k).le
    _ = (k + 1 : ℝ) * refBasisLinfConst k * M := by simp [mul_assoc]

private lemma deriv_lagrangeInterp1D_eq_sum (k : ℕ) (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    deriv (lagrangeInterp1D k a b g) x =
      ∑ s : Fin (k + 1), g (localNode k a b s) * deriv (scaledBasis k a b s) x :=
  (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (k + 1)))) fun s _ ↦
    (((contDiff_scaledBasis (n := (1 : ℕ)) k a b s).differentiable
      one_ne_zero x).hasDerivAt).const_mul (g (localNode k a b s))).deriv

/-- **1D $C^1$ derivative stability**: for `a < b`, `f ∈ C^1(ℝ)` with `|deriv f| ≤ M` on `[a, b]`,
and `x ∈ [a, b]`, the bound
`|deriv (lagrangeInterp1D k a b f) x| ≤ (k + 1 : ℝ) * refBasisDerivLinfConst k * M` holds. -/
theorem abs_deriv_lagrangeInterp1D_le_of_deriv_le (k : ℕ) {a b M : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (1 : ℕ) f) (hM : ∀ y ∈ Set.Icc a b, |deriv f y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |deriv (lagrangeInterp1D k a b f) x| ≤ (k + 1 : ℝ) * refBasisDerivLinfConst k * M := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  let g : ℝ → ℝ := fun t ↦ f t - f a
  have hshift : lagrangeInterp1D k a b f = fun y ↦ lagrangeInterp1D k a b g y + f a := by
    ext y; simp [g, lagrangeInterp1D_sub, lagrangeInterp1D_const]
  have hg_node : ∀ s : Fin (k + 1), |g (localNode k a b s)| ≤ M * (b - a) := fun s ↦ by
    have hmem := localNode_mem_Icc k hab.le s
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hf.differentiable one_ne_zero y)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hM y hy) (convex_Icc a b)
      (Set.left_mem_Icc.mpr hab.le) hmem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmem.1)] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hmem.2 a) hM0)
  rw [hshift, deriv_add_const, deriv_lagrangeInterp1D_eq_sum]
  calc |∑ s : Fin (k + 1), g (localNode k a b s) * deriv (scaledBasis k a b s) x|
      ≤ ∑ s : Fin (k + 1), |g (localNode k a b s) * deriv (scaledBasis k a b s) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin (k + 1), refBasisDerivLinfConst k * M := Finset.sum_le_sum fun s _ ↦ by
        rw [abs_mul]; exact (mul_le_mul (hg_node s) (abs_deriv_scaledBasis_le hab s hx)
          (abs_nonneg _) (mul_nonneg hM0 hba.le)).trans_eq (by field_simp [hba.ne'])
    _ = (k + 1 : ℝ) * refBasisDerivLinfConst k * M := by simp [mul_assoc]

/-- Squared $L^2$ bound `l2NormSq1D a b (scaledBasis k a b s) ≤ (refBasisLinfConst k) ^ 2 * (b - a)`
for `a < b`. -/
theorem l2NormSq1D_scaledBasis_le {k : ℕ} {a b : ℝ} (hab : a < b) (s : Fin (k + 1)) :
    l2NormSq1D a b (scaledBasis k a b s) ≤ (refBasisLinfConst k) ^ 2 * (b - a) :=
  l2NormSq1D_le_of_forall_abs_le hab.le fun _ hx ↦ abs_scaledBasis_le hab s hx

/-- Squared $L^2$ derivative bound
`l2NormSq1D a b (deriv (scaledBasis k a b s)) ≤ (refBasisDerivLinfConst k) ^ 2 * (b - a)⁻¹`
for `a < b`. -/
theorem l2NormSq1D_deriv_scaledBasis_le {k : ℕ} {a b : ℝ} (hab : a < b) (s : Fin (k + 1)) :
    l2NormSq1D a b (deriv (scaledBasis k a b s)) ≤
      (refBasisDerivLinfConst k) ^ 2 * (b - a)⁻¹ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact (l2NormSq1D_le_of_forall_abs_le hab.le fun _ hx ↦ abs_deriv_scaledBasis_le hab s hx
    ).trans_eq (by field_simp [hba.ne'])

/-- Explicit positive $k$-only Ciarlet–Markov inverse constant governing both the nodal-$L^\infty$
and $L^2$ inverse inequalities for `lagrangeInterp1D`. -/
noncomputable def ciarletInv1DConst (k : ℕ) : ℝ :=
  max ((k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2)
    ((k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 *
      (sInf ((fun c : Fin (k + 1) → ℝ ↦
        l2NormSq1D 0 1 (fun t ↦ ∑ s : Fin (k + 1), c s * refBasis k s t)) '' Metric.sphere 0 1))⁻¹)

theorem ciarletInv1DConst_def (k : ℕ) :
    ciarletInv1DConst k = max ((k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2)
      ((k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * (sInf ((fun c : Fin (k + 1) → ℝ ↦
        l2NormSq1D 0 1 (fun t ↦ ∑ s : Fin (k + 1), c s * refBasis k s t)) ''
          Metric.sphere 0 1))⁻¹) := rfl

/-- `ciarletInv1DConst k` is strictly positive for every `k : ℕ`. -/
theorem ciarletInv1DConst_pos (k : ℕ) : 0 < ciarletInv1DConst k := by
  rw [ciarletInv1DConst_def]; have := refBasisDerivLinfConst_pos k
  exact lt_max_of_lt_left (by positivity)

private noncomputable def refMassQuadForm (k : ℕ) (c : Fin (k + 1) → ℝ) : ℝ :=
  l2NormSq1D 0 1 (fun t ↦ ∑ s : Fin (k + 1), c s * refBasis k s t)

private noncomputable def refMassSphereMin (k : ℕ) : ℝ :=
  sInf (refMassQuadForm k '' Metric.sphere (0 : Fin (k + 1) → ℝ) 1)

private lemma continuous_refMassQuadForm (k : ℕ) : Continuous (refMassQuadForm k) := by
  have hform : refMassQuadForm k = fun c ↦ ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
      c r * c s * ∫ t in (0 : ℝ)..1, refBasis k r t * refBasis k s t := by
    ext c; simp only [refMassQuadForm, l2NormSq1D_def, sq, Finset.sum_mul_sum]
    have hint : ∀ r s : Fin (k + 1), IntervalIntegrable
        (fun t ↦ (c r * refBasis k r t) * (c s * refBasis k s t)) volume 0 1 := fun r s ↦
      (((contDiff_refBasis (n := 0) k r).continuous.const_mul _).mul
        ((contDiff_refBasis (n := 0) k s).continuous.const_mul _)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum fun r _ ↦
      (IntervalIntegrable.sum _ fun s _ ↦ hint r s).congr fun t _ ↦ Finset.sum_apply t _ _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun s _ ↦ hint r s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show (fun t ↦ c r * refBasis k r t * (c s * refBasis k s t)) =
      fun t ↦ (c r * c s) * (refBasis k r t * refBasis k s t) by ext t; ring,
      intervalIntegral.integral_const_mul]
  rw [hform]; fun_prop

private lemma refMassSphereMin_pos (k : ℕ) : 0 < refMassSphereMin k := by
  have hne : (Metric.sphere (0 : Fin (k + 1) → ℝ) 1).Nonempty :=
    ⟨1, by rw [mem_sphere_zero_iff_norm, norm_one]⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    (isCompact_sphere 0 1).exists_isMinOn hne (continuous_refMassQuadForm k).continuousOn
  have hc₀_ne : c₀ ≠ 0 := by rintro rfl; have h1 := mem_sphere_zero_iff_norm.mp hc₀_mem; simp at h1
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hc₀_ne; simp only [Pi.zero_apply] at hs₀
  let φ : ℝ → ℝ := fun t ↦ ∑ s : Fin (k + 1), c₀ s * refBasis k s t
  have hφ : Continuous (fun t ↦ (φ t) ^ 2) :=
    ((ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_refBasis (n := 0) k s)).continuous).pow 2
  have hpos : 0 < refMassQuadForm k c₀ := by
    refine intervalIntegral.integral_pos zero_lt_one hφ.continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨refNode k s₀, refNode_mem_Icc k s₀, ?_⟩
    change 0 < (φ (refNode k s₀)) ^ 2
    rw [show φ (refNode k s₀) = c₀ s₀ by simp [φ, refBasis_eval_refNode]]
    exact sq_pos_of_ne_zero hs₀
  exact hpos.trans_le (le_csInf (hne.image _) (by rintro _ ⟨c, hc, rfl⟩; exact hc₀_min hc))

private lemma sum_sq_le_inv_refMassSphereMin (k : ℕ) (c : Fin (k + 1) → ℝ) :
    ∑ s : Fin (k + 1), (c s) ^ 2 ≤ (k + 1 : ℝ) * (refMassSphereMin k)⁻¹ * refMassQuadForm k c := by
  by_cases hc : c = 0
  · subst hc
    have h0 : 0 ≤ (k + 1 : ℝ) * (refMassSphereMin k)⁻¹ * refMassQuadForm k 0 :=
      mul_nonneg (mul_nonneg (Nat.cast_add_one_pos k).le
        (inv_nonneg.mpr (refMassSphereMin_pos k).le)) (l2NormSq1D_nonneg zero_le_one _)
    simpa using h0
  · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : Fin (k + 1) → ℝ := ‖c‖⁻¹ • c
    have hu_mem : u ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    have hmin_le : refMassSphereMin k ≤ refMassQuadForm k u :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact l2NormSq1D_nonneg zero_le_one _⟩ ⟨u, hu_mem, rfl⟩
    have hquad_u : refMassQuadForm k u = ‖c‖⁻¹ ^ 2 * refMassQuadForm k c := by
      simp only [refMassQuadForm, u, Pi.smul_apply, smul_eq_mul]
      rw [show (fun t ↦ ∑ s : Fin (k + 1), ‖c‖⁻¹ * c s * refBasis k s t) =
        fun t ↦ ‖c‖⁻¹ * ∑ s : Fin (k + 1), c s * refBasis k s t by
          ext t; simp only [mul_assoc, ← Finset.mul_sum], l2NormSq1D_const_mul]
    have hnorm_sq : ‖c‖ ^ 2 ≤ (refMassSphereMin k)⁻¹ * refMassQuadForm k c := by
      rw [hquad_u] at hmin_le
      have h1 := mul_le_mul_of_nonneg_left hmin_le (sq_nonneg ‖c‖)
      have hcancel : ‖c‖ ^ 2 * (‖c‖⁻¹ ^ 2 * refMassQuadForm k c) = refMassQuadForm k c := by
        field_simp [hnorm_pos.ne']
      rw [hcancel] at h1
      exact (le_inv_mul_iff₀' (refMassSphereMin_pos k)).mpr (by simpa [mul_comm] using h1)
    calc ∑ s : Fin (k + 1), (c s) ^ 2
        ≤ ∑ _s : Fin (k + 1), ‖c‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ by
          rw [← sq_abs (c s)]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm c s) 2
      _ = (k + 1 : ℝ) * ‖c‖ ^ 2 := by simp
      _ ≤ (k + 1 : ℝ) * (refMassSphereMin k)⁻¹ * refMassQuadForm k c := by
          linarith [mul_le_mul_of_nonneg_left hnorm_sq (Nat.cast_add_one_pos k).le]

private lemma l2NormSq1D_deriv_lagrangeInterp1D_le_sum_sq {k : ℕ} {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) : l2NormSq1D a b (deriv (lagrangeInterp1D k a b f)) ≤
      (k + 1 : ℝ) * (refBasisDerivLinfConst k) ^ 2 * (b - a)⁻¹ *
        ∑ s : Fin (k + 1), (f (localNode k a b s)) ^ 2 := by
  have hint : ∀ s ∈ (Finset.univ : Finset (Fin (k + 1))), IntervalIntegrable
      (fun x ↦ (f (localNode k a b s) * deriv (scaledBasis k a b s) x) ^ 2) volume a b :=
    fun s _ ↦ (((((contDiff_scaledBasis (n := (1 : ℕ)) k a b s).continuous_deriv
      le_rfl).const_mul _).pow 2)).intervalIntegrable a b
  rw [funext (deriv_lagrangeInterp1D_eq_sum k a b f)]
  calc l2NormSq1D a b (fun x ↦ ∑ s : Fin (k + 1),
        f (localNode k a b s) * deriv (scaledBasis k a b s) x)
      ≤ (k + 1 : ℝ) * ∑ s : Fin (k + 1),
          l2NormSq1D a b (fun x ↦ f (localNode k a b s) * deriv (scaledBasis k a b s) x) := by
        simpa using l2NormSq1D_sum_le Finset.univ hab.le hint
    _ ≤ (k + 1 : ℝ) * ∑ s : Fin (k + 1),
          (f (localNode k a b s)) ^ 2 * ((refBasisDerivLinfConst k) ^ 2 * (b - a)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
        rw [l2NormSq1D_const_mul]
        exact mul_le_mul_of_nonneg_left (l2NormSq1D_deriv_scaledBasis_le hab s) (sq_nonneg _)
    _ = (k + 1 : ℝ) * (refBasisDerivLinfConst k) ^ 2 * (b - a)⁻¹ *
          ∑ s : Fin (k + 1), (f (localNode k a b s)) ^ 2 := by rw [← Finset.sum_mul]; ring

/-- **1D Ciarlet nodal-$L^\infty$ inverse inequality**: if `|f (localNode k a b s)| ≤ M` for all
`s` on `[a, b]` (`a < b`), then
`l2NormSq1D a b (deriv (lagrangeInterp1D k a b f)) ≤ ciarletInv1DConst k * (b - a)⁻¹ * M ^ 2`. -/
theorem l2NormSq1D_deriv_lagrangeInterp1D_le_linf {k : ℕ} {a b M : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hv : ∀ s : Fin (k + 1), |f (localNode k a b s)| ≤ M) :
    l2NormSq1D a b (deriv (lagrangeInterp1D k a b f)) ≤
      ciarletInv1DConst k * (b - a)⁻¹ * M ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsum_sq : ∑ s : Fin (k + 1), (f (localNode k a b s)) ^ 2 ≤ (k + 1 : ℝ) * M ^ 2 := by
    calc ∑ s : Fin (k + 1), (f (localNode k a b s)) ^ 2
        ≤ ∑ _s : Fin (k + 1), M ^ 2 := Finset.sum_le_sum fun s _ ↦ by
          rw [← sq_abs (f (localNode k a b s))]; exact pow_le_pow_left₀ (abs_nonneg _) (hv s) 2
      _ = (k + 1 : ℝ) * M ^ 2 := by simp
  calc l2NormSq1D a b (deriv (lagrangeInterp1D k a b f))
      ≤ (k + 1 : ℝ) * (refBasisDerivLinfConst k) ^ 2 * (b - a)⁻¹ * ((k + 1 : ℝ) * M ^ 2) :=
        (l2NormSq1D_deriv_lagrangeInterp1D_le_sum_sq hab f).trans
          (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
    _ = ((k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2) * (b - a)⁻¹ * M ^ 2 := by ring
    _ ≤ ciarletInv1DConst k * (b - a)⁻¹ * M ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hba.le)) (sq_nonneg M)

/-- **1D Markov–Ciarlet $H^1$–$L^2$ inverse inequality**: for `a < b` and any `f : ℝ → ℝ`,
`l2NormSq1D a b (deriv (lagrangeInterp1D k a b f)) ≤
  ciarletInv1DConst k * (b - a)⁻¹ ^ 2 * l2NormSq1D a b (lagrangeInterp1D k a b f)`. -/
theorem l2NormSq1D_deriv_lagrangeInterp1D_le_l2NormSq1D (k : ℕ) {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) : l2NormSq1D a b (deriv (lagrangeInterp1D k a b f)) ≤
      ciarletInv1DConst k * (b - a)⁻¹ ^ 2 * l2NormSq1D a b (lagrangeInterp1D k a b f) := by
  let c : Fin (k + 1) → ℝ := fun s ↦ f (localNode k a b s)
  have hquad_eq : refMassQuadForm k c =
      (b - a)⁻¹ * l2NormSq1D a b (lagrangeInterp1D k a b f) := by
    rw [← l2NormSq1D_comp_affine hab.ne (lagrangeInterp1D k a b f)]; simp only [refMassQuadForm]
    congr 1; ext t; rw [← lagrangeInterp1D_comp_affine k hab.ne f t, lagrangeInterp1D_def]
    simp [c, localNode_def, scaledBasis_def]
  have hsum_sq := sum_sq_le_inv_refMassSphereMin k c; rw [hquad_eq] at hsum_sq
  have hcoef : (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * (refMassSphereMin k)⁻¹ ≤
      ciarletInv1DConst k := by rw [ciarletInv1DConst_def]; exact le_max_right _ _
  calc l2NormSq1D a b (deriv (lagrangeInterp1D k a b f))
      ≤ (k + 1 : ℝ) * (refBasisDerivLinfConst k) ^ 2 * (b - a)⁻¹ *
          ((k + 1 : ℝ) * (refMassSphereMin k)⁻¹ *
            ((b - a)⁻¹ * l2NormSq1D a b (lagrangeInterp1D k a b f))) :=
        (l2NormSq1D_deriv_lagrangeInterp1D_le_sum_sq hab f).trans
          (mul_le_mul_of_nonneg_left hsum_sq (by have := sub_pos.mpr hab; positivity))
    _ = ((k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * (refMassSphereMin k)⁻¹) *
          (b - a)⁻¹ ^ 2 * l2NormSq1D a b (lagrangeInterp1D k a b f) := by ring
    _ ≤ ciarletInv1DConst k * (b - a)⁻¹ ^ 2 * l2NormSq1D a b (lagrangeInterp1D k a b f) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
          (l2NormSq1D_nonneg hab.le _)

end ReferenceBoundsAndInverse

/-! ### 4. 1D Taylor Integral-Remainder Error Bounds ($1 \le m \le k + 1$) and Quadratic Witness -/

section TaylorErrorBounds

/-- Explicit positive $k$-only constant in the 1D $L^2$-squared Lagrange interpolation error bound.
-/
noncomputable def lagrangeL2Const1D (k : ℕ) : ℝ := 2 + 2 * ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2

theorem lagrangeL2Const1D_def (k : ℕ) :
    lagrangeL2Const1D k = 2 + 2 * ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2 := rfl

/-- `lagrangeL2Const1D k` is strictly positive for every `k : ℕ`. -/
theorem lagrangeL2Const1D_pos (k : ℕ) : 0 < lagrangeL2Const1D k := by
  rw [lagrangeL2Const1D_def]; positivity

/-- Explicit positive $k$-only constant in the 1D $H^1$-squared Lagrange interpolation error bound.
-/
noncomputable def lagrangeH1Const1D (k : ℕ) : ℝ := 2 + 2 * ciarletInv1DConst k

theorem lagrangeH1Const1D_def (k : ℕ) : lagrangeH1Const1D k = 2 + 2 * ciarletInv1DConst k := rfl

/-- `lagrangeH1Const1D k` is strictly positive for every `k : ℕ`. -/
theorem lagrangeH1Const1D_pos (k : ℕ) : 0 < lagrangeH1Const1D k := by
  rw [lagrangeH1Const1D_def]; linarith [ciarletInv1DConst_pos k]

private noncomputable def maclaurinPoly (n : ℕ) (g : ℝ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j g 0) * Polynomial.X ^ j

private lemma eval_maclaurinPoly (n : ℕ) (g : ℝ → ℝ) (t : ℝ) : (maclaurinPoly n g).eval t =
    ∑ j ∈ Finset.range (n + 1), (Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j g 0 * t ^ j := by
  simp [maclaurinPoly, Polynomial.eval_finsetSum]

private lemma deriv_eval_maclaurinPoly_succ (n : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun u ↦ (maclaurinPoly (n + 1) g).eval u) t = (maclaurinPoly n (deriv g)).eval t := by
  have hd : HasDerivAt (fun u ↦ ∑ j ∈ Finset.range (n + 2),
        (Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j g 0 * u ^ j)
      (∑ j ∈ Finset.range (n + 2),
        (Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j g 0 * ((j : ℝ) * t ^ (j - 1))) t :=
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa [mul_assoc] using (hasDerivAt_pow j t).const_mul
        ((Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j g 0)
  rw [funext (eval_maclaurinPoly (n + 1) g), hd.deriv, Finset.sum_range_succ', eval_maclaurinPoly]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj0 : (j + 1 : ℝ) ≠ 0 := by positivity
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hj0, hfac]

private lemma abs_sub_maclaurinPoly_le (n : ℕ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |g t - (maclaurinPoly n g).eval t| ≤ l2Norm1D 0 1 (iteratedDeriv (n + 1) g) := by
  induction n generalizing g t with
  | zero =>
    have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
    have hftc : g t - (maclaurinPoly 0 g).eval t = ∫ τ in (0 : ℝ)..t, deriv g τ := by
      simp only [eval_maclaurinPoly, zero_add, Finset.sum_range_one, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, pow_zero, mul_one]
      exact (intervalIntegral.integral_deriv_eq_sub (fun τ _ ↦ hg.differentiable one_ne_zero τ)
        (hdg.intervalIntegrable 0 t)).symm
    have habs : |∫ τ in (0 : ℝ)..t, deriv g τ| ≤ ∫ τ in (0 : ℝ)..1, |deriv g τ| :=
      (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun _ ↦ abs_nonneg _) (hdg.abs.intervalIntegrable 0 1))
    rw [hftc, l2Norm1D_def, iteratedDeriv_one, ← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (sq_integral_abs_zero_one_le hdg.continuousOn))
  | succ n ih =>
    let P : Polynomial ℝ := maclaurinPoly (n + 1) g
    let R : ℝ → ℝ := fun u ↦ g u - P.eval u
    have hP_cd : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (fun u ↦ P.eval u) := by
      rw [show (fun u : ℝ ↦ P.eval u) = fun u ↦ P.aeval u by ext u; simp]; exact P.contDiff_aeval _
    have hdg_cd : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (deriv g) :=
      (contDiff_succ_iff_deriv.mp hg).2.2
    let M : ℝ := l2Norm1D 0 1 (iteratedDeriv (n + 2) g)
    have hdR_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv R u‖ ≤ M := fun u hu ↦ by
      have hsub : deriv R u = deriv g u - deriv (fun z ↦ P.eval z) u :=
        deriv_sub ((hg.of_le (Nat.cast_le.mpr (by omega))).differentiable one_ne_zero u)
          ((hP_cd.of_le (Nat.cast_le.mpr (by omega))).differentiable one_ne_zero u)
      have hiter : iteratedDeriv (n + 1) (deriv g) = iteratedDeriv (n + 2) g :=
        iteratedDeriv_succ'.symm
      rw [Real.norm_eq_abs, hsub, show P = maclaurinPoly (n + 1) g from rfl,
        deriv_eval_maclaurinPoly_succ]; simpa [M, hiter] using ih hdg_cd hu
    have hR0 : g 0 - P.eval 0 = 0 := by simp [P, eval_maclaurinPoly, Finset.sum_range_succ']
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (((hg.sub hP_cd).of_le (Nat.cast_le.mpr (by omega))).differentiable
        one_ne_zero) u) hdR_bound (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (l2Norm1D_nonneg 0 1 _) ht.2)

private lemma zero_one_taylor_bounds {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k + 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) g) :
    l2NormSq1D 0 1 (fun t ↦ g t - lagrangeInterp1D k 0 1 g t) ≤
        lagrangeL2Const1D k * l2NormSq1D 0 1 (iteratedDeriv m g) ∧
      l2NormSq1D 0 1 (deriv (fun t ↦ g t - lagrangeInterp1D k 0 1 g t)) ≤
        lagrangeH1Const1D k * l2NormSq1D 0 1 (iteratedDeriv m g) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hnk : n ≤ k := Nat.le_of_succ_le_succ hmk
  let P : Polynomial ℝ := maclaurinPoly n g; let R : ℝ → ℝ := fun t ↦ g t - P.eval t
  let M : ℝ := l2Norm1D 0 1 (iteratedDeriv (n + 1) g)
  have hP_deg : P ∈ Polynomial.degreeLE ℝ k := Submodule.sum_mem (Polynomial.degreeLE ℝ k)
    fun j hj ↦ Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_of_natDegree_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ j).trans
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hnk))
  have hdegP : P.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLE.mp hP_deg).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  have herr_eq : (fun t ↦ g t - lagrangeInterp1D k 0 1 g t) =
      fun t ↦ R t - lagrangeInterp1D k 0 1 R t := by
    ext t
    have hinterp := congrArg (fun Q ↦ Q.eval t) (Lagrange.eq_interpolate
      (s := (Finset.univ : Finset (Fin (k + 1)))) (strictMono_refNode hk).injective.injOn hdegP)
    have hP_repro : lagrangeInterp1D k 0 1 P.eval t = P.eval t := by
      simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, lagrangeInterp1D_def,
        localNode_def, scaledBasis_def, refBasis_def, refBasisPoly_def] using hinterp.symm
    rw [lagrangeInterp1D_sub, hP_repro]; dsimp [R]; ring
  have hP_cd : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun t ↦ P.eval t) := by
    rw [show (fun t : ℝ ↦ P.eval t) = fun t ↦ P.aeval t by ext t; simp]; exact P.contDiff_aeval _
  have hR_cd1 : ContDiff ℝ (1 : ℕ) R :=
    (hg.sub hP_cd).of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le n)))
  have hIR_cd1 : ContDiff ℝ (1 : ℕ) (lagrangeInterp1D k 0 1 R) := contDiff_lagrangeInterp1D k 0 1 R
  have hR_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |R t| ≤ M := fun _ ht ↦ abs_sub_maclaurinPoly_le n hg ht
  have hR_node : ∀ s : Fin (k + 1), |R (localNode k 0 1 s)| ≤ M := fun s ↦ by
    simpa [localNode_def] using hR_abs (refNode k s) (refNode_mem_Icc k s)
  have hM_sq : M ^ 2 = l2NormSq1D 0 1 (iteratedDeriv (n + 1) g) :=
    sq_l2Norm1D zero_le_one (iteratedDeriv (n + 1) g)
  rw [herr_eq]; refine ⟨?_, ?_⟩
  · have hR_l2 : l2NormSq1D 0 1 R ≤ M ^ 2 := by
      simpa using l2NormSq1D_le_of_forall_abs_le zero_le_one hR_abs
    have hIR_l2 : l2NormSq1D 0 1 (lagrangeInterp1D k 0 1 R) ≤
        ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2 * M ^ 2 := by
      have h := l2NormSq1D_le_of_forall_abs_le zero_le_one fun t ht ↦
        abs_lagrangeInterp1D_le zero_lt_one hR_node ht
      linarith [show ((k + 1 : ℝ) * refBasisLinfConst k * M) ^ 2 * (1 - 0) =
        ((k + 1 : ℝ) * refBasisLinfConst k) ^ 2 * M ^ 2 by ring]
    refine (l2NormSq1D_sub_le zero_le_one ((hR_cd1.continuous.pow 2).intervalIntegrable 0 1)
      ((hIR_cd1.continuous.pow 2).intervalIntegrable 0 1)).trans ?_
    rw [lagrangeL2Const1D_def, ← hM_sq]; linarith
  · have hderiv_sub : deriv (fun t ↦ R t - lagrangeInterp1D k 0 1 R t) =
        fun t ↦ deriv R t - deriv (lagrangeInterp1D k 0 1 R) t :=
      funext fun t ↦ deriv_sub (hR_cd1.differentiable one_ne_zero t)
        (hIR_cd1.differentiable one_ne_zero t)
    have hdR_l2 : l2NormSq1D 0 1 (deriv R) ≤ l2NormSq1D 0 1 (iteratedDeriv (n + 1) g) := by
      rcases n with _ | r
      · have hc : R = fun u ↦ g u - g 0 := by ext u; simp [R, P, eval_maclaurinPoly]
        rw [hc, show deriv (fun u ↦ g u - g 0) = iteratedDeriv 1 g by
          ext t; rw [deriv_sub_const, iteratedDeriv_one]]
      · have hdg_cd : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (deriv g) :=
          (contDiff_succ_iff_deriv.mp hg).2.2
        have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |deriv R t| ≤ l2Norm1D 0 1 (iteratedDeriv (r + 1) (deriv g)) := fun t ht ↦ by
          have hsub : deriv R t = deriv g t - deriv (fun u ↦ P.eval u) t :=
            deriv_sub ((hg.of_le (Nat.cast_le.mpr (by omega))).differentiable one_ne_zero t)
              ((hP_cd.of_le (Nat.cast_le.mpr (by omega))).differentiable one_ne_zero t)
          rw [hsub, show P = maclaurinPoly (r + 1) g from rfl, deriv_eval_maclaurinPoly_succ]
          exact abs_sub_maclaurinPoly_le r hdg_cd ht
        have hiter : iteratedDeriv (r + 1) (deriv g) = iteratedDeriv (r + 2) g :=
          iteratedDeriv_succ'.symm
        simpa [hiter, sq_l2Norm1D zero_le_one] using l2NormSq1D_le_of_forall_abs_le zero_le_one hpt
    have hdIR_l2 : l2NormSq1D 0 1 (deriv (lagrangeInterp1D k 0 1 R)) ≤
        ciarletInv1DConst k * l2NormSq1D 0 1 (iteratedDeriv (n + 1) g) := by
      simpa [M, hM_sq] using l2NormSq1D_deriv_lagrangeInterp1D_le_linf zero_lt_one hR_node
    rw [hderiv_sub]
    refine (l2NormSq1D_sub_le zero_le_one
      (((hR_cd1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 1)
      (((hIR_cd1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 1)).trans ?_
    rw [lagrangeH1Const1D_def]; linarith

/-- **1D Taylor $L^2$ interpolation error bound**: for `1 ≤ k`, `1 ≤ m`, `m ≤ k + 1`, `a < b`,
and `f ∈ C^m(ℝ)`,
`l2NormSq1D a b (fun x ↦ f x - lagrangeInterp1D k a b f x) ≤
  lagrangeL2Const1D k * (b - a) ^ (2 * m) * l2NormSq1D a b (iteratedDeriv m f)`. -/
theorem l2NormSq1D_sub_lagrangeInterp1D_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmk : m ≤ k + 1) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) f) :
    l2NormSq1D a b (fun x ↦ f x - lagrangeInterp1D k a b f x) ≤
      lagrangeL2Const1D k * (b - a) ^ (2 * m) * l2NormSq1D a b (iteratedDeriv m f) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hg : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun t ↦ f (a + t * (b - a))) :=
    hf.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  let E : ℝ → ℝ := fun x ↦ f x - lagrangeInterp1D k a b f x
  have h01 := (zero_one_taylor_bounds hk hm hmk hg).1
  have hp : (fun t ↦ f (a + t * (b - a)) - lagrangeInterp1D k 0 1 (fun u ↦ f (a + u * (b - a))) t) =
      fun t ↦ E (a + t * (b - a)) := by ext t; simp only [E, lagrangeInterp1D_comp_affine k hab.ne]
  rw [hp, l2NormSq1D_comp_affine hab.ne E, l2NormSq1D_iteratedDeriv_comp_affine hab.ne m f] at h01
  exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hba)).mp (by linarith)

/-- **1D Taylor $H^1$ interpolation error bound**: for `1 ≤ k`, `1 ≤ m`, `m ≤ k + 1`, `a < b`,
and `f ∈ C^m(ℝ)`,
`l2NormSq1D a b (deriv (fun x ↦ f x - lagrangeInterp1D k a b f x)) ≤
  lagrangeH1Const1D k * (b - a) ^ (2 * (m - 1)) * l2NormSq1D a b (iteratedDeriv m f)`. -/
theorem l2NormSq1D_deriv_sub_lagrangeInterp1D_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmk : m ≤ k + 1) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) f) :
    l2NormSq1D a b (deriv (fun x ↦ f x - lagrangeInterp1D k a b f x)) ≤
      lagrangeH1Const1D k * (b - a) ^ (2 * (m - 1)) * l2NormSq1D a b (iteratedDeriv m f) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hg : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun t ↦ f (a + t * (b - a))) :=
    hf.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  let E : ℝ → ℝ := fun x ↦ f x - lagrangeInterp1D k a b f x
  have h01 := (zero_one_taylor_bounds hk hm hmk hg).2
  have hp : (fun t ↦ f (a + t * (b - a)) - lagrangeInterp1D k 0 1 (fun u ↦ f (a + u * (b - a))) t) =
      fun t ↦ E (a + t * (b - a)) := by ext t; simp only [E, lagrangeInterp1D_comp_affine k hab.ne]
  rw [hp, l2NormSq1D_deriv_comp_affine hab.ne E, l2NormSq1D_iteratedDeriv_comp_affine hab.ne m f,
    show 2 * m = 2 * (m - 1) + 2 by omega, pow_add] at h01
  have hcancel : (b - a) ^ (2 * (m - 1)) * (b - a) ^ 2 *
      ((b - a)⁻¹ * l2NormSq1D a b (iteratedDeriv m f)) =
      (b - a) * ((b - a) ^ (2 * (m - 1)) * l2NormSq1D a b (iteratedDeriv m f)) := by
    field_simp [hba.ne']
  rw [hcancel] at h01; exact (mul_le_mul_iff_of_pos_left hba).mp (by linarith)

/-- Exact $L^2$-squared interpolation error `h ^ 5 / 30` for `x ↦ x ^ 2` under degree-`1`
Lagrange interpolation on `[0, h]` (`0 < h`). -/
theorem l2NormSq1D_quad_sub_lagrangeInterp1D_one {h : ℝ} (hh : 0 < h) :
    l2NormSq1D 0 h (fun x ↦ x ^ 2 - lagrangeInterp1D 1 0 h (fun t ↦ t ^ 2) x) = h ^ 5 / 30 := by
  have hinterp : ∀ x : ℝ, lagrangeInterp1D 1 0 h (fun t ↦ t ^ 2) x = h * x := fun x ↦ by
    rw [lagrangeInterp1D_def, Fin.sum_univ_two]
    have h1 : localNode 1 0 h 1 = h := localNode_last le_rfl 0 h
    have hb1 : scaledBasis 1 0 h 1 x = x / h := by
      rw [scaledBasis_def, refBasis_def, refBasisPoly_def,
        show (Finset.univ : Finset (Fin 2)) = {1, 0} by decide,
        Lagrange.basis_pair_left (by decide : (1 : Fin 2) ≠ 0), Lagrange.basisDivisor]
      simp [refNode_def, sub_zero]
    rw [localNode_zero, zero_pow two_ne_zero, zero_mul, zero_add, h1, hb1]; field_simp [hh.ne']
  simp_rw [hinterp]
  let F : ℝ → ℝ := fun x ↦ x ^ 5 / 5 - h * x ^ 4 / 2 + h ^ 2 * x ^ 3 / 3
  have hderiv : ∀ x ∈ Set.uIcc 0 h, HasDerivAt F ((x ^ 2 - h * x) ^ 2) x := fun x _ ↦
    ((((hasDerivAt_pow 5 x).div_const 5).sub (((hasDerivAt_pow 4 x).const_mul h).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul (h ^ 2)).div_const 3)).congr_deriv (by ring)
  rw [l2NormSq1D_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x ↦ (x ^ 2 - h * x) ^ 2).intervalIntegrable 0 h)]
  simp only [F]; ring

/-- Strict positivity of the quadratic degree-`1` Lagrange interpolation error on `[0, h]` for
`0 < h`. -/
theorem l2NormSq1D_quad_sub_lagrangeInterp1D_one_pos {h : ℝ} (hh : 0 < h) :
    0 < l2NormSq1D 0 h (fun x ↦ x ^ 2 - lagrangeInterp1D 1 0 h (fun t ↦ t ^ 2) x) := by
  rw [l2NormSq1D_quad_sub_lagrangeInterp1D_one hh]; positivity

end TaylorErrorBounds

end FiniteElement.AnisotropicLagrange
