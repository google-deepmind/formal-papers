module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Univariate $hp$-Projector and Gevrey Polynomial Approximation on `[-1, 1]`

Constructs `Approximation.legendreProjIcc` and the Costabel–Dauge–Schwab $C^{k-1}$-conforming
univariate $hp$-projector `Approximation.hpProjector` on `[-1, 1]`, establishes its degree,
reproduction, endpoint-interpolation, $H^k$-stability, and exact factorial-ratio $L^2$ error
bounds, and proves exponential $W^{1,\infty}([-1, 1])$ approximation for Gevrey functions.

## Main declarations

* `Approximation.legendreCoeffIcc`, `Approximation.legendreProjIcc`,
  `Approximation.integral_sub_legendreProjIcc_sq_le_factorial_ratio`.
* `Approximation.polyAntideriv`, `Approximation.hpProjector`, `Approximation.hpProjector_poly`,
  `Approximation.hpProjector_idem`, `Approximation.iterate_derivative_hpProjector`,
  `Approximation.eval_neg_one_iterate_derivative_hpProjector_within`,
  `Approximation.eval_one_iterate_derivative_hpProjector_within`.
* `Approximation.exists_hpProjector_sobolev_stability`,
  `Approximation.integral_sub_iterate_derivative_hpProjector_sq_le`.
* `Approximation.exists_gevrey_poly_approx_within`, `Approximation.exists_gevrey_poly_approx`,
  `Approximation.exists_gevrey_poly_approx_sup`.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Polynomial Real Topology
namespace Approximation

private lemma uDiffIcc : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
private lemma idw_eq_id {u : ℝ → ℝ} {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    iteratedDerivWithin n u (Icc (-1 : ℝ) 1) t = iteratedDeriv n u t := by
  rw [iteratedDerivWithin, iteratedDeriv, iteratedFDerivWithin_congr_set
      (Filter.eventuallyEqSet_univ.mpr (Icc_mem_nhds ht.1 ht.2)) n, iteratedFDerivWithin_univ]
private lemma integral_congr_Ioo {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (-1 : ℝ) 1, f t = g t) :
    ∫ t in (-1 : ℝ)..1, f t = ∫ t in (-1 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h
private lemma integral_idw_congr {u : ℝ → ℝ} (n : ℕ) (G : ℝ → ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, G t (iteratedDerivWithin n u (Icc (-1 : ℝ) 1) t) =
      ∫ t in (-1 : ℝ)..1, G t (iteratedDeriv n u t) :=
  integral_congr_Ioo fun _ ht ↦ by rw [idw_eq_id ht]
private lemma idw_idw (u : ℝ → ℝ) (k : ℕ) :
    ∀ r : ℕ, iteratedDerivWithin r (iteratedDerivWithin k u (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) =
      iteratedDerivWithin (r + k) u (Icc (-1 : ℝ) 1)
  | 0 => by simp [iteratedDerivWithin_zero]
  | r + 1 => by
      rw [iteratedDerivWithin_succ, idw_idw u k r, ← iteratedDerivWithin_succ, Nat.succ_add]
private lemma cd_idw_add :
    ∀ (j m : ℕ) {u : ℝ → ℝ}, ContDiffOn ℝ (j + m : ℕ) u (Icc (-1 : ℝ) 1) →
      ContDiffOn ℝ m (iteratedDerivWithin j u (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1)
  | 0, _, _, hu => by simpa [iteratedDerivWithin_zero] using hu
  | j + 1, m, _, hu => by
      rw [iteratedDerivWithin_succ']
      exact cd_idw_add j m (hu.derivWithin uDiffIcc (by norm_cast; omega))
private lemma hasDerivAt_cd1 {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc (-1 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt h (derivWithin h (Icc (-1 : ℝ) 1) t) t :=
  ((hh.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
private lemma eval_sum_C_mul_legendre (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (∑ m ∈ Finset.range n, Polynomial.C (c m) * Polynomial.legendre m).eval t =
      ∑ m ∈ Finset.range n, c m * (Polynomial.legendre m).eval t := by
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom t) (fun m ↦ Polynomial.C (c m) * Polynomial.legendre m) _
private lemma cd_poly (q : ℝ[X]) (m : ℕ) : ContDiff ℝ m (fun t : ℝ ↦ q.eval t) := by
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simpa only [Polynomial.eval_add] using h₁.add h₂
  | monomial n _ =>
    have hpow : ContDiff ℝ m (fun t : ℝ ↦ t ^ n) := contDiff_id.pow n
    simpa only [Polynomial.eval_monomial] using contDiff_const.mul hpow
private lemma idw_poly (q : ℝ[X]) :
    ∀ (j : ℕ) {t : ℝ}, t ∈ (Icc (-1 : ℝ) 1) →
      iteratedDerivWithin j (fun s : ℝ ↦ q.eval s) (Icc (-1 : ℝ) 1) t =
        ((Polynomial.derivative^[j]) q).eval t
  | 0, _, _ => by simp [iteratedDerivWithin_zero]
  | j + 1, t, ht => by
    have hc : EqOn (iteratedDerivWithin j (fun s : ℝ ↦ q.eval s) (Icc (-1 : ℝ) 1))
        (fun s ↦ ((Polynomial.derivative^[j]) q).eval s) (Icc (-1 : ℝ) 1) :=
      fun _ hs ↦ idw_poly q j hs
    rw [iteratedDerivWithin_succ, Function.iterate_succ_apply', derivWithin_congr hc (hc ht),
      (((Polynomial.derivative^[j]) q).hasDerivAt t).hasDerivWithinAt.derivWithin (uDiffIcc t ht)]
private lemma idw_sub_poly (q : ℝ[X]) :
    ∀ (l : ℕ) {u : ℝ → ℝ}, ContDiffOn ℝ l u (Icc (-1 : ℝ) 1) → ∀ {t : ℝ}, t ∈ (Icc (-1 : ℝ) 1) →
      iteratedDerivWithin l (fun s ↦ u s - q.eval s) (Icc (-1 : ℝ) 1) t =
        iteratedDerivWithin l u (Icc (-1 : ℝ) 1) t - ((Polynomial.derivative^[l]) q).eval t
  | 0, _, _, _, _ => by simp [iteratedDerivWithin_zero]
  | l + 1, u, hu, t, ht => by
    have ⟨hu_l, hul1⟩ := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin uDiffIcc).mp hu
    have hc : EqOn (iteratedDerivWithin l (fun s ↦ u s - q.eval s) (Icc (-1 : ℝ) 1))
        (fun s ↦ iteratedDerivWithin l u (Icc (-1 : ℝ) 1) s -
          ((Polynomial.derivative^[l]) q).eval s) (Icc (-1 : ℝ) 1) :=
      fun _ hs ↦ idw_sub_poly q l hu_l hs
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, Function.iterate_succ_apply',
      derivWithin_congr hc (hc ht), derivWithin_fun_sub (hul1.differentiableOn one_ne_zero t ht)
        (((Polynomial.derivative^[l]) q).hasDerivAt t).differentiableAt.differentiableWithinAt,
      (((Polynomial.derivative^[l]) q).hasDerivAt t).hasDerivWithinAt.derivWithin (uDiffIcc t ht)]
private lemma integral_mono_subinterval {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a d)) (hnn : ∀ t ∈ Icc a d, 0 ≤ f t) :
    ∫ t in b..c, f t ≤ ∫ t in a..d, f t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (Icc_subset_Icc le_rfl (hbc.trans hcd))).intervalIntegrable_of_Icc hab)
    ((hf.mono (Icc_subset_Icc hab hcd)).intervalIntegrable_of_Icc hbc)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (Icc_subset_Icc le_rfl hcd)).intervalIntegrable_of_Icc (hab.trans hbc))
    ((hf.mono (Icc_subset_Icc (hab.trans hbc) le_rfl)).intervalIntegrable_of_Icc hcd)
  linarith [intervalIntegral.integral_nonneg (μ := volume) hab
      fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hbc.trans hcd)⟩,
    intervalIntegral.integral_nonneg (μ := volume) hcd
      fun t ht ↦ hnn t ⟨(hab.trans hbc).trans ht.1, ht.2⟩]

section LegendreProjIcc
/-- The `m`-th unnormalized Legendre Fourier coefficient on `[-1, 1]`,
$\hat{f}_m = \frac{2m+1}{2} \int_{-1}^1 f(t) P_m(t)\,dt$. -/
@[expose] def legendreCoeffIcc (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  ((2 * (m : ℝ) + 1) / 2) * ∫ t in (-1 : ℝ)..1, f t * (Polynomial.legendre m).eval t

/-- Definitional unfolding of `Approximation.legendreCoeffIcc`. -/
lemma legendreCoeffIcc_def (f : ℝ → ℝ) (m : ℕ) :
    legendreCoeffIcc f m =
      ((2 * (m : ℝ) + 1) / 2) * ∫ t in (-1 : ℝ)..1, f t * (Polynomial.legendre m).eval t := rfl
/-- The degree-`p` $L^2([-1, 1])$ Legendre orthogonal projection polynomial of `f`. -/
@[expose] def legendreProjIcc (p : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range (p + 1), Polynomial.C (legendreCoeffIcc f m) * Polynomial.legendre m

/-- Definitional unfolding of `Approximation.legendreProjIcc`. -/
lemma legendreProjIcc_def (p : ℕ) (f : ℝ → ℝ) :
    legendreProjIcc p f =
      ∑ m ∈ Finset.range (p + 1), Polynomial.C (legendreCoeffIcc f m) * Polynomial.legendre m := rfl

@[simp, grind =] theorem legendreCoeffIcc_zero (m : ℕ) :
    legendreCoeffIcc (fun _ ↦ 0) m = 0 := by simp [legendreCoeffIcc_def]

@[simp, grind =] theorem legendreProjIcc_zero_fun (p : ℕ) :
    legendreProjIcc p (fun _ ↦ 0) = 0 := by simp [legendreProjIcc_def]

/-- `legendreCoeffIcc` depends only on the values of `f` on `(-1, 1)`. -/
theorem legendreCoeffIcc_congr_Ioo {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (-1 : ℝ) 1, f t = g t)
    (m : ℕ) : legendreCoeffIcc f m = legendreCoeffIcc g m :=
  congrArg _ (integral_congr_Ioo fun t ht ↦ by rw [h t ht])

/-- `legendreProjIcc` depends only on the values of `f` on `(-1, 1)`. -/
theorem legendreProjIcc_congr_Ioo {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (-1 : ℝ) 1, f t = g t)
    (p : ℕ) : legendreProjIcc p f = legendreProjIcc p g :=
  Finset.sum_congr rfl fun m _ ↦ by rw [legendreCoeffIcc_congr_Ioo h m]

/-- The `m`-th Legendre coefficient of `Polynomial.legendre n` is `1` iff `n = m`. -/
theorem legendreCoeffIcc_legendre (n m : ℕ) :
    legendreCoeffIcc (fun t ↦ (Polynomial.legendre n).eval t) m = if n = m then 1 else 0 := by
  rw [legendreCoeffIcc_def, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hnm
  · subst hnm; have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  · simp

/-- The degree of `legendreProjIcc p f` is at most `p`. -/
theorem natDegree_legendreProjIcc_le (p : ℕ) (f : ℝ → ℝ) : (legendreProjIcc p f).natDegree ≤ p := by
  rw [legendreProjIcc_def]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le p, fun m hm ↦ ((Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_legendre m).le).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩

private lemma integral_Icc_eq_two_mul_I01 (h : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, h t = 2 * ∫ x in (0 : ℝ)..1, h (2 * x - 1) := by
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1) h two_ne_zero 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  linarith
private lemma legendreCoeffIcc_bridge (f : ℝ → ℝ) (m : ℕ) :
    legendreCoeffIcc f m =
      Real.sqrt (2 * (m : ℝ) + 1) * Polynomial.legendreCoeff (fun x ↦ f (2 * x - 1)) m := by
  rw [legendreCoeffIcc_def, Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP,
    Polynomial.legendreIP_def, integral_Icc_eq_two_mul_I01]
  have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)
  linear_combination
    -(∫ x in (0 : ℝ)..1, f (2 * x - 1) * (Polynomial.legendre m).eval (2 * x - 1)) * hsq
private lemma eval_legendreProjIcc_bridge (p : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (legendreProjIcc p f).eval t =
      Polynomial.legendreProj (p + 1) (fun x ↦ f (2 * x - 1)) ((t + 1) / 2) := by
  rw [legendreProjIcc_def, Polynomial.legendreProj_apply, eval_sum_C_mul_legendre]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [legendreCoeffIcc_bridge, Polynomial.shiftedLegendreOrthonormal_apply,
    show 2 * ((t + 1) / 2) - 1 = t by ring]; ring
private lemma legendreCoeffIcc_sum_C_mul (n : ℕ) (c : ℕ → ℝ) {m : ℕ} (hm : m < n) :
    legendreCoeffIcc
      (fun t ↦ (∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.legendre k).eval t) m =
      c m := by
  rw [legendreCoeffIcc_def, show (fun t ↦ (∑ k ∈ Finset.range n,
        Polynomial.C (c k) * Polynomial.legendre k).eval t * (Polynomial.legendre m).eval t) =
      fun t ↦ ∑ k ∈ Finset.range n,
        c k * ((Polynomial.legendre k).eval t * (Polynomial.legendre m).eval t) by
      ext t; rw [eval_sum_C_mul_legendre, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum (f := fun k t ↦
      c k * ((Polynomial.legendre k).eval t * (Polynomial.legendre m).eval t)) fun k _ ↦
      (continuous_const.mul ((Polynomial.legendre k).continuous.mul
        (Polynomial.legendre m).continuous)).intervalIntegrable (-1) 1]
  simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  rw [Finset.sum_eq_single m (fun _ _ hkm ↦ by simp [hkm])
    (fun h ↦ absurd (Finset.mem_range.mpr hm) h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

/-- `legendreProjIcc p` reproduces every polynomial of degree at most `p`. -/
theorem legendreProjIcc_poly {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    legendreProjIcc p (fun t ↦ q.eval t) = q := by
  have hdeg : q.degree < ((p + 1 : ℕ) : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
  obtain ⟨c, rfl⟩ := Polynomial.exists_eq_sum_legendre hdeg
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [legendreCoeffIcc_sum_C_mul (p + 1) c (Finset.mem_range.mp hm)]

private lemma ii_comp_affine {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (fun x ↦ f (2 * x - 1)) volume 0 1 := by
  simpa [sub_eq_add_neg, mul_add] using
    (IntervalIntegrable.comp_mul_left (c := (2 : ℝ)) (hf.comp_sub_right (1 : ℝ)))

/-- Residual orthogonality: `f - legendreProjIcc p f` is $L^2([-1, 1])$-orthogonal to every
polynomial of degree at most `p`. -/
theorem integral_sub_legendreProjIcc_mul_eval {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    ∫ t in (-1 : ℝ)..1, (f t - (legendreProjIcc p f).eval t) * q.eval t = 0 := by
  rw [integral_Icc_eq_two_mul_I01]
  let q' : ℝ[X] := q.comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)
  have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree = 1 := by
    rw [show Polynomial.C (2 : ℝ) * Polynomial.X - 1 =
        Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (-1 : ℝ) by simp [sub_eq_add_neg],
      Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ two_ne_zero]
  have hq'_nat : q'.natDegree ≤ p :=
    Polynomial.natDegree_comp_le.trans (by rw [hlin, mul_one]; exact hq)
  have hq'_deg : q'.degree < ((p + 1 : ℕ) : WithBot ℕ) := by
    by_cases hq0 : q' = 0
    · simp [hq0]
    · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
  rw [show (fun x : ℝ ↦
        (f (2 * x - 1) - (legendreProjIcc p f).eval (2 * x - 1)) * q.eval (2 * x - 1)) =
      fun x ↦
        (f (2 * x - 1) - Polynomial.legendreProj (p + 1) (fun y ↦ f (2 * y - 1)) x) * q'.eval x by
      ext x; rw [eval_legendreProjIcc_bridge, show ((2 * x - 1) + 1) / 2 = x by ring]
      simp [q', Polynomial.eval_comp],
    Polynomial.integral_sub_legendreProj_mul_eval (ii_comp_affine hf) hq'_deg, mul_zero]

/-- **Pythagorean identity** for `legendreProjIcc p f` on `[-1, 1]`. -/
theorem integral_sub_legendreProjIcc_sq_add_sum_sq {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1)
    (hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume (-1) 1) (p : ℕ) :
    (∫ t in (-1 : ℝ)..1, (f t - (legendreProjIcc p f).eval t) ^ 2) +
      ∑ m ∈ Finset.range (p + 1), (2 / (2 * (m : ℝ) + 1)) * (legendreCoeffIcc f m) ^ 2 =
      ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  have hpy := Polynomial.integral_sub_legendreProj_sq_add_sum_sq
    (ii_comp_affine hf) (ii_comp_affine hf2) (p + 1)
  have h1 : ∫ t in (-1 : ℝ)..1, (f t - (legendreProjIcc p f).eval t) ^ 2 =
      2 * ∫ x in (0 : ℝ)..1,
        (f (2 * x - 1) - Polynomial.legendreProj (p + 1) (fun y ↦ f (2 * y - 1)) x) ^ 2 := by
    rw [integral_Icc_eq_two_mul_I01]; congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [eval_legendreProjIcc_bridge, show ((2 * x - 1) + 1) / 2 = x by ring]
  have h2 : ∑ m ∈ Finset.range (p + 1), (2 / (2 * (m : ℝ) + 1)) * (legendreCoeffIcc f m) ^ 2 =
      2 * ∑ m ∈ Finset.range (p + 1), (Polynomial.legendreCoeff (fun x ↦ f (2 * x - 1)) m) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [legendreCoeffIcc_bridge, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)]
    have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  rw [h1, h2, integral_Icc_eq_two_mul_I01 (fun t ↦ (f t) ^ 2)]; linarith

/-- $L^2([-1, 1])$-norm identity for `legendreProjIcc p f`. -/
theorem integral_legendreProjIcc_sq (p : ℕ) (f : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, ((legendreProjIcc p f).eval t) ^ 2 =
      ∑ m ∈ Finset.range (p + 1), (2 / (2 * (m : ℝ) + 1)) * (legendreCoeffIcc f m) ^ 2 := by
  have hpy := integral_sub_legendreProjIcc_sq_add_sum_sq (f := fun t ↦ (legendreProjIcc p f).eval t)
    ((legendreProjIcc p f).continuous.intervalIntegrable (-1) 1)
    (((legendreProjIcc p f).continuous.pow 2).intervalIntegrable (-1) 1) p
  rw [legendreProjIcc_poly (natDegree_legendreProjIcc_le p f)] at hpy
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, zero_add] at hpy
  rw [← hpy]; exact Finset.sum_congr rfl fun m hm ↦ by
    rw [legendreProjIcc_def, legendreCoeffIcc_sum_C_mul (p + 1) _ (Finset.mem_range.mp hm)]

/-- $L^2([-1, 1])$-contraction of `legendreProjIcc p`. -/
theorem integral_legendreProjIcc_sq_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume (-1) 1) (p : ℕ) :
    ∫ t in (-1 : ℝ)..1, ((legendreProjIcc p f).eval t) ^ 2 ≤ ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  rw [integral_legendreProjIcc_sq]
  linarith [integral_sub_legendreProjIcc_sq_add_sum_sq hf hf2 p,
    intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      fun t _ ↦ sq_nonneg (f t - (legendreProjIcc p f).eval t)]

/-- $L^2([-1, 1])$-contraction of the residual `f - legendreProjIcc p f`. -/
theorem integral_sub_legendreProjIcc_sq_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume (-1) 1) (p : ℕ) :
    ∫ t in (-1 : ℝ)..1, (f t - (legendreProjIcc p f).eval t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  have hsum : 0 ≤ ∑ m ∈ Finset.range (p + 1),
      (2 / (2 * (m : ℝ) + 1)) * (legendreCoeffIcc f m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [integral_sub_legendreProjIcc_sq_add_sum_sq hf hf2 p]

/-- $L^2([-1, 1])$ convergence of `legendreProjIcc p f` to `f` for continuous `f`. -/
theorem tendsto_integral_sub_legendreProjIcc_sq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Tendsto (fun p ↦ ∫ t in (-1 : ℝ)..1, (f t - (legendreProjIcc p f).eval t) ^ 2)
      atTop (nhds 0) := by
  have hf01 : ContinuousOn (fun x ↦ f (2 * x - 1)) (Icc (0 : ℝ) 1) :=
    hf.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hshift : Tendsto (fun p ↦ 2 * ∫ x in (0 : ℝ)..1,
      (f (2 * x - 1) - Polynomial.legendreProj (p + 1) (fun y ↦ f (2 * y - 1)) x) ^ 2)
      atTop (nhds 0) := by
    simpa [mul_zero] using ((Polynomial.tendsto_integral_sub_legendreProj_sq hf01).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
  refine hshift.congr fun p ↦ ?_; rw [integral_Icc_eq_two_mul_I01]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [eval_legendreProjIcc_bridge, show ((2 * x - 1) + 1) / 2 = x by ring]
end LegendreProjIcc
section LegendreErrorBound
private lemma hasDerivAt_weighted_leg (n j : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (1 - t ^ 2) ^ (j + 1) *
        ((Polynomial.derivative^[j + 1]) (Polynomial.legendre n)).eval t)
      (-(((n : ℝ) - j) * ((n : ℝ) + j + 1)) *
        ((1 - x ^ 2) ^ j * ((Polynomial.derivative^[j]) (Polynomial.legendre n)).eval x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ j * (-2 * x)) x := by
    have hb : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    refine ((hasDerivAt_pow (j + 1) (1 - x ^ 2)).comp x hb).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ((Polynomial.derivative^[j + 1]) (Polynomial.legendre n)).eval t)
      (((Polynomial.derivative^[j + 2]) (Polynomial.legendre n)).eval x) x := by
    simpa only [← Function.iterate_succ_apply' Polynomial.derivative] using
      ((Polynomial.derivative^[j + 1]) (Polynomial.legendre n)).hasDerivAt x
  refine (h1.mul h2).congr_deriv ?_; rw [pow_succ (1 - x ^ 2) j]; push_cast
  linear_combination (1 - x ^ 2) ^ j * Polynomial.iterate_derivative_legendre_eval_ode n j x

private lemma integral_weighted_leg_step {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc (-1 : ℝ) 1)) (n j : ℕ) :
    ∫ t in (-1 : ℝ)..1, derivWithin h (Icc (-1 : ℝ) 1) t *
        ((1 - t ^ 2) ^ (j + 1) * ((Polynomial.derivative^[j + 1]) (Polynomial.legendre n)).eval t) =
      ((n : ℝ) - j) * ((n : ℝ) + j + 1) *
        ∫ t in (-1 : ℝ)..1, h t *
          ((1 - t ^ 2) ^ j * ((Polynomial.derivative^[j]) (Polynomial.legendre n)).eval t) := by
  let v : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (j + 1) *
    ((Polynomial.derivative^[j + 1]) (Polynomial.legendre n)).eval t
  let v' : ℝ → ℝ := fun t ↦ -(((n : ℝ) - j) * ((n : ℝ) + j + 1)) *
    ((1 - t ^ 2) ^ j * ((Polynomial.derivative^[j]) (Polynomial.legendre n)).eval t)
  have hv : Continuous v := ((continuous_const.sub (continuous_id.pow 2)).pow (j + 1)).mul
    ((Polynomial.derivative^[j + 1]) (Polynomial.legendre n)).continuous
  have hv' : Continuous v' := continuous_const.mul
    (((continuous_const.sub (continuous_id.pow 2)).pow j).mul
      ((Polynomial.derivative^[j]) (Polynomial.legendre n)).continuous)
  have hi1 : IntervalIntegrable (fun t ↦ derivWithin h (Icc (-1 : ℝ) 1) t * v t) volume (-1) 1 :=
    ((hh.continuousOn_derivWithin uDiffIcc le_rfl).mul hv.continuousOn).intervalIntegrable_of_Icc
      (by norm_num)
  have hi2 : IntervalIntegrable (fun t ↦ h t * v' t) volume (-1) 1 :=
    (hh.continuousOn.mul hv'.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (hh.continuousOn.mul hv.continuousOn)
    (fun t ht ↦ (hasDerivAt_cd1 hh ht).mul (hasDerivAt_weighted_leg n j t)) (hi1.add hi2)
  simp only [Pi.mul_apply] at hftc
  rw [intervalIntegral.integral_add hi1 hi2, show v 1 = 0 by simp [v], show v (-1) = 0 by simp [v],
    mul_zero, mul_zero, sub_self,
    show (fun t ↦ h t * v' t) = fun t ↦ (-(((n : ℝ) - j) * ((n : ℝ) + j + 1))) *
        (h t * ((1 - t ^ 2) ^ j * ((Polynomial.derivative^[j]) (Polynomial.legendre n)).eval t)) by
      ext t; dsimp [v']; ring, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma integral_idw_mul_weighted_leg {g : ℝ → ℝ} :
    ∀ (r n : ℕ), r ≤ n → ContDiffOn ℝ r g (Icc (-1 : ℝ) 1) →
      ∫ t in (-1 : ℝ)..1, iteratedDerivWithin r g (Icc (-1 : ℝ) 1) t *
          ((1 - t ^ 2) ^ r * ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval t) =
        (((n + r).factorial : ℝ) / ((n - r).factorial : ℝ)) *
          ∫ t in (-1 : ℝ)..1, g t * (Polynomial.legendre n).eval t
  | 0, _, _, _ => by simp [iteratedDerivWithin_zero, Nat.factorial_ne_zero]
  | r + 1, n, hrn, hg => by
    have ⟨hg_r, hgr1⟩ := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin uDiffIcc).mp hg
    rw [show (fun t ↦ iteratedDerivWithin (r + 1) g (Icc (-1 : ℝ) 1) t * ((1 - t ^ 2) ^ (r + 1) *
          ((Polynomial.derivative^[r + 1]) (Polynomial.legendre n)).eval t)) = fun t ↦
          derivWithin (iteratedDerivWithin r g (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t *
          ((1 - t ^ 2) ^ (r + 1) *
            ((Polynomial.derivative^[r + 1]) (Polynomial.legendre n)).eval t) by
        ext t; rw [iteratedDerivWithin_succ],
      integral_weighted_leg_step hgr1 n r, integral_idw_mul_weighted_leg r n (by omega) hg_r,
      show n - r = (n - (r + 1)) + 1 by omega, show n + (r + 1) = (n + r) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
      show (((n - (r + 1)) + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) by
        exact_mod_cast (show (((n - (r + 1)) + 1 : ℕ) : ℤ) = (n : ℤ) - r by omega),
      show (((n + r) + 1 : ℕ) : ℝ) = (n : ℝ) + (r : ℝ) + 1 by
        exact_mod_cast (show (((n + r) + 1 : ℕ) : ℤ) = (n : ℤ) + r + 1 by omega)]
    have hf1 : ((n - (r + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub : (n : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) < (n : ℝ) := by exact_mod_cast (show r < n by omega)
      linarith
    field_simp [hf1, hsub]

private lemma factorial_ratio_mono {r n₁ n₂ : ℕ} (hr : r ≤ n₁) (h : n₁ ≤ n₂) :
    ((n₁ + r).factorial : ℝ) / ((n₁ - r).factorial : ℝ) ≤
      ((n₂ + r).factorial : ℝ) / ((n₂ - r).factorial : ℝ) := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hrm : r ≤ m := hr.trans hm
    refine ih.trans ?_
    rw [show m + 1 + r = (m + r) + 1 by omega, show m + 1 - r = (m - r) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
    have hle : ((m - r + 1 : ℕ) : ℝ) ≤ ((m + r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith [show (0 : ℝ) ≤ ((m + r).factorial : ℝ) * ((m - r).factorial : ℝ) by positivity]

private lemma continuous_assocLeg (n r : ℕ) :
    Continuous fun t : ℝ ↦ Real.assocLegendre n (r : ℤ) t := by
  rw [show (fun t : ℝ ↦ Real.assocLegendre n (r : ℤ) t) = fun t ↦ (-1 : ℝ) ^ r *
      ((1 - t ^ 2) ^ ((r : ℝ) / 2) *
        ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval t) by
      ext t; rw [Real.assocLegendre_natCast, mul_assoc]]
  exact continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).rpow_const
    fun _ ↦ Or.inr (by positivity)).mul
      ((Polynomial.derivative^[r]) (Polynomial.legendre n)).continuous)

private lemma rpow_half_mul_self {a : ℝ} (ha : 0 ≤ a) (r : ℕ) :
    a ^ ((r : ℝ) / 2) * a ^ ((r : ℝ) / 2) = a ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [← Real.rpow_add' ha (by positivity : (r : ℝ) / 2 + (r : ℝ) / 2 ≠ 0),
      show (r : ℝ) / 2 + (r : ℝ) / 2 = (r : ℝ) by ring, Real.rpow_natCast]

private lemma sum_Ico_legendreCoeffIcc_sq_le {g : ℝ → ℝ} {p r N : ℕ}
    (hr : r ≤ p + 1) (hg : ContDiffOn ℝ r g (Icc (-1 : ℝ) 1)) :
    ∑ n ∈ Finset.Ico (p + 1) N, (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2 ≤
      (((p + 1 - r).factorial : ℝ) / ((p + 1 + r).factorial : ℝ)) *
        ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin r g (Icc (-1 : ℝ) 1) t) ^ 2 := by
  let S := Finset.Ico (p + 1) N
  let h : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ ((r : ℝ) / 2) *
    iteratedDerivWithin r g (Icc (-1 : ℝ) 1) t
  let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ r * legendreCoeffIcc g n
  have hgr := hg.continuousOn_iteratedDerivWithin le_rfl uDiffIcc
  have hh : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    ((continuous_const.sub (continuous_id.pow 2)).rpow_const
      fun _ ↦ Or.inr (by positivity)).continuousOn.mul hgr
  let ψ : ℝ → ℝ := fun t ↦ ∑ n ∈ S, c n * Real.assocLegendre n (r : ℤ) t
  have hψ : Continuous ψ :=
    continuous_finsetSum S fun n _ ↦ continuous_const.mul (continuous_assocLeg n r)
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
  have hψ_sq : ∫ t in (-1 : ℝ)..1, (ψ t) ^ 2 = ∑ n ∈ S,
      (((n + r).factorial : ℝ) / ((n - r).factorial : ℝ)) *
        ((2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2) := by
    rw [show (fun t ↦ (ψ t) ^ 2) = fun t ↦ ∑ n ∈ S, ∑ m ∈ S,
        (c n * c m) * (Real.assocLegendre n (r : ℤ) t * Real.assocLegendre m (r : ℤ) t) by
        ext t; dsimp [ψ]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum (f := fun n t ↦ ∑ m ∈ S,
        (c n * c m) * (Real.assocLegendre n (r : ℤ) t * Real.assocLegendre m (r : ℤ) t))
        fun n _ ↦ (continuous_finsetSum S fun m _ ↦ continuous_const.mul
          ((continuous_assocLeg n r).mul (continuous_assocLeg m r))).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hrn_nat : r ≤ n := hr.trans (Finset.mem_Ico.mp hn).1
    have hrn : |(r : ℤ)| ≤ (n : ℤ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg r)]; exact_mod_cast hrn_nat
    rw [intervalIntegral.integral_finsetSum (f := fun m t ↦
        (c n * c m) * (Real.assocLegendre n (r : ℤ) t * Real.assocLegendre m (r : ℤ) t))
        fun m _ ↦ (continuous_const.mul ((continuous_assocLeg n r).mul
          (continuous_assocLeg m r))).intervalIntegrable (-1) 1,
      Finset.sum_eq_single n (fun m _ hmn ↦ by
        rw [intervalIntegral.integral_const_mul,
          SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne (r : ℤ) hmn.symm,
          mul_zero]) (fun h ↦ absurd hn h),
      intervalIntegral.integral_const_mul,
      SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self hrn,
      show ((n : ℤ) + (r : ℤ)).toNat = n + r by omega,
      show ((n : ℤ) - (r : ℤ)).toNat = n - r by omega]
    dsimp only [c]
    linear_combination (legendreCoeffIcc g n) ^ 2 *
      (((n + r).factorial : ℝ) / ((n - r).factorial : ℝ)) * (2 / (2 * (n : ℝ) + 1)) * hsign
  have hhψ : ∫ t in (-1 : ℝ)..1, h t * ψ t = ∑ n ∈ S,
      (((n + r).factorial : ℝ) / ((n - r).factorial : ℝ)) *
        ((2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2) := by
    rw [show (fun t ↦ h t * ψ t) = fun t ↦ ∑ n ∈ S, c n * (h t * Real.assocLegendre n (r : ℤ) t) by
        ext t; dsimp [ψ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum
        (f := fun n t ↦ c n * (h t * Real.assocLegendre n (r : ℤ) t))
        fun n _ ↦ ((hh.mul (continuous_assocLeg n r).continuousOn).const_mul
          (c n)).intervalIntegrable_of_Icc (by norm_num)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hrn : r ≤ n := hr.trans (Finset.mem_Ico.mp hn).1
    have heq : ∫ t in (-1 : ℝ)..1, h t * Real.assocLegendre n (r : ℤ) t =
        (-1 : ℝ) ^ r * ∫ t in (-1 : ℝ)..1, iteratedDerivWithin r g (Icc (-1 : ℝ) 1) t *
          ((1 - t ^ 2) ^ r * ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      dsimp only [h]; rw [Real.assocLegendre_natCast]
      linear_combination (-1 : ℝ) ^ r * iteratedDerivWithin r g (Icc (-1 : ℝ) 1) t *
        ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval t *
        rpow_half_mul_self (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2) r
    rw [intervalIntegral.integral_const_mul, heq, integral_idw_mul_weighted_leg r n hrn hg,
      show ∫ t in (-1 : ℝ)..1, g t * (Polynomial.legendre n).eval t =
        (2 / (2 * (n : ℝ) + 1)) * legendreCoeffIcc g n by
        rw [legendreCoeffIcc_def]; have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]]
    dsimp only [c]
    linear_combination (legendreCoeffIcc g n) ^ 2 *
      (((n + r).factorial : ℝ) / ((n - r).factorial : ℝ)) * (2 / (2 * (n : ℝ) + 1)) * hsign
  have hih2 : IntervalIntegrable (fun t ↦ (h t) ^ 2) volume (-1) 1 :=
    (hh.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hihψ : IntervalIntegrable (fun t ↦ 2 * (h t * ψ t)) volume (-1) 1 :=
    ((hh.mul hψ.continuousOn).const_mul 2).intervalIntegrable_of_Icc (by norm_num)
  have hiψ2 : IntervalIntegrable (fun t ↦ (ψ t) ^ 2) volume (-1) 1 :=
    (hψ.pow 2).intervalIntegrable (-1) 1
  have hnonneg : 0 ≤ ∫ t in (-1 : ℝ)..1, (h t - ψ t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  rw [show (fun t ↦ (h t - ψ t) ^ 2) = fun t ↦ ((h t) ^ 2 - 2 * (h t * ψ t)) + (ψ t) ^ 2 by
      ext t; ring,
    intervalIntegral.integral_add (hih2.sub hihψ) hiψ2, intervalIntegral.integral_sub hih2 hihψ,
    intervalIntegral.integral_const_mul, hhψ, hψ_sq] at hnonneg
  have hh_le : ∫ t in (-1 : ℝ)..1, (h t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin r g (Icc (-1 : ℝ) 1) t) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hih2
      ((hgr.pow 2).intervalIntegrable_of_Icc (by norm_num)) fun t ht ↦ ?_
    dsimp only [h]; have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [mul_pow, sq, rpow_half_mul_self hnn r]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hnn (by nlinarith [sq_nonneg t]))
  have hmono : (((p + 1 + r).factorial : ℝ) / ((p + 1 - r).factorial : ℝ)) *
      ∑ n ∈ S, (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2 ≤
      ∑ n ∈ S, (((n + r).factorial : ℝ) / ((n - r).factorial : ℝ)) *
        ((2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right
      (factorial_ratio_mono hr (Finset.mem_Ico.mp hn).1) (by positivity)
  have htot : (((p + 1 + r).factorial : ℝ) / ((p + 1 - r).factorial : ℝ)) *
      ∑ n ∈ S, (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin r g (Icc (-1 : ℝ) 1) t) ^ 2 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at htot
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]; linarith

/-- **Exact factorial-ratio $L^2([-1, 1])$ error bound for the Legendre projection**:
for `r ≤ p + 1` and `g ∈ C^r([-1, 1])`,
$\int_{-1}^1 (g(t) - (\pi_p g)(t))^2\,dt \le \frac{(p+1-r)!}{(p+1+r)!}
\int_{-1}^1 (g^{(r)}(t))^2\,dt$. -/
theorem integral_sub_legendreProjIcc_sq_le_factorial_ratio {p r : ℕ} (hr : r ≤ p + 1)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ r g (Icc (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1, (g t - (legendreProjIcc p g).eval t) ^ 2 ≤
      (((p + 1 - r).factorial : ℝ) / ((p + 1 + r).factorial : ℝ)) *
        ∫ t in (-1 : ℝ)..1, (iteratedDeriv r g t) ^ 2 := by
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    hg.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hg2_int : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume (-1) 1 :=
    (hg.continuousOn.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hpy_p := integral_sub_legendreProjIcc_sq_add_sum_sq hg_int hg2_int p
  have htend : Tendsto (fun N ↦ ∑ n ∈ Finset.Ico (p + 1) N,
      (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2) atTop
      (nhds (∫ t in (-1 : ℝ)..1, (g t - (legendreProjIcc p g).eval t) ^ 2)) := by
    have hlim : Tendsto (fun N ↦ (∫ t in (-1 : ℝ)..1, (g t - (legendreProjIcc p g).eval t) ^ 2) -
        ∫ t in (-1 : ℝ)..1, (g t - (legendreProjIcc (N - 1) g).eval t) ^ 2) atTop
        (nhds ((∫ t in (-1 : ℝ)..1, (g t - (legendreProjIcc p g).eval t) ^ 2) - 0)) :=
      tendsto_const_nhds.sub
        ((tendsto_integral_sub_legendreProjIcc_sq hg.continuousOn).comp (tendsto_sub_atTop_nat 1))
    rw [sub_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (p + 1)] with N hN
    have hpy_N := integral_sub_legendreProjIcc_sq_add_sum_sq hg_int hg2_int (N - 1)
    rw [show N - 1 + 1 = N by omega] at hpy_N
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun n ↦ (2 / (2 * (n : ℝ) + 1)) * (legendreCoeffIcc g n) ^ 2) hN
    linarith
  rw [← integral_idw_congr r (fun _ y ↦ y ^ 2)]
  exact le_of_tendsto htend (Eventually.of_forall fun _ ↦ sum_Ico_legendreCoeffIcc_sq_le hr hg)
end LegendreErrorBound
section HpProjectorConstruction
private def polyIntegral (q : ℝ[X]) : ℝ[X] :=
  q.sum fun i a ↦ Polynomial.C (a / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)
private lemma derivative_polyIntegral (q : ℝ[X]) : (polyIntegral q).derivative = q := by
  rw [polyIntegral, Polynomial.sum_def, map_sum]
  conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow]
  have hpos : ((i : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; congr 1; field_simp [hpos]
private lemma natDegree_polyIntegral_le (q : ℝ[X]) :
    (polyIntegral q).natDegree ≤ q.natDegree + 1 := by
  rw [polyIntegral, Polynomial.sum_def]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun i hi ↦ ((Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_X_pow_le (i + 1))).trans
    (Nat.add_le_add_right (Polynomial.le_natDegree_of_mem_supp i hi) 1)⟩

/-- Formal polynomial antiderivative of `q ∈ ℝ[X]` normalized to take value `c` at `a`. -/
def polyAntideriv (a c : ℝ) (q : ℝ[X]) : ℝ[X] :=
  polyIntegral q + Polynomial.C (c - (polyIntegral q).eval a)

@[simp, grind =] theorem derivative_polyAntideriv (a c : ℝ) (q : ℝ[X]) :
    (polyAntideriv a c q).derivative = q := by
  rw [polyAntideriv, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
    derivative_polyIntegral]

@[simp, grind =] theorem eval_polyAntideriv (a c : ℝ) (q : ℝ[X]) :
    (polyAntideriv a c q).eval a = c := by simp [polyAntideriv]

/-- The degree of `polyAntideriv a c q` is at most `q.natDegree + 1`. -/
theorem natDegree_polyAntideriv_le (a c : ℝ) (q : ℝ[X]) :
    (polyAntideriv a c q).natDegree ≤ q.natDegree + 1 := by
  rw [polyAntideriv, Polynomial.natDegree_add_C]; exact natDegree_polyIntegral_le q

/-- Antiderivation recovers `q` from `q.derivative` and `q.eval a`. -/
theorem polyAntideriv_derivative (a : ℝ) (q : ℝ[X]) :
    polyAntideriv a (q.eval a) q.derivative = q := by
  have hder : (polyAntideriv a (q.eval a) q.derivative - q).derivative = 0 := by
    rw [Polynomial.derivative_sub, derivative_polyAntideriv, sub_self]
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hder)
  have h0 := congr_arg (Polynomial.eval a) hc
  simp only [Polynomial.eval_sub, eval_polyAntideriv, sub_self, Polynomial.eval_C] at h0
  rw [← h0, map_zero, sub_eq_zero] at hc; exact hc

private def iterAntiderivNegOne (u : ℝ → ℝ) : ℕ → ℝ[X] → ℝ[X]
  | 0, q => q
  | k + 1, q => iterAntiderivNegOne u k
      (polyAntideriv (-1) (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) (-1)) q)
private lemma iterDeriv_iterAntideriv (u : ℝ → ℝ) :
    ∀ (k : ℕ) (q : ℝ[X]), (Polynomial.derivative^[k]) (iterAntiderivNegOne u k q) = q
  | 0, _ => rfl
  | k + 1, _ => by rw [iterAntiderivNegOne, Function.iterate_succ_apply',
      iterDeriv_iterAntideriv u k, derivative_polyAntideriv]
private lemma eval_neg_one_iterAntideriv (u : ℝ → ℝ) :
    ∀ (k j : ℕ), j < k → ∀ (q : ℝ[X]),
      ((Polynomial.derivative^[j]) (iterAntiderivNegOne u k q)).eval (-1) =
        iteratedDerivWithin j u (Icc (-1 : ℝ) 1) (-1)
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj, _ => by
    rw [iterAntiderivNegOne]; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact eval_neg_one_iterAntideriv u k j hlt _
    · rw [iterDeriv_iterAntideriv u j, eval_polyAntideriv]
private lemma natDegree_iterAntideriv_le (u : ℝ → ℝ) :
    ∀ (k : ℕ) (q : ℝ[X]), (iterAntiderivNegOne u k q).natDegree ≤ q.natDegree + k
  | 0, _ => le_rfl
  | k + 1, q => by
    rw [iterAntiderivNegOne]
    have := natDegree_iterAntideriv_le u k
      (polyAntideriv (-1) (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) (-1)) q)
    have := natDegree_polyAntideriv_le (-1) (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) (-1)) q
    omega
private lemma iterAntideriv_poly :
    ∀ (k : ℕ) (q : ℝ[X]),
      iterAntiderivNegOne (fun t ↦ q.eval t) k ((Polynomial.derivative^[k]) q) = q
  | 0, _ => rfl
  | k + 1, q => by rw [iterAntiderivNegOne, idw_poly q k ⟨le_rfl, by norm_num⟩,
      Function.iterate_succ_apply', polyAntideriv_derivative, iterAntideriv_poly k q]

/-- The Costabel–Dauge–Schwab $C^{k-1}$-conforming univariate $hp$-projector $\hat{\pi}_{p,k}$
on `[-1, 1]`. For `k ≤ p`, it integrates `legendreProjIcc (p - k) (u^{(k)})` `k` times from `-1`
matching `iteratedDerivWithin j u (Set.Icc (-1) 1) (-1)` for `j < k`; for `p < k`, it defaults to
`legendreProjIcc p u`. -/
def hpProjector (p k : ℕ) (u : ℝ → ℝ) : ℝ[X] :=
  if k ≤ p then
    iterAntiderivNegOne u k (legendreProjIcc (p - k) (iteratedDerivWithin k u (Icc (-1 : ℝ) 1)))
  else
    legendreProjIcc p u

@[simp, grind =] theorem hpProjector_zero_order (p : ℕ) (u : ℝ → ℝ) :
    hpProjector p 0 u = legendreProjIcc p u := by
  simp [hpProjector, iterAntiderivNegOne, iteratedDerivWithin_zero]

/-- For `p < k`, `hpProjector p k u` reduces to `legendreProjIcc p u`. -/
theorem hpProjector_of_lt {p k : ℕ} (h : p < k) (u : ℝ → ℝ) :
    hpProjector p k u = legendreProjIcc p u := by
  rw [hpProjector, ite_eq_right_iff.mpr (by omega)]

/-- The polynomial `hpProjector p k u` has degree at most `p`. -/
theorem natDegree_hpProjector_le (p k : ℕ) (u : ℝ → ℝ) : (hpProjector p k u).natDegree ≤ p := by
  rw [hpProjector]; split_ifs with hkp
  · have := natDegree_iterAntideriv_le u k
      (legendreProjIcc (p - k) (iteratedDerivWithin k u (Icc (-1 : ℝ) 1)))
    have := natDegree_legendreProjIcc_le (p - k) (iteratedDerivWithin k u (Icc (-1 : ℝ) 1))
    omega
  · exact natDegree_legendreProjIcc_le p u

/-- For `k ≤ p`, the `k`-th derivative of `hpProjector p k u` equals the degree-`(p - k)` Legendre
$L^2([-1, 1])$ projection of `iteratedDeriv k u`. -/
theorem iterate_derivative_hpProjector {p k : ℕ} (hkp : k ≤ p) (u : ℝ → ℝ) :
    (Polynomial.derivative^[k]) (hpProjector p k u) =
      legendreProjIcc (p - k) (iteratedDeriv k u) := by
  rw [hpProjector, ite_eq_left_iff.mpr (fun h ↦ absurd hkp h), iterDeriv_iterAntideriv]
  exact legendreProjIcc_congr_Ioo (fun _ ht ↦ idw_eq_id ht) (p - k)

/-- `hpProjector p k` reproduces every polynomial of degree at most `p`. -/
theorem hpProjector_poly {p : ℕ} (k : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    hpProjector p k (fun t ↦ q.eval t) = q := by
  rw [hpProjector]; split_ifs with hkp
  · rw [legendreProjIcc_congr_Ioo (fun _ ht ↦ idw_poly q k (Ioo_subset_Icc_self ht)) (p - k),
      legendreProjIcc_poly
        ((Polynomial.natDegree_iterate_derivative q k).trans (Nat.sub_le_sub_right hq k)),
      iterAntideriv_poly]
  · exact legendreProjIcc_poly hq

/-- `hpProjector p k` is an idempotent projection. -/
theorem hpProjector_idem (p k : ℕ) (u : ℝ → ℝ) :
    hpProjector p k (fun t ↦ (hpProjector p k u).eval t) = hpProjector p k u :=
  hpProjector_poly k (natDegree_hpProjector_le p k u)

/-- Left endpoint interpolation of `hpProjector p k u` for all `j < k` when `k ≤ p`. -/
theorem eval_neg_one_iterate_derivative_hpProjector_within {p k j : ℕ} (hkp : k ≤ p) (hjk : j < k)
    (u : ℝ → ℝ) :
    ((Polynomial.derivative^[j]) (hpProjector p k u)).eval (-1) =
      iteratedDerivWithin j u (Icc (-1 : ℝ) 1) (-1) := by
  rw [hpProjector, ite_eq_left_iff.mpr (fun h ↦ absurd hkp h)]
  exact eval_neg_one_iterAntideriv u k j hjk _

private lemma eval_one_eq_taylor_integral :
    ∀ (m : ℕ), 1 ≤ m → ∀ {h : ℝ → ℝ}, ContDiffOn ℝ m h (Icc (-1 : ℝ) 1) →
      (∀ i < m, iteratedDerivWithin i h (Icc (-1 : ℝ) 1) (-1) = 0) →
      h 1 = (1 / ((m - 1).factorial : ℝ)) *
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ (m - 1) * iteratedDerivWithin m h (Icc (-1 : ℝ) 1) t
  | 0, hm, _, _, _ => absurd hm (by omega)
  | 1, _, h, hh, h0 => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hh.continuousOn (fun _ ht ↦ hasDerivAt_cd1 hh ht)
      ((hh.continuousOn_derivWithin uDiffIcc le_rfl).intervalIntegrable_of_Icc (by norm_num))
    have hneg1 : h (-1) = 0 := by simpa [iteratedDerivWithin_zero] using h0 0 Nat.zero_lt_one
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul,
      iteratedDerivWithin_one, hneg1, sub_zero] at hftc ⊢
    exact hftc.symm
  | m + 2, _, h, hh, h0 => by
    have ⟨hh_prev, hhm1⟩ :=
      (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin uDiffIcc).mp hh
    have ih := eval_one_eq_taylor_integral (m + 1) (by omega) hh_prev (fun i hi ↦ h0 i (by omega))
    let g : ℝ → ℝ := iteratedDerivWithin (m + 1) h (Icc (-1 : ℝ) 1)
    have hdp : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (m + 1)) (-((m + 1 : ℕ) : ℝ) * (1 - t) ^ m) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      refine ((hasDerivAt_pow (m + 1) (1 - t)).comp t h1).congr_deriv ?_
      simp only [Nat.add_sub_cancel]; ring
    have hi1 : IntervalIntegrable (fun t ↦ (1 - t) ^ (m + 1) * derivWithin g (Icc (-1 : ℝ) 1) t)
        volume (-1) 1 := (((continuous_const.sub continuous_id).pow (m + 1)).continuousOn.mul
      (hhm1.continuousOn_derivWithin uDiffIcc le_rfl)).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun t ↦ ((m + 1 : ℕ) : ℝ) * ((1 - t) ^ m * g t)) volume (-1) 1 :=
      ((((continuous_const.sub continuous_id).pow m).continuousOn.mul hhm1.continuousOn).const_mul
        _).intervalIntegrable_of_Icc (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      (((continuous_const.sub continuous_id).pow (m + 1)).continuousOn.mul hhm1.continuousOn)
      (fun t ht ↦ ((hdp t).mul (hasDerivAt_cd1 hhm1 ht)).congr_deriv (by ring)) (hi1.sub hi2)
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq] at hftc
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      show (1 - (1 : ℝ)) ^ (m + 1) = 0 by simp, h0 (m + 1) (by omega), zero_mul, mul_zero, sub_self,
      show (fun t ↦ (1 - t) ^ (m + 1) * derivWithin g (Icc (-1 : ℝ) 1) t) = fun t ↦
        (1 - t) ^ (m + 1) * iteratedDerivWithin (m + 2) h (Icc (-1 : ℝ) 1) t by
        ext t; congr 1; exact congrFun (iteratedDerivWithin_succ (n := m + 1) (f := h)
          (s := Icc (-1 : ℝ) 1)).symm t] at hftc
    have hm_pos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf_pos : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [ih, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, Nat.factorial_succ,
      Nat.cast_mul, show ∫ t in (-1 : ℝ)..1,
          (1 - t) ^ (m + 1) * iteratedDerivWithin (m + 2) h (Icc (-1 : ℝ) 1) t =
        ((m + 1 : ℕ) : ℝ) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ m * g t by linarith]
    dsimp only [g]; field_simp [hm_pos, hf_pos]

/-- Right endpoint interpolation of `hpProjector p k u` for all `j < k` when `2 * k - 1 ≤ p` and
`u ∈ C^k([-1, 1])`. -/
theorem eval_one_iterate_derivative_hpProjector_within {p k j : ℕ} (hp : 2 * k - 1 ≤ p)
    (hjk : j < k) {u : ℝ → ℝ} (hu : ContDiffOn ℝ k u (Icc (-1 : ℝ) 1)) :
    ((Polynomial.derivative^[j]) (hpProjector p k u)).eval 1 =
      iteratedDerivWithin j u (Icc (-1 : ℝ) 1) 1 := by
  have hkp : k ≤ p := by omega
  let e : ℝ → ℝ := fun t ↦ u t - (hpProjector p k u).eval t
  have he_cd : ContDiffOn ℝ k e (Icc (-1 : ℝ) 1) :=
    hu.sub (cd_poly (hpProjector p k u) k).contDiffOn
  let h : ℝ → ℝ := iteratedDerivWithin j e (Icc (-1 : ℝ) 1)
  have hh_cd : ContDiffOn ℝ (k - j : ℕ) h (Icc (-1 : ℝ) 1) :=
    cd_idw_add j (k - j) (by rwa [Nat.add_sub_cancel' (by omega)])
  have hh_der : ∀ i t, iteratedDerivWithin i h (Icc (-1 : ℝ) 1) t =
      iteratedDerivWithin (j + i) e (Icc (-1 : ℝ) 1) t := fun i t ↦ by
    dsimp only [h]; rw [idw_idw, add_comm]
  have htay := eval_one_eq_taylor_integral (k - j) (by omega) hh_cd fun i hi ↦ by
    rw [hh_der i (-1), idw_sub_poly (hpProjector p k u) (j + i)
        (hu.of_le (by norm_cast; omega)) ⟨le_rfl, by norm_num⟩,
      eval_neg_one_iterate_derivative_hpProjector_within hkp (by omega), sub_self]
  let q : ℝ[X] := (1 - Polynomial.X) ^ (k - j - 1)
  have hq_deg : q.natDegree ≤ p - k := by
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      rw [show (1 - Polynomial.X : ℝ[X]) = -Polynomial.X + Polynomial.C 1 by
          rw [Polynomial.C_1]; ring,
        Polynomial.natDegree_add_C, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ h1).trans (by omega))
  have hint_zero : ∫ t in (-1 : ℝ)..1,
      (1 - t) ^ (k - j - 1) * iteratedDerivWithin (k - j) h (Icc (-1 : ℝ) 1) t = 0 := by
    rw [show ∫ t in (-1 : ℝ)..1,
        (1 - t) ^ (k - j - 1) * iteratedDerivWithin (k - j) h (Icc (-1 : ℝ) 1) t =
        ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) t -
          (legendreProjIcc (p - k) (iteratedDerivWithin k u (Icc (-1 : ℝ) 1))).eval t) * q.eval t by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        rw [hh_der (k - j) t, Nat.add_sub_cancel' (by omega),
          idw_sub_poly (hpProjector p k u) k hu ht, iterate_derivative_hpProjector hkp,
          legendreProjIcc_congr_Ioo (fun _ hs ↦ (idw_eq_id hs).symm)]
        simp only [q, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X]
        ring]
    exact integral_sub_legendreProjIcc_mul_eval
      ((hu.continuousOn_iteratedDerivWithin le_rfl uDiffIcc).intervalIntegrable_of_Icc
        (by norm_num)) hq_deg
  rw [hint_zero, mul_zero] at htay
  have h1 := idw_sub_poly (hpProjector p k u) j
    (hu.of_le (by norm_cast; omega)) ⟨by norm_num, le_rfl⟩
  dsimp only [h] at htay; linarith

/-- Left endpoint interpolation in terms of `iteratedDeriv` when `u` is `C^k` at `-1`. -/
theorem eval_neg_one_iterate_derivative_hpProjector {p k j : ℕ} (hkp : k ≤ p) (hjk : j < k)
    {u : ℝ → ℝ} (hu : ContDiffAt ℝ k u (-1)) :
    ((Polynomial.derivative^[j]) (hpProjector p k u)).eval (-1) = iteratedDeriv j u (-1) := by
  rw [eval_neg_one_iterate_derivative_hpProjector_within hkp hjk,
    iteratedDerivWithin_eq_iteratedDeriv uDiffIcc
      (hu.of_le (by norm_cast; omega)) ⟨le_rfl, by norm_num⟩]

/-- Right endpoint interpolation in terms of `iteratedDeriv` when `u` is `C^k` on `[-1, 1]`
and `2 * k - 1 ≤ p`. -/
theorem eval_one_iterate_derivative_hpProjector {p k j : ℕ} (hp : 2 * k - 1 ≤ p) (hjk : j < k)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ k u t) :
    ((Polynomial.derivative^[j]) (hpProjector p k u)).eval 1 = iteratedDeriv j u 1 := by
  rw [eval_one_iterate_derivative_hpProjector_within hp hjk (fun t ht ↦ (hu t ht).contDiffWithinAt),
    iteratedDerivWithin_eq_iteratedDeriv uDiffIcc
      ((hu 1 ⟨by norm_num, le_rfl⟩).of_le (by norm_cast; omega)) ⟨by norm_num, le_rfl⟩]
end HpProjectorConstruction
section PoincareAndSobolev
private lemma sq_integral_abs_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, |f t|) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let c : ℝ := (∫ t in a..b, |f t|) / (b - a)
    have hnonneg : 0 ≤ ∫ t in a..b, (|f t| - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have h1 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun t ↦ 2 * c * |f t|) volume a b :=
      (hf.abs.const_mul (2 * c)).intervalIntegrable_of_Icc hab
    rw [show (fun t ↦ (|f t| - c) ^ 2) = fun t ↦ ((f t) ^ 2 - 2 * c * |f t|) + c ^ 2 by
        ext t; rw [sub_sq, sq_abs]; ring,
      intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_nonneg hba.le hnonneg
    nlinarith [sq_nonneg ((b - a) * c), mul_div_cancel₀ (∫ t in a..b, |f t|) hba.ne']

private lemma abs_sub_le_integral_abs_dw {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc (-1 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) (hab : a ≤ b) :
    |F b - F a| ≤ ∫ s in a..b, |derivWithin F (Icc (-1 : ℝ) 1) s| := by
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hF.continuousOn.mono hsub)
    (fun s hs ↦ hasDerivAt_cd1 hF ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩)
    (((hF.continuousOn_derivWithin uDiffIcc le_rfl).mono hsub).intervalIntegrable_of_Icc hab)
  rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs hab

/-- **Elementary 1D Poincaré inequality on `[-1, 1]`**: if `F ∈ C^1([-1, 1])` vanishes at both
endpoints `-1` and `1`, then $\int_{-1}^1 F(t)^2\,dt \le \frac{1}{2} \int_{-1}^1 F'(t)^2\,dt$. -/
theorem integral_sq_le_half_integral_derivWithin_sq {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc (-1 : ℝ) 1)) (hneg1 : F (-1) = 0) (h1 : F 1 = 0) :
    ∫ t in (-1 : ℝ)..1, (F t) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (derivWithin F (Icc (-1 : ℝ) 1) t) ^ 2 := by
  have hcont' := hF.continuousOn_derivWithin uDiffIcc le_rfl
  have hsq' : ContinuousOn (fun s ↦ (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2) (Icc (-1 : ℝ) 1) :=
    hcont'.pow 2
  have hF2 : ContinuousOn (fun t ↦ (F t) ^ 2) (Icc (-1 : ℝ) 1) := hF.continuousOn.pow 2
  have hleft : ∀ t ∈ Icc (-1 : ℝ) 0,
      (F t) ^ 2 ≤ (t + 1) * ∫ s in (-1 : ℝ)..0, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2 := by
    intro t ht
    have habs := abs_sub_le_integral_abs_dw hF
      ⟨le_rfl, by norm_num⟩ ⟨ht.1, ht.2.trans zero_le_one⟩ ht.1
    rw [hneg1, sub_zero] at habs
    have hcs := sq_integral_abs_le ht.1
      (hcont'.mono (Icc_subset_Icc le_rfl (ht.2.trans zero_le_one)))
    have hmono := integral_mono_subinterval le_rfl ht.1 ht.2
      (f := fun s ↦ (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2)
      (hsq'.mono (Icc_subset_Icc le_rfl zero_le_one)) (fun _ _ ↦ sq_nonneg _)
    have hsq : (F t) ^ 2 ≤
        (t + 1) * ∫ s in (-1 : ℝ)..t, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2 := by
      rw [← sq_abs]; simpa [sub_neg_eq_add] using (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs
    nlinarith [show 0 ≤ t + 1 by linarith [ht.1]]
  have hright : ∀ t ∈ Icc (0 : ℝ) 1,
      (F t) ^ 2 ≤ (1 - t) * ∫ s in (0 : ℝ)..1, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2 := by
    intro t ht
    have habs := abs_sub_le_integral_abs_dw hF ⟨by linarith [ht.1], ht.2⟩ ⟨by norm_num, le_rfl⟩ ht.2
    rw [h1, zero_sub, abs_neg] at habs
    have hcs := sq_integral_abs_le ht.2 (hcont'.mono (Icc_subset_Icc (by linarith [ht.1]) le_rfl))
    have hmono := integral_mono_subinterval ht.1 ht.2 le_rfl
      (f := fun s ↦ (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2)
      (hsq'.mono (Icc_subset_Icc (by norm_num) le_rfl)) (fun _ _ ↦ sq_nonneg _)
    have hsq : (F t) ^ 2 ≤ (1 - t) * ∫ s in t..1, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs
    nlinarith [show 0 ≤ 1 - t by linarith [ht.2]]
  have hI1 : ∫ t in (-1 : ℝ)..0, (F t) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..0, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2 := by
    have hlin : IntervalIntegrable
        (fun t : ℝ ↦ (t + 1) * ∫ s in (-1 : ℝ)..0, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2)
        volume (-1) 0 :=
      ((continuous_id.add continuous_const).mul continuous_const).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 0)
      ((hF2.mono (Icc_subset_Icc le_rfl zero_le_one)).intervalIntegrable_of_Icc (by norm_num))
      hlin hleft
    have hval : ∫ t in (-1 : ℝ)..0, (t + 1) = 1 / 2 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (t + 1) ^ 2 / 2)
        (f' := fun t : ℝ ↦ t + 1) (a := -1) (b := 0)
        (fun t _ ↦ by simpa using (((hasDerivAt_id t).add_const (1 : ℝ)).pow 2).div_const 2)
        ((continuous_id.add continuous_const).intervalIntegrable _ _)
      norm_num at this; exact this
    rwa [intervalIntegral.integral_mul_const, hval] at hle
  have hI2 : ∫ t in (0 : ℝ)..1, (F t) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2 := by
    have hlin : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * ∫ s in (0 : ℝ)..1, (derivWithin F (Icc (-1 : ℝ) 1) s) ^ 2)
        volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      ((hF2.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc zero_le_one)
      hlin hright
    have hval : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -((1 - t) ^ 2 / 2))
        (f' := fun t : ℝ ↦ 1 - t) (a := 0) (b := 1)
        (fun t _ ↦ by
          refine ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).pow 2).div_const
            2).neg.congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)
      norm_num at this; exact this
    rwa [intervalIntegral.integral_mul_const, hval] at hle
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hF2.mono (Icc_subset_Icc le_rfl zero_le_one)).intervalIntegrable_of_Icc (by norm_num))
      ((hF2.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hsq'.mono (Icc_subset_Icc le_rfl zero_le_one)).intervalIntegrable_of_Icc (by norm_num))
      ((hsq'.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc zero_le_one)]

private lemma integral_abs_le_sqrt_two {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1, |f t| ≤ Real.sqrt 2 * Real.sqrt (∫ t in (-1 : ℝ)..1, (f t) ^ 2) := by
  have hcs := sq_integral_abs_le (by norm_num : (-1 : ℝ) ≤ 1) hf
  rw [show (1 : ℝ) - -1 = 2 by norm_num] at hcs
  have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1, |f t| :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
  have := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq hnn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at this

private lemma abs_le_sqrt_two_deriv_of_neg_one {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc (-1 : ℝ) 1)) (hneg1 : F (-1) = 0)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |F x| ≤
      Real.sqrt 2 * Real.sqrt (∫ t in (-1 : ℝ)..1, (derivWithin F (Icc (-1 : ℝ) 1) t) ^ 2) := by
  have hcont' := hF.continuousOn_derivWithin uDiffIcc le_rfl
  have habs := abs_sub_le_integral_abs_dw hF ⟨le_rfl, by norm_num⟩ hx hx.1
  rw [hneg1, sub_zero] at habs
  exact (habs.trans (integral_mono_subinterval le_rfl hx.1 hx.2 hcont'.abs
    (fun _ _ ↦ abs_nonneg _))).trans (integral_abs_le_sqrt_two hcont')

private lemma abs_le_sqrt_two_h1 {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc (-1 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |F x| ≤ Real.sqrt 2 * (Real.sqrt (∫ t in (-1 : ℝ)..1, (F t) ^ 2) +
        Real.sqrt (∫ t in (-1 : ℝ)..1, (derivWithin F (Icc (-1 : ℝ) 1) t) ^ 2)) := by
  have hcont' := hF.continuousOn_derivWithin uDiffIcc le_rfl
  have hdiff : ∀ y ∈ Icc (-1 : ℝ) 1,
      |F x| ≤ |F y| + ∫ s in (-1 : ℝ)..1, |derivWithin F (Icc (-1 : ℝ) 1) s| := by
    intro y hy
    have hxy : |F x - F y| ≤ ∫ s in (-1 : ℝ)..1, |derivWithin F (Icc (-1 : ℝ) 1) s| := by
      rcases le_total y x with hyx | hxy'
      · exact (abs_sub_le_integral_abs_dw hF hy hx hyx).trans
          (integral_mono_subinterval hy.1 hyx hx.2 hcont'.abs (fun _ _ ↦ abs_nonneg _))
      · rw [abs_sub_comm]; exact (abs_sub_le_integral_abs_dw hF hx hy hxy').trans
          (integral_mono_subinterval hx.1 hxy' hy.2 hcont'.abs (fun _ _ ↦ abs_nonneg _))
    have htri : |F x| ≤ |F y| + |F x - F y| := by simpa using abs_add_le (F y) (F x - F y)
    linarith
  have hi_abs : IntervalIntegrable (fun y ↦ |F y|) volume (-1) 1 :=
    hF.continuousOn.abs.intervalIntegrable_of_Icc (by norm_num)
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    intervalIntegrable_const (hi_abs.add intervalIntegrable_const) hdiff
  rw [intervalIntegral.integral_add hi_abs intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    show (1 : ℝ) - -1 = 2 by norm_num] at hint
  have hL1 := integral_abs_le_sqrt_two hF.continuousOn
  have hL2 := integral_abs_le_sqrt_two hcont'
  have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (∫ t in (-1 : ℝ)..1, (F t) ^ 2) := by positivity
  linarith

private lemma integral_error_deriv_le_top {p k : ℕ} (hp : 2 * k - 1 ≤ p) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ k u (Icc (-1 : ℝ) 1)) :
    ∀ j ≤ k, ∫ t in (-1 : ℝ)..1,
        (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t -
          ((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) t -
          ((Polynomial.derivative^[k]) (hpProjector p k u)).eval t) ^ 2 := by
  have hkp : k ≤ p := by omega
  let e : ℝ → ℝ := fun t ↦ u t - (hpProjector p k u).eval t
  have he_cd : ContDiffOn ℝ k e (Icc (-1 : ℝ) 1) :=
    hu.sub (cd_poly (hpProjector p k u) k).contDiffOn
  have hstep : ∀ l < k,
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin l e (Icc (-1 : ℝ) 1) t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin (l + 1) e (Icc (-1 : ℝ) 1) t) ^ 2 := by
    intro l hl
    have hl_cd := cd_idw_add l 1 (he_cd.of_le (by exact_mod_cast (show l + 1 ≤ k by omega)))
    have hpoin := integral_sq_le_half_integral_derivWithin_sq hl_cd
      (by
        rw [idw_sub_poly (hpProjector p k u) l (hu.of_le (by norm_cast; omega))
            ⟨le_rfl, by norm_num⟩,
          eval_neg_one_iterate_derivative_hpProjector_within hkp hl, sub_self])
      (by
        rw [idw_sub_poly (hpProjector p k u) l (hu.of_le (by norm_cast; omega))
            ⟨by norm_num, le_rfl⟩,
          eval_one_iterate_derivative_hpProjector_within hp hl hu, sub_self])
    rw [show (fun t ↦
          (derivWithin (iteratedDerivWithin l e (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t) ^ 2) =
        fun t ↦ (iteratedDerivWithin (l + 1) e (Icc (-1 : ℝ) 1) t) ^ 2 by
      ext t; rw [iteratedDerivWithin_succ]] at hpoin
    have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin (l + 1) e (Icc (-1 : ℝ) 1) t) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    linarith
  have hchain : ∀ m ≤ k,
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin (k - m) e (Icc (-1 : ℝ) 1) t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin k e (Icc (-1 : ℝ) 1) t) ^ 2 := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (k - (m + 1)) (by omega); rw [show k - (m + 1) + 1 = k - m by omega] at h1
      exact h1.trans (ih (by omega))
  intro j hj
  have hc := hchain (k - j) (Nat.sub_le k j); rw [Nat.sub_sub_self hj] at hc
  have hcongr : ∀ l ≤ k, ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin l e (Icc (-1 : ℝ) 1) t) ^ 2 =
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin l u (Icc (-1 : ℝ) 1) t -
        ((Polynomial.derivative^[l]) (hpProjector p k u)).eval t) ^ 2 := fun l hl ↦
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [idw_sub_poly (hpProjector p k u) l (hu.of_le (by norm_cast)) ht]
  rwa [← hcongr j hj, ← hcongr k le_rfl]

/-- **$H^k([-1, 1])$-stability of the univariate $hp$-projector** (Part (i)):
for every $k \in \mathbb{N}$, there exists $C_k > 0$ independent of $p$ and $u$ such that for all
$p \ge 2k - 1$ and $u \in C^k([-1, 1])$,
$\sum_{j=0}^k \|(\hat{\pi}_{p,k} u)^{(j)}\|_{L^2}^2 \le C_k^2 \sum_{j=0}^k \|u^{(j)}\|_{L^2}^2$. -/
theorem exists_hpProjector_sobolev_stability (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), 2 * k - 1 ≤ p →
      ∀ (u : ℝ → ℝ), ContDiffOn ℝ k u (Icc (-1 : ℝ) 1) →
        ∑ j ∈ Finset.range (k + 1),
            ∫ t in (-1 : ℝ)..1, (((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2 ≤
          C ^ 2 * ∑ j ∈ Finset.range (k + 1), ∫ t in (-1 : ℝ)..1, (iteratedDeriv j u t) ^ 2 := by
  refine ⟨(k : ℝ) + 2, by positivity, fun p hp u hu ↦ ?_⟩
  have hkp : k ≤ p := by omega
  have htop_err : ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) t -
        ((Polynomial.derivative^[k]) (hpProjector p k u)).eval t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) t) ^ 2 := by
    rw [iterate_derivative_hpProjector hkp,
      legendreProjIcc_congr_Ioo (fun _ ht ↦ (idw_eq_id ht).symm)]
    have hck := hu.continuousOn_iteratedDerivWithin le_rfl uDiffIcc
    exact integral_sub_legendreProjIcc_sq_le (hck.intervalIntegrable_of_Icc (by norm_num))
      ((hck.pow 2).intervalIntegrable_of_Icc (by norm_num)) (p - k)
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (∫ t in (-1 : ℝ)..1, (((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2) ≤
        2 * (∫ t in (-1 : ℝ)..1, (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t) ^ 2) +
        2 * (∫ t in (-1 : ℝ)..1, (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) t) ^ 2) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcj := hu.continuousOn_iteratedDerivWithin (m := j) (by norm_cast) uDiffIcc
    have hpj := ((Polynomial.derivative^[j]) (hpProjector p k u)).continuous
    have hi0 : IntervalIntegrable
        (fun t ↦ (((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2)
        volume (-1) 1 := (hpj.pow 2).intervalIntegrable (-1) 1
    have hi1 : IntervalIntegrable (fun t ↦ 2 * (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t) ^ 2)
        volume (-1) 1 := ((hcj.pow 2).intervalIntegrable_of_Icc (by norm_num)).const_mul 2
    have hi2 : IntervalIntegrable (fun t ↦ 2 * (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t -
          ((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2) volume (-1) 1 :=
      (((hcj.sub hpj.continuousOn).pow 2).intervalIntegrable_of_Icc (by norm_num)).const_mul 2
    have hpt := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hi0 (hi1.add hi2)
      fun t _ ↦ by nlinarith [sq_nonneg (2 * iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t -
        ((Polynomial.derivative^[j]) (hpProjector p k u)).eval t)]
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hpt
    linarith [integral_error_deriv_le_top hp hu j hjk, htop_err]
  have hsum_le : ∑ j ∈ Finset.range (k + 1),
      (∫ t in (-1 : ℝ)..1, (((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2) ≤
      2 * (∑ j ∈ Finset.range (k + 1),
        ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t) ^ 2) +
      2 * ((k : ℝ) + 1) * (∫ t in (-1 : ℝ)..1, (iteratedDerivWithin k u (Icc (-1 : ℝ) 1) t) ^ 2) :=
    (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast; ring)
  have hk_le_sum := Finset.single_le_sum (f := fun j ↦
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t) ^ 2)
    (fun _ _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1),
      ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  rw [show ∑ j ∈ Finset.range (k + 1), ∫ t in (-1 : ℝ)..1, (iteratedDeriv j u t) ^ 2 =
      ∑ j ∈ Finset.range (k + 1),
        ∫ t in (-1 : ℝ)..1, (iteratedDerivWithin j u (Icc (-1 : ℝ) 1) t) ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ (integral_idw_congr j (fun _ y ↦ y ^ 2)).symm]
  nlinarith [sq_nonneg (k : ℝ)]

/-- **Exact factorial-ratio $L^2([-1, 1])$ error bound for `hpProjector`** (Part (ii)):
for `2 * k - 1 ≤ p`, `r ≤ p - k + 1`, `j ≤ k`, and `u ∈ C^{k + r}([-1, 1])`,
$\|(u - \hat{\pi}_{p,k} u)^{(j)}\|_{L^2}^2 \le \frac{(k_1 - r)!}{(k_1 + r)!} \|u^{(k+r)}\|_{L^2}^2$
with $k_1 = p - k + 1$. -/
theorem integral_sub_iterate_derivative_hpProjector_sq_le {p k r j : ℕ} (hp : 2 * k - 1 ≤ p)
    (hr : r ≤ p - k + 1) (hj : j ≤ k) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ (k + r : ℕ) u (Icc (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1,
        (iteratedDeriv j u t - ((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2 ≤
      (((p - k + 1 - r).factorial : ℝ) / ((p - k + 1 + r).factorial : ℝ)) *
        ∫ t in (-1 : ℝ)..1, (iteratedDeriv (k + r) u t) ^ 2 := by
  have hkp : k ≤ p := by omega
  have hdesc := integral_error_deriv_le_top hp (hu.of_le (by norm_cast; omega)) j hj
  rw [integral_idw_congr j (fun t y ↦
    (y - ((Polynomial.derivative^[j]) (hpProjector p k u)).eval t) ^ 2)] at hdesc
  refine hdesc.trans ?_
  rw [iterate_derivative_hpProjector hkp,
    legendreProjIcc_congr_Ioo (fun _ ht ↦ (idw_eq_id ht).symm)]
  refine (integral_sub_legendreProjIcc_sq_le_factorial_ratio (p := p - k) hr
    (cd_idw_add k r hu)).trans_eq ?_
  congr 1
  rw [← integral_idw_congr r (fun _ y ↦ y ^ 2), ← integral_idw_congr (k + r) (fun _ y ↦ y ^ 2)]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [idw_idw, add_comm]
end PoincareAndSobolev
section GevreyApprox
private lemma factorial_le_pow_self : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1)
      ((factorial_le_pow_self n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n))
private lemma nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
      have := nat_le_two_pow n; have := Nat.one_le_pow n 2 (by omega); rw [pow_succ]; omega
private lemma factorial_add_two_le {r : ℕ} (hr : 1 ≤ r) :
    ((r + 2).factorial : ℝ) ≤ (24 * (r : ℝ)) ^ r := by
  have hnat : (r + 2).factorial ≤ (24 * r) ^ r := by
    have h3 : r ^ 2 ≤ 4 ^ r := calc r ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left (nat_le_two_pow r) 2
      _ = (2 ^ 2) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 4 ^ r := by norm_num
    have h5 : (r + 2) * (r + 1) ≤ 24 ^ r := calc (r + 2) * (r + 1)
      _ ≤ (3 * r) * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * r ^ 2 := by ring
      _ ≤ 6 ^ r * 4 ^ r :=
          Nat.mul_le_mul ((pow_one 6).symm.trans_le (Nat.pow_le_pow_right (by omega) hr)) h3
      _ = 24 ^ r := by rw [← mul_pow]; norm_num
    calc (r + 2).factorial = ((r + 2) * (r + 1)) * r.factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      _ ≤ 24 ^ r * r ^ r := Nat.mul_le_mul h5 (factorial_le_pow_self r)
      _ = (24 * r) ^ r := (mul_pow 24 r r).symm
  exact_mod_cast hnat
private lemma pow_mul_factorial_le (a : ℕ) : ∀ m : ℕ, (a + 1) ^ m * a.factorial ≤ (a + m).factorial
  | 0 => by simp
  | m + 1 => by rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
                exact Nat.mul_le_mul (by omega) (pow_mul_factorial_le a m)
private lemma sqrt_factorial_ratio_le {p r : ℕ} (hr : r ≤ p - 1) (hp : 1 ≤ p) :
    Real.sqrt (((p - 1 - r).factorial : ℝ) / ((p - 1 + r).factorial : ℝ)) ≤
      1 / ((p : ℝ) - (r : ℝ)) ^ r := by
  have hpr : 0 < (p : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (p : ℝ) := by exact_mod_cast (show r < p by omega)
    linarith
  have hnat := pow_mul_factorial_le (p - 1 - r) (2 * r)
  rw [show p - 1 - r + 1 = p - r by omega, show p - 1 - r + 2 * r = p - 1 + r by omega] at hnat
  have hreal : ((p : ℝ) - (r : ℝ)) ^ (2 * r) * ((p - 1 - r).factorial : ℝ) ≤
      ((p - 1 + r).factorial : ℝ) := by
    rw [← show (((p - r : ℕ) : ℝ)) = (p : ℝ) - (r : ℝ) by
      exact_mod_cast (show (((p - r : ℕ) : ℤ)) = (p : ℤ) - r by omega)]
    exact_mod_cast hnat
  have hdiv : ((p - 1 - r).factorial : ℝ) / ((p - 1 + r).factorial : ℝ) ≤
      (1 / ((p : ℝ) - (r : ℝ)) ^ r) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm r 2,
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
    linarith
  have hrt := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) - (r : ℝ)) ^ r)] at hrt

private lemma hpProjector_two_w1infty_bound {p r : ℕ} (hp3 : 3 ≤ p) (hrp : r ≤ p - 1)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (2 + r : ℕ) u (Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |u x - (hpProjector p 2 u).eval x| +
      |derivWithin u (Icc (-1 : ℝ) 1) x - (hpProjector p 2 u).derivative.eval x| ≤
      2 * Real.sqrt 2 * Real.sqrt (((p - 1 - r).factorial : ℝ) / ((p - 1 + r).factorial : ℝ)) *
        Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv (2 + r) u t) ^ 2) := by
  have hu2 : ContDiffOn ℝ 2 u (Icc (-1 : ℝ) 1) := hu.of_le (by norm_cast; omega)
  let e : ℝ → ℝ := fun t ↦ u t - (hpProjector p 2 u).eval t
  have he_cd2 : ContDiffOn ℝ 2 e (Icc (-1 : ℝ) 1) :=
    hu2.sub (cd_poly (hpProjector p 2 u) 2).contDiffOn
  have he'_eq : ∀ t ∈ Icc (-1 : ℝ) 1, derivWithin e (Icc (-1 : ℝ) 1) t =
      derivWithin u (Icc (-1 : ℝ) 1) t - (hpProjector p 2 u).derivative.eval t := fun t ht ↦ by
    simpa only [iteratedDerivWithin_one, Function.iterate_one] using
      idw_sub_poly (hpProjector p 2 u) 1 (hu2.of_le (by norm_cast)) ht
  have he''_eq : ∀ t ∈ Icc (-1 : ℝ) 1,
      derivWithin (derivWithin e (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t =
        iteratedDerivWithin 2 u (Icc (-1 : ℝ) 1) t -
          ((Polynomial.derivative^[2]) (hpProjector p 2 u)).eval t := fun t ht ↦ by
    rw [show derivWithin (derivWithin e (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t =
        iteratedDerivWithin 2 e (Icc (-1 : ℝ) 1) t by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]]
    exact idw_sub_poly (hpProjector p 2 u) 2 hu2 ht
  have hb0 := abs_le_sqrt_two_deriv_of_neg_one (he_cd2.of_le (by norm_cast))
    (by
      have h0 := eval_neg_one_iterate_derivative_hpProjector_within (p := p) (k := 2) (j := 0)
        (by omega) (by omega) u
      simp only [Function.iterate_zero, id_eq, iteratedDerivWithin_zero] at h0
      dsimp [e]; linarith) hx
  have hb1 := abs_le_sqrt_two_deriv_of_neg_one (he_cd2.derivWithin uDiffIcc (by norm_cast))
    (by
      rw [he'_eq (-1) ⟨le_rfl, by norm_num⟩]
      have h1 := eval_neg_one_iterate_derivative_hpProjector_within (p := p) (k := 2) (j := 1)
        (by omega) (by omega) u
      simp only [Function.iterate_one, iteratedDerivWithin_one] at h1; linarith) hx
  rw [he'_eq x hx] at hb1
  rw [show ∫ t in (-1 : ℝ)..1, (derivWithin e (Icc (-1 : ℝ) 1) t) ^ 2 = ∫ t in (-1 : ℝ)..1,
        (iteratedDeriv 1 u t - ((Polynomial.derivative^[1]) (hpProjector p 2 u)).eval t) ^ 2 by
      rw [← integral_idw_congr 1
        (fun t y ↦ (y - ((Polynomial.derivative^[1]) (hpProjector p 2 u)).eval t) ^ 2)]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        rw [he'_eq t ht, iteratedDerivWithin_one, Function.iterate_one]] at hb0
  rw [show ∫ t in (-1 : ℝ)..1,
        (derivWithin (derivWithin e (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t) ^ 2 = ∫ t in (-1 : ℝ)..1,
        (iteratedDeriv 2 u t - ((Polynomial.derivative^[2]) (hpProjector p 2 u)).eval t) ^ 2 by
      rw [← integral_idw_congr 2
        (fun t y ↦ (y - ((Polynomial.derivative^[2]) (hpProjector p 2 u)).eval t) ^ 2)]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht; rw [he''_eq t ht]] at hb1
  have hrt : ∀ j ≤ 2, Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv j u t -
        ((Polynomial.derivative^[j]) (hpProjector p 2 u)).eval t) ^ 2) ≤
      Real.sqrt (((p - 1 - r).factorial : ℝ) / ((p - 1 + r).factorial : ℝ)) *
        Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv (2 + r) u t) ^ 2) := fun j hj ↦ by
    rw [← Real.sqrt_mul (by positivity)]
    simpa [show p - 2 + 1 = p - 1 by omega] using Real.sqrt_le_sqrt
      (integral_sub_iterate_derivative_hpProjector_sq_le (p := p) (k := 2) (r := r) (j := j)
        (by omega) (by omega) hj hu)
  have hsq2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  dsimp only [e] at hb0; nlinarith [hrt 1 (by omega), hrt 2 le_rfl]

/-- **Exponential polynomial approximation of Gevrey functions on `[-1, 1]`** (using
`derivWithin u (Set.Icc (-1) 1)` under `ContDiffOn ℝ ⊤ u (Set.Icc (-1) 1)`):
for `s ≥ 1` and `γ > 0`, there exist `C, σ > 0` depending only on `γ` and `s` such that every
Gevrey-regular `u` admits `P : ℕ → ℝ[X]` with `(P p).natDegree ≤ p` and `P p = hpProjector p 2 u`
for `p ≥ 3`, achieving `|u x - (P p).eval x| + |derivWithin u (Set.Icc (-1) 1) x -
(P p).derivative.eval x| ≤ C * C_u * exp (-σ * p ^ (1 / s))` uniformly on `[-1, 1]`. -/
theorem exists_gevrey_poly_approx_within {s γ : ℝ} (hs : 1 ≤ s) (hγ : 0 < γ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
      ∀ (C_u : ℝ), 0 ≤ C_u →
        ∀ (u : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) u (Icc (-1 : ℝ) 1) →
          (∀ n : ℕ, Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv n u t) ^ 2) ≤
            C_u * γ ^ n * ((n.factorial : ℝ) ^ s)) →
          ∃ P : ℕ → ℝ[X],
            (∀ p : ℕ, (P p).natDegree ≤ p) ∧
            (∀ p : ℕ, 3 ≤ p → P p = hpProjector p 2 u) ∧
            ∀ (p : ℕ), ∀ x ∈ Icc (-1 : ℝ) 1,
              |u x - (P p).eval x| +
                |derivWithin u (Icc (-1 : ℝ) 1) x - (P p).derivative.eval x| ≤
                C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
  have hs_pos : 0 < s := by linarith
  let γt : ℝ := γ * (24 : ℝ) ^ s
  have hγt_pos : 0 < γt := by dsimp [γt]; positivity
  let c : ℝ := 2 * γt + 2
  have hc_gt2 : 2 < c := by dsimp [c]; linarith
  have hc_pos : 0 < c := by linarith
  let q : ℝ := γt / (c - 1)
  have hq_pos : 0 < q := div_pos hγt_pos (by linarith)
  have hq_lt1 : q < 1 := by rw [div_lt_one (by linarith : (0 : ℝ) < c - 1)]; dsimp [c]; linarith
  let σ : ℝ := (-Real.log q) / c ^ (1 / s)
  have hσ_pos : 0 < σ := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) (by positivity)
  let p₀ : ℕ := Nat.ceil c + 3
  let C₁ : ℝ := 2 * Real.sqrt 2 * γ ^ 2 * q⁻¹
  let C₂ : ℝ := Real.sqrt 2 * (1 + 2 * γ + 2 * γ ^ 2 * (2 : ℝ) ^ s) *
    Real.exp (σ * (p₀ : ℝ) ^ (1 / s))
  let C : ℝ := max C₁ C₂
  refine ⟨C, σ, lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _), hσ_pos,
    fun C_u hCu u hu hgev ↦ ?_⟩
  let P : ℕ → ℝ[X] := fun p ↦ if 3 ≤ p then hpProjector p 2 u else 0
  refine ⟨P, fun p ↦ by dsimp [P]; split_ifs; exacts [natDegree_hpProjector_le p 2 u, by simp],
    fun p hp ↦ by simp [P, hp], fun p x hx ↦ ?_⟩
  have hu_all : ∀ m : ℕ, ContDiffOn ℝ m u (Icc (-1 : ℝ) 1) := fun _ ↦ hu.of_le (by simp)
  by_cases hbig : p₀ ≤ p
  · have hp3 : 3 ≤ p := by dsimp [p₀] at hbig; omega
    rw [show P p = hpProjector p 2 u by simp [P, hp3]]
    have hpc : 1 ≤ (p : ℝ) / c := (one_le_div hc_pos).mpr <| (Nat.le_ceil c).trans
      (by exact_mod_cast (show Nat.ceil c ≤ p by dsimp [p₀] at hbig; omega))
    let r : ℕ := Nat.floor (((p : ℝ) / c) ^ (1 / s))
    have hr_ge1 : 1 ≤ r :=
      Nat.le_floor (by simpa using Real.one_le_rpow hpc (by positivity : (0 : ℝ) ≤ 1 / s))
    have hr_le_rpow : (r : ℝ) ≤ ((p : ℝ) / c) ^ (1 / s) := Nat.floor_le (by positivity)
    have hr_le_div : (r : ℝ) ≤ (p : ℝ) / c := hr_le_rpow.trans <|
      (Real.rpow_le_rpow_of_exponent_le hpc (div_le_one_of_le₀ hs hs_pos.le)).trans_eq
        (Real.rpow_one _)
    have hr_lt_p : r ≤ p - 1 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have : (p : ℝ) / c < (p : ℝ) / 2 := div_lt_div_of_pos_left hp_pos (by norm_num) hc_gt2
      have : r < p := by exact_mod_cast (show (r : ℝ) < (p : ℝ) by linarith)
      omega
    have herr := hpProjector_two_w1infty_bound hp3 hr_lt_p (hu_all (2 + r)) hx
    have hgev_r := hgev (2 + r); rw [show 2 + r = r + 2 by omega] at hgev_r herr
    have hfact : (((r + 2).factorial : ℝ)) ^ s ≤ ((24 : ℝ) ^ s * (r : ℝ) ^ s) ^ r := calc
      (((r + 2).factorial : ℝ)) ^ s ≤ ((24 * (r : ℝ)) ^ r) ^ s :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (factorial_add_two_le hr_ge1) hs_pos.le
      _ = ((24 * (r : ℝ)) ^ s) ^ r := by
          rw [← Real.rpow_natCast (24 * (r : ℝ)) r, ← Real.rpow_mul (by positivity),
            mul_comm (r : ℝ) s, Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ = ((24 : ℝ) ^ s * (r : ℝ) ^ s) ^ r := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg r)]
    have hpr_pos : 0 < (p : ℝ) - (r : ℝ) := by
      have : (r : ℝ) < (p : ℝ) := by exact_mod_cast (show r < p by omega)
      linarith
    have hrs_le : (r : ℝ) ^ s ≤ (p : ℝ) / c :=
      (Real.rpow_le_rpow (Nat.cast_nonneg r) hr_le_rpow hs_pos.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_pos.ne', Real.rpow_one])
    have hbase_le : γt * (r : ℝ) ^ s / ((p : ℝ) - (r : ℝ)) ≤ q := by
      rw [div_le_iff₀ hpr_pos]
      have hden : (p : ℝ) * (c - 1) / c ≤ (p : ℝ) - (r : ℝ) := by
        have : (p : ℝ) * (c - 1) / c = (p : ℝ) - (p : ℝ) / c := by field_simp [hc_pos.ne']
        linarith
      have h1 := mul_le_mul_of_nonneg_left hrs_le hγt_pos.le
      have h2 : γt * ((p : ℝ) / c) = q * ((p : ℝ) * (c - 1) / c) := by
        dsimp only [q]; field_simp [hc_pos.ne', (by linarith : c - 1 ≠ 0)]
      nlinarith
    have hq_pow : q ^ r ≤ q⁻¹ * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le
        (Nat.lt_floor_add_one (((p : ℝ) / c) ^ (1 / s))).le
      have h2 : q ^ (((p : ℝ) / c) ^ (1 / s)) = Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
        rw [Real.rpow_def_of_pos hq_pos, Real.div_rpow (Nat.cast_nonneg p) hc_pos.le]
        congr 1; dsimp only [σ]; ring
      have h3 : q ^ ((r : ℝ) + 1) = q * q ^ r := by
        rw [Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_one, mul_comm]
      rw [h2, h3] at h1
      have h4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul] at h4
    have hstep1 := mul_le_mul (sqrt_factorial_ratio_le hr_lt_p (by omega)) hgev_r
      (Real.sqrt_nonneg _) (by positivity)
    have hstep2 : (1 / ((p : ℝ) - (r : ℝ)) ^ r) *
        (C_u * γ ^ (r + 2) * (((r + 2).factorial : ℝ)) ^ s) ≤
        C_u * γ ^ 2 * (γt * (r : ℝ) ^ s / ((p : ℝ) - (r : ℝ))) ^ r := by
      have hmul := mul_le_mul_of_nonneg_left hfact
        (show 0 ≤ (1 / ((p : ℝ) - (r : ℝ)) ^ r) * (C_u * γ ^ (r + 2)) by positivity)
      refine (by linarith : (1 / ((p : ℝ) - (r : ℝ)) ^ r) *
          (C_u * γ ^ (r + 2) * (((r + 2).factorial : ℝ)) ^ s) ≤ (1 / ((p : ℝ) - (r : ℝ)) ^ r) *
          (C_u * γ ^ (r + 2)) * ((24 : ℝ) ^ s * (r : ℝ) ^ s) ^ r).trans_eq ?_
      rw [pow_add, div_pow, mul_pow]; dsimp only [γt]; rw [mul_pow]; ring
    have hstep3 := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hbase_le r).trans hq_pow)
      (show 0 ≤ C_u * γ ^ 2 by positivity)
    have hcomb := mul_le_mul_of_nonneg_left ((hstep1.trans hstep2).trans hstep3)
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
    have hC1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hCu)
      (Real.exp_pos (-σ * (p : ℝ) ^ (1 / s))).le
    dsimp only [C₁] at hC1; linarith
  · have hexp : (1 : ℝ) ≤
        Real.exp (σ * (p₀ : ℝ) ^ (1 / s)) * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have := Real.rpow_le_rpow (Nat.cast_nonneg p) (Nat.cast_le.mpr (by omega : p ≤ p₀))
        (by positivity : (0 : ℝ) ≤ 1 / s)
      nlinarith
    have hfin : Real.sqrt 2 * (1 + 2 * γ + 2 * γ ^ 2 * (2 : ℝ) ^ s) * C_u ≤
        C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
      have hm := mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ Real.sqrt 2 * (1 + 2 * γ + 2 * γ ^ 2 * (2 : ℝ) ^ s) * C_u by positivity)
      have hC2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hCu)
        (Real.exp_pos (-σ * (p : ℝ) ^ (1 / s))).le
      dsimp only [C₂] at hC2; linarith
    by_cases hp3 : 3 ≤ p
    · rw [show P p = hpProjector p 2 u by simp [P, hp3]]
      have herr := hpProjector_two_w1infty_bound hp3 (Nat.zero_le _) (hu_all 2) hx
      have hdiv1 : ((p - 1).factorial : ℝ) / ((p - 1).factorial : ℝ) = 1 :=
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [Nat.sub_zero, add_zero, hdiv1, Real.sqrt_one, mul_one] at herr
      have hg2 := hgev 2; simp only [Nat.factorial_two, Nat.cast_ofNat] at hg2
      have h1 := mul_le_mul_of_nonneg_left hg2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
      have h2 : (0 : ℝ) ≤ Real.sqrt 2 * (1 + 2 * γ) * C_u := by positivity
      linarith
    · rw [show P p = 0 by simp [P, hp3], Polynomial.derivative_zero, Polynomial.eval_zero,
        sub_zero, sub_zero]
      have hb0 := abs_le_sqrt_two_h1 (hu_all 1) hx
      have hb1 := abs_le_sqrt_two_h1 ((hu_all 2).derivWithin uDiffIcc (by norm_cast)) hx
      have hi1 : ∫ t in (-1 : ℝ)..1, (derivWithin u (Icc (-1 : ℝ) 1) t) ^ 2 =
          ∫ t in (-1 : ℝ)..1, (iteratedDeriv 1 u t) ^ 2 := by
        simpa [iteratedDerivWithin_one] using integral_idw_congr (u := u) 1 (fun _ y ↦ y ^ 2)
      have hi2 : ∫ t in (-1 : ℝ)..1,
          (derivWithin (derivWithin u (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) t) ^ 2 =
          ∫ t in (-1 : ℝ)..1, (iteratedDeriv 2 u t) ^ 2 := by
        simpa [iteratedDerivWithin_succ, iteratedDerivWithin_one] using
          integral_idw_congr (u := u) 2 (fun _ y ↦ y ^ 2)
      rw [show ∫ t in (-1 : ℝ)..1, (u t) ^ 2 = ∫ t in (-1 : ℝ)..1, (iteratedDeriv 0 u t) ^ 2 by
        simp [iteratedDeriv_zero], hi1] at hb0
      rw [hi1, hi2] at hb1
      have hg0 := hgev 0
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.one_rpow] at hg0
      have hg1 := hgev 1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, Real.one_rpow, mul_one] at hg1
      have hg2 := hgev 2; simp only [Nat.factorial_two, Nat.cast_ofNat] at hg2
      have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hextra : 0 ≤ Real.sqrt 2 * (γ ^ 2 * (2 : ℝ) ^ s) * C_u := by positivity
      nlinarith

/-- **Exponential polynomial approximation of Gevrey functions on `[-1, 1]`** (in terms of `deriv u`
for functions smooth at every point of `[-1, 1]`, including `ContDiff ℝ ⊤ u`). -/
theorem exists_gevrey_poly_approx {s γ : ℝ} (hs : 1 ≤ s) (hγ : 0 < γ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
      ∀ (C_u : ℝ), 0 ≤ C_u →
        ∀ (u : ℝ → ℝ), (∀ x ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) u x) →
          (∀ n : ℕ, Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv n u t) ^ 2) ≤
            C_u * γ ^ n * ((n.factorial : ℝ) ^ s)) →
          ∃ P : ℕ → ℝ[X],
            (∀ p : ℕ, (P p).natDegree ≤ p) ∧
            (∀ p : ℕ, 3 ≤ p → P p = hpProjector p 2 u) ∧
            ∀ (p : ℕ), ∀ x ∈ Icc (-1 : ℝ) 1,
              |u x - (P p).eval x| + |deriv u x - (P p).derivative.eval x| ≤
                C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
  obtain ⟨C, σ, hC, hσ, hmain⟩ := exists_gevrey_poly_approx_within hs hγ
  refine ⟨C, σ, hC, hσ, fun C_u hCu u hu hgev ↦ ?_⟩
  obtain ⟨P, hdeg, hhp, hbd⟩ := hmain C_u hCu u (fun x hx ↦ (hu x hx).contDiffWithinAt) hgev
  refine ⟨P, hdeg, hhp, fun p x hx ↦ ?_⟩
  have hdeq : derivWithin u (Icc (-1 : ℝ) 1) x = deriv u x :=
    ((hu x hx).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.derivWithin (uDiffIcc x hx)
  simpa only [hdeq] using hbd p x hx

/-- **Supremum-norm ($W^{1,\infty}$) Gevrey polynomial approximation on `[-1, 1]`**:
under the same hypotheses as `exists_gevrey_poly_approx_within`, the sum of $L^\infty([-1, 1])$
suprema of `|u - P p|` and `|u' - (P p)'|` decays as $C C_u \exp(-\sigma p^{1/s})$. -/
theorem exists_gevrey_poly_approx_sup {s γ : ℝ} (hs : 1 ≤ s) (hγ : 0 < γ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
      ∀ (C_u : ℝ), 0 ≤ C_u →
        ∀ (u : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) u (Icc (-1 : ℝ) 1) →
          (∀ n : ℕ, Real.sqrt (∫ t in (-1 : ℝ)..1, (iteratedDeriv n u t) ^ 2) ≤
            C_u * γ ^ n * ((n.factorial : ℝ) ^ s)) →
          ∃ P : ℕ → ℝ[X],
            (∀ p : ℕ, (P p).natDegree ≤ p) ∧
            (∀ p : ℕ, 3 ≤ p → P p = hpProjector p 2 u) ∧
            ∀ (p : ℕ),
              sSup ((fun x ↦ |u x - (P p).eval x|) '' Icc (-1 : ℝ) 1) +
                sSup ((fun x ↦ |derivWithin u (Icc (-1 : ℝ) 1) x -
                  (P p).derivative.eval x|) '' Icc (-1 : ℝ) 1) ≤
                C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) := by
  obtain ⟨C, σ, hC, hσ, hmain⟩ := exists_gevrey_poly_approx_within hs hγ
  refine ⟨2 * C, σ, by positivity, hσ, fun C_u hCu u hu hgev ↦ ?_⟩
  obtain ⟨P, hdeg, hhp, hbd⟩ := hmain C_u hCu u hu hgev
  refine ⟨P, hdeg, hhp, fun p ↦ ?_⟩
  have hne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hs0 : sSup ((fun x ↦ |u x - (P p).eval x|) '' Icc (-1 : ℝ) 1) ≤
      C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) :=
    csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by
      linarith [hbd p x hx, abs_nonneg (derivWithin u (Icc (-1 : ℝ) 1) x - (P p).derivative.eval x)]
  have hs1 : sSup ((fun x ↦ |derivWithin u (Icc (-1 : ℝ) 1) x -
      (P p).derivative.eval x|) '' Icc (-1 : ℝ) 1) ≤
      C * C_u * Real.exp (-σ * (p : ℝ) ^ (1 / s)) :=
    csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by
      linarith [hbd p x hx, abs_nonneg (u x - (P p).eval x)]
  linarith
end GevreyApprox
section Witnesses
/-- Concrete non-vacuity witness: the `0`-th Legendre coefficient of `1` on `[-1, 1]` equals `1`. -/
theorem legendreCoeffIcc_one_zero : legendreCoeffIcc (fun _ ↦ (1 : ℝ)) 0 = 1 := by
  simpa [Polynomial.legendre_zero] using legendreCoeffIcc_legendre 0 0

/-- Concrete negative witness: the degree-`0` Legendre projection annihilates `t ↦ t`. -/
theorem legendreProjIcc_zero_id : legendreProjIcc 0 (fun t ↦ t) = 0 := by
  rw [legendreProjIcc_def, Finset.range_one, Finset.sum_singleton]
  have h0 : legendreCoeffIcc (fun t ↦ t) 0 = 0 := by
    simpa [Polynomial.legendre_one] using legendreCoeffIcc_legendre 1 0
  simp [h0]

/-- Concrete reproduction witness: `hpProjector 3 2` reproduces `X ^ 3`. -/
theorem hpProjector_three_two_cube : hpProjector 3 2 (fun t ↦ t ^ 3) = Polynomial.X ^ 3 := by
  have h : (fun t : ℝ ↦ (Polynomial.X ^ 3 : ℝ[X]).eval t) = fun t ↦ t ^ 3 := by ext t; simp
  rw [← h]; exact hpProjector_poly 2 (by simp)

/-- Concrete non-reproduction witness: `hpProjector 3 2` does not reproduce `X ^ 4`. -/
theorem hpProjector_three_two_pow_four_ne :
    hpProjector 3 2 (fun t ↦ t ^ 4) ≠ Polynomial.X ^ 4 := fun h ↦ by
  have hle := natDegree_hpProjector_le 3 2 (fun t ↦ t ^ 4)
  rw [h, Polynomial.natDegree_X_pow] at hle; omega
end Witnesses
end Approximation
