module

public import PaperLib.MeasureTheory.Integral.PettisDunford
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Star

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Parametric Pettis and Bochner Integration of Real-Analytic Maps on Star-Shaped Domains

Banach-space parametric Pettis and Bochner integration of real-analytic maps along segments in
domains star-shaped at `0`, under standard Lean axioms: Cauchy multilinear series characterization
(`AnalyticAt.iff_exists_multilinear_series_bound`,
`AnalyticOnNhd.iff_exists_multilinear_series_bound`,
`AnalyticOnNhd.iff_exists_ball_subset_multilinear_series_bound`), compact Cauchy estimate
(`AnalyticOnNhd.exists_uniform_iteratedFDeriv_bound_of_isCompact`), interval Pettis integral and
Bochner–Pettis–Dunford bridge (`MeasureTheory.HasIntervalPettisIntegral`,
`MeasureTheory.IsIntervalPettisIntegrable`, `MeasureTheory.intervalPettisIntegral`), star-shaped
parametric analyticity (`AnalyticOnNhd.setIntegral_Ioo_smul`,
`AnalyticOnNhd.intervalPettisIntegral_smul`), integral second-order Taylor remainders
(`ContDiffOn.eq_taylor_two_add_integral_Ioo`, `ContDiffOn.eq_taylor_two_add_integral_Icc`), and
a concrete witness on `(-3, 1)` beyond the origin disk of convergence.

## Source correspondence

* K. Deimling, *Nonlinear Functional Analysis*, Springer, Berlin, 1985, Section 15.
* B. J. Pettis, *On integration in vector spaces*, Trans. Amer. Math. Soc. 44 (1938), 277–304.

## References

* Riccardo Molinarolo, *Existence of solutions for a singularly perturbed nonlinear
  non-autonomous transmission problem*, arXiv:2211.12533 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat

universe u v

/-! ### 1. Cauchy Multilinear Power-Series Characterization of Real Analyticity -/

/-- Real-analyticity at `x` iff there exist `ρ > 0`, `M > 0`, and `j`-multilinear maps `a j` with
`‖a j‖ ≤ M * ρ⁻¹ ^ j` whose series sums to `f y` on `Metric.ball x ρ`. -/
theorem AnalyticAt.iff_exists_multilinear_series_bound
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X} :
    AnalyticAt ℝ f x ↔
      ∃ ρ > (0 : ℝ), ∃ M > (0 : ℝ),
        ∃ a : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) Y,
          (∀ j, ‖a j‖ ≤ M * ρ⁻¹ ^ j) ∧
          ∀ y ∈ Metric.ball x ρ, HasSum (fun j ↦ a j (fun _ ↦ y - x)) (f y) := by
  constructor
  · rintro ⟨p, r, hp⟩
    obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hρ0)
    obtain ⟨M, hM_pos, hM⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
    refine ⟨(ρ : ℝ), hρ_pos, M, hM_pos, p,
      fun j ↦ by rw [inv_pow]; exact (le_div_iff₀ (pow_pos hρ_pos j)).mpr (hM j), fun y hy ↦ ?_⟩
    have hlt : (‖y - x‖₊ : ℝ) < (ρ : ℝ) := by simpa [dist_eq_norm] using hy
    simpa [add_sub_cancel] using hp.hasSum (show y - x ∈ Metric.eball (0 : X) r by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hlt)).trans hρr)
  · rintro ⟨ρ, hρ_pos, M, _, a, ha_bound, ha_sum⟩
    let ρ_nn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
    have hrad : (ρ_nn : ℝ≥0∞) ≤ FormalMultilinearSeries.radius a :=
      FormalMultilinearSeries.le_radius_of_bound a M fun j ↦
        (mul_le_mul_of_nonneg_right (ha_bound j) (by positivity)).trans_eq (by
          rw [mul_assoc, ← mul_pow, show (ρ_nn : ℝ) = ρ from rfl, inv_mul_cancel₀ hρ_pos.ne',
            one_pow, mul_one])
    refine ⟨a, (ρ_nn : ℝ≥0∞), hrad, ENNReal.coe_pos.mpr (NNReal.coe_pos.mpr hρ_pos),
      fun {v} hv ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe] at hv
    simpa [add_sub_cancel_left] using ha_sum (x + v) (by simpa [Metric.mem_ball, dist_eq_norm])

namespace AnalyticOnNhd

/-- Pointwise Cauchy multilinear power-series characterization of `AnalyticOnNhd ℝ f U`. -/
theorem iff_exists_multilinear_series_bound
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {U : Set X} :
    AnalyticOnNhd ℝ f U ↔
      ∀ x ∈ U, ∃ ρ > (0 : ℝ), ∃ M > (0 : ℝ),
        ∃ a : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) Y,
          (∀ j, ‖a j‖ ≤ M * ρ⁻¹ ^ j) ∧
          ∀ y ∈ Metric.ball x ρ, HasSum (fun j ↦ a j (fun _ ↦ y - x)) (f y) :=
  forall₂_congr fun _ _ ↦ AnalyticAt.iff_exists_multilinear_series_bound

/-- Open-set ball-contained Cauchy multilinear series characterization. -/
theorem iff_exists_ball_subset_multilinear_series_bound
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {U : Set X} (hU : IsOpen U) :
    AnalyticOnNhd ℝ f U ↔
      ∀ x ∈ U, ∃ ρ > (0 : ℝ), Metric.ball x ρ ⊆ U ∧ ∃ M > (0 : ℝ),
        ∃ a : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) Y,
          (∀ j, ‖a j‖ ≤ M * ρ⁻¹ ^ j) ∧
          ∀ y ∈ Metric.ball x ρ, HasSum (fun j ↦ a j (fun _ ↦ y - x)) (f y) := by
  rw [iff_exists_multilinear_series_bound]
  refine forall₂_congr fun x hx ↦ ⟨fun ⟨ρ₁, hρ₁, M, hM, a, ha_norm, ha_sum⟩ ↦ ?_,
    fun ⟨ρ, hρ, _, M, hM, a, ha_norm, ha_sum⟩ ↦ ⟨ρ, hρ, M, hM, a, ha_norm, ha_sum⟩⟩
  obtain ⟨ρ₂, hρ₂, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, Metric.ball_subset_ball (min_le_right _ _) |>.trans hsub,
    M, hM, a, fun j ↦ (ha_norm j).trans ?_,
    fun y hy ↦ ha_sum y (Metric.ball_subset_ball (min_le_left _ _) hy)⟩
  gcongr; exact min_le_left _ _

private lemma exists_ball_iteratedFDeriv_bound_of_analyticAt
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X → Y} {z₀ : X} (hA : AnalyticAt ℝ A z₀) :
    ∃ r > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z ∈ Metric.ball z₀ r,
      (∀ j : ℕ, ‖(j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A z‖ ≤ M * r⁻¹ ^ j) ∧
      ∀ v : X, ‖v‖ < r →
        HasSum (fun j ↦ (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A z (fun _ ↦ v)) (A (z + v)) := by
  rcases hA with ⟨p, R, hp⟩
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (ENNReal.div_pos hp.r_pos.ne' (by simp) : (0 : ℝ≥0∞) < R / 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr0)
  have h2r_lt_R : ((r + r : ℝ≥0) : ℝ≥0∞) < R :=
    (by push_cast; ring : ((r + r : ℝ≥0) : ℝ≥0∞) = 2 * (r : ℝ≥0∞)).trans_lt
      (((ENNReal.mul_lt_mul_iff_right (by simp) (by simp)).mpr hrR).trans_eq
        (ENNReal.mul_div_cancel (by simp) (by simp)))
  have hsum := p.changeOriginSeries_summable_aux₁ (r := r) (r' := r) (h2r_lt_R.trans_le hp.r_le)
  let C : ℝ := (∑' s : Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
      ‖p (s.1 + s.2.1)‖₊ * r ^ s.2.1 * r ^ s.1 : ℝ≥0) + 1
  refine ⟨(r : ℝ), hr_pos, C, by positivity, fun z hz ↦ ?_⟩
  have hy_le : ‖z - z₀‖₊ ≤ r := NNReal.coe_le_coe.mp
    (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - z₀‖ < r).le
  have hy_lt_R : (‖z - z₀‖₊ : ℝ≥0∞) < R := (ENNReal.coe_le_coe.mpr hy_le).trans_lt
    ((ENNReal.coe_le_coe.mpr le_self_add).trans_lt h2r_lt_R)
  have hpz : HasFPowerSeriesOnBall A (p.changeOrigin (z - z₀)) z (R - ‖z - z₀‖₊) := by
    simpa [add_sub_cancel] using hp.changeOrigin hy_lt_R
  have hr_le_rad : (r : ℝ≥0∞) ≤ R - ‖z - z₀‖₊ := ENNReal.le_sub_of_add_le_right (by simp) <|
    (add_le_add_right (ENNReal.coe_le_coe.mpr hy_le) _).trans
      ((by push_cast; rfl : (r : ℝ≥0∞) + r = ((r + r : ℝ≥0) : ℝ≥0∞)).trans_le h2r_lt_R.le)
  refine ⟨fun j ↦ ?_, fun v hv ↦ hpz.hasSum_iteratedFDeriv (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hv : ‖v‖₊ < r)).trans_le hr_le_rad)⟩
  have hperm : ‖iteratedFDeriv ℝ j A z‖ ≤ (j ! : ℝ) * ‖p.changeOrigin (z - z₀) j‖ :=
    ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ by
      rw [hpz.iteratedFDeriv_eq_sum_of_completeSpace]
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun σ _ ↦
        ((p.changeOrigin (z - z₀) j).le_opNorm _).trans_eq
          (by rw [Equiv.prod_comp σ fun i ↦ ‖m i‖])).trans_eq ?_
      simp [Finset.sum_const, Fintype.card_perm, mul_assoc]
  have hco_nn : ‖p.changeOrigin (z - z₀) j‖₊ * r ^ j ≤
      ∑' s : Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
        ‖p (s.1 + s.2.1)‖₊ * r ^ s.2.1 * r ^ s.1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (p.nnNorm_changeOrigin_le j (hy_lt_R.trans_le hp.r_le)) (zero_le : (0 : ℝ≥0) ≤ r ^ j)
    rw [← NNReal.tsum_mul_right] at h1
    refine (h1.trans (Summable.tsum_le_tsum (fun s ↦ by gcongr)
      ((p.changeOriginSeries_summable_aux₂ (hy_lt_R.trans_le hp.r_le) j).mul_right _)
      ((NNReal.summable_sigma.mp hsum).1 j))).trans ?_
    rw [hsum.tsum_sigma' (NNReal.summable_sigma.mp hsum).1]
    exact (NNReal.summable_sigma.mp hsum).2.le_tsum j fun _ _ ↦ by simp
  have hdiv : ‖(j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A z‖ ≤ ‖p.changeOrigin (z - z₀) j‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ (by positivity)).mpr hperm
  rw [inv_pow]
  exact hdiv.trans ((le_div_iff₀ (pow_pos hr_pos j)).mpr
    ((NNReal.coe_le_coe.mpr hco_nn).trans (le_add_of_nonneg_right zero_le_one)))

/-- **Uniform Cauchy estimate on a compact set**: uniform `r > 0`, `M > 0` bounding
`‖(j!)⁻¹ • iteratedFDeriv ℝ j A z‖ ≤ M * r⁻¹ ^ j` on compact `K` with convergent Taylor series. -/
theorem exists_uniform_iteratedFDeriv_bound_of_isCompact
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X → Y} {K : Set X} (hK : IsCompact K) (hA : AnalyticOnNhd ℝ A K) :
    ∃ r > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z ∈ K,
      (∀ j : ℕ, ‖(j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A z‖ ≤ M * r⁻¹ ^ j) ∧
      ∀ v : X, ‖v‖ < r →
        HasSum (fun j ↦ (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A z (fun _ ↦ v)) (A (z + v)) := by
  classical
  by_cases hKne : K.Nonempty
  · choose r hr_pos M hM_pos hspec using fun z : K ↦
      exists_ball_iteratedFDeriv_bound_of_analyticAt (hA z.val z.property)
    obtain ⟨t, ht_cover⟩ := hK.elim_nhds_subcover' (fun z hz ↦ Metric.ball z (r ⟨z, hz⟩))
      fun x hx ↦ Metric.ball_mem_nhds x (hr_pos ⟨x, hx⟩)
    have ht_ne : t.Nonempty :=
      let ⟨z₀, hz₀⟩ := hKne; let ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cover hz₀); ⟨i, hi⟩
    let r₀ := t.inf' ht_ne r; let M₀ := t.sup' ht_ne M
    have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ hr_pos i
    have hM₀_pos : 0 < M₀ := let ⟨i, hi⟩ := ht_ne; (hM_pos i).trans_le (Finset.le_sup' M hi)
    refine ⟨r₀, hr₀_pos, M₀, hM₀_pos, fun z hz ↦ ?_⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (ht_cover hz)
    refine ⟨fun j ↦ ((hspec i z hzi).1 j).trans (mul_le_mul (Finset.le_sup' M hi)
        (pow_le_pow_left₀ (inv_nonneg.mpr (hr_pos i).le)
          ((inv_le_inv₀ (hr_pos i) hr₀_pos).mpr (Finset.inf'_le r hi)) j)
        (pow_nonneg (inv_nonneg.mpr (hr_pos i).le) j) hM₀_pos.le),
      fun v hv ↦ (hspec i z hzi).2 v (hv.trans_le (Finset.inf'_le r hi))⟩
  · rw [not_nonempty_iff_eq_empty] at hKne; exact ⟨1, zero_lt_one, 1, zero_lt_one, by simp [hKne]⟩

end AnalyticOnNhd

/-! ### 2. Interval Pettis Integral and the Bochner–Pettis–Dunford Bridge -/

namespace MeasureTheory

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `x : X` is the **interval Pettis integral** of `F : ℝ → X` on `(a, b)`. -/
@[expose] def HasIntervalPettisIntegral (F : ℝ → X) (a b : ℝ) (x : X) : Prop :=
  ∀ L : StrongDual ℝ X,
    IntegrableOn (fun τ ↦ L (F τ)) (Set.Ioo a b) volume ∧ L x = ∫ τ in Set.Ioo a b, L (F τ)

theorem hasIntervalPettisIntegral_def (F : ℝ → X) (a b : ℝ) (x : X) :
    HasIntervalPettisIntegral F a b x = ∀ L : StrongDual ℝ X,
      IntegrableOn (fun τ ↦ L (F τ)) (Set.Ioo a b) volume ∧
        L x = ∫ τ in Set.Ioo a b, L (F τ) := rfl

@[simp, grind =] theorem hasIntervalPettisIntegral_iff {F : ℝ → X} {a b : ℝ} {x : X} :
    HasIntervalPettisIntegral F a b x ↔ ∀ L : StrongDual ℝ X,
      IntegrableOn (fun τ ↦ L (F τ)) (Set.Ioo a b) volume ∧
        L x = ∫ τ in Set.Ioo a b, L (F τ) := Iff.rfl

/-- `F : ℝ → X` is **interval Pettis integrable** on `(a, b)` if it admits a Pettis integral. -/
@[expose] def IsIntervalPettisIntegrable (F : ℝ → X) (a b : ℝ) : Prop :=
  ∃ x : X, HasIntervalPettisIntegral F a b x

theorem isIntervalPettisIntegrable_def (F : ℝ → X) (a b : ℝ) :
    IsIntervalPettisIntegrable F a b = ∃ x : X, HasIntervalPettisIntegral F a b x := rfl

@[simp, grind =] theorem isIntervalPettisIntegrable_iff {F : ℝ → X} {a b : ℝ} :
    IsIntervalPettisIntegrable F a b ↔ ∃ x : X, HasIntervalPettisIntegral F a b x := Iff.rfl

/-- The **interval Pettis integral** of `F : ℝ → X` on `(a, b)`, or `0` if not integrable. -/
noncomputable def intervalPettisIntegral (F : ℝ → X) (a b : ℝ) : X := by
  classical exact if h : IsIntervalPettisIntegrable F a b then Exists.choose h else 0

theorem intervalPettisIntegral_of_not_integrable {F : ℝ → X} {a b : ℝ}
    (h : ¬ IsIntervalPettisIntegrable F a b) : intervalPettisIntegral F a b = 0 := by
  classical simp only [intervalPettisIntegral, h, ↓reduceDIte]

theorem HasIntervalPettisIntegral.isIntervalPettisIntegrable {F : ℝ → X} {a b : ℝ} {x : X}
    (hx : HasIntervalPettisIntegral F a b x) : IsIntervalPettisIntegrable F a b := ⟨x, hx⟩

theorem HasIntervalPettisIntegral.isDunfordIntegrable_restrict {F : ℝ → X} {a b : ℝ} {x : X}
    (hx : HasIntervalPettisIntegral F a b x) :
    IsDunfordIntegrable F (volume.restrict (Set.Ioo a b)) :=
  isDunfordIntegrable_iff.mpr fun L ↦ (hx L).1

theorem isIntervalPettisIntegrable_iff_hasPettisExpectation_restrict {F : ℝ → X} {a b : ℝ} :
    IsIntervalPettisIntegrable F a b ↔
      HasPettisExpectation F (volume.restrict (Set.Ioo a b)) := by
  rw [isIntervalPettisIntegrable_iff, hasPettisExpectation_iff, isDunfordIntegrable_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun L ↦ (hx L).1, x, fun L ↦ (hx L).2⟩,
    fun ⟨hD, x, hx⟩ ↦ ⟨x, fun L ↦ ⟨hD L, hx L⟩⟩⟩

/-- **Uniqueness of the interval Pettis integral** via Hahn–Banach separation on `X`. -/
theorem HasIntervalPettisIntegral.unique {F : ℝ → X} {a b : ℝ} {x₁ x₂ : X}
    (h₁ : HasIntervalPettisIntegral F a b x₁) (h₂ : HasIntervalPettisIntegral F a b x₂) :
    x₁ = x₂ :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ (h₁ L).2.trans (h₂ L).2.symm

theorem IsIntervalPettisIntegrable.hasIntervalPettisIntegral {F : ℝ → X} {a b : ℝ}
    (h : IsIntervalPettisIntegrable F a b) :
    HasIntervalPettisIntegral F a b (intervalPettisIntegral F a b) := by
  classical simp only [intervalPettisIntegral, h, ↓reduceDIte]; exact Exists.choose_spec h

theorem HasIntervalPettisIntegral.intervalPettisIntegral_eq {F : ℝ → X} {a b : ℝ} {x : X}
    (hx : HasIntervalPettisIntegral F a b x) : intervalPettisIntegral F a b = x :=
  hx.isIntervalPettisIntegrable.hasIntervalPettisIntegral.unique hx

@[grind =]
theorem IsIntervalPettisIntegrable.apply_intervalPettisIntegral {F : ℝ → X} {a b : ℝ}
    (h : IsIntervalPettisIntegrable F a b) (L : StrongDual ℝ X) :
    L (intervalPettisIntegral F a b) = ∫ τ in Set.Ioo a b, L (F τ) :=
  (h.hasIntervalPettisIntegral L).2

theorem intervalPettisIntegral_eq_pettisExpectation_restrict (F : ℝ → X) (a b : ℝ) :
    intervalPettisIntegral F a b = pettisExpectation F (volume.restrict (Set.Ioo a b)) := by
  by_cases h : IsIntervalPettisIntegrable F a b
  · exact eq_pettisExpectation_of_forall_apply_eq
      (isIntervalPettisIntegrable_iff_hasPettisExpectation_restrict.mp h).isDunfordIntegrable
      fun L ↦ h.apply_intervalPettisIntegral L
  · rw [intervalPettisIntegral_of_not_integrable h]
    exact (pettisExpectation_eq_zero_of_not_hasPettisExpectation
      (by rwa [← isIntervalPettisIntegrable_iff_hasPettisExpectation_restrict])).symm

/-- **Bochner-to-Pettis bridge on `(a, b)`** in a Banach space `X`. -/
theorem IntegrableOn.hasIntervalPettisIntegral [CompleteSpace X] {F : ℝ → X} {a b : ℝ}
    (hF : IntegrableOn F (Set.Ioo a b) volume) :
    HasIntervalPettisIntegral F a b (∫ τ in Set.Ioo a b, F τ) := fun L ↦
  ⟨L.integrable_comp hF, (L.integral_comp_comm hF).symm⟩

theorem IntegrableOn.isIntervalPettisIntegrable [CompleteSpace X] {F : ℝ → X} {a b : ℝ}
    (hF : IntegrableOn F (Set.Ioo a b) volume) : IsIntervalPettisIntegrable F a b :=
  hF.hasIntervalPettisIntegral.isIntervalPettisIntegrable

theorem IntegrableOn.intervalPettisIntegral_eq [CompleteSpace X] {F : ℝ → X} {a b : ℝ}
    (hF : IntegrableOn F (Set.Ioo a b) volume) :
    intervalPettisIntegral F a b = ∫ τ in Set.Ioo a b, F τ :=
  hF.hasIntervalPettisIntegral.intervalPettisIntegral_eq

end MeasureTheory

/-! ### 3. Star-Shaped Parametric Analyticity Theorem -/

namespace AnalyticOnNhd

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma integrableOn_Ioo_smul_of_continuousOn
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ℝ → ℝ} {g : ℝ → Z}
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntegrableOn (fun τ ↦ f τ • g τ) (Set.Ioo 0 1) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hf.norm.mul_const (max C 0)).mono' (hf.aestronglyMeasurable.smul
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hC τ (Ioo_subset_Icc_self hτ)).trans (le_max_left C 0))
    (norm_nonneg _)

/-- Along `[0, w]` in a set `U` star-shaped at `0`, `τ ↦ f τ • A (τ • w)` is Bochner
integrable on `(0, 1)`. -/
theorem integrableOn_smul_comp_line {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) {w : X} (hw : w ∈ U) :
    IntegrableOn (fun τ : ℝ ↦ f τ • A (τ • w)) (Set.Ioo 0 1) volume :=
  integrableOn_Ioo_smul_of_continuousOn hf fun τ hτ ↦
    ((hA (τ • w) (hU_star w hw τ hτ)).continuousAt.comp (f := fun s : ℝ ↦ s • w)
      (continuousAt_id.smul continuousAt_const)).continuousWithinAt

theorem integrableOn_Icc_smul_comp_line {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Icc 0 1) volume) {w : X} (hw : w ∈ U) :
    IntegrableOn (fun τ : ℝ ↦ f τ • A (τ • w)) (Set.Icc 0 1) volume := by
  rw [← integrableOn_congr_set_ae Ioo_ae_eq_Icc] at hf ⊢
  exact hA.integrableOn_smul_comp_line hU_star hf hw

section CompleteTarget

variable [CompleteSpace Y]

theorem hasIntervalPettisIntegral_smul_comp_line {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) {w : X} (hw : w ∈ U) :
    HasIntervalPettisIntegral (fun τ ↦ f τ • A (τ • w)) 0 1
      (∫ τ in Set.Ioo (0 : ℝ) 1, f τ • A (τ • w)) :=
  (hA.integrableOn_smul_comp_line hU_star hf hw).hasIntervalPettisIntegral

theorem isIntervalPettisIntegrable_smul_comp_line {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) {w : X} (hw : w ∈ U) :
    IsIntervalPettisIntegrable (fun τ ↦ f τ • A (τ • w)) 0 1 :=
  (hA.hasIntervalPettisIntegral_smul_comp_line hU_star hf hw).isIntervalPettisIntegrable

theorem intervalPettisIntegral_smul_comp_line_eq {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) {w : X} (hw : w ∈ U) :
    intervalPettisIntegral (fun τ ↦ f τ • A (τ • w)) 0 1 =
      ∫ τ in Set.Ioo (0 : ℝ) 1, f τ • A (τ • w) :=
  (hA.hasIntervalPettisIntegral_smul_comp_line hU_star hf hw).intervalPettisIntegral_eq

/-- **Star-shaped parametric Bochner analyticity theorem**: if `U ⊆ X` is star-shaped at `0`,
`A : X → Y` is real-analytic on `U` into a Banach space `Y`, and `f ∈ L¹(0, 1)`, then
`w ↦ ∫ τ in Set.Ioo 0 1, f τ • A (τ • w)` is real-analytic on `U`. -/
theorem setIntegral_Ioo_smul {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U)
    (hA : AnalyticOnNhd ℝ A U) (hf : IntegrableOn f (Set.Ioo 0 1) volume) :
    AnalyticOnNhd ℝ (fun w ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, f τ • A (τ • w)) U := by
  rw [iff_exists_multilinear_series_bound]
  intro w₀ hw₀
  obtain ⟨r, hr_pos, M, hM_pos, hKM⟩ := exists_uniform_iteratedFDeriv_bound_of_isCompact
    (isCompact_Icc.image (continuous_id.smul continuous_const))
    (hA.mono (by rintro _ ⟨τ, hτ, rfl⟩; exact hU_star w₀ hw₀ τ hτ))
  let B : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) Y := fun j ↦
    ∫ τ in Set.Ioo (0 : ℝ) 1, (f τ * τ ^ j) • ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀))
  have hB_cont (j : ℕ) : ContinuousOn
      (fun τ : ℝ ↦ τ ^ j • ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀))) (Set.Icc 0 1) :=
    (continuous_pow j).continuousOn.smul <| ContinuousOn.const_smul (fun τ hτ ↦
      (((hA.iteratedFDeriv j) (τ • w₀) (hU_star w₀ hw₀ τ hτ)).continuousAt.comp
        (f := fun s : ℝ ↦ s • w₀) (continuousAt_id.smul continuousAt_const)).continuousWithinAt)
      ((j ! : ℝ)⁻¹)
  have hB_int (j : ℕ) : IntegrableOn
      (fun τ : ℝ ↦ (f τ * τ ^ j) • ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀)))
      (Set.Ioo 0 1) volume := by
    simpa only [mul_smul] using integrableOn_Ioo_smul_of_continuousOn hf (hB_cont j)
  let C_int : ℝ := max (∫ τ in Set.Ioo (0 : ℝ) 1, ‖f τ‖) 1
  refine ⟨r / 2, half_pos hr_pos, C_int * M,
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hM_pos, B, fun j ↦ ?_, fun w hw ↦ ?_⟩
  · have hpoint : ∀ᵐ τ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖(f τ * τ ^ j) • ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀))‖ ≤
          ‖f τ‖ * (M * r⁻¹ ^ j) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (pow_nonneg hτ.1.le j)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hτ.1.le hτ.2.le) (norm_nonneg _))
        ((hKM (τ • w₀) ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩).1 j)
        (by positivity) (by positivity)).trans_eq (by ring)
    calc ‖B j‖ ≤ ∫ τ in Set.Ioo (0 : ℝ) 1, ‖f τ‖ * (M * r⁻¹ ^ j) :=
          norm_integral_le_of_norm_le (hf.norm.mul_const _) hpoint
      _ = (∫ τ in Set.Ioo (0 : ℝ) 1, ‖f τ‖) * (M * r⁻¹ ^ j) := integral_mul_const _ _
      _ ≤ C_int * (M * r⁻¹ ^ j) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C_int * M * (r / 2)⁻¹ ^ j := by rw [mul_assoc]; gcongr; exact half_le_self hr_pos.le
  · have hw_lt : ‖w - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    let ev (j : ℕ) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ X) Y (fun _ ↦ w - w₀)
    have hrew (j : ℕ) : (fun τ : ℝ ↦ ev j
          ((f τ * τ ^ j) • ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀)))) =
        fun τ ↦ f τ • ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀) (fun _ ↦ τ • (w - w₀))) := by
      ext τ; simp only [ev, ContinuousMultilinearMap.apply_apply, smul_apply,
        ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
      rw [mul_smul, smul_comm (τ ^ j) ((j ! : ℝ)⁻¹)]
    simp_rw [show ∀ j, B j (fun _ ↦ w - w₀) = ∫ τ in Set.Ioo (0 : ℝ) 1, f τ •
      ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀) (fun _ ↦ τ • (w - w₀))) from
      fun j ↦ hrew j ▸ ((ev j).integral_comp_comm (hB_int j)).symm]
    let bound : ℕ → ℝ → ℝ := fun j τ ↦ ‖f τ‖ * (M * (2⁻¹ : ℝ) ^ j)
    refine hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (F := fun j τ ↦ f τ • ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀) (fun _ ↦ τ • (w - w₀))))
      (f := fun τ ↦ f τ • A (τ • w)) bound
      (fun j ↦ hrew j ▸ ((ev j).integrable_comp (hB_int j)).aestronglyMeasurable)
      (fun j ↦ ?_) ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hv_le : ‖τ • (w - w₀)‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
        simpa using mul_le_mul hτ.2.le hw_lt.le (norm_nonneg _) (by positivity)
      have hmult : ‖((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j A (τ • w₀)) (fun _ ↦ τ • (w - w₀))‖ ≤
          M * (2⁻¹ : ℝ) ^ j := by
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        rw [Finset.prod_const, Finset.card_fin]
        exact (mul_le_mul ((hKM (τ • w₀) ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩).1 j)
          (pow_le_pow_left₀ (norm_nonneg _) hv_le j) (by positivity) (by positivity)).trans_eq
          (by rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hr_pos.ne'])
      simpa only [bound, smul_apply, norm_smul] using
        mul_le_mul_of_nonneg_left hmult (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun τ ↦ by
        simpa only [one_div] using (summable_geometric_two.mul_left M).mul_left ‖f τ‖
    · rw [show (fun τ ↦ ∑' j : ℕ, bound j τ) = fun τ ↦ ‖f τ‖ * (M * 2) from
        funext fun τ ↦ by simp only [bound, tsum_mul_left, tsum_geometric_inv_two]]
      exact hf.norm.mul_const (M * 2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hv_lt : ‖τ • (w - w₀)‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
        exact (mul_le_mul hτ.2.le hw_lt.le (norm_nonneg _) (by positivity)).trans_lt (by linarith)
      have hsum_A := (hKM (τ • w₀) ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩).2 (τ • (w - w₀)) hv_lt
      rw [← smul_add, add_sub_cancel] at hsum_A; exact hsum_A.const_smul (f τ)

theorem setIntegral_Icc_smul {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Icc 0 1) volume) :
    AnalyticOnNhd ℝ (fun w ↦ ∫ τ in Set.Icc (0 : ℝ) 1, f τ • A (τ • w)) U := by
  rw [show (fun w ↦ ∫ τ in Set.Icc (0 : ℝ) 1, f τ • A (τ • w)) =
      fun w ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, f τ • A (τ • w) from
    funext fun _ ↦ setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  exact hA.setIntegral_Ioo_smul hU_star ((integrableOn_congr_set_ae Ioo_ae_eq_Icc).mpr hf)

/-- **Star-shaped parametric Pettis analyticity theorem**: under the hypotheses of
`AnalyticOnNhd.setIntegral_Ioo_smul`, `w ↦ intervalPettisIntegral (fun τ ↦ f τ • A (τ • w)) 0 1`
is real-analytic on `U`. -/
theorem intervalPettisIntegral_smul {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U)
    (hA : AnalyticOnNhd ℝ A U) (hf : IntegrableOn f (Set.Ioo 0 1) volume) :
    AnalyticOnNhd ℝ
      (fun w ↦ MeasureTheory.intervalPettisIntegral (fun τ ↦ f τ • A (τ • w)) 0 1) U := by
  intro w₀ hw₀
  have hnhds : ∀ᶠ w in 𝓝 w₀, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ {x | AnalyticAt ℝ A x} :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ ↦
      (continuous_snd.smul continuous_fst).tendsto (w₀, τ)
        ((isOpen_analyticAt ℝ A).mem_nhds (hA (τ • w₀) (hU_star w₀ hw₀ τ hτ)))
  refine (hA.setIntegral_Ioo_smul hU_star hf w₀ hw₀).congr ?_
  filter_upwards [hnhds] with w hw
  exact (integrableOn_Ioo_smul_of_continuousOn hf fun τ hτ ↦
    ((hw τ hτ).continuousAt.comp (f := fun s : ℝ ↦ s • w)
      (continuousAt_id.smul continuousAt_const)).continuousWithinAt
    ).intervalPettisIntegral_eq.symm

theorem setIntegral_Ioo_smul_of_starConvex {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : StarConvex ℝ 0 U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) :
    AnalyticOnNhd ℝ (fun w ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, f τ • A (τ • w)) U :=
  hA.setIntegral_Ioo_smul (fun _ hw _ hτ ↦ hU_star.smul_mem hw hτ.1 hτ.2) hf

theorem intervalPettisIntegral_smul_of_starConvex {U : Set X} {A : X → Y} {f : ℝ → ℝ}
    (hU_star : StarConvex ℝ 0 U) (hA : AnalyticOnNhd ℝ A U)
    (hf : IntegrableOn f (Set.Ioo 0 1) volume) :
    AnalyticOnNhd ℝ
      (fun w ↦ MeasureTheory.intervalPettisIntegral (fun τ ↦ f τ • A (τ • w)) 0 1) U :=
  hA.intervalPettisIntegral_smul (fun _ hw _ hτ ↦ hU_star.smul_mem hw hτ.1 hτ.2) hf

theorem setIntegral_Ioo_one_sub_smul {U : Set X} {A : X → Y}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U) :
    AnalyticOnNhd ℝ (fun w ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • A (τ • w)) U :=
  hA.setIntegral_Ioo_smul hU_star <| (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mpr
    ((continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc)

theorem setIntegral_Icc_one_sub_smul {U : Set X} {A : X → Y}
    (hU_star : ∀ w ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ • w ∈ U) (hA : AnalyticOnNhd ℝ A U) :
    AnalyticOnNhd ℝ (fun w ↦ ∫ τ in Set.Icc (0 : ℝ) 1, (1 - τ) • A (τ • w)) U :=
  hA.setIntegral_Icc_smul hU_star
    ((continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc)

end CompleteTarget

end AnalyticOnNhd

/-! ### 4. Second-Order Integral Taylor Remainder Formula and Concrete Witness -/

/-- **Second-order integral Taylor remainder on `(-ε₀, ε₀)`**: for `g : ℝ → Y` of class `C²` on
`Set.Ioo (-ε₀) ε₀` into a Banach space `Y`,
`g ε = g 0 + ε • deriv g 0 + ε ^ 2 • ∫ τ in Set.Ioo 0 1, (1 - τ) • iteratedDeriv 2 g (τ * ε)`.
-/
theorem ContDiffOn.eq_taylor_two_add_integral_Ioo
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : ℝ → Y} {ε₀ ε : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ε₀) ε₀)) (hε : ε ∈ Set.Ioo (-ε₀) ε₀) :
    g ε = g 0 + ε • deriv g 0 +
      ε ^ 2 • ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • iteratedDeriv 2 g (τ * ε) := by
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (1 + 1) g ((0 : ℝ) + τ • ε) :=
    fun τ ⟨hτ0, hτ1⟩ ↦ hg.contDiffAt <| isOpen_Ioo.mem_nhds (by
      simp only [zero_add, smul_eq_mul, mem_Ioo] at hε ⊢; constructor <;> nlinarith [hε.1, hε.2])
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (x := (0 : ℝ)) (y := ε) hseg
  simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Nat.factorial_one, pow_one,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin, pow_zero,
    iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul] at htay
  rw [htay, intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  congr 1; rw [← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ smul_comm _ _ _

theorem ContDiffOn.eq_taylor_two_add_integral_Icc
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : ℝ → Y} {ε₀ ε : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-ε₀) ε₀)) (hε : ε ∈ Set.Ioo (-ε₀) ε₀) :
    g ε = g 0 + ε • deriv g 0 +
      ε ^ 2 • ∫ τ in Set.Icc (0 : ℝ) 1, (1 - τ) • iteratedDeriv 2 g (τ * ε) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]; exact hg.eq_taylor_two_add_integral_Ioo hε

/-- **Concrete witness beyond the origin disk of convergence**: on `Set.Ioo (-3 : ℝ) 1`,
`x ↦ (1 - x)⁻¹` yields a real-analytic segment integral while `∑ j, (-2) ^ j` diverges. -/
theorem AnalyticOnNhd.analyticOnNhd_setIntegral_one_sub_smul_inv_sub :
    AnalyticOnNhd ℝ (fun w : ℝ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, (1 - τ) • (1 - τ * w)⁻¹)
      (Set.Ioo (-3 : ℝ) 1) ∧
    (-2 : ℝ) ∈ Set.Ioo (-3 : ℝ) 1 ∧ ¬ Summable (fun j : ℕ ↦ (-2 : ℝ) ^ j) := by
  have hstar : ∀ w ∈ Set.Ioo (-3 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      τ • w ∈ Set.Ioo (-3 : ℝ) 1 := fun w hw τ ⟨hτ0, hτ1⟩ ↦ by
    simp only [smul_eq_mul, mem_Ioo] at hw ⊢; constructor <;> nlinarith [hw.1, hw.2]
  have hA : AnalyticOnNhd ℝ (fun x : ℝ ↦ (1 - x)⁻¹) (Set.Ioo (-3 : ℝ) 1) := fun x hx ↦
    (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hx.2.ne')
  refine ⟨hA.setIntegral_Ioo_one_sub_smul hstar, by norm_num, fun hsum ↦ ?_⟩
  have hlim_norm : Tendsto (fun j : ℕ ↦ ‖(-2 : ℝ) ^ j‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  exact not_le_of_gt zero_lt_one (ge_of_tendsto hlim_norm (Eventually.of_forall fun j ↦ by
    rw [norm_pow, Real.norm_eq_abs, abs_neg, abs_of_pos zero_lt_two]
    exact one_le_pow₀ one_le_two))
