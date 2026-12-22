/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Riemann–Lebesgue Lemma on Compact Intervals

This module establishes the uniform Riemann–Lebesgue lemma for Bochner-integrable functions
$f \in L^1([a, b]; E)$ taking values in a complex normed space $E$: the partial Fourier integrals
$x \mapsto \int_a^x e^{i \omega t} \cdot f(t)\,dt$ converge to $0$ uniformly for $x \in [a, b]$ as
$|\omega| \to \infty$, together with the discrete-frequency specialization on $[a, b]$ as
$|m| \to \infty$ ($m \in \mathbb{Z}$).

## Main declarations

* `MeasureTheory.tendsto_uniform_intervalIntegral_fourierChar_cocompact`: uniform vanishing on
  `[a, b]` of `∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t` along `cocompact ℝ`.
* `MeasureTheory.tendsto_uniform_intervalIntegral_exp_mul_cocompact`: uniform vanishing on
  `[a, b]` of `∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * t) • f t` along `cocompact ℝ`.
* `MeasureTheory.tendsto_sSup_norm_intervalIntegral_exp_mul_cocompact`: `sSup` norm convergence
  to `0` along `cocompact ℝ`.
* `MeasureTheory.tendsto_uniform_intervalIntegral_fourier_cocompact`: uniform vanishing on
  `[a, b]` (`a < b`) of `∫ t in a..x, fourier m (t : AddCircle (b - a)) • f t` along
  `cocompact ℤ`.
* `MeasureTheory.tendsto_sSup_norm_intervalIntegral_fourier_cocompact`: `sSup` norm convergence
  to `0` along `cocompact ℤ`.

## References

* Alp Arslan Kıraç, *On the asymptotically simplicity of periodic eigenvalues and Titchmarsh's
  formula*, arXiv:1407.4994 (2014) (source licensed under CC-PDDC).
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma intervalIntegrable_fourierChar_smul {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (ω : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.fourierChar (-((ω : ℝ) * t)) • f t) volume a b := by
  have hcast : (fun t : ℝ ↦ Real.fourierChar (-((ω : ℝ) * t)) • f t) =
      fun t : ℝ ↦ (Real.fourierChar (-((ω : ℝ) * t)) : ℂ) • f t := rfl
  rw [hcast]
  have hc : Continuous fun t : ℝ ↦ (Real.fourierChar (-((ω : ℝ) * t)) : ℂ) :=
    (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id).neg).subtypeVal
  exact hf.continuousOn_smul hc.continuousOn

private lemma tendsto_pointwise_fourierChar_cocompact {f : ℝ → E} {a x : ℝ}
    (hax : a ≤ x) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t)
      (cocompact ℝ) (𝓝 0) := by
  let g : ℝ → E := (Ioc a x).indicator f
  refine (Real.tendsto_integral_exp_smul_cocompact g).congr fun ω ↦ ?_
  rw [intervalIntegral.integral_of_le hax, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioc a x
  · simp [g, indicator_of_mem ht, mul_comm]
  · simp [g, indicator_of_notMem ht]

omit [NormedSpace ℂ E] in
private lemma continuousOn_norm_primitive {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in a..x, ‖f t‖) (Icc a b) := by
  have hi : IntegrableOn (fun t : ℝ ↦ ‖f t‖) (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf.norm
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hi

private lemma norm_integral_fourierChar_sub_le {f : ℝ → E} {a b x y : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ω : ℝ) :
    ‖(∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t) -
        (∫ t in a..y, Real.fourierChar (-((ω : ℝ) * t)) • f t)‖ ≤
      |(∫ t in a..x, ‖f t‖) - (∫ t in a..y, ‖f t‖)| := by
  let g : ℝ → E := fun t ↦ Real.fourierChar (-((ω : ℝ) * t)) • f t
  have hg : IntervalIntegrable g volume a b := intervalIntegrable_fourierChar_smul hf ω
  have hsub : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖(∫ t in a..v, g t) - (∫ t in a..u, g t)‖ ≤
        |(∫ t in a..v, ‖f t‖) - (∫ t in a..u, ‖f t‖)| := by
    intro u v hu hv huv
    have hau : IntervalIntegrable g volume a u :=
      hg.mono_set (by rw [uIcc_of_le hu.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hu.2)
    have huv_int : IntervalIntegrable g volume u v :=
      hg.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hab]; exact Icc_subset_Icc hu.1 hv.2)
    have hau_n : IntervalIntegrable (fun t ↦ ‖f t‖) volume a u :=
      hf.norm.mono_set (by rw [uIcc_of_le hu.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hu.2)
    have huv_n : IntervalIntegrable (fun t ↦ ‖f t‖) volume u v :=
      hf.norm.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hab]; exact Icc_subset_Icc hu.1 hv.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hau huv_int, add_sub_cancel_left,
      ← intervalIntegral.integral_add_adjacent_intervals hau_n huv_n, add_sub_cancel_left]
    have hnn : 0 ≤ ∫ t in u..v, ‖f t‖ :=
      intervalIntegral.integral_nonneg huv (fun _ _ ↦ norm_nonneg _)
    calc ‖∫ t in u..v, g t‖ ≤ ∫ t in u..v, ‖g t‖ :=
          intervalIntegral.norm_integral_le_integral_norm huv
      _ = ∫ t in u..v, ‖f t‖ := intervalIntegral.integral_congr fun t _ ↦ by
          simp [g, Circle.norm_smul]
      _ = |∫ t in u..v, ‖f t‖| := (abs_of_nonneg hnn).symm
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev, abs_sub_comm]
    exact hsub hx hy hxy
  · exact hsub hy hx hyx

private lemma uniform_grid_cover {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ (N : ℕ) (pts : Fin (N + 1) → ℝ),
      (∀ i, pts i ∈ Icc a b) ∧ ∀ x ∈ Icc a b, ∃ i, |x - pts i| < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN0 : N ≠ 0 := by
    rintro rfl
    have hnn : 0 ≤ (b - a) / δ := div_nonneg (sub_nonneg.mpr hab) hδ.le
    simp only [Nat.cast_zero] at hN
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let pts : Fin (N + 1) → ℝ := fun i ↦ a + ((i : ℕ) : ℝ) * ((b - a) / N)
  refine ⟨N, pts, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · have hi : ((i : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    have hnonneg : 0 ≤ ((i : ℕ) : ℝ) * ((b - a) / N) := by positivity
    have hle : ((i : ℕ) : ℝ) * ((b - a) / N) ≤ b - a := by
      calc ((i : ℕ) : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) := by gcongr
        _ = b - a := mul_div_cancel₀ _ hNpos.ne'
    exact ⟨by dsimp [pts]; linarith, by dsimp [pts]; linarith⟩
  · have hstep : (b - a) / N < δ := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hN
      linarith [mul_comm (N : ℝ) δ]
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · refine ⟨0, ?_⟩
      have hxa : x = a := le_antisymm hx.2 hx.1
      subst hxa
      simpa [pts] using hδ
    · let k : ℕ := min N (Nat.floor ((x - a) / ((b - a) / N)))
      have hk_lt : k < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      have hstep_pos : 0 < (b - a) / N := div_pos (sub_pos.mpr hab_lt) hNpos
      have hr_nn : 0 ≤ (x - a) / ((b - a) / N) := div_nonneg (sub_nonneg.mpr hx.1) hstep_pos.le
      have hr_le : (x - a) / ((b - a) / N) ≤ N := by
        rw [div_le_iff₀ hstep_pos]
        calc x - a ≤ b - a := by linarith [hx.2]
          _ = (N : ℝ) * ((b - a) / N) := (mul_div_cancel₀ _ hNpos.ne').symm
      have hk_eq : k = Nat.floor ((x - a) / ((b - a) / N)) :=
        min_eq_right (Nat.floor_le_of_le hr_le)
      have hfl := Nat.floor_le hr_nn
      have hlt := Nat.lt_floor_add_one ((x - a) / ((b - a) / N))
      rw [← hk_eq] at hfl hlt
      have h1 : ((k : ℕ) : ℝ) * ((b - a) / N) ≤ x - a := (le_div_iff₀ hstep_pos).mp hfl
      have h2 : x - a < (((k : ℕ) : ℝ) + 1) * ((b - a) / N) := (div_lt_iff₀ hstep_pos).mp hlt
      dsimp [pts]
      rw [abs_of_nonneg (by linarith)]
      linarith

private lemma tendsto_cocompact_comp_continuous {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {l : Filter ι} {φ : X → Y} (hφ : Continuous φ) {f : ι → X}
    (hf : Tendsto (φ ∘ f) l (cocompact Y)) : Tendsto f l (cocompact X) := by
  rw [hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  filter_upwards [(hasBasis_cocompact.tendsto_right_iff.1 hf) (φ '' K) (hK.image hφ)] with i hi
  exact fun hmem ↦ hi ⟨f i, hmem, rfl⟩

private lemma tendsto_mul_intCast_cocompact {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun m : ℤ ↦ c * (m : ℝ)) (cocompact ℤ) (cocompact ℝ) := by
  rw [hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let N : ℤ := Int.ceil (R / |c|)
  refine (hasBasis_cocompact.mem_iff.mpr ⟨Icc (-N) N, (Set.finite_Icc (-N) N).isCompact, ?_⟩)
  intro m hm hmem
  apply hm
  have hmem' : |c * (m : ℝ)| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  rw [abs_mul] at hmem'
  have hm_abs : |(m : ℝ)| ≤ R / |c| := (le_div_iff₀ (abs_pos.mpr hc)).mpr (by linarith)
  have hm_ceil : |(m : ℝ)| ≤ (N : ℝ) := hm_abs.trans (Int.le_ceil _)
  refine ⟨?_, ?_⟩
  · exact Int.cast_le (R := ℝ).mp (by push_cast; exact neg_le_of_abs_le hm_ceil)
  · exact Int.cast_le (R := ℝ).mp (le_of_abs_le hm_ceil)

/-- **Uniform Riemann–Lebesgue lemma on `[a, b]`** (`Real.fourierChar` form): for `a ≤ b` and
`f` interval-integrable on `[a, b]`, the partial integrals
`∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t` tend to `0` uniformly in `x ∈ [a, b]`
along `cocompact ℝ`. -/
theorem tendsto_uniform_intervalIntegral_fourierChar_cocompact {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ∀ ε > 0, ∀ᶠ ω : ℝ in cocompact ℝ, ∀ x ∈ Icc a b,
      ‖∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t‖ < ε := by
  intro ε hε
  let F : ℝ → ℝ := fun x ↦ ∫ t in a..x, ‖f t‖
  have hF_uc : UniformContinuousOn F (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_norm_primitive hab hf)
  rw [Metric.uniformContinuousOn_iff] at hF_uc
  obtain ⟨δ, hδ, hF_delta⟩ := hF_uc (ε / 2) (half_pos hε)
  obtain ⟨N, pts, hpts_mem, hcover⟩ := uniform_grid_cover hab hδ
  have hfin : ∀ i : Fin (N + 1), ∀ᶠ ω : ℝ in cocompact ℝ,
      ‖∫ t in a..(pts i), Real.fourierChar (-((ω : ℝ) * t)) • f t‖ < ε / 2 := by
    intro i
    have hpt_mem := hpts_mem i
    exact (Metric.tendsto_nhds.mp (tendsto_pointwise_fourierChar_cocompact (f := f) hpt_mem.1))
      (ε / 2) (half_pos hε) |>.mono fun ω hω ↦ by simpa [dist_zero_right] using hω
  filter_upwards [eventually_all.mpr hfin] with ω hω x hx
  obtain ⟨i, hi⟩ := hcover x hx
  have hdiff := norm_integral_fourierChar_sub_le hab hf hx (hpts_mem i) ω
  have hF_lt : |F x - F (pts i)| < ε / 2 := by
    simpa only [Real.dist_eq] using hF_delta x hx (pts i) (hpts_mem i) hi
  have hpt_lt := hω i
  calc ‖∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t‖
      = ‖(∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t) -
          (∫ t in a..(pts i), Real.fourierChar (-((ω : ℝ) * t)) • f t) +
          ∫ t in a..(pts i), Real.fourierChar (-((ω : ℝ) * t)) • f t‖ := by
          congr 1; abel
    _ ≤ ‖(∫ t in a..x, Real.fourierChar (-((ω : ℝ) * t)) • f t) -
          (∫ t in a..(pts i), Real.fourierChar (-((ω : ℝ) * t)) • f t)‖ +
          ‖∫ t in a..(pts i), Real.fourierChar (-((ω : ℝ) * t)) • f t‖ := norm_add_le _ _
    _ ≤ |F x - F (pts i)| + ‖∫ t in a..(pts i), Real.fourierChar (-((ω : ℝ) * t)) • f t‖ := by
          gcongr
    _ < ε / 2 + ε / 2 := add_lt_add hF_lt hpt_lt
    _ = ε := add_halves ε

/-- **Uniform Riemann–Lebesgue lemma on `[a, b]`** (`Complex.exp` form): for `a ≤ b` and
`f` interval-integrable on `[a, b]`, the partial integrals
`∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * t) • f t` tend to `0` uniformly in `x ∈ [a, b]`
along `cocompact ℝ`. -/
theorem tendsto_uniform_intervalIntegral_exp_mul_cocompact {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ∀ ε > 0, ∀ᶠ ω : ℝ in cocompact ℝ, ∀ x ∈ Icc a b,
      ‖∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • f t‖ < ε := by
  intro ε hε
  have hscale : Tendsto (fun ω : ℝ ↦ -ω / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    refine tendsto_cocompact_comp_continuous
      (continuous_const.mul continuous_id : Continuous fun w : ℝ ↦ (-2 * Real.pi) * w) ?_
    refine (tendsto_id : Tendsto id (cocompact ℝ) (cocompact ℝ)).congr fun ω ↦ ?_
    dsimp [Function.comp_apply]
    field_simp
  have hev := hscale.eventually (tendsto_uniform_intervalIntegral_fourierChar_cocompact hab hf ε hε)
  filter_upwards [hev] with ω hω x hx
  have heq : (∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • f t) =
      ∫ t in a..x, Real.fourierChar (-((-ω / (2 * Real.pi)) * t)) • f t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Circle.smul_def, Real.fourierChar_apply]
    congr 2
    push_cast
    field_simp
  rw [heq]
  exact hω x hx

/-- **`sSup`-norm uniform Riemann–Lebesgue lemma on `[a, b]`** (`Complex.exp` form): for `a ≤ b`
and `f` interval-integrable on `[a, b]`,
`sSup { ‖∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * t) • f t‖ | x ∈ [a, b] }` tends to `0`
along `cocompact ℝ`. -/
theorem tendsto_sSup_norm_intervalIntegral_exp_mul_cocompact {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    Tendsto (fun ω : ℝ ↦ sSup ((fun x : ℝ ↦
      ‖∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • f t‖) '' Icc a b))
      (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := tendsto_uniform_intervalIntegral_exp_mul_cocompact hab hf (ε / 2) (half_pos hε)
  filter_upwards [hev] with ω hω
  have hne : ((fun x : ℝ ↦
      ‖∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • f t‖) '' Icc a b).Nonempty :=
    ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr hab)⟩
  have hnn : 0 ≤ sSup ((fun x : ℝ ↦
      ‖∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • f t‖) '' Icc a b) :=
    Real.sSup_nonneg fun y ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hle : sSup ((fun x : ℝ ↦
      ‖∫ t in a..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • f t‖) '' Icc a b) ≤ ε / 2 :=
    csSup_le hne fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hω x hx).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **Uniform Riemann–Lebesgue lemma on `[a, b]`** (`AddCircle (b - a)` Fourier character form):
for `a < b` and `f` interval-integrable on `[a, b]`, the partial integrals
`∫ t in a..x, fourier m (t : AddCircle (b - a)) • f t` tend to `0` uniformly in `x ∈ [a, b]`
along `cocompact ℤ`. -/
theorem tendsto_uniform_intervalIntegral_fourier_cocompact {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) :
    ∀ ε > 0, ∀ᶠ m : ℤ in cocompact ℤ, ∀ x ∈ Icc a b,
      ‖∫ t in a..x, AddCircle.fourier m (t : AddCircle (b - a)) • f t‖ < ε := by
  intro ε hε
  have hc : 2 * Real.pi / (b - a) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (sub_ne_zero.mpr hab.ne')
  have hscale : Tendsto (fun m : ℤ ↦ (2 * Real.pi / (b - a)) * (m : ℝ))
      (cocompact ℤ) (cocompact ℝ) := tendsto_mul_intCast_cocompact hc
  have hev := hscale.eventually
    (tendsto_uniform_intervalIntegral_exp_mul_cocompact hab.le hf ε hε)
  filter_upwards [hev] with m hm x hx
  have heq : (∫ t in a..x, AddCircle.fourier m (t : AddCircle (b - a)) • f t) =
      ∫ t in a..x, Complex.exp (Complex.I * ((2 * Real.pi / (b - a) * (m : ℝ) : ℝ) : ℂ) *
        (t : ℂ)) • f t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]
    congr 2
    push_cast
    ring
  rw [heq]
  exact hm x hx

/-- **`sSup`-norm uniform Riemann–Lebesgue lemma on `[a, b]`** (`AddCircle (b - a)` Fourier
character form): for `a < b` and `f` interval-integrable on `[a, b]`,
`sSup { ‖∫ t in a..x, fourier m (t : AddCircle (b - a)) • f t‖ | x ∈ [a, b] }` tends to `0`
along `cocompact ℤ`. -/
theorem tendsto_sSup_norm_intervalIntegral_fourier_cocompact {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) :
    Tendsto (fun m : ℤ ↦ sSup ((fun x : ℝ ↦
      ‖∫ t in a..x, AddCircle.fourier m (t : AddCircle (b - a)) • f t‖) '' Icc a b))
      (cocompact ℤ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := tendsto_uniform_intervalIntegral_fourier_cocompact hab hf (ε / 2) (half_pos hε)
  filter_upwards [hev] with m hm
  have hne : ((fun x : ℝ ↦
      ‖∫ t in a..x, AddCircle.fourier m (t : AddCircle (b - a)) • f t‖) '' Icc a b).Nonempty :=
    ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr hab.le)⟩
  have hnn : 0 ≤ sSup ((fun x : ℝ ↦
      ‖∫ t in a..x, AddCircle.fourier m (t : AddCircle (b - a)) • f t‖) '' Icc a b) :=
    Real.sSup_nonneg fun y ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hle : sSup ((fun x : ℝ ↦
      ‖∫ t in a..x, AddCircle.fourier m (t : AddCircle (b - a)) • f t‖) '' Icc a b) ≤ ε / 2 :=
    csSup_le hne fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hm x hx).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end MeasureTheory
