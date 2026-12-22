module

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Definite Integrals of Univariate FIFs and Affine Partition Haar Set Integrals

Establishes closed-form definite integrals for univariate fractal interpolation functions on
$[p_0, p_M] \subseteq \mathbb{R}$ via subinterval affine substitution, and proves closed-form Haar
set-integral identities across almost-disjoint affine partitions of finite-dimensional real normed
spaces $E$ for real-valued Read–Bajraktarević fractal interpolation functions.

## Main declarations

- `Dynamics.sum_fifScaleCoeff_eq_one`, `Dynamics.one_sub_sum_fifScaleCoeff_mul_pos`,
  `Dynamics.intervalIntegral_fifSubMap`, `Dynamics.sum_intervalIntegral_Icc_eq`,
  `Dynamics.intervalIntegral_eq_div_of_functional_eq`,
  `Dynamics.intervalIntegral_univariateFIF_eq_div`.
- `Dynamics.setIntegral_image_affine_eq`, `Dynamics.one_sub_sum_abs_det_mul_setIntegral_eq`,
  `Dynamics.sum_abs_det_eq_one_of_affine_partition`, `Dynamics.one_sub_sum_abs_det_mul_pos`,
  `Dynamics.setIntegral_eq_div_of_functional_eq`, `Dynamics.IsRBCompatible.setIntegral_fif_eq_div`.

## References

* Aiswarya T, Srijanani Anurag Prasad, *Nonlinear Fractal Histopolation Function*,
  arXiv:2509.18657 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section UnivariateFIFIntegral

open Set MeasureTheory

private lemma sum_sub_succ_castSucc {N : ℕ} (p : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (p i.succ - p i.castSucc)) = p (Fin.last N) - p 0 := by
  induction N with
  | zero => simp [Fin.last_zero]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin N, (p i.castSucc.succ - p i.castSucc.castSucc)) =
        ∑ i : Fin N, ((p ∘ Fin.castSucc) i.succ - (p ∘ Fin.castSucc) i.castSucc) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp only [Function.comp_apply, Fin.succ_castSucc]
    rw [hcongr, ih (p ∘ Fin.castSucc), Function.comp_apply, Function.comp_apply,
      Fin.castSucc_zero, Fin.succ_last]; ring

/-- Telescoping partition-of-unity identity $\sum_{i \in \mathrm{Fin}\,M} a_i = 1$. -/
theorem sum_fifScaleCoeff_eq_one {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p) :
    (∑ i : Fin M, fifScaleCoeff p i) = 1 := by
  have hne : p (Fin.last M) - p 0 ≠ 0 := (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos M)))).ne'
  simp_rw [fifScaleCoeff_apply]; rw [← Finset.sum_div, sum_sub_succ_castSucc p, div_self hne]

/-- Denominator positivity $1 - \sum_{i \in \mathrm{Fin}\,M} a_i \alpha_i > 0$. -/
theorem one_sub_sum_fifScaleCoeff_mul_pos {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    {α : Fin M → ℝ} (hp : StrictMono p) (hα : IsRBVerticallyContractive α) :
    0 < 1 - ∑ i : Fin M, fifScaleCoeff p i * α i :=
  one_sub_sum_mul_pos_of_abs_lt_one (fun i ↦ (fifScaleCoeff_pos hp i).le)
    (sum_fifScaleCoeff_eq_one hp) hα.abs_lt_one

/-- Affine subinterval substitution $\int_{p_i}^{p_{i+1}} g(t)\,dt =
a_i \int_{p_0}^{p_M} g(S_i(t))\,dt$ under `StrictMono p`. -/
theorem intervalIntegral_fifSubMap {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (g : ℝ → ℝ)
    (i : Fin M) :
    ∫ t in p i.castSucc..p i.succ, g t =
      fifScaleCoeff p i * ∫ t in p 0..p (Fin.last M), g (fifSubMap p i t) := by
  have hscale : fifScaleCoeff p i ≠ 0 := fifScaleCoeff_ne_zero hp i
  have hcomp := intervalIntegral.integral_comp_mul_add (a := p 0) (b := p (Fin.last M))
    (c := fifScaleCoeff p i) g hscale (fifShiftCoeff p i)
  simp only [smul_eq_mul] at hcomp
  have h_left : fifScaleCoeff p i * p 0 + fifShiftCoeff p i = p i.castSucc := by
    rw [← fifSubMap_apply, fifSubMap_zero]
  have h_right : fifScaleCoeff p i * p (Fin.last M) + fifShiftCoeff p i = p i.succ := by
    rw [← fifSubMap_apply, fifSubMap_last hp i]
  rw [h_left, h_right] at hcomp; simp_rw [fifSubMap_apply]
  rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hscale, one_mul]

/-- Additivity of interval integrals across consecutive nodes $p_0 \le \dots \le p_M$. -/
theorem sum_intervalIntegral_Icc_eq {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : Monotone p) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (p 0) (p (Fin.last M)))) :
    (∑ i : Fin M, ∫ t in p i.castSucc..p i.succ, g t) = ∫ t in p 0..p (Fin.last M), g t := by
  induction M with
  | zero => simp [Fin.last_zero]
  | succ M ih =>
    let p' : Fin (M + 1) → ℝ := fun k ↦ p k.castSucc
    have hp' : Monotone p' := hp.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h
    have hsub1 : Icc (p' 0) (p' (Fin.last M)) ⊆ Icc (p 0) (p (Fin.last (M + 1))) :=
      Icc_subset_Icc le_rfl (hp (Fin.le_last _))
    have hsub2 : Icc (p (Fin.last M).castSucc) (p (Fin.last M).succ) ⊆
        Icc (p 0) (p (Fin.last (M + 1))) :=
      Icc_subset_Icc (hp (Fin.zero_le _)) (hp (Fin.le_last _))
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin M, ∫ t in p i.castSucc.castSucc..p i.castSucc.succ, g t) =
        ∑ i : Fin M, ∫ t in p' i.castSucc..p' i.succ, g t :=
      Finset.sum_congr rfl fun _ _ ↦ by simp only [p', Fin.succ_castSucc]
    rw [hcongr, ih hp' (hg.mono hsub1), Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hg.mono hsub1).intervalIntegrable_of_Icc (hp' (Fin.zero_le _)))
      ((hg.mono hsub2).intervalIntegrable_of_Icc (hp (Fin.castSucc_le_succ _)))

/-- Subinterval integral identity for a continuous solution $\psi$ of
$\psi(S_i(t)) = \alpha_i \psi(t) + V_i(t)$ on $[p_0, p_M]$. -/
theorem intervalIntegral_subinterval_eq_of_functional_eq {M : ℕ} {p : Fin (M + 1) → ℝ}
    {α : Fin M → ℝ} {V : Fin M → ℝ → ℝ} (hp : StrictMono p)
    (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M)))) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc (p 0) (p (Fin.last M))))
    (hfunc : ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
      ψ (fifSubMap p i t) = α i * ψ t + V i t) (i : Fin M) :
    ∫ t in p i.castSucc..p i.succ, ψ t =
      fifScaleCoeff p i * α i * (∫ t in p 0..p (Fin.last M), ψ t) +
        fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), V i t) := by
  have hle : p 0 ≤ p (Fin.last M) := hp.monotone (Fin.zero_le _)
  rw [intervalIntegral_fifSubMap hp ψ i]
  have h_congr : (∫ t in p 0..p (Fin.last M), ψ (fifSubMap p i t)) =
      ∫ t in p 0..p (Fin.last M), (α i * ψ t + V i t) := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hle]; exact fun t ht ↦ hfunc i t ht
  rw [h_congr, intervalIntegral.integral_add ((hψ.intervalIntegrable_of_Icc hle).const_mul (α i))
      ((hV i).intervalIntegrable_of_Icc hle), intervalIntegral.integral_const_mul]; ring

/-- Linear definite-integral identity
$(1 - \sum_{i \in \mathrm{Fin}\,M} a_i \alpha_i) \int_{p_0}^{p_M} \psi(t)\,dt =
\sum_{i \in \mathrm{Fin}\,M} a_i \int_{p_0}^{p_M} V_i(t)\,dt$. -/
theorem one_sub_sum_fifScaleCoeff_mul_intervalIntegral_eq {M : ℕ} {p : Fin (M + 1) → ℝ}
    {α : Fin M → ℝ} {V : Fin M → ℝ → ℝ} (hp : StrictMono p)
    (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M)))) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc (p 0) (p (Fin.last M))))
    (hfunc : ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
      ψ (fifSubMap p i t) = α i * ψ t + V i t) :
    (1 - ∑ i : Fin M, fifScaleCoeff p i * α i) * (∫ t in p 0..p (Fin.last M), ψ t) =
      ∑ i : Fin M, fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), V i t) := by
  have hsum := sum_intervalIntegral_Icc_eq hp.monotone hψ
  have hterm := intervalIntegral_subinterval_eq_of_functional_eq hp hV hψ hfunc
  have hsum2 : (∫ t in p 0..p (Fin.last M), ψ t) =
      (∑ i : Fin M, fifScaleCoeff p i * α i) * (∫ t in p 0..p (Fin.last M), ψ t) +
        ∑ i : Fin M, fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), V i t) := by
    calc ∫ t in p 0..p (Fin.last M), ψ t
        = ∑ i : Fin M, ∫ t in p i.castSucc..p i.succ, ψ t := hsum.symm
      _ = _ := by simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith

/-- Exact closed-form definite integral for any continuous solution $\psi$ of
$\psi(S_i(t)) = \alpha_i \psi(t) + V_i(t)$ on $[p_0, p_M]$. -/
theorem intervalIntegral_eq_div_of_functional_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    {α : Fin M → ℝ} {V : Fin M → ℝ → ℝ} (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
    (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M)))) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc (p 0) (p (Fin.last M))))
    (hfunc : ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
      ψ (fifSubMap p i t) = α i * ψ t + V i t) :
    ∫ t in p 0..p (Fin.last M), ψ t =
      (∑ i : Fin M, fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), V i t)) /
        (1 - ∑ i : Fin M, fifScaleCoeff p i * α i) := by
  rw [eq_div_iff (one_sub_sum_fifScaleCoeff_mul_pos hp hα).ne', mul_comm]
  exact one_sub_sum_fifScaleCoeff_mul_intervalIntegral_eq hp hV hψ hfunc

/-- Exact closed-form definite integral of `Dynamics.univariateFIF` over $[p_0, p_M]$. -/
theorem intervalIntegral_univariateFIF_eq_div {M : ℕ} [NeZero M] {p q : Fin (M + 1) → ℝ}
    {α : Fin M → ℝ} {V : Fin M → ℝ → ℝ} (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
    (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M))))
    (hjoin : IsFIFEndpointJoined p q α V) :
    ∫ t in p 0..p (Fin.last M), univariateFIF hp hα hV hjoin t =
      (∑ i : Fin M, fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), V i t)) /
        (1 - ∑ i : Fin M, fifScaleCoeff p i * α i) :=
  intervalIntegral_eq_div_of_functional_eq hp hα hV (continuousOn_univariateFIF hp hα hV hjoin)
    fun i _ ht ↦ univariateFIF_fifSubMap_eq hp hα hV hjoin i ht

end UnivariateFIFIntegral

section AffinePartitionIntegral

open Set MeasureTheory

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Haar Jacobian affine change-of-variables formula on a finite-dimensional real normed space $E$:
$\int_{x \in (A(\cdot)+b)(D)} g(x)\,d\mu(x) = |\det A| \int_{u \in D} g(A u + b)\,d\mu(u)$. -/
theorem setIntegral_image_affine_eq (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E}
    (hD : MeasurableSet D) (A : E →L[ℝ] E) (b : E) (h_inj : InjOn (fun u ↦ A u + b) D)
    (g : E → ℝ) :
    ∫ x in (fun u ↦ A u + b) '' D, g x ∂μ = |A.det| * ∫ u in D, g (A u + b) ∂μ := by
  have hfderiv : ∀ u ∈ D, HasFDerivWithinAt (fun x ↦ A x + b) A D u :=
    fun _ _ ↦ (A.hasFDerivAt.add_const b).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hD hfderiv h_inj g]
  simp_rw [smul_eq_mul, integral_const_mul]

/-- Subdomain Haar set-integral identity for $f(A u + b) = \alpha f(u) + Q(u)$ on $D$. -/
theorem setIntegral_subdomain_eq_of_functional_eq (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E}
    (hD : MeasurableSet D) (A : E →L[ℝ] E) (b : E) (h_inj : InjOn (fun u ↦ A u + b) D)
    {f Q : E → ℝ} {α : ℝ} (hf : IntegrableOn f D μ) (hQ : IntegrableOn Q D μ)
    (hfunc : ∀ u ∈ D, f (A u + b) = α * f u + Q u) :
    ∫ x in (fun u ↦ A u + b) '' D, f x ∂μ =
      |A.det| * α * (∫ u in D, f u ∂μ) + |A.det| * (∫ u in D, Q u ∂μ) := by
  rw [setIntegral_image_affine_eq μ hD A b h_inj f,
    setIntegral_congr_fun hD fun u hu ↦ hfunc u hu,
    integral_add (hf.const_mul α) hQ, integral_const_mul]; ring

/-- Linear Haar set-integral identity across an almost-disjoint affine partition
$D = \bigcup_{n \in \iota} (A_n(\cdot) + b_n)(D)$. -/
theorem one_sub_sum_abs_det_mul_setIntegral_eq [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hD : MeasurableSet D) (A : ι → E →L[ℝ] E) (b : ι → E)
    (h_inj : ∀ n, InjOn (fun u ↦ A n u + b n) D)
    (h_meas_sub : ∀ n, NullMeasurableSet ((fun u ↦ A n u + b n) '' D) μ)
    (h_union : (⋃ n : ι, (fun u ↦ A n u + b n) '' D) = D)
    (h_disj : Pairwise (Function.onFun (AEDisjoint μ) (fun n ↦ (fun u ↦ A n u + b n) '' D)))
    {f : E → ℝ} {Q : ι → E → ℝ} {α : ι → ℝ} (hf : IntegrableOn f D μ)
    (hQ : ∀ n, IntegrableOn (Q n) D μ)
    (hfunc : ∀ n : ι, ∀ u ∈ D, f (A n u + b n) = α n * f u + Q n u) :
    (1 - ∑ n : ι, |(A n).det| * α n) * (∫ u in D, f u ∂μ) =
      ∑ n : ι, |(A n).det| * (∫ u in D, Q n u ∂μ) := by
  have hf_union : IntegrableOn f (⋃ n : ι, (fun u ↦ A n u + b n) '' D) μ := by rwa [h_union]
  have hsum : (∫ u in D, f u ∂μ) = ∑ n : ι, ∫ x in (fun u ↦ A n u + b n) '' D, f x ∂μ := by
    calc ∫ u in D, f u ∂μ
        = ∫ u in (⋃ n : ι, (fun u ↦ A n u + b n) '' D), f u ∂μ := by rw [h_union]
      _ = ∑' n : ι, ∫ x in (fun u ↦ A n u + b n) '' D, f x ∂μ :=
          integral_iUnion_ae h_meas_sub h_disj hf_union
      _ = ∑ n : ι, ∫ x in (fun u ↦ A n u + b n) '' D, f x ∂μ := tsum_fintype _
  have hterm : ∀ n : ι, ∫ x in (fun u ↦ A n u + b n) '' D, f x ∂μ =
      |(A n).det| * α n * (∫ u in D, f u ∂μ) + |(A n).det| * (∫ u in D, Q n u ∂μ) :=
    fun n ↦ setIntegral_subdomain_eq_of_functional_eq μ hD (A n) (b n) (h_inj n) hf (hQ n) (hfunc n)
  have hsum2 : (∫ u in D, f u ∂μ) =
      (∑ n : ι, |(A n).det| * α n) * (∫ u in D, f u ∂μ) +
        ∑ n : ι, |(A n).det| * (∫ u in D, Q n u ∂μ) := by
    calc ∫ u in D, f u ∂μ = ∑ n : ι, ∫ x in (fun u ↦ A n u + b n) '' D, f x ∂μ := hsum
      _ = _ := by simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith

/-- Partition-of-unity identity $\sum_{n \in \iota} |\det A_n| = 1$ for an almost-disjoint affine
partition of a measurable set $D \subseteq E$ with $0 < \mu(D) < \top$. -/
theorem sum_abs_det_eq_one_of_affine_partition [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hD : MeasurableSet D) (hD_pos : 0 < μ D) (hD_ne_top : μ D ≠ ⊤)
    (A : ι → E →L[ℝ] E) (b : ι → E) (h_inj : ∀ n, InjOn (fun u ↦ A n u + b n) D)
    (h_meas_sub : ∀ n, NullMeasurableSet ((fun u ↦ A n u + b n) '' D) μ)
    (h_union : (⋃ n : ι, (fun u ↦ A n u + b n) '' D) = D)
    (h_disj : Pairwise (Function.onFun (AEDisjoint μ) (fun n ↦ (fun u ↦ A n u + b n) '' D))) :
    ∑ n : ι, |(A n).det| = 1 := by
  have hlin := one_sub_sum_abs_det_mul_setIntegral_eq μ hD A b h_inj h_meas_sub h_union h_disj
    (f := fun _ ↦ (1 : ℝ)) (Q := fun _ _ ↦ (0 : ℝ)) (α := fun _ ↦ (1 : ℝ))
    integrableOn_const (fun _ ↦ integrableOn_zero) (fun _ _ _ ↦ by ring)
  simp only [mul_one, setIntegral_const, smul_eq_mul, integral_zero, mul_zero,
    Finset.sum_const_zero] at hlin
  have hreal_ne : μ.real D ≠ 0 := (measureReal_ne_zero_iff (h := hD_ne_top)).mpr hD_pos.ne'
  rcases mul_eq_zero.mp hlin with hsub | hreal; · linarith
  exact absurd hreal hreal_ne

/-- Denominator positivity $1 - \sum_{n \in \iota} |\det A_n| \alpha_n > 0$ across an
almost-disjoint affine partition of $D$ ($0 < \mu(D) < \top$) when $|\alpha_n| < 1$. -/
theorem one_sub_sum_abs_det_mul_pos [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E}
    (hD : MeasurableSet D) (hD_pos : 0 < μ D) (hD_ne_top : μ D ≠ ⊤) (A : ι → E →L[ℝ] E)
    (b : ι → E) (h_inj : ∀ n, InjOn (fun u ↦ A n u + b n) D)
    (h_meas_sub : ∀ n, NullMeasurableSet ((fun u ↦ A n u + b n) '' D) μ)
    (h_union : (⋃ n : ι, (fun u ↦ A n u + b n) '' D) = D)
    (h_disj : Pairwise (Function.onFun (AEDisjoint μ) (fun n ↦ (fun u ↦ A n u + b n) '' D)))
    {α : ι → ℝ} (hα : ∀ n, |α n| < 1) : 0 < 1 - ∑ n : ι, |(A n).det| * α n :=
  one_sub_sum_mul_pos_of_abs_lt_one (fun _ ↦ abs_nonneg _)
    (sum_abs_det_eq_one_of_affine_partition μ hD hD_pos hD_ne_top A b h_inj h_meas_sub h_union
      h_disj) hα

/-- Haar set-integral quotient formula when $1 - \sum_{n \in \iota} |\det A_n| \alpha_n \ne 0$. -/
theorem setIntegral_eq_div_of_ne_zero [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hD : MeasurableSet D) (A : ι → E →L[ℝ] E) (b : ι → E)
    (h_inj : ∀ n, InjOn (fun u ↦ A n u + b n) D)
    (h_meas_sub : ∀ n, NullMeasurableSet ((fun u ↦ A n u + b n) '' D) μ)
    (h_union : (⋃ n : ι, (fun u ↦ A n u + b n) '' D) = D)
    (h_disj : Pairwise (Function.onFun (AEDisjoint μ) (fun n ↦ (fun u ↦ A n u + b n) '' D)))
    {f : E → ℝ} {Q : ι → E → ℝ} {α : ι → ℝ} (hf : IntegrableOn f D μ)
    (hQ : ∀ n, IntegrableOn (Q n) D μ)
    (hfunc : ∀ n : ι, ∀ u ∈ D, f (A n u + b n) = α n * f u + Q n u)
    (h_denom : 1 - ∑ n : ι, |(A n).det| * α n ≠ 0) :
    ∫ u in D, f u ∂μ =
      (∑ n : ι, |(A n).det| * (∫ u in D, Q n u ∂μ)) / (1 - ∑ n : ι, |(A n).det| * α n) := by
  rw [eq_div_iff h_denom, mul_comm]
  exact one_sub_sum_abs_det_mul_setIntegral_eq μ hD A b h_inj h_meas_sub h_union h_disj hf hQ hfunc

/-- Exact closed-form Haar set-integral formula across an almost-disjoint affine partition of a
measurable set $D \subseteq E$ with $0 < \mu(D) < \top$ under $|\alpha_n| < 1$. -/
theorem setIntegral_eq_div_of_functional_eq [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hD : MeasurableSet D) (hD_pos : 0 < μ D) (hD_ne_top : μ D ≠ ⊤)
    (A : ι → E →L[ℝ] E) (b : ι → E) (h_inj : ∀ n, InjOn (fun u ↦ A n u + b n) D)
    (h_meas_sub : ∀ n, NullMeasurableSet ((fun u ↦ A n u + b n) '' D) μ)
    (h_union : (⋃ n : ι, (fun u ↦ A n u + b n) '' D) = D)
    (h_disj : Pairwise (Function.onFun (AEDisjoint μ) (fun n ↦ (fun u ↦ A n u + b n) '' D)))
    {f : E → ℝ} {Q : ι → E → ℝ} {α : ι → ℝ} (hα : ∀ n, |α n| < 1) (hf : IntegrableOn f D μ)
    (hQ : ∀ n, IntegrableOn (Q n) D μ)
    (hfunc : ∀ n : ι, ∀ u ∈ D, f (A n u + b n) = α n * f u + Q n u) :
    ∫ u in D, f u ∂μ =
      (∑ n : ι, |(A n).det| * (∫ u in D, Q n u ∂μ)) / (1 - ∑ n : ι, |(A n).det| * α n) :=
  setIntegral_eq_div_of_ne_zero μ hD A b h_inj h_meas_sub h_union h_disj hf hQ hfunc
    (one_sub_sum_abs_det_mul_pos μ hD hD_pos hD_ne_top A b h_inj h_meas_sub h_union h_disj hα).ne'

/-- Closed-form Haar set integral of `hcompat.fif hα` for any compatible, vertically contractive
real-valued Read–Bajraktarević tuple on a finite-dimensional real normed space $E$ with
$\mu(D) \ne 0$ whose subdomain maps $L_n$ agree on $D$ with $A_n(\cdot) + b_n$, are injective on
$D$, and have pairwise $\mu$-almost-disjoint images $L_n(D)$. -/
theorem IsRBCompatible.setIntegral_fif_eq_div [Fintype ι] {D : Set E} {L Linv : ι → E → E}
    {R : Set E} {z₀ : E → ℝ} {α : ι → ℝ} {Q : ι → E → ℝ}
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hD_ne_zero : μ D ≠ 0) (A : ι → E →L[ℝ] E) (b : ι → E)
    (hL : ∀ n, ∀ u ∈ D, L n u = A n u + b n) (h_inj : ∀ n, InjOn (L n) D)
    (h_disj : Pairwise (Function.onFun (AEDisjoint μ) (fun n ↦ L n '' D))) :
    ∫ u in D, hcompat.fif hα u ∂μ =
      (∑ n : ι, |(A n).det| * (∫ u in D, Q n u ∂μ)) / (1 - ∑ n : ι, |(A n).det| * α n) := by
  have hD_comp : IsCompact D := hcompat.isCompact_domain
  have himg : ∀ n, (fun u ↦ A n u + b n) '' D = L n '' D :=
    fun n ↦ image_congr fun u hu ↦ (hL n u hu).symm
  refine setIntegral_eq_div_of_functional_eq μ hD_comp.isClosed.measurableSet
    (pos_iff_ne_zero.mpr hD_ne_zero) hD_comp.measure_lt_top.ne A b
    (fun n x hx y hy hxy ↦ h_inj n hx hy ((hL n x hx).trans (hxy.trans (hL n y hy).symm)))
    (fun n ↦ by
      rw [himg n]; exact (hcompat.isCompact_subdomain n).isClosed.measurableSet.nullMeasurableSet)
    (by simp_rw [himg]; exact hcompat.iUnion_subdomain_eq)
    (fun m n hmn ↦ by
      change AEDisjoint μ ((fun u ↦ A m u + b m) '' D) ((fun u ↦ A n u + b n) '' D)
      rw [himg m, himg n]; exact h_disj hmn)
    hα.abs_lt_one ((hcompat.continuousOn_fif hα).integrableOn_compact hD_comp)
    (fun n ↦ (hcompat.continuousOn_perturb n).integrableOn_compact hD_comp) fun n u hu ↦ ?_
  rw [← hL n u hu]; simpa only [smul_eq_mul] using hcompat.fif_domainMap_eq hα n hu

end AffinePartitionIntegral

end Dynamics
