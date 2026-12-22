module

public import PaperLib.Analysis.SingularSturmLiouville.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Volterra Sturm–Liouville Equations, Uniqueness, and Carathéodory Equivalence

This module develops the inhomogeneous Volterra integral formulation of the Sturm–Liouville
equation `-y'' + q(x) y = -g(x)` (equivalently `y'' - q(x) y = g(x)`) on `[0, l]` (`0 ≤ l`)
for `q ∈ L²(0, l)`:
`y(x) = y₀ + x y₁ + ∫₀ˣ (x - τ) (q(τ) y(τ) + g(τ)) dτ`.

We prove Picard-iterate uniqueness via simplex-weight induction for arbitrary complex-valued
potentials `q ∈ L²(0, l)` and interval-integrable forcing `g`, establish equivalence with the
Savchuk–Shkalikov Carathéodory system `SingularSturmLiouville.IsSturmLiouvilleSol` for real-valued
`q ∈ L²(0, l)` via integration by parts (avoiding pointwise differentiation of `q`), and deduce
fundamental-basis representations in terms of `fundC` and `fundS`.

## Main declarations

* `SingularSturmLiouville.IsVolterraSLSol`, `SingularSturmLiouville.isVolterraSLSol_iff`,
  `SingularSturmLiouville.isVolterraSLSol_sub_spectral_iff`: inhomogeneous Volterra Sturm–Liouville
  solution predicate on `[0, l]` and spectral-shift equivalence.
* `SingularSturmLiouville.eq_of_volterra_sl`: uniqueness on `[0, l]` for `q ∈ L²(0, l)` and any
  interval-integrable forcing `g`.
* `SingularSturmLiouville.isSturmLiouvilleSol_of_isVolterraSLSol`,
  `SingularSturmLiouville.eq_linear_comb_fund_of_isVolterraSLSol`: conversion from Volterra
  solutions with real `q ∈ L²(0, l)` to Savchuk–Shkalikov Carathéodory pairs and `{fundC, fundS}`
  linear combinations.

## References

* Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis, *Neumann series of
  Bessel functions in direct and inverse spherically symmetric transmission eigenvalue
  problems*, arXiv:2507.16554 (2025) (source licensed under CC BY 4.0).
-/

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal

namespace SingularSturmLiouville

public section

/-! ### Inhomogeneous Volterra Sturm–Liouville Solutions -/

/-- Volterra integral formulation of `y'' - q y = g` on `[0, l]` with `y(0) = y₀`, `y'(0) = y₁`:
`y(x) = y₀ + x y₁ + ∫₀ˣ (x - τ) (q(τ) y(τ) + g(τ)) dτ` for all `x ∈ [0, l]`. -/
def IsVolterraSLSol (l : ℝ) (q g : ℝ → ℂ) (y₀ y₁ : ℂ) (y : ℝ → ℂ) : Prop :=
  0 ≤ l ∧ ContinuousOn y (Icc 0 l) ∧
    ∀ x ∈ Icc 0 l,
      y x = y₀ + (x : ℂ) * y₁ + ∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) * (q τ * y τ + g τ)

@[simp, grind =]
theorem isVolterraSLSol_iff (l : ℝ) (q g : ℝ → ℂ) (y₀ y₁ : ℂ) (y : ℝ → ℂ) :
    IsVolterraSLSol l q g y₀ y₁ y ↔
      0 ≤ l ∧ ContinuousOn y (Icc 0 l) ∧
        ∀ x ∈ Icc 0 l,
          y x = y₀ + (x : ℂ) * y₁ +
            ∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) * (q τ * y τ + g τ) :=
  Iff.rfl

/-- Nonnegativity of the interval length `l` for a Volterra Sturm–Liouville solution. -/
theorem IsVolterraSLSol.nonneg_length {l : ℝ} {q g : ℝ → ℂ} {y₀ y₁ : ℂ} {y : ℝ → ℂ}
    (h : IsVolterraSLSol l q g y₀ y₁ y) : 0 ≤ l :=
  h.1

/-- Continuity of `y` on `[0, l]` for a Volterra Sturm–Liouville solution. -/
theorem IsVolterraSLSol.continuousOn {l : ℝ} {q g : ℝ → ℂ} {y₀ y₁ : ℂ} {y : ℝ → ℂ}
    (h : IsVolterraSLSol l q g y₀ y₁ y) : ContinuousOn y (Icc 0 l) :=
  h.2.1

/-- Volterra integral identity at any `x ∈ [0, l]`. -/
theorem IsVolterraSLSol.eq_add_integral {l : ℝ} {q g : ℝ → ℂ} {y₀ y₁ : ℂ} {y : ℝ → ℂ}
    (h : IsVolterraSLSol l q g y₀ y₁ y) {x : ℝ} (hx : x ∈ Icc 0 l) :
    y x = y₀ + (x : ℂ) * y₁ + ∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) * (q τ * y τ + g τ) :=
  h.2.2 x hx

/-- Initial value `y(0) = y₀` for a Volterra Sturm–Liouville solution. -/
theorem IsVolterraSLSol.zero_left {l : ℝ} {q g : ℝ → ℂ} {y₀ y₁ : ℂ} {y : ℝ → ℂ}
    (h : IsVolterraSLSol l q g y₀ y₁ y) : y 0 = y₀ := by
  simpa using h.eq_add_integral ⟨le_rfl, h.nonneg_length⟩

/-- Equivalence between shifting the potential by `-lam` and moving `-lam * y` into the forcing
term `g`. -/
theorem isVolterraSLSol_sub_spectral_iff (l : ℝ) (q g : ℝ → ℂ) (lam y₀ y₁ : ℂ) (y : ℝ → ℂ) :
    IsVolterraSLSol l (fun t ↦ q t - lam) g y₀ y₁ y ↔
      IsVolterraSLSol l q (fun τ ↦ g τ - lam * y τ) y₀ y₁ y := by
  simp only [isVolterraSLSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  have heq : (fun τ ↦ ((x - τ : ℝ) : ℂ) * ((q τ - lam) * y τ + g τ)) =
      fun τ ↦ ((x - τ : ℝ) : ℂ) * (q τ * y τ + (g τ - lam * y τ)) := by
    ext τ; ring
  rw [heq]

/-! ### Integration-by-Parts and Simplex Helpers -/

private lemma intervalIntegrable_complex_of_memLp {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) : IntervalIntegrable q volume 0 l := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hq.integrable one_le_two)

private lemma real_integral_mul_add_mul_eq_sub {l : ℝ} {f g f' g' : ℝ → ℝ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  let F (t : ℝ) : ℝ := f 0 + ∫ s in (0 : ℝ)..t, f' s
  let G (t : ℝ) : ℝ := g 0 + ∫ s in (0 : ℝ)..t, g' s
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hf'x : IntervalIntegrable f' volume 0 x := hf'.mono_set hsub
  have hg'x : IntervalIntegrable g' volume 0 x := hg'.mono_set hsub
  have hF_ac : AbsolutelyContinuousOnInterval F 0 x :=
    ((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hf'x.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 x :=
    ((LipschitzWith.const (g 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hg'x.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hF_ac.integral_deriv_mul_eq_sub hG_ac
  have hF0 : F 0 = f 0 := by simp [F]
  have hG0 : G 0 = g 0 := by simp [G]
  rw [hF0, hG0] at hprod
  dsimp only [F, G] at hprod
  rw [(hf x hx).symm, (hg x hx).symm] at hprod
  rw [← hprod]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf'x.ae_hasDerivAt_integral, hg'x.ae_hasDerivAt_integral] with t hFt hGt ht
  have ht_u : t ∈ uIcc 0 x := uIoc_subset_uIcc ht
  have ht_I : t ∈ Icc 0 l := uIcc_of_le hl ▸ hsub ht_u
  rw [((hFt ht_u 0 left_mem_uIcc).const_add (f 0)).deriv,
    ((hGt ht_u 0 left_mem_uIcc).const_add (g 0)).deriv, (hf t ht_I).symm, (hg t ht_I).symm]

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma complex_integral_mul_add_mul_eq_sub {l : ℝ} {f g f' g' : ℝ → ℂ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hcont {u u' : ℝ → ℂ} (hu' : IntervalIntegrable u' volume 0 l)
      (hu : ∀ t ∈ Icc 0 l, u t = u 0 + ∫ s in (0 : ℝ)..t, u' s) : ContinuousOn u (uIcc 0 l) :=
    (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hu' left_mem_uIcc)).congr
      fun t ht ↦ hu t (uIcc_of_le hl ▸ ht)
  have hf_c := hcont hf' hf
  have hg_c := hcont hg' hg
  have hint := ((hf'.mul_continuousOn hg_c).add (hg'.continuousOn_mul hf_c)).mono_set hsub
  let P (L₁ L₂ : ℂ →L[ℝ] ℝ) (t : ℝ) : ℝ := L₁ (f' t) * L₂ (g t) + L₁ (f t) * L₂ (g' t)
  have hclm (L₁ L₂ : ℂ →L[ℝ] ℝ) :
      ∫ t in (0 : ℝ)..x, P L₁ L₂ t = L₁ (f x) * L₂ (g x) - L₁ (f 0) * L₂ (g 0) :=
    real_integral_mul_add_mul_eq_sub hl (intervalIntegrable_clm_comp L₁ hf')
      (intervalIntegrable_clm_comp L₂ hg')
      (fun t ht ↦ by
        rw [hf t ht, map_add, L₁.intervalIntegral_comp_comm
          (hf'.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)))])
      (fun t ht ↦ by
        rw [hg t ht, map_add, L₂.intervalIntegral_comp_comm
          (hg'.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)))]) hx
  have hip (L₁ L₂ : ℂ →L[ℝ] ℝ) : IntervalIntegrable (P L₁ L₂) volume 0 x :=
    (((intervalIntegrable_clm_comp L₁ hf').mul_continuousOn
        (L₂.continuous.comp_continuousOn hg_c)).add
      ((intervalIntegrable_clm_comp L₂ hg').continuousOn_mul
        (L₁.continuous.comp_continuousOn hf_c))).mono_set hsub
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.reCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.reCLM t - P Complex.imCLM Complex.imCLM t by
          ext t; simp [P, Complex.mul_re]; ring,
      intervalIntegral.integral_sub (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_re]; ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.imCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.imCLM t + P Complex.imCLM Complex.reCLM t by
          ext t; simp [P, Complex.mul_im]; ring,
      intervalIntegral.integral_add (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_im]; ring

private lemma integral_weight_mul_pow {l : ℝ} {w : ℝ → ℝ} (hl : 0 ≤ l)
    (hw : IntervalIntegrable w volume 0 l) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    (n + 1 : ℝ) * ∫ t in (0 : ℝ)..x, w t * (∫ s in (0 : ℝ)..t, w s) ^ n =
      (∫ s in (0 : ℝ)..x, w s) ^ (n + 1) := by
  let Φ (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, w s
  have hΦ_c : ContinuousOn Φ (uIcc 0 l) :=
    intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hg' : IntervalIntegrable (fun t ↦ (n + 1 : ℝ) * (w t * Φ t ^ n)) volume 0 l := by
      simpa only [Pi.pow_apply] using (hw.mul_continuousOn (hΦ_c.pow n)).const_mul (n + 1 : ℝ)
    have hprod := real_integral_mul_add_mul_eq_sub (f := Φ) (g := fun t ↦ Φ t ^ (n + 1)) hl hw
      hg' (fun t _ ↦ by simp [Φ])
      (fun t ht ↦ by rw [intervalIntegral.integral_const_mul, ih ht]; simp [Φ]) hx
    rw [show (fun t ↦ w t * Φ t ^ (n + 1) + Φ t * ((n + 1 : ℝ) * (w t * Φ t ^ n))) =
        fun t ↦ ((n + 1 : ℕ) + 1 : ℝ) * (w t * Φ t ^ (n + 1)) by ext t; push_cast; ring,
      intervalIntegral.integral_const_mul] at hprod
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero] at hprod
    simpa [Φ, pow_succ, mul_comm] using hprod

/-! ### Volterra Uniqueness -/

/-- Uniqueness of Volterra Sturm–Liouville solutions on `[0, l]` for `q ∈ L²(0, l)` and any
interval-integrable forcing `g` with prescribed initial values `(y₀, y₁)`. -/
theorem eq_of_volterra_sl {l : ℝ} {q g : ℝ → ℂ} {y₀ y₁ : ℂ} {yₐ yᵦ : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hg : IntervalIntegrable g volume 0 l)
    (hₐ : IsVolterraSLSol l q g y₀ y₁ yₐ) (hᵦ : IsVolterraSLSol l q g y₀ y₁ yᵦ)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    yₐ x = yᵦ x := by
  rcases hₐ with ⟨hl, hyₐ_c, hyₐ_eq⟩
  rcases hᵦ with ⟨_, hyᵦ_c, hyᵦ_eq⟩
  let u (t : ℝ) : ℂ := yₐ t - yᵦ t
  have hu_c : ContinuousOn u (Icc 0 l) := hyₐ_c.sub hyᵦ_c
  have hq_int : IntervalIntegrable q volume 0 l := intervalIntegrable_complex_of_memLp hl hq
  have hu_eq : ∀ t ∈ Icc 0 l,
      u t = ∫ τ in (0 : ℝ)..t, ((t - τ : ℝ) : ℂ) * (q τ * u τ) := fun t ht ↦ by
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)
    have hlin : ContinuousOn (fun s ↦ ((t - s : ℝ) : ℂ)) (uIcc 0 t) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    have h1 : IntervalIntegrable (fun τ ↦ ((t - τ : ℝ) : ℂ) * (q τ * yₐ τ + g τ)) volume 0 t :=
      (((hq_int.mul_continuousOn (uIcc_of_le hl ▸ hyₐ_c)).add hg).mono_set hsub).continuousOn_mul
        hlin
    have h2 : IntervalIntegrable (fun τ ↦ ((t - τ : ℝ) : ℂ) * (q τ * yᵦ τ + g τ)) volume 0 t :=
      (((hq_int.mul_continuousOn (uIcc_of_le hl ▸ hyᵦ_c)).add hg).mono_set hsub).continuousOn_mul
        hlin
    dsimp only [u]
    rw [hyₐ_eq t ht, hyᵦ_eq t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  let M' : ℝ := max M 0
  let w (τ : ℝ) : ℝ := l * ‖q τ‖
  have hw : IntervalIntegrable w volume 0 l := hq_int.norm.const_mul l
  have hΦ_c : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, w τ) (uIcc 0 l) :=
    intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  have hbound : ∀ n : ℕ, ∀ t ∈ Icc 0 l,
      ‖u t‖ ≤ M' * (∫ τ in (0 : ℝ)..t, w τ) ^ n / (Nat.factorial n : ℝ) := by
    intro n; induction n with
    | zero =>
      intro t ht
      simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using
        (hM t ht).trans (le_max_left M 0)
    | succ n ih =>
      intro t ht
      have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)
      have hint_lhs :
          IntervalIntegrable (fun τ ↦ ‖((t - τ : ℝ) : ℂ) * (q τ * u τ)‖) volume 0 t :=
        (((hq_int.mul_continuousOn (uIcc_of_le hl ▸ hu_c)).mono_set hsub).continuousOn_mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).norm
      have hint_rhs : IntervalIntegrable
          (fun τ ↦ w τ * (M' * (∫ s in (0 : ℝ)..τ, w s) ^ n / (Nat.factorial n : ℝ))) volume 0 t :=
        (hw.mul_continuousOn (((hΦ_c.pow n).const_mul M').div_const _)).mono_set hsub
      rw [hu_eq t ht]
      calc ‖∫ τ in (0 : ℝ)..t, ((t - τ : ℝ) : ℂ) * (q τ * u τ)‖
          ≤ ∫ τ in (0 : ℝ)..t, ‖((t - τ : ℝ) : ℂ) * (q τ * u τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ τ in (0 : ℝ)..t,
              w τ * (M' * (∫ s in (0 : ℝ)..τ, w s) ^ n / (Nat.factorial n : ℝ)) := by
            refine intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun τ hτ ↦ ?_
            have hτl : τ ∈ Icc 0 l := ⟨hτ.1, hτ.2.trans ht.2⟩
            have hlen : ‖((t - τ : ℝ) : ℂ)‖ ≤ l := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
              linarith [ht.2, hτ.1]
            rw [norm_mul, norm_mul]
            calc ‖((t - τ : ℝ) : ℂ)‖ * (‖q τ‖ * ‖u τ‖)
                ≤ l * (‖q τ‖ * (M' * (∫ s in (0 : ℝ)..τ, w s) ^ n / (Nat.factorial n : ℝ))) := by
                  gcongr; exact ih τ hτl
              _ = w τ * (M' * (∫ s in (0 : ℝ)..τ, w s) ^ n / (Nat.factorial n : ℝ)) := by
                  dsimp only [w]; ring
        _ = (M' / (Nat.factorial n : ℝ)) * ∫ τ in (0 : ℝ)..t,
              w τ * (∫ s in (0 : ℝ)..τ, w s) ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun τ _ ↦ ?_; ring
        _ = (M' / (Nat.factorial n : ℝ)) * ((∫ s in (0 : ℝ)..t, w s) ^ (n + 1) / (n + 1 : ℝ)) := by
            have hw_pow :
                (∫ τ in (0 : ℝ)..t, w τ * (∫ s in (0 : ℝ)..τ, w s) ^ n) =
                  (∫ s in (0 : ℝ)..t, w s) ^ (n + 1) / (n + 1 : ℝ) :=
              eq_div_of_mul_eq (by positivity)
                (by linear_combination integral_weight_mul_pow hl hw n ht)
            rw [hw_pow]
        _ = M' * (∫ τ in (0 : ℝ)..t, w τ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
            have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            rw [hfac]; field_simp
  have htend : Tendsto
      (fun n : ℕ ↦ M' * (∫ τ in (0 : ℝ)..x, w τ) ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      (Real.summable_pow_div_factorial (∫ τ in (0 : ℝ)..x, w τ)).tendsto_atTop_zero.const_mul M'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' htend (fun n ↦ hbound n x hx)))

/-! ### Equivalence with Savchuk–Shkalikov Carathéodory Solutions -/

/-- Any Volterra Sturm–Liouville solution `y` of `y'' - (q - lam) y = 0` on `[0, l]` with real
potential `q ∈ L²(0, l)` yields a Savchuk–Shkalikov Carathéodory solution `(y, y^[1])` with
primitive potential `σ(x) = ∫₀ˣ q(t) dt`. -/
theorem isSturmLiouvilleSol_of_isVolterraSLSol {l : ℝ} {q : ℝ → ℝ} {lam y₀ y₁ : ℂ} {y : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l)))
    (hy : IsVolterraSLSol l (fun t ↦ (q t : ℂ) - lam) 0 y₀ y₁ y) :
    IsSturmLiouvilleSol l (fun x ↦ ∫ t in (0 : ℝ)..x, q t) lam y
      (fun x ↦ y₁ + (∫ τ in (0 : ℝ)..x, ((q τ : ℂ) - lam) * y τ) -
        ((∫ t in (0 : ℝ)..x, q t : ℝ) : ℂ) * y x) := by
  have hl := hy.nonneg_length
  have hy_c := hy.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hq_int : IntervalIntegrable q volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hq.integrable one_le_two)
  have hq_cint : IntervalIntegrable (fun t ↦ (q t : ℂ)) volume 0 l :=
    intervalIntegrable_clm_comp Complex.ofRealCLM hq_int
  let σ (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, q t
  let u (τ : ℝ) : ℂ := ((q τ : ℂ) - lam) * y τ
  let z (x : ℝ) : ℂ := ∫ τ in (0 : ℝ)..x, u τ
  let yQ (x : ℝ) : ℂ := y₁ + z x - (σ x : ℂ) * y x
  have hu_int : IntervalIntegrable u volume 0 l :=
    (hq_cint.sub intervalIntegrable_const).mul_continuousOn (uIcc_of_le hl ▸ hy_c)
  have hσ_c : ContinuousOn σ (Icc 0 l) :=
    uIcc_of_le hl ▸ intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  have hz_c : ContinuousOn z (Icc 0 l) :=
    uIcc_of_le hl ▸ intervalIntegral.continuousOn_primitive_interval' hu_int left_mem_uIcc
  have hyQ_c : ContinuousOn yQ (Icc 0 l) :=
    (continuousOn_const.add hz_c).sub ((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hy_c)
  have heq1 : ∀ x ∈ Icc 0 l, y x = y 0 + ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * y t + yQ t) := by
    intro x hx
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    have hx_ibp := complex_integral_mul_add_mul_eq_sub hl
      (f := fun t ↦ ((x - t : ℝ) : ℂ)) (g := z) (f' := fun _ ↦ (-1 : ℂ)) (g' := u)
      intervalIntegrable_const hu_int
      (fun t _ ↦ by
        rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        push_cast; ring)
      (fun t _ ↦ by simp [z]) hx
    have hlin_c : ContinuousOn (fun t ↦ ((x - t : ℝ) : ℂ)) (uIcc 0 l) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    have h1 : IntervalIntegrable (fun t ↦ (-1 : ℂ) * z t) volume 0 x :=
      ((continuousOn_const.mul hz_c).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
        hx.1
    have h2 : IntervalIntegrable (fun t ↦ ((x - t : ℝ) : ℂ) * u t) volume 0 x :=
      (hu_int.continuousOn_mul hlin_c).mono_set hsub
    rw [intervalIntegral.integral_add h1 h2] at hx_ibp
    simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero] at hx_ibp
    have hz0 : z 0 = 0 := by simp [z]
    rw [hz0, mul_zero, sub_zero] at hx_ibp
    have hz_vol : ∫ t in (0 : ℝ)..x, z t = ∫ t in (0 : ℝ)..x, ((x - t : ℝ) : ℂ) * u t := by
      have hneg : ∫ t in (0 : ℝ)..x, (-1 : ℂ) * z t = -∫ t in (0 : ℝ)..x, z t := by
        rw [intervalIntegral.integral_const_mul]; ring
      linear_combination -hx_ibp + hneg
    have hcongr : ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * y t + yQ t) =
        ∫ t in (0 : ℝ)..x, (y₁ + z t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [yQ]; ring
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
      ((hz_c.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1),
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, hz_vol, hy.zero_left]
    have hyx := hy.eq_add_integral hx
    simp only [Pi.zero_apply, add_zero] at hyx
    dsimp only [u]
    simpa only [add_assoc, mul_assoc] using hyx
  have heq2 : ∀ x ∈ Icc 0 l,
      yQ x = yQ 0 - ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) := by
    intro x hx
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    have hgp_int : IntervalIntegrable (fun t ↦ (σ t : ℂ) * y t + yQ t) volume 0 l :=
      (((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hy_c).add
        hyQ_c).intervalIntegrable_of_Icc hl
    have hibp := complex_integral_mul_add_mul_eq_sub hl
      (f := fun t ↦ (σ t : ℂ)) (g := y) (f' := fun t ↦ (q t : ℂ))
      (g' := fun t ↦ (σ t : ℂ) * y t + yQ t)
      hq_cint hgp_int
      (fun t ht ↦ by
        have ht_sub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)
        have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm (hq_int.mono_set ht_sub)
        simp only [Complex.ofRealCLM_apply] at hcomm
        rw [show σ 0 = 0 by simp [σ], Complex.ofReal_zero, zero_add, ← hcomm])
      heq1 hx
    have hσ0 : σ 0 = 0 := by simp [σ]
    rw [hσ0, Complex.ofReal_zero, zero_mul, sub_zero] at hibp
    have hia : IntervalIntegrable (fun t ↦ (q t : ℂ) * y t +
        (σ t : ℂ) * ((σ t : ℂ) * y t + yQ t)) volume 0 x :=
      ((hq_cint.mul_continuousOn (uIcc_of_le hl ▸ hy_c)).mono_set hsub).add
        (((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul
          ((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hy_c |>.add hyQ_c)).mono
          (Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1)
    have hib : IntervalIntegrable
        (fun t ↦ (σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) volume 0 x :=
      ((((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hyQ_c).add
        ((((Complex.continuous_ofReal.comp_continuousOn hσ_c).pow 2).add continuousOn_const).mul
          hy_c)).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have hdiff_int :
        (∫ t in (0 : ℝ)..x, ((q t : ℂ) * y t + (σ t : ℂ) * ((σ t : ℂ) * y t + yQ t))) -
          (∫ t in (0 : ℝ)..x, ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t)) = z x := by
      rw [← intervalIntegral.integral_sub hia hib]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [u]; ring
    have hyQ0 : yQ 0 = y₁ := by simp [yQ, z, σ]
    rw [hyQ0]
    have hgoal : z x = (σ x : ℂ) * y x -
        ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) := by
      rw [← hdiff_int, hibp]
    dsimp only [yQ]
    linear_combination hgoal
  exact isSturmLiouvilleSol_iff.mpr ⟨hl, hy_c, hyQ_c, heq1, heq2⟩

/-- Any Volterra Sturm–Liouville solution `y` of `y'' - (q - lam) y = 0` on `[0, l]` with real
potential `q ∈ L²(0, l)` is the exact linear combination `y₀ fundC + y₁ fundS` of the
Savchuk–Shkalikov fundamental basis for `σ(x) = ∫₀ˣ q(t) dt`. -/
theorem eq_linear_comb_fund_of_isVolterraSLSol {l : ℝ} {q : ℝ → ℝ} {lam y₀ y₁ : ℂ} {y : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l)))
    (hy : IsVolterraSLSol l (fun t ↦ (q t : ℂ) - lam) 0 y₀ y₁ y)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    y x = y₀ * fundC l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x lam +
      y₁ * fundS l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x lam := by
  have hl := hy.nonneg_length
  have : IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hq_int : IntervalIntegrable q volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hq.integrable one_le_two)
  let σ (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, q t
  have hσ_c : ContinuousOn σ (Icc 0 l) :=
    uIcc_of_le hl ▸ intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ_c
  have hσ_lp : MemLp σ 2 (volume.restrict (Ioc 0 l)) :=
    MemLp.of_bound ((hσ_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦ hC t ⟨ht.1.le, ht.2⟩))
  have hsl := isSturmLiouvilleSol_of_isVolterraSLSol hq hy
  have hlin := eq_linear_comb_of_isSturmLiouvilleSol hσ_lp hsl hx
  simpa [hy.zero_left, σ] using hlin

end

end SingularSturmLiouville
