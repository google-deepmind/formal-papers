/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.FiniteRankEnergy

import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Smooth Compactly Supported Approximation of Orthonormal $W^{1,2}$ Spin-Orbitals

This module provides Step 3 of Lieb's variational principle
(`PaperLib.LiebThirring.exists_smooth_orthonormal_approx_hartreeFockEnergy`): any finite
orthonormal family of $W^{1,2}$ spin-orbitals in $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q;
\mathbb{C})$ can be approximated arbitrarily closely in Hartree–Fock energy by an orthonormal
family of smooth, compactly supported spin-orbitals, via density of smooth compactly supported
functions in $W^{1,2}(\mathbb{R}^3; \mathbb{C})$, Gram–Schmidt orthonormalization, and
$W^{1,2}$-continuity of the kinetic, nuclear, direct Coulomb, and exchange terms.

## Main declarations

* `PaperLib.LiebThirring.exists_smooth_orthonormal_approx_hartreeFockEnergy`

## References

* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  457–459.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate Distributions
open LiebThirring

namespace PaperLib.LiebThirring

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev L2 := Lp ℂ 2 (volume : Measure R3)

private abbrev W12 := TauCeti.W12Complex (volume : Measure R3) ⊤

private lemma ae_of_restrict_top {P : R3 → Prop}
    (h : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens R3) : Set R3)), P x) :
    ∀ᵐ x ∂(volume : Measure R3), P x := by
  simpa [Measure.restrict_univ] using h

private lemma ae_spinMeasure_iff {q : ℕ} {P : SpinSpace R3 q → Prop} :
    (∀ᵐ x ∂spinMeasure R3 q, P x) ↔ ∀ σ : Fin q, ∀ᵐ r ∂(volume : Measure R3), P (r, σ) := by
  constructor
  · intro h σ
    rw [spinMeasure_def] at h
    have hae := Measure.ae_ae_of_ae_prod (μ := (volume : Measure R3)) (ν := Measure.count) h
    exact hae.mono fun r hr ↦ (Measure.ae_count_iff.mp hr) σ
  · intro h
    rw [ae_iff]
    let N : Fin q → Set R3 := fun σ ↦ toMeasurable volume {r : R3 | ¬ P (r, σ)}
    have hN (σ : Fin q) : volume (N σ) = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp (h σ)
    have hsub : {x : SpinSpace R3 q | ¬ P x} ⊆ ⋃ σ : Fin q, N σ ×ˢ ({σ} : Set (Fin q)) := by
      rintro ⟨r, σ⟩ hx; exact mem_iUnion.mpr ⟨σ, subset_toMeasurable volume _ hx, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun σ ↦ ?_)
    rw [spinMeasure_def, Measure.prod_prod, hN, zero_mul]

private lemma tendsto_sum_finset {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {f : ι → α → E} {a : ι → E} (s : Finset ι)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lp_coeFn_sum {ι : Type*} (s : Finset ι) (f : ι → L2) :
    ((∑ i ∈ s, f i : L2) : R3 → ℂ) =ᵐ[volume] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx
    exact hx
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

private lemma lp_integral_norm_sq (f : L2) : ∫ x : R3, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := congrArg Complex.re (L2.inner_def f f)
  have hlhs : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  have h1 : (∫ x : R3, ⟪f x, f x⟫_ℂ) = ((∫ x : R3, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
    rw [RCLike.inner_apply', Complex.conj_mul']; norm_cast
  rw [hlhs, h1, Complex.ofReal_re] at h
  exact h.symm

/-! ### 1. Pure Algebraic Helpers and $L^2$/$W^{1,2}$ Coulomb Estimates -/

section Continuity

private lemma real_am_gm_div (a b d : ℝ) (hd : 0 ≤ d) :
    (a * b) / d ≤ (1 / 2 : ℝ) * (a ^ 2 / d + b ^ 2 / d) := by
  have ham : a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  calc (a * b) / d ≤ ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) / d := div_le_div_of_nonneg_right ham hd
    _ = (1 / 2 : ℝ) * (a ^ 2 / d + b ^ 2 / d) := by ring

private lemma real_weighted_am_gm {n1 n2 : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2) (a b : ℝ) :
    a * b ≤ (n2 / (2 * n1)) * a ^ 2 + (n1 / (2 * n2)) * b ^ 2 := by
  have hsq : 0 ≤ (n2 * a - n1 * b) ^ 2 := sq_nonneg _
  have hd : 0 < 2 * n1 * n2 := by positivity
  have heq : (n2 / (2 * n1)) * a ^ 2 + (n1 / (2 * n2)) * b ^ 2 =
      (n2 ^ 2 * a ^ 2 + n1 ^ 2 * b ^ 2) / (2 * n1 * n2) := by field_simp [hn1.ne', hn2.ne']
  rw [heq, le_div_iff₀ hd]; nlinarith

private lemma real_weighted_am_gm_div {n1 n2 : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (a b d : ℝ) (hd : 0 ≤ d) :
    (a * b) / d ≤ (n2 / (2 * n1)) * (a ^ 2 / d) + (n1 / (2 * n2)) * (b ^ 2 / d) := by
  have hm := real_weighted_am_gm hn1 hn2 a b
  calc (a * b) / d ≤ ((n2 / (2 * n1)) * a ^ 2 + (n1 / (2 * n2)) * b ^ 2) / d :=
        div_le_div_of_nonneg_right hm hd
    _ = (n2 / (2 * n1)) * (a ^ 2 / d) + (n1 / (2 * n2)) * (b ^ 2 / d) := by ring

private lemma real_weighted_bound_comb {n1 n2 c : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2) :
    (n2 / (2 * n1)) * (c * n1 ^ 2) + (n1 / (2 * n2)) * (c * n2 ^ 2) = c * n1 * n2 := by
  field_simp [hn1.ne', hn2.ne']; ring

private lemma real_weighted_unit_comb {n1 n2 : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2) :
    (n2 / (2 * n1)) * n1 ^ 2 + (n1 / (2 * n2)) * n2 ^ 2 = n1 * n2 := by
  field_simp [hn1.ne', hn2.ne']; ring

private lemma real_norm_le_of_sq_eq {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ^ 2 = a ^ 2 + b) : a ≤ c := by
  nlinarith

private lemma real_hardy_comb {I a b c : ℝ} (hI : I ≤ 4 * 1 * b + (1 / (4 * 1)) * a ^ 2)
    (hsq : c ^ 2 = a ^ 2 + b) : I ≤ 4 * c ^ 2 := by
  nlinarith [sq_nonneg a]

private lemma real_four_add_le {a1 a2 a3 a4 b1 b2 b3 b4 : ℝ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    (a1 + a2) + (a3 + a4) ≤ b1 + b2 + b3 + b4 := by
  linarith

private lemma complex_coulomb_norm (a b c d : ℂ) (r : ℝ) :
    ‖(starRingEnd ℂ a * b * starRingEnd ℂ c * d) / (r : ℂ)‖ =
      ((‖a‖ * ‖b‖) / ‖r‖) * (‖c‖ * ‖d‖) := by
  simp only [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real]
  ring

private lemma complex_add_first_div (a₁ a₂ b c d r : ℂ) :
    (starRingEnd ℂ (a₁ + a₂) * b * starRingEnd ℂ c * d) / r =
      (starRingEnd ℂ a₁ * b * starRingEnd ℂ c * d) / r +
      (starRingEnd ℂ a₂ * b * starRingEnd ℂ c * d) / r := by
  rw [map_add]; ring

private lemma complex_add_second_div (a b₁ b₂ c d r : ℂ) :
    (starRingEnd ℂ a * (b₁ + b₂) * starRingEnd ℂ c * d) / r =
      (starRingEnd ℂ a * b₁ * starRingEnd ℂ c * d) / r +
      (starRingEnd ℂ a * b₂ * starRingEnd ℂ c * d) / r := by
  ring

private lemma complex_add_third_div (a b c₁ c₂ d r : ℂ) :
    (starRingEnd ℂ a * b * starRingEnd ℂ (c₁ + c₂) * d) / r =
      (starRingEnd ℂ a * b * starRingEnd ℂ c₁ * d) / r +
      (starRingEnd ℂ a * b * starRingEnd ℂ c₂ * d) / r := by
  rw [map_add]; ring

private lemma complex_add_fourth_div (a b c d₁ d₂ r : ℂ) :
    (starRingEnd ℂ a * b * starRingEnd ℂ c * (d₁ + d₂)) / r =
      (starRingEnd ℂ a * b * starRingEnd ℂ c * d₁) / r +
      (starRingEnd ℂ a * b * starRingEnd ℂ c * d₂) / r := by
  ring

private lemma complex_self_coulomb_re (a b : ℂ) (r : ℝ) :
    ((starRingEnd ℂ a * a * starRingEnd ℂ b * b) / (r : ℂ)).re =
      (‖a‖ ^ 2 * ‖b‖ ^ 2) / r := by
  have h : (starRingEnd ℂ a * a * starRingEnd ℂ b * b) / (r : ℂ) =
      (((‖a‖ ^ 2 * ‖b‖ ^ 2) / r : ℝ) : ℂ) := by
    rw [Complex.conj_mul', mul_assoc, Complex.conj_mul']; push_cast; ring
  rw [h, Complex.ofReal_re]

private lemma real_sq_sub_div_le (z₁ z₂ : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ‖‖z₁‖ ^ 2 / r - ‖z₂‖ ^ 2 / r‖ ≤
      (‖z₁ - z₂‖ * ‖z₁‖) / r + (‖z₁ - z₂‖ * ‖z₂‖) / r := by
  rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg hr,
    show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have htri : |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
  calc |‖z₁‖ - ‖z₂‖| * (‖z₁‖ + ‖z₂‖) / r
      ≤ ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) / r :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right htri (add_nonneg (norm_nonneg _) (norm_nonneg _))) hr
    _ = (‖z₁ - z₂‖ * ‖z₁‖) / r + (‖z₁ - z₂‖ * ‖z₂‖) / r := by ring

private lemma w12_norm_sq_eq (w : W12) : ‖w‖ ^ 2 = ‖w12ToL2 w‖ ^ 2 + dirichletEnergy w := by
  have h1 := TauCeti.W12Complex.norm_sq_eq_value_grad w
  have h2 : ‖w12ToL2 w‖ ^ 2 = ‖TauCeti.W12Complex.value w‖ ^ 2 := congrArg (· ^ 2) (norm_w12ToL2 w)
  have h3 := dirichletEnergy_def w
  rw [h1, h2, h3, add_assoc]

private lemma norm_w12ToL2_le (w : W12) : ‖w12ToL2 w‖ ≤ ‖w‖ :=
  real_norm_le_of_sq_eq (dirichletEnergy_nonneg w) (norm_nonneg _) (w12_norm_sq_eq w)

private lemma hardy_norm_sq_le_four_norm_sq (a : R3) (w : W12) :
    ∫ x : R3, ‖w12ToL2 w x‖ ^ 2 / ‖x - a‖ ≤ 4 * ‖w‖ ^ 2 :=
  real_hardy_comb (integrable_and_integral_div_norm_w12Complex_le a one_pos w).2 (w12_norm_sq_eq w)

private lemma integral_mul_div_norm_sub_l2_le (a : R3) {f₁ f₂ : L2} {r₁ r₂ : ℝ}
    (hf1 : ‖f₁‖ ≤ r₁) (hf2 : ‖f₂‖ ≤ r₂)
    (hi1 : Integrable (fun x : R3 ↦ ‖f₁ x‖ ^ 2 / ‖x - a‖) volume)
    (hi2 : Integrable (fun x : R3 ↦ ‖f₂ x‖ ^ 2 / ‖x - a‖) volume)
    (hb1 : ∫ x : R3, ‖f₁ x‖ ^ 2 / ‖x - a‖ ≤ 4 * r₁ ^ 2)
    (hb2 : ∫ x : R3, ‖f₂ x‖ ^ 2 / ‖x - a‖ ≤ 4 * r₂ ^ 2) :
    Integrable (fun x : R3 ↦ (‖f₁ x‖ * ‖f₂ x‖) / ‖x - a‖) volume ∧
      ∫ x : R3, (‖f₁ x‖ * ‖f₂ x‖) / ‖x - a‖ ≤ 4 * r₁ * r₂ := by
  have hm : AEStronglyMeasurable (fun x : R3 ↦ (‖f₁ x‖ * ‖f₂ x‖) / ‖x - a‖) volume :=
    ((((Lp.aestronglyMeasurable f₁).norm.mul (Lp.aestronglyMeasurable f₂).norm).aemeasurable).div
      ((continuous_id.sub continuous_const).norm.measurable.aemeasurable)).aestronglyMeasurable
  have hint : Integrable (fun x : R3 ↦ (‖f₁ x‖ * ‖f₂ x‖) / ‖x - a‖) volume := by
    refine ((hi1.add hi2).const_mul (1 / 2 : ℝ)).mono' hm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))]
    exact real_am_gm_div _ _ _ (norm_nonneg _)
  refine ⟨hint, ?_⟩
  have hr1 : 0 ≤ r₁ := (norm_nonneg f₁).trans hf1
  have hr2 : 0 ≤ r₂ := (norm_nonneg f₂).trans hf2
  by_cases hn1 : r₁ = 0
  · have hfn1 : f₁ = 0 := norm_eq_zero.mp (le_antisymm (hf1.trans_eq hn1) (norm_nonneg f₁))
    subst hfn1
    have h0 : (fun x : R3 ↦ (‖(0 : L2) x‖ * ‖f₂ x‖) / ‖x - a‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx
      rw [hx]; simp
    rw [integral_congr_ae h0, integral_zero, hn1]; simp
  · by_cases hn2 : r₂ = 0
    · have hfn2 : f₂ = 0 := norm_eq_zero.mp (le_antisymm (hf2.trans_eq hn2) (norm_nonneg f₂))
      subst hfn2
      have h0 : (fun x : R3 ↦ (‖f₁ x‖ * ‖(0 : L2) x‖) / ‖x - a‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx
        rw [hx]; simp
      rw [integral_congr_ae h0, integral_zero, hn2]; simp
    · have hp1 : 0 < r₁ := lt_of_le_of_ne hr1 (Ne.symm hn1)
      have hp2 : 0 < r₂ := lt_of_le_of_ne hr2 (Ne.symm hn2)
      let c₁ : ℝ := r₂ / (2 * r₁)
      let c₂ : ℝ := r₁ / (2 * r₂)
      have hdom : Integrable (fun x : R3 ↦
          c₁ * (‖f₁ x‖ ^ 2 / ‖x - a‖) + c₂ * (‖f₂ x‖ ^ 2 / ‖x - a‖)) volume :=
        (hi1.const_mul c₁).add (hi2.const_mul c₂)
      have hbd := integral_mono hint hdom (fun x ↦
        real_weighted_am_gm_div hp1 hp2 ‖f₁ x‖ ‖f₂ x‖ ‖x - a‖ (norm_nonneg _))
      rw [integral_add (hi1.const_mul c₁) (hi2.const_mul c₂),
        integral_const_mul, integral_const_mul] at hbd
      have h1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ c₁ by positivity)
      have h2 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ c₂ by positivity)
      exact hbd.trans ((add_le_add h1 h2).trans_eq (real_weighted_bound_comb hp1 hp2))

private lemma integral_mul_norm_l2_le (f₁ f₂ : L2) :
    Integrable (fun y : R3 ↦ ‖f₁ y‖ * ‖f₂ y‖) volume ∧
      ∫ y : R3, ‖f₁ y‖ * ‖f₂ y‖ ≤ ‖f₁‖ * ‖f₂‖ := by
  have hint1 : Integrable (fun y : R3 ↦ ‖f₁ y‖ ^ 2) volume := (Lp.memLp f₁).norm.integrable_sq
  have hint2 : Integrable (fun y : R3 ↦ ‖f₂ y‖ ^ 2) volume := (Lp.memLp f₂).norm.integrable_sq
  have hsq1 : ∫ y : R3, ‖f₁ y‖ ^ 2 = ‖f₁‖ ^ 2 := lp_integral_norm_sq f₁
  have hsq2 : ∫ y : R3, ‖f₂ y‖ ^ 2 = ‖f₂‖ ^ 2 := lp_integral_norm_sq f₂
  have hm : AEStronglyMeasurable (fun y : R3 ↦ ‖f₁ y‖ * ‖f₂ y‖) volume :=
    (Lp.aestronglyMeasurable f₁).norm.mul (Lp.aestronglyMeasurable f₂).norm
  have hint : Integrable (fun y : R3 ↦ ‖f₁ y‖ * ‖f₂ y‖) volume := by
    refine ((hint1.add hint2).const_mul (1 / 2 : ℝ)).mono' hm (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h := real_am_gm_div ‖f₁ y‖ ‖f₂ y‖ 1 zero_le_one
    simpa only [div_one, Pi.add_apply] using h
  refine ⟨hint, ?_⟩
  by_cases hn1 : ‖f₁‖ = 0
  · have hf1 : f₁ = 0 := norm_eq_zero.mp hn1
    subst hf1
    have h0 : (fun y : R3 ↦ ‖(0 : L2) y‖ * ‖f₂ y‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hy
      rw [hy]; simp
    rw [integral_congr_ae h0, integral_zero]; simp
  · by_cases hn2 : ‖f₂‖ = 0
    · have hf2 : f₂ = 0 := norm_eq_zero.mp hn2
      subst hf2
      have h0 : (fun y : R3 ↦ ‖f₁ y‖ * ‖(0 : L2) y‖) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hy
        rw [hy]; simp
      rw [integral_congr_ae h0, integral_zero]; simp
    · have hp1 : 0 < ‖f₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn1)
      have hp2 : 0 < ‖f₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn2)
      let c₁ : ℝ := ‖f₂‖ / (2 * ‖f₁‖)
      let c₂ : ℝ := ‖f₁‖ / (2 * ‖f₂‖)
      have hdom : Integrable (fun y : R3 ↦ c₁ * ‖f₁ y‖ ^ 2 + c₂ * ‖f₂ y‖ ^ 2) volume :=
        (hint1.const_mul c₁).add (hint2.const_mul c₂)
      have hbd := integral_mono hint hdom (fun y ↦ real_weighted_am_gm hp1 hp2 ‖f₁ y‖ ‖f₂ y‖)
      rw [integral_add (hint1.const_mul c₁) (hint2.const_mul c₂),
        integral_const_mul, integral_const_mul, hsq1, hsq2] at hbd
      exact hbd.trans_eq (real_weighted_unit_comb hp1 hp2)

private def coulomb4Lp (a b c d : L2) : ℂ :=
  ∫ p : R3 × R3,
    (starRingEnd ℂ (a p.1) * b p.1 * starRingEnd ℂ (c p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ)
    ∂((volume : Measure R3).prod volume)

private lemma integrable_and_norm_coulomb4Lp_le {a b c d : L2} {ra rb : ℝ}
    (ha_n : ‖a‖ ≤ ra) (hb_n : ‖b‖ ≤ rb)
    (ha_h : ∀ y : R3, Integrable (fun x : R3 ↦ ‖a x‖ ^ 2 / ‖x - y‖) volume ∧
      ∫ x : R3, ‖a x‖ ^ 2 / ‖x - y‖ ≤ 4 * ra ^ 2)
    (hb_h : ∀ y : R3, Integrable (fun x : R3 ↦ ‖b x‖ ^ 2 / ‖x - y‖) volume ∧
      ∫ x : R3, ‖b x‖ ^ 2 / ‖x - y‖ ≤ 4 * rb ^ 2) :
    Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a p.1) * b p.1 * starRingEnd ℂ (c p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume) ∧
      ‖coulomb4Lp a b c d‖ ≤ 4 * ra * rb * ‖c‖ * ‖d‖ := by
  let F : R3 × R3 → ℂ := fun p ↦
    (starRingEnd ℂ (a p.1) * b p.1 * starRingEnd ℂ (c p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ)
  have hm : AEStronglyMeasurable F ((volume : Measure R3).prod volume) := by
    have h1 := (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable a)).comp_fst (ν := (volume : Measure R3))
    have h2 := (Lp.aestronglyMeasurable b).comp_fst (ν := (volume : Measure R3))
    have h3 := (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable c)).comp_snd (μ := (volume : Measure R3))
    have h4 := (Lp.aestronglyMeasurable d).comp_snd (μ := (volume : Measure R3))
    have hd : AEStronglyMeasurable (fun p : R3 × R3 ↦ (‖p.1 - p.2‖ : ℂ))
        ((volume : Measure R3).prod volume) :=
      (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd).norm).aestronglyMeasurable
    exact ((((h1.mul h2).mul h3).mul h4).aemeasurable.div hd.aemeasurable).aestronglyMeasurable
  have hnorm_eq (p : R3 × R3) : ‖F p‖ =
      ((‖a p.1‖ * ‖b p.1‖) / ‖p.1 - p.2‖) * (‖c p.2‖ * ‖d p.2‖) := by
    have h := complex_coulomb_norm (a p.1) (b p.1) (c p.2) (d p.2) ‖p.1 - p.2‖
    rwa [norm_norm] at h
  have hinner (y : R3) : Integrable (fun x : R3 ↦ F (x, y)) volume ∧
      ∫ x : R3, ‖F (x, y)‖ ≤ (4 * ra * rb) * (‖c y‖ * ‖d y‖) := by
    have hab := integral_mul_div_norm_sub_l2_le y ha_n hb_n
      (ha_h y).1 (hb_h y).1 (ha_h y).2 (hb_h y).2
    have hmy : AEStronglyMeasurable (fun x : R3 ↦ F (x, y)) volume := by
      have h12 : AEStronglyMeasurable (fun x : R3 ↦ starRingEnd ℂ (a x) * b x) volume :=
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable a)).mul (Lp.aestronglyMeasurable b)
      have hnum : AEStronglyMeasurable (fun x : R3 ↦
          starRingEnd ℂ (a x) * b x * starRingEnd ℂ (c y) * d y) volume :=
        (h12.mul aestronglyMeasurable_const).mul aestronglyMeasurable_const
      have hd : AEStronglyMeasurable (fun x : R3 ↦ (‖x - y‖ : ℂ)) volume :=
        (Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const).norm).aestronglyMeasurable
      exact (hnum.aemeasurable.div hd.aemeasurable).aestronglyMeasurable
    have hdom := hab.1.mul_const (‖c y‖ * ‖d y‖)
    refine ⟨hdom.mono' hmy (ae_of_all _ fun x ↦ (hnorm_eq (x, y)).le), ?_⟩
    simp_rw [hnorm_eq]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hab.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcd := integral_mul_norm_l2_le c d
  have hdom_y := hcd.1.const_mul (4 * ra * rb)
  have hint_prod : Integrable F ((volume : Measure R3).prod volume) := by
    rw [integrable_prod_iff' hm]
    refine ⟨ae_of_all _ fun y ↦ (hinner y).1, hdom_y.mono'
      hm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun y ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hinner y).2
  refine ⟨hint_prod, ?_⟩
  have hbd : ‖coulomb4Lp a b c d‖ ≤ ∫ p : R3 × R3, ‖F p‖ ∂((volume : Measure R3).prod volume) :=
    norm_integral_le_integral_norm F
  rw [integral_prod_symm _ hint_prod.norm] at hbd
  have houter := integral_mono hint_prod.norm.integral_prod_right hdom_y (fun y ↦ (hinner y).2)
  rw [integral_const_mul] at houter
  have hr_nn : 0 ≤ 4 * ra * rb := by
    have : 0 ≤ ra := (norm_nonneg a).trans ha_n
    have : 0 ≤ rb := (norm_nonneg b).trans hb_n
    positivity
  have h1 := mul_le_mul_of_nonneg_left hcd.2 hr_nn
  exact (hbd.trans (houter.trans h1)).trans_eq (mul_assoc _ _ _).symm

private lemma coulomb4Lp_add_first {a₁ a₂ b c d : L2}
    (h1 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a₁ p.1) * b p.1 * starRingEnd ℂ (c p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume))
    (h2 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a₂ p.1) * b p.1 * starRingEnd ℂ (c p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume)) :
    coulomb4Lp (a₁ + a₂) b c d = coulomb4Lp a₁ b c d + coulomb4Lp a₂ b c d := by
  dsimp only [coulomb4Lp]
  rw [← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure R3))
    (ν := (volume : Measure R3))).ae_eq_comp (Lp.coeFn_add a₁ a₂)] with p hp
  dsimp only [Function.comp_apply, Pi.add_apply] at hp
  rw [hp]; exact complex_add_first_div _ _ _ _ _ _

private lemma coulomb4Lp_add_second {a b₁ b₂ c d : L2}
    (h1 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a p.1) * b₁ p.1 * starRingEnd ℂ (c p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume))
    (h2 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a p.1) * b₂ p.1 * starRingEnd ℂ (c p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume)) :
    coulomb4Lp a (b₁ + b₂) c d = coulomb4Lp a b₁ c d + coulomb4Lp a b₂ c d := by
  dsimp only [coulomb4Lp]
  rw [← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure R3))
    (ν := (volume : Measure R3))).ae_eq_comp (Lp.coeFn_add b₁ b₂)] with p hp
  dsimp only [Function.comp_apply, Pi.add_apply] at hp
  rw [hp]; exact complex_add_second_div _ _ _ _ _ _

private lemma coulomb4Lp_add_third {a b c₁ c₂ d : L2}
    (h1 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a p.1) * b p.1 * starRingEnd ℂ (c₁ p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume))
    (h2 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a p.1) * b p.1 * starRingEnd ℂ (c₂ p.2) * d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume)) :
    coulomb4Lp a b (c₁ + c₂) d = coulomb4Lp a b c₁ d + coulomb4Lp a b c₂ d := by
  dsimp only [coulomb4Lp]
  rw [← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure R3))
    (ν := (volume : Measure R3))).ae_eq_comp (Lp.coeFn_add c₁ c₂)] with p hp
  dsimp only [Function.comp_apply, Pi.add_apply] at hp
  rw [hp]; exact complex_add_third_div _ _ _ _ _ _

private lemma coulomb4Lp_add_fourth {a b c d₁ d₂ : L2}
    (h1 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a p.1) * b p.1 * starRingEnd ℂ (c p.2) * d₁ p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume))
    (h2 : Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (a p.1) * b p.1 * starRingEnd ℂ (c p.2) * d₂ p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume)) :
    coulomb4Lp a b c (d₁ + d₂) = coulomb4Lp a b c d₁ + coulomb4Lp a b c d₂ := by
  dsimp only [coulomb4Lp]
  rw [← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure R3))
    (ν := (volume : Measure R3))).ae_eq_comp (Lp.coeFn_add d₁ d₂)] with p hp
  dsimp only [Function.comp_apply, Pi.add_apply] at hp
  rw [hp]; exact complex_add_fourth_div _ _ _ _ _ _

private def coulomb4 (a b c d : W12) : ℂ :=
  coulomb4Lp (w12ToL2 a) (w12ToL2 b) (w12ToL2 c) (w12ToL2 d)

private lemma w12_hardy_pair (w : W12) (y : R3) :
    Integrable (fun x : R3 ↦ ‖w12ToL2 w x‖ ^ 2 / ‖x - y‖) volume ∧
      ∫ x : R3, ‖w12ToL2 w x‖ ^ 2 / ‖x - y‖ ≤ 4 * ‖w‖ ^ 2 :=
  ⟨(integrable_and_integral_div_norm_w12Complex_le y one_pos w).1,
    hardy_norm_sq_le_four_norm_sq y w⟩

private lemma integrable_and_norm_coulomb4_le (a b c d : W12) :
    Integrable (fun p : R3 × R3 ↦
      (starRingEnd ℂ (w12ToL2 a p.1) * w12ToL2 b p.1 *
        starRingEnd ℂ (w12ToL2 c p.2) * w12ToL2 d p.2) / (‖p.1 - p.2‖ : ℂ))
      ((volume : Measure R3).prod volume) ∧
      ‖coulomb4 a b c d‖ ≤ 4 * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  have h := integrable_and_norm_coulomb4Lp_le (c := w12ToL2 c) (d := w12ToL2 d)
    (norm_w12ToL2_le a) (norm_w12ToL2_le b) (w12_hardy_pair a) (w12_hardy_pair b)
  refine ⟨h.1, h.2.trans ?_⟩
  have hcd : ‖w12ToL2 c‖ * ‖w12ToL2 d‖ ≤ ‖c‖ * ‖d‖ :=
    mul_le_mul (norm_w12ToL2_le c) (norm_w12ToL2_le d) (norm_nonneg _) (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hcd (show 0 ≤ 4 * ‖a‖ * ‖b‖ by positivity)
  simpa only [mul_assoc] using hmul

private lemma coulomb4_sub_first (a₁ a₂ b c d : W12) :
    coulomb4 a₁ b c d - coulomb4 a₂ b c d = coulomb4 (a₁ - a₂) b c d := by
  have h : coulomb4 ((a₁ - a₂) + a₂) b c d =
      coulomb4 (a₁ - a₂) b c d + coulomb4 a₂ b c d := by
    dsimp only [coulomb4]; rw [map_add]
    exact coulomb4Lp_add_first (integrable_and_norm_coulomb4_le (a₁ - a₂) b c d).1
      (integrable_and_norm_coulomb4_le a₂ b c d).1
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h.symm).symm

private lemma coulomb4_sub_second (a b₁ b₂ c d : W12) :
    coulomb4 a b₁ c d - coulomb4 a b₂ c d = coulomb4 a (b₁ - b₂) c d := by
  have h : coulomb4 a ((b₁ - b₂) + b₂) c d =
      coulomb4 a (b₁ - b₂) c d + coulomb4 a b₂ c d := by
    dsimp only [coulomb4]; rw [map_add]
    exact coulomb4Lp_add_second (integrable_and_norm_coulomb4_le a (b₁ - b₂) c d).1
      (integrable_and_norm_coulomb4_le a b₂ c d).1
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h.symm).symm

private lemma coulomb4_sub_third (a b c₁ c₂ d : W12) :
    coulomb4 a b c₁ d - coulomb4 a b c₂ d = coulomb4 a b (c₁ - c₂) d := by
  have h : coulomb4 a b ((c₁ - c₂) + c₂) d =
      coulomb4 a b (c₁ - c₂) d + coulomb4 a b c₂ d := by
    dsimp only [coulomb4]; rw [map_add]
    exact coulomb4Lp_add_third (integrable_and_norm_coulomb4_le a b (c₁ - c₂) d).1
      (integrable_and_norm_coulomb4_le a b c₂ d).1
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h.symm).symm

private lemma coulomb4_sub_fourth (a b c d₁ d₂ : W12) :
    coulomb4 a b c d₁ - coulomb4 a b c d₂ = coulomb4 a b c (d₁ - d₂) := by
  have h : coulomb4 a b c ((d₁ - d₂) + d₂) =
      coulomb4 a b c (d₁ - d₂) + coulomb4 a b c d₂ := by
    dsimp only [coulomb4]; rw [map_add]
    exact coulomb4Lp_add_fourth (integrable_and_norm_coulomb4_le a b c (d₁ - d₂)).1
      (integrable_and_norm_coulomb4_le a b c d₂).1
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h.symm).symm

private lemma tendsto_coulomb4 {an bn cn dn : ℕ → W12} {a b c d : W12}
    (ha : Tendsto an atTop (𝓝 a)) (hb : Tendsto bn atTop (𝓝 b))
    (hc : Tendsto cn atTop (𝓝 c)) (hd : Tendsto dn atTop (𝓝 d)) :
    Tendsto (fun n ↦ coulomb4 (an n) (bn n) (cn n) (dn n)) atTop (𝓝 (coulomb4 a b c d)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle (n : ℕ) : ‖coulomb4 (an n) (bn n) (cn n) (dn n) - coulomb4 a b c d‖ ≤
      4 * ‖an n - a‖ * ‖bn n‖ * ‖cn n‖ * ‖dn n‖ +
      4 * ‖a‖ * ‖bn n - b‖ * ‖cn n‖ * ‖dn n‖ +
      4 * ‖a‖ * ‖b‖ * ‖cn n - c‖ * ‖dn n‖ +
      4 * ‖a‖ * ‖b‖ * ‖c‖ * ‖dn n - d‖ := by
    have hsplit : coulomb4 (an n) (bn n) (cn n) (dn n) - coulomb4 a b c d =
        (coulomb4 (an n - a) (bn n) (cn n) (dn n) + coulomb4 a (bn n - b) (cn n) (dn n)) +
        (coulomb4 a b (cn n - c) (dn n) + coulomb4 a b c (dn n - d)) := by
      rw [← coulomb4_sub_first, ← coulomb4_sub_second, ← coulomb4_sub_third,
        ← coulomb4_sub_fourth]; ring
    rw [hsplit]
    have h1 := (integrable_and_norm_coulomb4_le (an n - a) (bn n) (cn n) (dn n)).2
    have h2 := (integrable_and_norm_coulomb4_le a (bn n - b) (cn n) (dn n)).2
    have h3 := (integrable_and_norm_coulomb4_le a b (cn n - c) (dn n)).2
    have h4 := (integrable_and_norm_coulomb4_le a b c (dn n - d)).2
    have ht1 := norm_add_le
      (coulomb4 (an n - a) (bn n) (cn n) (dn n) + coulomb4 a (bn n - b) (cn n) (dn n))
      (coulomb4 a b (cn n - c) (dn n) + coulomb4 a b c (dn n - d))
    have ht2 := norm_add_le
      (coulomb4 (an n - a) (bn n) (cn n) (dn n)) (coulomb4 a (bn n - b) (cn n) (dn n))
    have ht3 := norm_add_le
      (coulomb4 a b (cn n - c) (dn n)) (coulomb4 a b c (dn n - d))
    exact (ht1.trans (add_le_add ht2 ht3)).trans (real_four_add_le h1 h2 h3 h4)
  have hzero : Tendsto (fun n ↦
      4 * ‖an n - a‖ * ‖bn n‖ * ‖cn n‖ * ‖dn n‖ +
      4 * ‖a‖ * ‖bn n - b‖ * ‖cn n‖ * ‖dn n‖ +
      4 * ‖a‖ * ‖b‖ * ‖cn n - c‖ * ‖dn n‖ +
      4 * ‖a‖ * ‖b‖ * ‖c‖ * ‖dn n - d‖) atTop (𝓝 0) := by
    have ha0 := tendsto_iff_norm_sub_tendsto_zero.mp ha
    have hb0 := tendsto_iff_norm_sub_tendsto_zero.mp hb
    have hc0 := tendsto_iff_norm_sub_tendsto_zero.mp hc
    have hd0 := tendsto_iff_norm_sub_tendsto_zero.mp hd
    have h1 := (((tendsto_const_nhds (x := (4 : ℝ)).mul ha0).mul hb.norm).mul hc.norm).mul hd.norm
    have h2 := (((tendsto_const_nhds (x := 4 * ‖a‖).mul hb0).mul hc.norm).mul hd.norm)
    have h3 := ((tendsto_const_nhds (x := 4 * ‖a‖ * ‖b‖).mul hc0).mul hd.norm)
    have h4 := tendsto_const_nhds (x := 4 * ‖a‖ * ‖b‖ * ‖c‖).mul hd0
    simpa only [mul_zero, zero_mul, add_zero] using ((h1.add h2).add h3).add h4
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hzero

private lemma tendsto_dirichletEnergy {wn : ℕ → W12} {w : W12}
    (hw : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n ↦ dirichletEnergy (wn n)) atTop (𝓝 (dirichletEnergy w)) := by
  simp_rw [dirichletEnergy_def]
  have hre : Tendsto (fun n ↦ ‖TauCeti.W12Complex.gradRe (wn n)‖ ^ 2) atTop
      (𝓝 (‖TauCeti.W12Complex.gradRe w‖ ^ 2)) :=
    (((TauCeti.W12Complex.gradReL (mu := (volume : Measure R3))
      (Omega := (⊤ : Opens R3))).continuous.tendsto w).comp hw).norm.pow 2
  have him : Tendsto (fun n ↦ ‖TauCeti.W12Complex.gradIm (wn n)‖ ^ 2) atTop
      (𝓝 (‖TauCeti.W12Complex.gradIm w‖ ^ 2)) :=
    (((TauCeti.W12Complex.gradImL (mu := (volume : Measure R3))
      (Omega := (⊤ : Opens R3))).continuous.tendsto w).comp hw).norm.pow 2
  exact hre.add him

private def nucL2 (f : L2) : ℝ := ∫ x : R3, ‖f x‖ ^ 2 / ‖x‖

private lemma nucL2_sub_le {f g : L2} {rf rg rd : ℝ}
    (hf_n : ‖f‖ ≤ rf) (hg_n : ‖g‖ ≤ rg) (hd_n : ‖f - g‖ ≤ rd)
    (hf : Integrable (fun x : R3 ↦ ‖f x‖ ^ 2 / ‖x - 0‖) volume ∧
      ∫ x : R3, ‖f x‖ ^ 2 / ‖x - 0‖ ≤ 4 * rf ^ 2)
    (hg : Integrable (fun x : R3 ↦ ‖g x‖ ^ 2 / ‖x - 0‖) volume ∧
      ∫ x : R3, ‖g x‖ ^ 2 / ‖x - 0‖ ≤ 4 * rg ^ 2)
    (hd : Integrable (fun x : R3 ↦ ‖(f - g) x‖ ^ 2 / ‖x - 0‖) volume ∧
      ∫ x : R3, ‖(f - g) x‖ ^ 2 / ‖x - 0‖ ≤ 4 * rd ^ 2) :
    ‖nucL2 f - nucL2 g‖ ≤ 4 * rd * (rf + rg) := by
  dsimp only [nucL2]
  have h1 : Integrable (fun x : R3 ↦ ‖f x‖ ^ 2 / ‖x‖) volume := by simpa only [sub_zero] using hf.1
  have h2 : Integrable (fun x : R3 ↦ ‖g x‖ ^ 2 / ‖x‖) volume := by simpa only [sub_zero] using hg.1
  rw [← integral_sub h1 h2]
  have hdom1 := integral_mul_div_norm_sub_l2_le 0 hd_n hf_n hd.1 hf.1 hd.2 hf.2
  have hdom2 := integral_mul_div_norm_sub_l2_le 0 hd_n hg_n hd.1 hg.1 hd.2 hg.2
  simp only [sub_zero] at hdom1 hdom2
  have hpt : ∀ᵐ x : R3 ∂volume,
      ‖‖f x‖ ^ 2 / ‖x‖ - ‖g x‖ ^ 2 / ‖x‖‖ ≤
        (‖(f - g) x‖ * ‖f x‖) / ‖x‖ + (‖(f - g) x‖ * ‖g x‖) / ‖x‖ := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]
    exact real_sq_sub_div_le (f x) (g x) ‖x‖ (norm_nonneg x)
  calc ‖∫ x : R3, (‖f x‖ ^ 2 / ‖x‖ - ‖g x‖ ^ 2 / ‖x‖)‖
      ≤ ∫ x : R3, ‖‖f x‖ ^ 2 / ‖x‖ - ‖g x‖ ^ 2 / ‖x‖‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : R3, ((‖(f - g) x‖ * ‖f x‖) / ‖x‖ + (‖(f - g) x‖ * ‖g x‖) / ‖x‖) :=
        integral_mono_ae (h1.sub h2).norm (hdom1.1.add hdom2.1) hpt
    _ = (∫ x : R3, (‖(f - g) x‖ * ‖f x‖) / ‖x‖) + (∫ x : R3, (‖(f - g) x‖ * ‖g x‖) / ‖x‖) :=
        integral_add hdom1.1 hdom2.1
    _ ≤ 4 * rd * rf + 4 * rd * rg := add_le_add hdom1.2 hdom2.2
    _ = 4 * rd * (rf + rg) := (mul_add _ _ _).symm

private lemma tendsto_nuclear_w12 {wn : ℕ → W12} {w : W12}
    (hw : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n ↦ nucL2 (w12ToL2 (wn n))) atTop (𝓝 (nucL2 (w12ToL2 w))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle (n : ℕ) :
      ‖nucL2 (w12ToL2 (wn n)) - nucL2 (w12ToL2 w)‖ ≤ 4 * ‖wn n - w‖ * (‖wn n‖ + ‖w‖) := by
    have hsub : w12ToL2 (wn n) - w12ToL2 w = w12ToL2 (wn n - w) :=
      (w12ToL2.map_sub (wn n) w).symm
    have hd_n : ‖w12ToL2 (wn n) - w12ToL2 w‖ ≤ ‖wn n - w‖ := by
      rw [hsub]; exact norm_w12ToL2_le (wn n - w)
    have hd_h : Integrable (fun x : R3 ↦ ‖(w12ToL2 (wn n) - w12ToL2 w) x‖ ^ 2 / ‖x - 0‖) volume ∧
        ∫ x : R3, ‖(w12ToL2 (wn n) - w12ToL2 w) x‖ ^ 2 / ‖x - 0‖ ≤ 4 * ‖wn n - w‖ ^ 2 := by
      rw [hsub]; exact w12_hardy_pair (wn n - w) 0
    exact nucL2_sub_le (norm_w12ToL2_le (wn n)) (norm_w12ToL2_le w) hd_n
      (w12_hardy_pair (wn n) 0) (w12_hardy_pair w 0) hd_h
  have hzero : Tendsto (fun n ↦ 4 * ‖wn n - w‖ * (‖wn n‖ + ‖w‖)) atTop (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hw
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (4 : ℝ)).mul h0).mul (hw.norm.add tendsto_const_nhds))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hzero

private def w12TupleToSpin {q : ℕ} (w : Fin q → W12) : Lp ℂ 2 (spinMeasure R3 q) :=
  ∑ σ : Fin q, spinEmbedCLM σ (w12ToL2 (w σ))

private lemma spinSliceCLM_w12TupleToSpin {q : ℕ} (w : Fin q → W12) (σ : Fin q) :
    spinSliceCLM σ (w12TupleToSpin w) = w12ToL2 (w σ) := by
  dsimp only [w12TupleToSpin]
  rw [map_sum, Finset.sum_eq_single σ]
  · exact spinSliceCLM_spinEmbedCLM_self σ _
  · intro τ _ hτσ; exact spinSliceCLM_spinEmbedCLM_of_ne hτσ.symm _
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma w12TupleToSpin_smul {q : ℕ} (c : ℂ) (w : Fin q → W12) :
    w12TupleToSpin (c • w) = c • w12TupleToSpin w := by
  simp [w12TupleToSpin, Finset.smul_sum]

private lemma tendsto_w12TupleToSpin {q : ℕ} {wn : ℕ → Fin q → W12} {w : Fin q → W12}
    (hw : ∀ σ, Tendsto (fun n ↦ wn n σ) atTop (𝓝 (w σ))) :
    Tendsto (fun n ↦ w12TupleToSpin (wn n)) atTop (𝓝 (w12TupleToSpin w)) := by
  dsimp only [w12TupleToSpin]
  exact tendsto_sum_finset Finset.univ fun σ _ ↦
    ((spinEmbedCLM σ).continuous.comp w12ToL2.continuous).tendsto (w σ) |>.comp (hw σ)

private lemma w12TupleToSpin_ae_of_slices {q : ℕ} {w : Fin q → W12} {u : SpinSpace R3 q → ℂ}
    (h : ∀ σ, (w12ToL2 (w σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ u (x, σ)) :
    (w12TupleToSpin w : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u := by
  change ∀ᵐ z ∂spinMeasure R3 q, w12TupleToSpin w z = u z
  rw [ae_spinMeasure_iff]
  intro σ
  filter_upwards [coeFn_spinSliceCLM σ (w12TupleToSpin w),
    spinSliceCLM_w12TupleToSpin w σ ▸ h σ] with x h1 h2
  rw [← h1, h2]

private lemma spin_coulomb_direct_eq_sum_coulomb4Lp {q : ℕ} {φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)}
    (hint : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖)
      ((spinMeasure R3 q).prod (spinMeasure R3 q)))
    (hint_c : ∀ σ τ : Fin q,
      Integrable (fun p : R3 × R3 ↦
        (starRingEnd ℂ (spinSliceCLM σ φ₁ p.1) * spinSliceCLM σ φ₁ p.1 *
          starRingEnd ℂ (spinSliceCLM τ φ₂ p.2) * spinSliceCLM τ φ₂ p.2) / (‖p.1 - p.2‖ : ℂ))
        ((volume : Measure R3).prod volume)) :
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
      ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) =
    ∑ σ : Fin q, ∑ τ : Fin q,
      (coulomb4Lp (spinSliceCLM σ φ₁) (spinSliceCLM σ φ₁)
        (spinSliceCLM τ φ₂) (spinSliceCLM τ φ₂)).re := by
  let μq := spinMeasure R3 q
  rw [integral_prod _ hint, integral_spinMeasure _ hint.integral_prod_left]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let f₁ : L2 := spinSliceCLM σ φ₁
  have hinner : ∀ᵐ x : R3 ∂volume,
      (∫ z₂ : SpinSpace R3 q, (‖φ₁ (x, σ)‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖x - z₂.1‖ ∂μq) =
      ∑ τ : Fin q, ∫ y : R3, (‖f₁ x‖ ^ 2 * ‖spinSliceCLM τ φ₂ y‖ ^ 2) / ‖x - y‖ := by
    have hslice_int : ∀ᵐ z₁ ∂μq,
        Integrable (fun z₂ : SpinSpace R3 q ↦
          (‖φ₁ z₁‖ ^ 2 * ‖φ₂ z₂‖ ^ 2) / ‖z₁.1 - z₂.1‖) μq := hint.prod_right_ae
    filter_upwards [ae_spinMeasure_iff.mp hslice_int σ,
      coeFn_spinSliceCLM σ φ₁] with x hx_int hφ1x
    rw [integral_spinMeasure _ hx_int]
    refine Finset.sum_congr rfl fun τ _ ↦ integral_congr_ae ?_
    filter_upwards [coeFn_spinSliceCLM τ φ₂] with y hφ2y
    rw [hφ1x, hφ2y]
  rw [integral_congr_ae hinner]
  have hint_pair (τ : Fin q) :
      Integrable (fun p : R3 × R3 ↦
        (‖f₁ p.1‖ ^ 2 * ‖spinSliceCLM τ φ₂ p.2‖ ^ 2) / ‖p.1 - p.2‖)
        ((volume : Measure R3).prod volume) :=
    (hint_c σ τ).re.congr (ae_of_all _ fun p ↦ complex_self_coulomb_re _ _ _)
  rw [integral_finsetSum Finset.univ fun τ _ ↦ (hint_pair τ).integral_prod_left]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← integral_prod _ (hint_pair τ)]
  dsimp only [coulomb4Lp]
  have hcomm := Complex.reCLM.integral_comp_comm (hint_c σ τ)
  refine (integral_congr_ae (ae_of_all _ fun p ↦ (complex_self_coulomb_re _ _ _).symm)).trans ?_
  exact hcomm

private lemma spin_coulomb_exchange_eq_sum_coulomb4Lp {q : ℕ} {φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)}
    (hint : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ))
      ((spinMeasure R3 q).prod (spinMeasure R3 q)))
    (hint_c : ∀ σ τ : Fin q,
      Integrable (fun p : R3 × R3 ↦
        (starRingEnd ℂ (spinSliceCLM σ φ₁ p.1) * spinSliceCLM σ φ₂ p.1 *
          starRingEnd ℂ (spinSliceCLM τ φ₂ p.2) * spinSliceCLM τ φ₁ p.2) / (‖p.1 - p.2‖ : ℂ))
        ((volume : Measure R3).prod volume)) :
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) =
    ∑ σ : Fin q, ∑ τ : Fin q,
      coulomb4Lp (spinSliceCLM σ φ₁) (spinSliceCLM σ φ₂)
        (spinSliceCLM τ φ₂) (spinSliceCLM τ φ₁) := by
  let μq := spinMeasure R3 q
  rw [integral_prod _ hint, integral_spinMeasure _ hint.integral_prod_left]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hinner : ∀ᵐ x : R3 ∂volume,
      (∫ z₂ : SpinSpace R3 q,
        (starRingEnd ℂ (φ₁ (x, σ)) * φ₂ (x, σ) * starRingEnd ℂ (φ₂ z₂) * φ₁ z₂) /
          (‖x - z₂.1‖ : ℂ) ∂μq) =
      ∑ τ : Fin q, ∫ y : R3,
        (starRingEnd ℂ (spinSliceCLM σ φ₁ x) * spinSliceCLM σ φ₂ x *
          starRingEnd ℂ (spinSliceCLM τ φ₂ y) * spinSliceCLM τ φ₁ y) / (‖x - y‖ : ℂ) := by
    have hslice_int : ∀ᵐ z₁ ∂μq,
        Integrable (fun z₂ : SpinSpace R3 q ↦
          (starRingEnd ℂ (φ₁ z₁) * φ₂ z₁ * starRingEnd ℂ (φ₂ z₂) * φ₁ z₂) /
            (‖z₁.1 - z₂.1‖ : ℂ)) μq := hint.prod_right_ae
    filter_upwards [ae_spinMeasure_iff.mp hslice_int σ,
      coeFn_spinSliceCLM σ φ₁, coeFn_spinSliceCLM σ φ₂] with x hx_int hφ1x hφ2x
    rw [integral_spinMeasure _ hx_int]
    refine Finset.sum_congr rfl fun τ _ ↦ integral_congr_ae ?_
    filter_upwards [coeFn_spinSliceCLM τ φ₂, coeFn_spinSliceCLM τ φ₁] with y hφ2y hφ1y
    rw [hφ1x, hφ2x, hφ2y, hφ1y]
  rw [integral_congr_ae hinner,
    integral_finsetSum Finset.univ fun τ _ ↦ (hint_c σ τ).integral_prod_left]
  refine Finset.sum_congr rfl fun τ _ ↦ (integral_prod _ (hint_c σ τ)).symm

private lemma hartreeFockEnergy_w12Tuple_eq {k q : ℕ} (Z : ℝ) (v : Fin k → Fin q → W12)
    (hv : Orthonormal ℂ (fun i : Fin k ↦ w12TupleToSpin (v i))) :
    hartreeFockEnergy Z (∑ i : Fin k, rankOne ℂ (w12TupleToSpin (v i)) (w12TupleToSpin (v i))) =
      (1 / 2 : ℝ) * (∑ i : Fin k, ∑ σ : Fin q, dirichletEnergy (v i σ)) -
        Z * (∑ i : Fin k, ∑ σ : Fin q, nucL2 (w12ToL2 (v i σ))) +
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
          (coulomb4 (v i σ) (v i σ) (v j τ) (v j τ)).re) -
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
          (coulomb4 (v i σ) (v j σ) (v j τ) (v i τ)).re) := by
  have hslice (i : Fin k) (σ : Fin q) : w12ToL2 (v i σ) = spinSliceCLM σ (w12TupleToSpin (v i)) :=
    (spinSliceCLM_w12TupleToSpin (v i) σ).symm
  have hhf := hartreeFockEnergy_sum_rankOne (M := k) Z hv hslice
    (lam := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  simp only [Complex.ofReal_one, one_smul, one_mul] at hhf
  refine hhf.trans ?_
  have hdir (i j : Fin k) :
      (∫ p : SpinSpace R3 q × SpinSpace R3 q,
        (‖w12TupleToSpin (v i) p.1‖ ^ 2 * ‖w12TupleToSpin (v j) p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
        ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) =
      ∑ σ : Fin q, ∑ τ : Fin q, (coulomb4 (v i σ) (v i σ) (v j τ) (v j τ)).re := by
    have h := spin_coulomb_direct_eq_sum_coulomb4Lp
      (integrable_coulomb_pair_w12 (hslice i) (φ₂ := w12TupleToSpin (v j)))
      (fun σ τ ↦ by
        rw [← hslice i σ, ← hslice j τ]
        exact (integrable_and_norm_coulomb4_le (v i σ) (v i σ) (v j τ) (v j τ)).1)
    simpa only [← hslice, coulomb4] using h
  have hex (i j : Fin k) :
      (∫ p : SpinSpace R3 q × SpinSpace R3 q,
        (starRingEnd ℂ (w12TupleToSpin (v i) p.1) * w12TupleToSpin (v j) p.1 *
          starRingEnd ℂ (w12TupleToSpin (v j) p.2) * w12TupleToSpin (v i) p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re =
      ∑ σ : Fin q, ∑ τ : Fin q, (coulomb4 (v i σ) (v j σ) (v j τ) (v i τ)).re := by
    have h := spin_coulomb_exchange_eq_sum_coulomb4Lp
      (integrable_exchange_pair_w12 (hslice i) (hslice j))
      (fun σ τ ↦ by
        rw [← hslice i σ, ← hslice j σ, ← hslice j τ, ← hslice i τ]
        exact (integrable_and_norm_coulomb4_le (v i σ) (v j σ) (v j τ) (v i τ)).1)
    rw [h]; simp only [← hslice, coulomb4, Complex.re_sum]
  simp_rw [hdir, hex, nucL2]

private lemma tendsto_hartreeFockEnergy_projection {k q : ℕ} (Z : ℝ)
    {wn : ℕ → Fin k → Fin q → W12} {w : Fin k → Fin q → W12}
    (hw : ∀ i σ, Tendsto (fun n ↦ wn n i σ) atTop (𝓝 (w i σ)))
    (horth_n : ∀ᶠ n in atTop, Orthonormal ℂ (fun i : Fin k ↦ w12TupleToSpin (wn n i)))
    (horth : Orthonormal ℂ (fun i : Fin k ↦ w12TupleToSpin (w i))) :
    Tendsto (fun n ↦ hartreeFockEnergy Z
        (∑ i : Fin k, rankOne ℂ (w12TupleToSpin (wn n i)) (w12TupleToSpin (wn n i))))
      atTop
      (𝓝 (hartreeFockEnergy Z
        (∑ i : Fin k, rankOne ℂ (w12TupleToSpin (w i)) (w12TupleToSpin (w i))))) := by
  have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, ∑ σ : Fin q, dirichletEnergy (wn n i σ))
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin k, ∑ σ : Fin q, dirichletEnergy (w i σ))) :=
    tendsto_const_nhds.mul (tendsto_sum_finset _ fun i _ ↦
      tendsto_sum_finset _ fun σ _ ↦ tendsto_dirichletEnergy (hw i σ))
  have h2 : Tendsto (fun n ↦ Z * ∑ i : Fin k, ∑ σ : Fin q, nucL2 (w12ToL2 (wn n i σ)))
      atTop (𝓝 (Z * ∑ i : Fin k, ∑ σ : Fin q, nucL2 (w12ToL2 (w i σ)))) :=
    tendsto_const_nhds.mul (tendsto_sum_finset _ fun i _ ↦
      tendsto_sum_finset _ fun σ _ ↦ tendsto_nuclear_w12 (hw i σ))
  have h3 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
        (coulomb4 (wn n i σ) (wn n i σ) (wn n j τ) (wn n j τ)).re)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
        (coulomb4 (w i σ) (w i σ) (w j τ) (w j τ)).re)) :=
    tendsto_const_nhds.mul (tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦
      tendsto_sum_finset _ fun σ _ ↦ tendsto_sum_finset _ fun τ _ ↦
        (Complex.continuous_re.tendsto _).comp
          (tendsto_coulomb4 (hw i σ) (hw i σ) (hw j τ) (hw j τ)))
  have h4 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
        (coulomb4 (wn n i σ) (wn n j σ) (wn n j τ) (wn n i τ)).re)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
        (coulomb4 (w i σ) (w j σ) (w j τ) (w i τ)).re)) :=
    tendsto_const_nhds.mul (tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦
      tendsto_sum_finset _ fun σ _ ↦ tendsto_sum_finset _ fun τ _ ↦
        (Complex.continuous_re.tendsto _).comp
          (tendsto_coulomb4 (hw i σ) (hw j σ) (hw j τ) (hw i τ)))
  have hcomb := ((h1.sub h2).add h3).sub h4
  have hlim : Tendsto (fun n ↦ hartreeFockEnergy Z
        (∑ i : Fin k, rankOne ℂ (w12TupleToSpin (wn n i)) (w12TupleToSpin (wn n i))))
      atTop
      (𝓝 ((1 / 2 : ℝ) * (∑ i : Fin k, ∑ σ : Fin q, dirichletEnergy (w i σ)) -
        Z * (∑ i : Fin k, ∑ σ : Fin q, nucL2 (w12ToL2 (w i σ))) +
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
          (coulomb4 (w i σ) (w i σ) (w j τ) (w j τ)).re) -
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin q, ∑ τ : Fin q,
          (coulomb4 (w i σ) (w j σ) (w j τ) (w i τ)).re))) :=
    hcomb.congr' (horth_n.mono fun n hn ↦ (hartreeFockEnergy_w12Tuple_eq Z (wn n) hn).symm)
  exact Eq.mp (congrArg (fun r : ℝ ↦
    Tendsto (fun n ↦ hartreeFockEnergy Z
      (∑ i : Fin k, rankOne ℂ (w12TupleToSpin (wn n i)) (w12TupleToSpin (wn n i))))
      atTop (𝓝 r)) (hartreeFockEnergy_w12Tuple_eq Z w horth).symm) hlim

end Continuity

/-! ### 2. Smooth $W^{1,2}$ Approximation and Gram–Schmidt Orthonormalization -/

section SmoothApproximation

private lemma exists_smooth_w12_seq (w : W12) :
    ∃ (u : ℕ → R3 → ℂ) (wn : ℕ → W12),
      (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n, HasCompactSupport (u n)) ∧
      (∀ n, (w12ToL2 (wn n) : R3 → ℂ) =ᵐ[volume] u n) ∧
      Tendsto wn atTop (𝓝 w) := by
  have hd := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure R3)) (p := 2)
    ENNReal.ofNat_ne_top
  have hex (n : ℕ) : ∃ (fRe fIm : 𝓓((⊤ : Opens R3), ℝ)),
      ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 fRe - w.re‖ < 1 / ((n : ℝ) + 1) ∧
      ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 fIm - w.im‖ < 1 / ((n : ℝ) + 1) := by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, h1, ⟨fRe, rfl⟩⟩ := Metric.dense_iff.mp hd w.re _ hε
    obtain ⟨_, h2, ⟨fIm, rfl⟩⟩ := Metric.dense_iff.mp hd w.im _ hε
    exact ⟨fRe, fIm, by simpa [Metric.mem_ball, dist_eq_norm] using h1,
      by simpa [Metric.mem_ball, dist_eq_norm] using h2⟩
  choose fRe fIm hfRe hfIm using hex
  let u (n : ℕ) (x : R3) : ℂ := ((fRe n x : ℝ) : ℂ) + Complex.I * ((fIm n x : ℝ) : ℂ)
  let wn (n : ℕ) : W12 :=
    TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (fRe n))
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (fIm n))
  refine ⟨u, wn, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (Complex.ofRealCLM.contDiff.comp (fRe n).contDiff).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (fIm n).contDiff))
  · intro n
    exact ((fRe n).hasCompactSupport.comp_left Complex.ofReal_zero).add
      (((fIm n).hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
  · intro n
    filter_upwards [w12ToL2_apply_ae (wn n),
      ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae (wn n)),
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure R3)) (p := 2) (fRe n),
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure R3)) (p := 2) (fIm n)]
      with x h1 h2 h3 h4
    rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h3, h4]
  · rw [TauCeti.W12Complex.tendsto_iff_re_im]
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hfRe n).le) tendsto_one_div_add_atTop_nhds_zero_nat),
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hfIm n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

private lemma l2_gramSchmidt_ae {m : ℕ} (s : ℂ) (c : Fin m → ℂ)
    (fl : L2) (fp : Fin m → L2) (ul : R3 → ℂ) (up : Fin m → R3 → ℂ)
    (hl : (fl : R3 → ℂ) =ᵐ[volume] ul)
    (hp : ∀ j : Fin m, (fp j : R3 → ℂ) =ᵐ[volume] up j) :
    ((s • (fl - ∑ j : Fin m, c j • fp j) : L2) : R3 → ℂ) =ᵐ[volume]
      fun x ↦ s * (ul x - ∑ j : Fin m, c j * up j x) := by
  have hsm (j : Fin m) : ((c j • fp j : L2) : R3 → ℂ) =ᵐ[volume] fun x ↦ c j * up j x := by
    filter_upwards [Lp.coeFn_smul (c j) (fp j), hp j] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hsum : ((∑ j : Fin m, c j • fp j : L2) : R3 → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j : Fin m, c j * up j x := by
    filter_upwards [lp_coeFn_sum Finset.univ (fun j ↦ c j • fp j),
      ae_all_iff.mpr hsm] with x hx hj
    rw [hx]; exact Finset.sum_congr rfl fun j _ ↦ hj j
  have hsub : ((fl - ∑ j : Fin m, c j • fp j : L2) : R3 → ℂ) =ᵐ[volume]
      fun x ↦ ul x - ∑ j : Fin m, c j * up j x := by
    filter_upwards [Lp.coeFn_sub fl (∑ j : Fin m, c j • fp j), hl, hsum] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  filter_upwards [Lp.coeFn_smul s (fl - ∑ j : Fin m, c j • fp j), hsub] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma w12ToL2_gramSchmidt_eq {m : ℕ} (s : ℂ) (c : Fin m → ℂ)
    (wl : W12) (wp : Fin m → W12) :
    w12ToL2 (s • (wl - ∑ j : Fin m, c j • wp j)) =
      s • (w12ToL2 wl - ∑ j : Fin m, c j • w12ToL2 (wp j)) := by
  rw [map_smul, map_sub, map_sum]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ map_smul w12ToL2 (c j) (wp j)

private lemma exists_smooth_orthonormal_seq {q : ℕ} :
    ∀ {m : ℕ} (w : Fin m → Fin q → W12),
      Orthonormal ℂ (fun i : Fin m ↦ w12TupleToSpin (w i)) →
      ∃ (u : ℕ → Fin m → SpinSpace R3 q → ℂ) (wn : ℕ → Fin m → Fin q → W12),
        (∀ n i σ, ContDiff ℝ ∞ (fun x : R3 ↦ u n i (x, σ))) ∧
        (∀ n i σ, HasCompactSupport (fun x : R3 ↦ u n i (x, σ))) ∧
        (∀ n i σ, (w12ToL2 (wn n i σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ u n i (x, σ)) ∧
        (∀ i σ, Tendsto (fun n ↦ wn n i σ) atTop (𝓝 (w i σ))) ∧
        (∀ᶠ n in atTop, Orthonormal ℂ (fun i : Fin m ↦ w12TupleToSpin (wn n i)))
  | 0, _, _ =>
      ⟨fun _ i ↦ i.elim0, fun _ i ↦ i.elim0, fun _ i ↦ i.elim0, fun _ i ↦ i.elim0,
        fun _ i ↦ i.elim0, fun i ↦ i.elim0,
        Eventually.of_forall fun _ ↦ ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩⟩
  | m + 1, w, horth => by
      let wPrev : Fin m → Fin q → W12 := fun i ↦ w i.castSucc
      have horthPrev : Orthonormal ℂ (fun i : Fin m ↦ w12TupleToSpin (wPrev i)) :=
        ⟨fun i ↦ horth.1 i.castSucc,
          fun {i j} hij ↦ horth.2 ((Fin.castSucc_injective m).ne hij)⟩
      obtain ⟨uPrev, wPrevN, huPrev_cd, huPrev_cpt, huPrev_ae, hwPrev_lim, horthPrev_ev⟩ :=
        exists_smooth_orthonormal_seq wPrev horthPrev
      have hexLast (σ : Fin q) := exists_smooth_w12_seq (w (Fin.last m) σ)
      choose uLast wLastN huLast_cd huLast_cpt huLast_ae hwLast_lim using hexLast
      let c (n : ℕ) (i : Fin m) : ℂ :=
        ⟪w12TupleToSpin (wPrevN n i), w12TupleToSpin (wLastN · n)⟫_ℂ
      let vU (n : ℕ) (z : SpinSpace R3 q) : ℂ :=
        uLast z.2 n z.1 - ∑ i : Fin m, c n i * uPrev n i z
      let vW (n : ℕ) (σ : Fin q) : W12 :=
        wLastN σ n - ∑ i : Fin m, c n i • wPrevN n i σ
      have hc_lim (i : Fin m) : Tendsto (fun n ↦ c n i) atTop (𝓝 (0 : ℂ)) := by
        have h1 := tendsto_w12TupleToSpin (hwPrev_lim i)
        have h2 := tendsto_w12TupleToSpin (fun σ ↦ hwLast_lim σ)
        have h0 : ⟪w12TupleToSpin (wPrev i), w12TupleToSpin (w (Fin.last m))⟫_ℂ = 0 :=
          horth.2 (Fin.castSucc_lt_last i).ne
        have hinner := (continuous_inner (𝕜 := ℂ)).tendsto
          (w12TupleToSpin (wPrev i), w12TupleToSpin (w (Fin.last m))) |>.comp (h1.prodMk_nhds h2)
        rw [h0] at hinner
        exact hinner
      have hvW_lim (σ : Fin q) : Tendsto (fun n ↦ vW n σ) atTop (𝓝 (w (Fin.last m) σ)) := by
        have hsum : Tendsto (fun n ↦ ∑ i : Fin m, c n i • wPrevN n i σ) atTop (𝓝 (0 : W12)) := by
          simpa only [zero_smul, Finset.sum_const_zero] using
            tendsto_sum_finset Finset.univ fun i _ ↦ (hc_lim i).smul (hwPrev_lim i σ)
        simpa only [vW, sub_zero] using (hwLast_lim σ).sub hsum
      have hv_spin (n : ℕ) :
          w12TupleToSpin (vW n) =
            w12TupleToSpin (fun σ ↦ wLastN σ n) -
              ∑ i : Fin m, c n i • w12TupleToSpin (wPrevN n i) := by
        dsimp only [w12TupleToSpin, vW]
        simp_rw [map_sub, map_sum, map_smul, Finset.sum_sub_distrib, Finset.smul_sum]
        rw [Finset.sum_comm]
      have hv_spin_lim :
          Tendsto (fun n ↦ w12TupleToSpin (vW n)) atTop
            (𝓝 (w12TupleToSpin (w (Fin.last m)))) := tendsto_w12TupleToSpin hvW_lim
      have hv_norm_lim : Tendsto (fun n ↦ ‖w12TupleToSpin (vW n)‖) atTop (𝓝 (1 : ℝ)) := by
        simpa only [horth.1 (Fin.last m)] using hv_spin_lim.norm
      have hv_pos_ev : ∀ᶠ n in atTop, 0 < ‖w12TupleToSpin (vW n)‖ :=
        hv_norm_lim.eventually (Ioi_mem_nhds zero_lt_one)
      let sc (n : ℕ) : ℂ := ((‖w12TupleToSpin (vW n)‖⁻¹ : ℝ) : ℂ)
      have hsc_lim : Tendsto sc atTop (𝓝 (1 : ℂ)) := by
        have hinv : Tendsto (fun n ↦ ‖w12TupleToSpin (vW n)‖⁻¹) atTop (𝓝 (1 : ℝ)) := by
          simpa using hv_norm_lim.inv₀ one_ne_zero
        have hcomp := (Complex.continuous_ofReal.tendsto 1).comp hinv
        simpa only [Function.comp_def, Complex.ofReal_one] using hcomp
      let u (n : ℕ) : Fin (m + 1) → SpinSpace R3 q → ℂ :=
        Fin.snoc (uPrev n) (fun z ↦ sc n * vU n z)
      let wn (n : ℕ) : Fin (m + 1) → Fin q → W12 :=
        Fin.snoc (wPrevN n) (fun σ ↦ sc n • vW n σ)
      refine ⟨u, wn, ?_, ?_, ?_, ?_, ?_⟩
      · intro n i σ
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [u, Fin.snoc_last]
          refine contDiff_const.mul ((huLast_cd σ n).sub ?_)
          exact ContDiff.sum fun j _ ↦ contDiff_const.mul (huPrev_cd n j σ)
        · simp only [u, Fin.snoc_castSucc]; exact huPrev_cd n j σ
      · intro n i σ
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [u, Fin.snoc_last]
          refine ((huLast_cpt σ n).sub ?_).mul_left
          have hsum_cpt : HasCompactSupport (∑ j : Fin m, fun x : R3 ↦ c n j * uPrev n j (x, σ)) :=
            HasCompactSupport.finset_sum fun j _ ↦ (huPrev_cpt n j σ).mul_left
          simpa only [Finset.sum_fn] using hsum_cpt
        · simp only [u, Fin.snoc_castSucc]; exact huPrev_cpt n j σ
      · intro n i σ
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [u, wn, Fin.snoc_last]
          rw [w12ToL2_gramSchmidt_eq]
          exact l2_gramSchmidt_ae (sc n) (c n) (w12ToL2 (wLastN σ n))
            (fun j ↦ w12ToL2 (wPrevN n j σ)) (uLast σ n) (fun j x ↦ uPrev n j (x, σ))
            (huLast_ae σ n) (fun j ↦ huPrev_ae n j σ)
        · simp only [u, wn, Fin.snoc_castSucc]; exact huPrev_ae n j σ
      · intro i σ
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [wn, Fin.snoc_last]
          simpa only [one_smul] using hsc_lim.smul (hvW_lim σ)
        · simp only [wn, Fin.snoc_castSucc]; exact hwPrev_lim j σ
      · filter_upwards [horthPrev_ev, hv_pos_ev] with n hprev hpos
        have hlast_eq : w12TupleToSpin (wn n (Fin.last m)) = sc n • w12TupleToSpin (vW n) := by
          simp only [wn, Fin.snoc_last]; exact w12TupleToSpin_smul (sc n) (vW n)
        have hlast_norm : ‖w12TupleToSpin (wn n (Fin.last m))‖ = 1 := by
          rw [hlast_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']
        have hlast_orth (j : Fin m) :
            ⟪w12TupleToSpin (wPrevN n j), w12TupleToSpin (vW n)⟫_ℂ = 0 := by
          rw [hv_spin n, inner_sub_right, inner_sum]
          have hterm (k : Fin m) :
              ⟪w12TupleToSpin (wPrevN n j), c n k • w12TupleToSpin (wPrevN n k)⟫_ℂ =
                if k = j then c n j else 0 := by
            rw [inner_smul_right]
            by_cases hkj : k = j
            · subst hkj
              simp [inner_self_eq_norm_sq_to_K, hprev.1 k]
            · simp [hkj, hprev.2 (Ne.symm hkj)]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact sub_self (c n j)
        refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
        · refine Fin.lastCases hlast_norm (fun j ↦ ?_) i
          simp only [wn, Fin.snoc_castSucc]; exact hprev.1 j
        · revert hij
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
            simp only [wn, Fin.snoc_castSucc, hlast_eq, inner_smul_left]
            rw [← inner_conj_symm, hlast_orth j', map_zero, mul_zero]
          · refine Fin.lastCases (fun _ ↦ ?_) (fun j' h' ↦ ?_) j
            · simp only [wn, Fin.snoc_castSucc, hlast_eq, inner_smul_right, hlast_orth i', mul_zero]
            · simp only [wn, Fin.snoc_castSucc]
              exact hprev.2 fun h ↦ h' (congrArg Fin.castSucc h)

/-- **Smooth compactly supported $W^{1,2}$ approximation in Hartree–Fock energy**: for any
orthonormal family `φ : Fin k → L²(ℝ³ × Fin q; ℂ)` with $W^{1,2}$ spin slices and any `ε > 0`,
there exists an orthonormal family of smooth, compactly supported spin-orbitals `u` representing
`ψ` such that
$$\mathcal{E}_Z^{\mathrm{HF}}\Bigl(\sum_{i=0}^{k-1} |\psi_i\rangle\langle\psi_i|\Bigr) \le
  \mathcal{E}_Z^{\mathrm{HF}}\Bigl(\sum_{i=0}^{k-1} |\varphi_i\rangle\langle\varphi_i|\Bigr) +
  \varepsilon.$$ -/
theorem exists_smooth_orthonormal_approx_hartreeFockEnergy {k q : ℕ} (Z : ℝ)
    {φ : Fin k → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)} (hφ_orth : Orthonormal ℂ φ)
    {w : Fin k → Fin q → TauCeti.W12Complex (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤}
    (hw : ∀ i σ, w12ToL2 (w i σ) = spinSliceCLM σ (φ i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : Fin k → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ)
      (ψ : Fin k → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)),
      (∀ i σ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ u i (x, σ))) ∧
      (∀ i σ, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ u i (x, σ))) ∧
      (∀ i, (ψ i : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[
        spinMeasure (EuclideanSpace ℝ (Fin 3)) q] u i) ∧
      Orthonormal ℂ ψ ∧
      hartreeFockEnergy Z (∑ i : Fin k, rankOne ℂ (ψ i) (ψ i)) ≤
        hartreeFockEnergy Z (∑ i : Fin k, rankOne ℂ (φ i) (φ i)) + ε := by
  have hφ_eq (i : Fin k) : w12TupleToSpin (w i) = φ i := by
    dsimp only [w12TupleToSpin]
    simp_rw [hw i]
    have hsum := congrArg (fun T ↦ T (φ i)) (sum_spinEmbedCLM_comp_spinSliceCLM (E := R3) (q := q))
    rw [FunLike.coe_sum, Finset.sum_apply] at hsum
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using hsum
  have hfun : φ = fun i ↦ w12TupleToSpin (w i) := funext fun i ↦ (hφ_eq i).symm
  subst hfun
  have hex := exists_smooth_orthonormal_seq w hφ_orth
  let un := hex.choose
  let wn := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec
  have hu_cd := hspec.1
  have hu_cpt := hspec.2.1
  have hu_ae := hspec.2.2.1
  have hw_lim := hspec.2.2.2.1
  have horth_ev := hspec.2.2.2.2
  have hlim := tendsto_hartreeFockEnergy_projection Z hw_lim horth_ev hφ_orth
  let E0 := hartreeFockEnergy Z
    (∑ i : Fin k, rankOne ℂ (w12TupleToSpin (w i)) (w12TupleToSpin (w i)))
  have hev_lt : ∀ᶠ n in atTop,
      hartreeFockEnergy Z (∑ i : Fin k, rankOne ℂ (w12TupleToSpin (wn n i))
        (w12TupleToSpin (wn n i))) < E0 + ε :=
    hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right E0 hε))
  have hex_n := (horth_ev.and hev_lt).exists
  let n := hex_n.choose
  exact ⟨un n, fun i ↦ w12TupleToSpin (wn n i), hu_cd n, hu_cpt n,
    fun i ↦ w12TupleToSpin_ae_of_slices (hu_ae n i), hex_n.choose_spec.1,
    hex_n.choose_spec.2.le⟩

end SmoothApproximation

end PaperLib.LiebThirring

end
