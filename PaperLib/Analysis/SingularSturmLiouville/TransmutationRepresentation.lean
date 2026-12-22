module

public import PaperLib.Analysis.SingularSturmLiouville.TransmutationOperator
public import PaperLib.Analysis.SingularSturmLiouville.VolterraSturmLiouville

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transmutation Volterra Representation and Fundamental-Basis Identification

This module proves the D'Alembert–Goursat integral transmutation theorem for
`SingularSturmLiouville.transmutationOperator`: without differentiating the Goursat kernel
`transmutationKernel l q x t` in `x`, a two-variable D'Alembert integral identity and Fubini
rearrangements on characteristic triangles show that for every `q ∈ L²(0, l)` (`0 ≤ l`) and
every `f ∈ C²([-l, l]; ℂ)`, `T[f]` solves the inhomogeneous Volterra Sturm–Liouville equation
`(T[f])'' - q T[f] = T[f'']` on `[0, l]` with initial data `T[f](0) = f(0)` and
`(T[f])'(0) = f'(0)`.

Specializing `f` yields the Volterra Sturm–Liouville equations for `transmutedCos`,
`transmutedSinc`, and the transmuted monomials `transmutedMonomial`, and converting to
Savchuk–Shkalikov Carathéodory solutions identifies `transmutedCos` and `transmutedSinc`
with `fundC` and `fundS` on `[0, l]` for arbitrary real-valued potentials `q ∈ L²(0, l)`.

## Main declarations

* `SingularSturmLiouville.transmutationOperator_isVolterraSLSol`: universal D'Alembert–Goursat
  Volterra Sturm–Liouville equation for `T[f]`.
* `SingularSturmLiouville.isVolterraSLSol_transmutedCos`,
  `SingularSturmLiouville.isVolterraSLSol_transmutedSinc`,
  `SingularSturmLiouville.isVolterraSLSol_transmutedMonomial_zero`,
  `SingularSturmLiouville.isVolterraSLSol_transmutedMonomial_one`,
  `SingularSturmLiouville.isVolterraSLSol_transmutedMonomial_succ_succ`: Volterra Sturm–Liouville
  identities for `φ(ρ, x)`, `S(ρ, x)`, and `χ_j(x)`.
* `SingularSturmLiouville.transmutedCos_eq_fundC`,
  `SingularSturmLiouville.transmutedSinc_eq_fundS`: identification of `transmutedCos` and
  `transmutedSinc` with `fundC` and `fundS` for real potentials `q ∈ L²(0, l)`.

## References

* Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis, *Neumann series of
  Bessel functions in direct and inverse spherically symmetric transmission eigenvalue
  problems*, arXiv:2507.16554 (2025) (source licensed under CC BY 4.0).
-/

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal

namespace SingularSturmLiouville

public section

private lemma intervalIntegrable_complex_of_memLp {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) : IntervalIntegrable q volume 0 l := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hq.integrable one_le_two)

private lemma complex_taylor_volterra {l : ℝ} {f f' f'' : ℝ → ℂ} (hl : 0 ≤ l)
    (hf_c : ContinuousOn f (Icc (-l) l)) (hf'_c : ContinuousOn f' (Icc (-l) l))
    (hf''_c : ContinuousOn f'' (Icc (-l) l))
    (hf1 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f (f' s) (Icc (-l) l) s)
    (hf2 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f' (f'' s) (Icc (-l) l) s)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    f x = f 0 + (x : ℂ) * f' 0 + ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * f'' r := by
  let Φ (r : ℝ) : ℂ := ((x - r : ℝ) : ℂ) * f' r + f r
  have hsub : Icc 0 x ⊆ Icc (-l) l := fun r hr ↦ ⟨by linarith [hl, hr.1], hr.2.trans hx.2⟩
  have hΦ_c : ContinuousOn Φ (Icc 0 x) :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
      (hf'_c.mono hsub)).add (hf_c.mono hsub)
  have hderiv : ∀ r ∈ Ioo 0 x, HasDerivAt Φ (((x - r : ℝ) : ℂ) * f'' r) r := fun r hr ↦ by
    have hrl : r ∈ Ioo (-l) l := ⟨by linarith [hl, hr.1], hr.2.trans_le hx.2⟩
    have hnhds : Icc (-l) l ∈ 𝓝 r := Icc_mem_nhds hrl.1 hrl.2
    have h1 := (hf1 r (Ioo_subset_Icc_self hrl)).hasDerivAt hnhds
    have h2 := (hf2 r (Ioo_subset_Icc_self hrl)).hasDerivAt hnhds
    have hlin : HasDerivAt (fun s : ℝ ↦ ((x - s : ℝ) : ℂ)) (-1 : ℂ) r := by
      simpa using ((hasDerivAt_const r x).sub (hasDerivAt_id r)).ofReal_comp
    exact ((hlin.mul h2).add h1).congr_deriv (by ring)
  have hint_rhs : IntervalIntegrable (fun r ↦ ((x - r : ℝ) : ℂ) * f'' r) volume 0 x :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
      (hf''_c.mono hsub)).intervalIntegrable_of_Icc hx.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hΦ_c hderiv hint_rhs
  simp only [Φ, sub_self, Complex.ofReal_zero, zero_mul, zero_add, sub_zero] at hftc
  linear_combination -hftc

private lemma dalembert_integral_identity {l τ X η : ℝ} {f f' f'' : ℝ → ℂ}
    (hτ0 : 0 ≤ τ) (hτX : τ ≤ X) (hXl : X ≤ l) (hη : η ∈ Icc (-τ) τ)
    (hf_c : ContinuousOn f (Icc (-l) l)) (hf'_c : ContinuousOn f' (Icc (-l) l))
    (hf''_c : ContinuousOn f'' (Icc (-l) l))
    (hf1 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f (f' s) (Icc (-l) l) s)
    (hf2 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f' (f'' s) (Icc (-l) l) s) :
    (1 / 2 : ℂ) * ∫ s in (η - (X - τ))..(η + (X - τ)), f s =
      ((X - τ : ℝ) : ℂ) * f η +
        ∫ r in τ..X,
          ((X - r : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ s in (η - (r - τ))..(η + (r - τ)), f'' s) := by
  rcases hτX.eq_or_lt with rfl | hlt
  · simp
  have hll : -l ≤ l := by linarith
  have hmem_plus : ∀ r ∈ Icc τ X, η + (r - τ) ∈ Icc (-l) l := fun r hr ↦
    ⟨by linarith [hXl, hτ0, hη.1, hr.1], by linarith [hXl, hη.2, hr.2]⟩
  have hmem_minus : ∀ r ∈ Icc τ X, η - (r - τ) ∈ Icc (-l) l := fun r hr ↦
    ⟨by linarith [hXl, hη.1, hr.2], by linarith [hXl, hτ0, hη.2, hr.1]⟩
  have hf_int : IntervalIntegrable f volume (-l) l := hf_c.intervalIntegrable_of_Icc hll
  have hf''_int : IntervalIntegrable f'' volume (-l) l := hf''_c.intervalIntegrable_of_Icc hll
  let F₀ (b : ℝ) : ℂ := ∫ s in (-l)..b, f s
  let F₂ (b : ℝ) : ℂ := ∫ s in (-l)..b, f'' s
  have hF₀_c : ContinuousOn F₀ (Icc (-l) l) :=
    uIcc_of_le hll ▸ intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  have hF₂_c : ContinuousOn F₂ (Icc (-l) l) :=
    uIcc_of_le hll ▸ intervalIntegral.continuousOn_primitive_interval' hf''_int left_mem_uIcc
  have hF₀_int : ∀ a ∈ Icc (-l) l, ∀ b ∈ Icc (-l) l, ∫ s in a..b, f s = F₀ b - F₀ a :=
    fun a ha b hb ↦ (intervalIntegral.integral_interval_sub_left
      (hf_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hll ▸ hb)))
      (hf_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hll ▸ ha)))).symm
  have hF₂_int : ∀ a ∈ Icc (-l) l, ∀ b ∈ Icc (-l) l, ∫ s in a..b, f'' s = F₂ b - F₂ a :=
    fun a ha b hb ↦ (intervalIntegral.integral_interval_sub_left
      (hf''_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hll ▸ hb)))
      (hf''_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hll ▸ ha)))).symm
  let I₀ (r : ℝ) : ℂ := (1 / 2 : ℂ) * (F₀ (η + (r - τ)) - F₀ (η - (r - τ)))
  let I₁ (r : ℝ) : ℂ := (1 / 2 : ℂ) * (f (η + (r - τ)) + f (η - (r - τ)))
  let I₂ (r : ℝ) : ℂ := (1 / 2 : ℂ) * (F₂ (η + (r - τ)) - F₂ (η - (r - τ)))
  let Ψ (r : ℝ) : ℂ := ((X - r : ℝ) : ℂ) * I₁ r + I₀ r
  have hplus_c : ContinuousOn (fun r : ℝ ↦ η + (r - τ)) (Icc τ X) :=
    (continuous_const.add (continuous_id.sub continuous_const)).continuousOn
  have hminus_c : ContinuousOn (fun r : ℝ ↦ η - (r - τ)) (Icc τ X) :=
    (continuous_const.sub (continuous_id.sub continuous_const)).continuousOn
  have hI₀_c : ContinuousOn I₀ (Icc τ X) :=
    continuousOn_const.mul ((hF₀_c.comp hplus_c hmem_plus).sub (hF₀_c.comp hminus_c hmem_minus))
  have hI₁_c : ContinuousOn I₁ (Icc τ X) :=
    continuousOn_const.mul ((hf_c.comp hplus_c hmem_plus).add (hf_c.comp hminus_c hmem_minus))
  have hI₂_c : ContinuousOn I₂ (Icc τ X) :=
    continuousOn_const.mul ((hF₂_c.comp hplus_c hmem_plus).sub (hF₂_c.comp hminus_c hmem_minus))
  have hΨ_c : ContinuousOn Ψ (Icc τ X) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul
      hI₁_c).add hI₀_c
  have hI₂_eq : ∀ r ∈ Icc τ X,
      I₂ r = (1 / 2 : ℂ) * ∫ s in (η - (r - τ))..(η + (r - τ)), f'' s := fun r hr ↦ by
    rw [hF₂_int _ (hmem_minus r hr) _ (hmem_plus r hr)]
  have hderiv : ∀ r ∈ Ioo τ X, HasDerivAt Ψ (((X - r : ℝ) : ℂ) * I₂ r) r := fun r hr ↦ by
    have hplus_ioo : η + (r - τ) ∈ Ioo (-l) l :=
      ⟨by linarith [hXl, hτ0, hη.1, hr.1], by linarith [hXl, hη.2, hr.2]⟩
    have hminus_ioo : η - (r - τ) ∈ Ioo (-l) l :=
      ⟨by linarith [hXl, hη.1, hr.2], by linarith [hXl, hτ0, hη.2, hr.1]⟩
    have hlin_p : HasDerivAt (fun s : ℝ ↦ η + (s - τ)) 1 r :=
      ((hasDerivAt_id r).sub_const τ).const_add η
    have hlin_m : HasDerivAt (fun s : ℝ ↦ η - (s - τ)) (-1) r :=
      (((hasDerivAt_id r).sub_const τ).const_sub η).congr_deriv (by ring)
    have hF₀_deriv (b : ℝ) (hb : b ∈ Ioo (-l) l) : HasDerivAt F₀ (f b) b := by
      have hsub := uIcc_subset_uIcc_left (uIcc_of_le hll ▸ Ioo_subset_Icc_self hb)
      exact intervalIntegral.integral_hasDerivAt_right (hf_int.mono_set hsub)
        ((hf_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo b hb)
        (hf_c.continuousAt (Icc_mem_nhds hb.1 hb.2))
    have hI₀_d : HasDerivAt I₀ (I₁ r) r := by
      have h1 := ((hF₀_deriv _ hplus_ioo).scomp r hlin_p)
      have h2 := ((hF₀_deriv _ hminus_ioo).scomp r hlin_m)
      refine (((h1.fun_sub h2).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [I₀, Function.comp_def]; simp only [Pi.smul_apply, Complex.real_smul]
        push_cast; rfl
      · dsimp only [I₁]; simp only [Complex.real_smul]; push_cast; ring
    have hI₁_d : HasDerivAt I₁ (I₂ r) r := by
      have hp1 := (hf1 _ (Ioo_subset_Icc_self hplus_ioo)).hasDerivAt
        (Icc_mem_nhds hplus_ioo.1 hplus_ioo.2)
      have hm1 := (hf1 _ (Ioo_subset_Icc_self hminus_ioo)).hasDerivAt
        (Icc_mem_nhds hminus_ioo.1 hminus_ioo.2)
      have h1 := hp1.scomp r hlin_p
      have h2 := hm1.scomp r hlin_m
      have hsub_ab : Icc (η - (r - τ)) (η + (r - τ)) ⊆ Icc (-l) l := fun s hs ↦
        ⟨hminus_ioo.1.le.trans hs.1, hs.2.trans hplus_ioo.2.le⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (by linarith [hr.1] : η - (r - τ) ≤ η + (r - τ)) (hf'_c.mono hsub_ab)
        (fun s hs ↦ (hf2 s (hsub_ab (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds (lt_of_lt_of_le hminus_ioo.1 hs.1.le)
            (lt_of_le_of_lt hs.2.le hplus_ioo.2)))
        ((hf''_c.mono hsub_ab).intervalIntegrable_of_Icc (by linarith [hr.1]))
      refine (((h1.fun_add h2).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [I₁, Function.comp_def]; simp only [Pi.smul_apply, Complex.real_smul]
        push_cast; rfl
      · rw [hI₂_eq r (Ioo_subset_Icc_self hr), hftc]
        simp only [Complex.real_smul]; push_cast; ring
    have hlin_xr : HasDerivAt (fun s : ℝ ↦ ((X - s : ℝ) : ℂ)) (-1 : ℂ) r := by
      simpa using ((hasDerivAt_id r).const_sub X).ofReal_comp
    have hprod : HasDerivAt (fun s ↦ ((X - s : ℝ) : ℂ) * I₁ s + I₀ s)
        ((-1 : ℂ) * I₁ r + ((X - r : ℝ) : ℂ) * I₂ r + I₁ r) r :=
      (hlin_xr.mul hI₁_d).add hI₀_d
    exact hprod.congr_deriv (by ring)
  have hint_rhs : IntervalIntegrable (fun r ↦ ((X - r : ℝ) : ℂ) * I₂ r) volume τ X :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
      hI₂_c).intervalIntegrable_of_Icc hτX
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτX hΨ_c hderiv hint_rhs
  have hΨX : Ψ X = (1 / 2 : ℂ) * ∫ s in (η - (X - τ))..(η + (X - τ)), f s := by
    simp only [Ψ, sub_self, Complex.ofReal_zero, zero_mul, zero_add, I₀]
    rw [hF₀_int _ (hmem_minus X ⟨hτX, le_rfl⟩) _ (hmem_plus X ⟨hτX, le_rfl⟩)]
  have hΨτ : Ψ τ = ((X - τ : ℝ) : ℂ) * f η := by
    simp only [Ψ, I₀, I₁, sub_self, add_zero, sub_zero]; ring
  rw [hΨX, hΨτ] at hftc
  rw [show ∫ r in τ..X, ((X - r : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * ∫ s in (η - (r - τ))..(η + (r - τ)), f'' s) =
      ∫ r in τ..X, ((X - r : ℝ) : ℂ) * I₂ r from
    intervalIntegral.integral_congr fun r hr ↦ by rw [hI₂_eq r (uIcc_of_le hτX ▸ hr)]]
  linear_combination -hftc

private lemma integrable_setIndicator_const {s : Set ℝ} (hs : MeasurableSet s)
    (hfin : volume s ≠ ⊤) : Integrable (s.indicator (fun _ ↦ (1 : ℂ))) volume :=
  (integrableOn_const (hs := hfin)).integrable_indicator hs

private lemma integral_upperTri_eq_and_swap {x : ℝ} (hx : 0 ≤ x) {u v : ℝ → ℂ}
    (hu : IntervalIntegrable u volume 0 x) (hv : IntervalIntegrable v volume 0 x)
    {W : ℝ × ℝ → ℂ}
    (hW : ContinuousOn W {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ x}) :
    IntervalIntegrable (fun a ↦ u a * ∫ b in a..x, v b * W (a, b)) volume 0 x ∧
      (∫ a in (0 : ℝ)..x, u a * ∫ b in a..x, v b * W (a, b) =
        ∫ b in (0 : ℝ)..x, v b * ∫ a in (0 : ℝ)..b, u a * W (a, b)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact ⟨IntervalIntegrable.refl, by simp⟩
  have hu_int : Integrable (Set.indicator (Ioc 0 x) u) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hu)
  have hv_int : Integrable (Set.indicator (Ioc 0 x) v) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hv)
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ x}
  have hΔ_closed : IsClosed Δ :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hΔ_sub : Δ ⊆ Icc 0 x ×ˢ Icc 0 x :=
    fun p hp ↦ ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have hΔ_compact : IsCompact Δ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  obtain ⟨M, hM⟩ := hΔ_compact.exists_bound_of_continuousOn hW
  let W₀ : ℝ × ℝ → ℂ := Δ.indicator W
  have hW₀_meas : AEStronglyMeasurable W₀ (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hΔ_closed.measurableSet).2
      (hW.aestronglyMeasurable hΔ_closed.measurableSet)
  have hW₀_bd : ∀ᵐ p ∂(volume.prod volume), ‖W₀ p‖ ≤ max M 0 :=
    Eventually.of_forall fun p ↦ by
      dsimp only [W₀]
      by_cases hp : p ∈ Δ
      · rw [Set.indicator_of_mem hp]; exact (hM p hp).trans (le_max_left M 0)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact le_max_right M 0
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < x}
  have hT_open : IsOpen T :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  let Φ (p : ℝ × ℝ) : ℂ := W₀ p * (Set.indicator (Ioc 0 x) u p.1 * Set.indicator (Ioc 0 x) v p.2)
  have hΦ_int : Integrable (T.indicator Φ) (volume.prod volume) :=
    ((hu_int.mul_prod hv_int).bdd_mul hW₀_meas hW₀_bd).indicator hT_open.measurableSet
  have hslice_a : ∀ a ∈ Ioo 0 x, ∫ b, T.indicator Φ (a, b) = u a * ∫ b in a..x, v b * W (a, b) :=
    fun a ha ↦ by
      have ha_ioc : a ∈ Ioc 0 x := Ioo_subset_Ioc_self ha
      have hind : (fun b ↦ T.indicator Φ (a, b)) =
          Set.indicator (Ioo a x) (fun b ↦ u a * (v b * W (a, b))) := by
        ext b
        by_cases hb : b ∈ Ioo a x
        · have hm : (a, b) ∈ T := ⟨ha.1, hb.1, hb.2⟩
          have hmΔ : (a, b) ∈ Δ := ⟨ha.1.le, hb.1.le, hb.2.le⟩
          have hb_ioc : b ∈ Ioc 0 x := ⟨ha.1.trans hb.1, hb.2.le⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hb]
          simp only [Φ, W₀, Set.indicator_of_mem hmΔ, Set.indicator_of_mem ha_ioc,
            Set.indicator_of_mem hb_ioc]; ring
        · have hnm : (a, b) ∉ T := fun hm ↦ hb ⟨hm.2.1, hm.2.2⟩
          simp [hnm, hb]
      rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_const_mul]
  have hleft_int : IntervalIntegrable (fun a ↦ u a * ∫ b in a..x, v b * W (a, b)) volume 0 x := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 ?_
    refine (hΦ_int.integral_prod_left.integrableOn (s := Ioc 0 x)).congr_fun ?_ measurableSet_Ioc
    intro a ha
    rcases ha.2.eq_or_lt with ha_eq | hax
    · rw [ha_eq]
      have hzero : (fun b ↦ T.indicator Φ (x, b)) = 0 := by
        ext b; simp [show (x, b) ∉ T from fun hm ↦ by linarith [hm.2.1, hm.2.2]]
      dsimp only; rw [hzero]; simp
    · exact hslice_a a ⟨ha.1, hax⟩
  have hleft : (∫ p, T.indicator Φ p ∂volume.prod volume) =
      ∫ a in (0 : ℝ)..x, u a * ∫ b in a..x, v b * W (a, b) := by
    rw [integral_prod _ hΦ_int, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 x)]
    · rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hslice_a
    · intro a ha
      have hzero : (fun b ↦ T.indicator Φ (a, b)) = 0 := by
        ext b; simp [show (a, b) ∉ T from fun hm ↦ ha ⟨hm.1, hm.2.1.trans hm.2.2⟩]
      rw [hzero]; simp
  have hright : (∫ p, T.indicator Φ p ∂volume.prod volume) =
      ∫ b in (0 : ℝ)..x, v b * ∫ a in (0 : ℝ)..b, u a * W (a, b) := by
    rw [integral_prod_symm _ hΦ_int,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 x)]
    · rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun b hb ↦ ?_
      have hb_ioc : b ∈ Ioc 0 x := Ioo_subset_Ioc_self hb
      have hind : (fun a ↦ T.indicator Φ (a, b)) =
          Set.indicator (Ioo 0 b) (fun a ↦ v b * (u a * W (a, b))) := by
        ext a
        by_cases ha : a ∈ Ioo 0 b
        · have hm : (a, b) ∈ T := ⟨ha.1, ha.2, hb.2⟩
          have hmΔ : (a, b) ∈ Δ := ⟨ha.1.le, ha.2.le, hb.2.le⟩
          have ha_ioc : a ∈ Ioc 0 x := ⟨ha.1, ha.2.le.trans hb.2.le⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem ha]
          simp only [Φ, W₀, Set.indicator_of_mem hmΔ, Set.indicator_of_mem ha_ioc,
            Set.indicator_of_mem hb_ioc]; ring
        · have hnm : (a, b) ∉ T := fun hm ↦ ha ⟨hm.1, hm.2.1⟩
          simp [hnm, ha]
      rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hb.1.le, intervalIntegral.integral_const_mul]
    · intro b hb
      have hzero : (fun a ↦ T.indicator Φ (a, b)) = 0 := by
        ext a; simp [show (a, b) ∉ T from fun hm ↦ hb ⟨hm.1.trans hm.2.1, hm.2.2⟩]
      rw [hzero]; simp
  exact ⟨hleft_int, hleft.symm.trans hright⟩

private lemma integral_tri_eq {x : ℝ} (hx : 0 ≤ x) {ψ : ℝ × ℝ → ℂ}
    (hψ : Integrable (({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < x - p.1}).indicator ψ)
      (volume.prod volume)) :
    ∫ p, ({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < x - p.1}).indicator ψ p
      ∂(volume.prod volume) =
      ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), ψ (α, β) := by
  let Tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < x - p.1}
  rcases hx.eq_or_lt with rfl | hx_pos
  · have htri0 : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 0 ∧ 0 < p.2 ∧ p.2 < -p.1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by linarith [hp.1, hp.2.1]
    simp only [zero_sub]
    rw [htri0, Set.indicator_empty']
    simp
  rw [integral_prod _ hψ, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 x)]
  · rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
    have hxa : 0 ≤ x - α := by linarith [hα.2]
    have hind_β : (fun β ↦ Tri.indicator ψ (α, β)) =
        Set.indicator (Ioo 0 (x - α)) (fun β ↦ ψ (α, β)) := by
      ext β
      by_cases hβ : β ∈ Ioo 0 (x - α)
      · have hmem : (α, β) ∈ Tri := ⟨hα.1, hα.2, hβ.1, hβ.2⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hβ]
      · have hnm : (α, β) ∉ Tri := fun hm ↦ hβ ⟨hm.2.2.1, hm.2.2.2⟩
        simp [hnm, hβ]
    rw [hind_β, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxa]
  · intro α hα
    have hzero : (fun β ↦ Tri.indicator ψ (α, β)) = 0 := by
      ext β; simp [show (α, β) ∉ Tri from fun hm ↦ hα ⟨hm.1, hm.2.1⟩]
    rw [hzero]; simp

private lemma fubini_triangle_part1 {l : ℝ} (hl : 0 ≤ l) {q f : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf : ContinuousOn f (Icc (-l) l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (-x)..x, ((1 / 2 : ℂ) * ∫ τ in (0 : ℝ)..((x + t) / 2), q τ) * f t =
      ∫ τ in (0 : ℝ)..x, q τ * ((1 / 2 : ℂ) * ∫ t in (2 * τ - x)..x, f t) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  have hq_int : Integrable (Set.indicator (Ioc 0 x) q) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
        ((intervalIntegrable_complex_of_memLp hl hq).mono_set
          (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx))))
  have hf_int : Integrable (Set.indicator (Icc (-x) x) f) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((hf.mono (Icc_subset_Icc (by linarith [hx.2]) hx.2)).integrableOn_Icc)
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | -x < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < (x + p.1) / 2}
  have hR_open : IsOpen R := by
    dsimp only [R]
    simp only [Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (x + p.1) / 2))))
  let G (p : ℝ × ℝ) : ℂ := Set.indicator (Icc (-x) x) f p.1 * Set.indicator (Ioc 0 x) q p.2
  have hG_int : Integrable (R.indicator G) (volume.prod volume) :=
    (hf_int.mul_prod hq_int).indicator hR_open.measurableSet
  have hleft : (∫ p, R.indicator G p ∂volume.prod volume) =
      ∫ t in (-x)..x, (∫ τ in (0 : ℝ)..((x + t) / 2), q τ) * f t := by
    rw [integral_prod _ hG_int,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-x) x)]
    · rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxt1 : 0 ≤ (x + t) / 2 := by linarith [ht.1]
      have htx : t ∈ Icc (-x) x := ⟨ht.1.le, ht.2.le⟩
      have hind : (fun τ ↦ R.indicator G (t, τ)) =
          Set.indicator (Ioo 0 ((x + t) / 2)) (fun τ ↦ f t * q τ) := by
        ext τ
        by_cases hτ : τ ∈ Ioo 0 ((x + t) / 2)
        · have hm : (t, τ) ∈ R := ⟨ht.1, ht.2, hτ.1, hτ.2⟩
          have hτx : τ ∈ Ioc 0 x := ⟨hτ.1, by linarith [hτ.2, ht.2]⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hτ]
          simp [G, Set.indicator_of_mem htx, Set.indicator_of_mem hτx]
        · have hnm : (t, τ) ∉ R := fun hm ↦ hτ ⟨hm.2.2.1, hm.2.2.2⟩
          simp [hnm, hτ]
      rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hxt1, intervalIntegral.integral_const_mul, mul_comm]
    · intro t ht
      have hzero : (fun τ ↦ R.indicator G (t, τ)) = 0 := by
        ext τ; simp [show (t, τ) ∉ R from fun hm ↦ ht ⟨hm.1, hm.2.1⟩]
      rw [hzero]; simp
  have hright : (∫ p, R.indicator G p ∂volume.prod volume) =
      ∫ τ in (0 : ℝ)..x, q τ * ∫ t in (2 * τ - x)..x, f t := by
    rw [integral_prod_symm _ hG_int,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 x)]
    · rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτ_ioc : τ ∈ Ioc 0 x := Ioo_subset_Ioc_self hτ
      have hlo : 2 * τ - x ≤ x := by linarith [hτ.2]
      have hind : (fun t ↦ R.indicator G (t, τ)) =
          Set.indicator (Ioo (2 * τ - x) x) (fun t ↦ f t * q τ) := by
        ext t
        by_cases ht : t ∈ Ioo (2 * τ - x) x
        · have hm : (t, τ) ∈ R := ⟨by linarith [hτ.1, ht.1], ht.2, hτ.1, by linarith [ht.1]⟩
          have htx : t ∈ Icc (-x) x := ⟨by linarith [hτ.1, ht.1], ht.2.le⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
          simp [G, Set.indicator_of_mem htx, Set.indicator_of_mem hτ_ioc]
        · have hnm : (t, τ) ∉ R := fun hm ↦ ht ⟨by linarith [hm.2.2.2], hm.2.1⟩
          simp [hnm, ht]
      rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlo, intervalIntegral.integral_mul_const, mul_comm]
    · intro τ hτ
      have hzero : (fun t ↦ R.indicator G (t, τ)) = 0 := by
        ext t; simp [show (t, τ) ∉ R from fun hm ↦ hτ ⟨hm.2.2.1, by linarith [hm.2.1, hm.2.2.2]⟩]
      rw [hzero]; simp
  have hcm := congrArg ((1 / 2 : ℂ) * ·) (hleft.symm.trans hright)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul] at hcm
  calc ∫ t in (-x)..x, ((1 / 2 : ℂ) * ∫ τ in (0 : ℝ)..((x + t) / 2), q τ) * f t
      = ∫ t in (-x)..x, (1 / 2 : ℂ) * ((∫ τ in (0 : ℝ)..((x + t) / 2), q τ) * f t) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
    _ = ∫ τ in (0 : ℝ)..x, (1 / 2 : ℂ) * (q τ * ∫ t in (2 * τ - x)..x, f t) := hcm
    _ = ∫ τ in (0 : ℝ)..x, q τ * ((1 / 2 : ℂ) * ∫ t in (2 * τ - x)..x, f t) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma fubini_triangle_part1_swap {l : ℝ} (hl : 0 ≤ l) {q f'' : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf'' : ContinuousOn f'' (Icc (-l) l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    IntervalIntegrable (fun τ ↦ q τ *
        ∫ r in τ..x, ((x - r : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ s in (2 * τ - r)..r, f'' s))
      volume 0 x ∧
      (∫ τ in (0 : ℝ)..x, q τ *
          ∫ r in τ..x, ((x - r : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ s in (2 * τ - r)..r, f'' s) =
        ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) *
          ∫ τ in (0 : ℝ)..r, q τ * ((1 / 2 : ℂ) * ∫ s in (2 * τ - r)..r, f'' s)) := by
  have hq_x : IntervalIntegrable q volume 0 x :=
    (intervalIntegrable_complex_of_memLp hl hq).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx))
  have hf''_full : Integrable (Set.indicator (Icc (-l) l) f'') volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hf''.integrableOn_Icc
  let F'' (u : ℝ) : ℂ := ∫ s in (-l)..u, Set.indicator (Icc (-l) l) f'' s
  have hF''_c : Continuous F'' :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hf''_full.intervalIntegrable) (-l)
  let W (p : ℝ × ℝ) : ℂ := ((x - p.2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * (F'' p.2 - F'' (2 * p.1 - p.2)))
  have hW_c : ContinuousOn W {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ x} :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
      (continuous_const.mul ((hF''_c.comp continuous_snd).sub
        (hF''_c.comp ((continuous_const.mul continuous_fst).sub continuous_snd))))).continuousOn
  have hW_eq : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ x →
      W p = ((x - p.2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ s in (2 * p.1 - p.2)..p.2, f'' s) := by
    intro p h1 h2 h3
    dsimp only [W]
    congr 2
    have hm1 : 2 * p.1 - p.2 ∈ Icc (-l) l := ⟨by linarith [hx.2], by linarith [hx.2]⟩
    have hm2 : p.2 ∈ Icc (-l) l := ⟨by linarith [hl], h3.trans hx.2⟩
    have hint_diff : ∫ s in (2 * p.1 - p.2)..p.2, Set.indicator (Icc (-l) l) f'' s =
        F'' p.2 - F'' (2 * p.1 - p.2) :=
      (intervalIntegral.integral_interval_sub_left hf''_full.intervalIntegrable
        hf''_full.intervalIntegrable).symm
    rw [← hint_diff]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith : 2 * p.1 - p.2 ≤ p.2)] at hs
    have hs_mem : s ∈ Icc (-l) l := ⟨hm1.1.trans hs.1, hs.2.trans hm2.2⟩
    exact Set.indicator_of_mem hs_mem f''
  obtain ⟨hInt, hEq⟩ := integral_upperTri_eq_and_swap hx.1 hq_x
    (v := fun _ : ℝ ↦ (1 : ℂ)) intervalIntegrable_const hW_c
  have hInt' : IntervalIntegrable (fun τ ↦ q τ *
      ∫ r in τ..x, ((x - r : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ s in (2 * τ - r)..r, f'' s))
      volume 0 x := by
    refine hInt.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    rw [uIoc_of_le hx.1] at hτ
    dsimp only
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hτ.2] at hr
    rw [one_mul, hW_eq (τ, r) hτ.1.le hr.1 hr.2]
  refine ⟨hInt', ?_⟩
  have hL : ∫ τ in (0 : ℝ)..x, q τ * ∫ r in τ..x, (1 : ℂ) * W (τ, r) =
      ∫ τ in (0 : ℝ)..x, q τ *
        ∫ r in τ..x, ((x - r : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ s in (2 * τ - r)..r, f'' s) := by
    refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
    rw [uIoo_of_le hx.1] at hτ
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hτ.2.le] at hr
    rw [one_mul, hW_eq (τ, r) hτ.1.le hr.1 hr.2]
  have hR : ∫ r in (0 : ℝ)..x, (1 : ℂ) * ∫ τ in (0 : ℝ)..r, q τ * W (τ, r) =
      ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) *
        ∫ τ in (0 : ℝ)..r, q τ * ((1 / 2 : ℂ) * ∫ s in (2 * τ - r)..r, f'' s) := by
    refine intervalIntegral.integral_congr_uIoo fun r hr ↦ ?_
    rw [uIoo_of_le hx.1] at hr
    rw [one_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1.le] at hτ
    rw [hW_eq (τ, r) hτ.1 hτ.2 hr.2.le]; ring
  exact hL.symm.trans (hEq.trans hR)

private lemma integrableOn_goursat_mul {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ Set.indicator (Ioc 0 l) q (p.1 + p.2) * transmutationGoursat l q p.1 p.2)
      (Ioc 0 l ×ˢ Ioc 0 l) (volume.prod volume) := by
  let q₀ : ℝ → ℂ := Set.indicator (Ioc 0 l) q
  let H : ℝ × ℝ → ℂ := fun p ↦ transmutationGoursat l q p.1 p.2
  have hq₀ : Integrable q₀ volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp
        (intervalIntegrable_complex_of_memLp hl hq))
  have hH_c : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l) := continuousOn_transmutationGoursat hl hq
  have hq_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2)) (volume.prod volume) :=
    hq₀.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add (μ := volume) (ν := volume))
  have hq_meas_res : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2))
      ((volume.restrict (Ioc 0 l)).prod (volume.restrict (Ioc 0 l))) := by
    rw [Measure.prod_restrict]; exact hq_meas.mono_measure Measure.restrict_le_self
  have hq_prod_int : Integrable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2))
      ((volume.restrict (Ioc 0 l)).prod (volume.restrict (Ioc 0 l))) := by
    refine (integrable_prod_iff' hq_meas_res).2 ⟨Eventually.of_forall fun β ↦
      (Integrable.comp_add_right hq₀ β).restrict, ?_⟩
    refine Integrable.of_bound hq_meas_res.norm.prod_swap.integral_prod_right'
      (∫ s, ‖q₀ s‖) (Eventually.of_forall fun β ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
    calc ∫ α in Ioc 0 l, ‖q₀ (α + β)‖
        ≤ ∫ α, ‖q₀ (α + β)‖ :=
          setIntegral_le_integral (Integrable.comp_add_right hq₀.norm β)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ = ∫ s, ‖q₀ s‖ := integral_add_right_eq_self (fun s ↦ ‖q₀ s‖) β
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_c
  have hH_meas : AEStronglyMeasurable H
      ((volume.restrict (Ioc 0 l)).prod (volume.restrict (Ioc 0 l))) := by
    rw [Measure.prod_restrict]
    exact (hH_c.mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine (hq_prod_int.norm.const_mul (max M₀ 0)).mono' (hq_meas_res.mul hH_meas) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  rw [norm_mul, mul_comm (max M₀ 0)]
  exact mul_le_mul_of_nonneg_left
    ((hM₀ p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left M₀ 0))
    (norm_nonneg _)

private lemma fubini_goursat_part2_swap {l : ℝ} (hl : 0 ≤ l) {q f : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf : ContinuousOn f (Icc (-l) l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (-x)..x, (∫ α in (0 : ℝ)..((x + t) / 2), ∫ β in (0 : ℝ)..((x - t) / 2),
        Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β) * f t =
      ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α),
        (Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β) *
          ∫ t in (2 * α - x)..(x - 2 * β), f t := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  let G (p : ℝ × ℝ) : ℂ :=
    Set.indicator (Ioc 0 l) q (p.1 + p.2) * transmutationGoursat l q p.1 p.2
  have hG_on : IntegrableOn G (Ioc 0 l ×ˢ Ioc 0 l) (volume.prod volume) :=
    integrableOn_goursat_mul hl hq
  let G₀ : ℝ × ℝ → ℂ := (Ioc 0 l ×ˢ Ioc 0 l).indicator G
  have hG₀_int : Integrable G₀ (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).2 hG_on
  have hf_int : Integrable (Set.indicator (Icc (-x) x) f) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((hf.mono (Icc_subset_Icc (by linarith [hx.2]) hx.2)).integrableOn_Icc)
  let U : Set (ℝ × (ℝ × ℝ)) :=
    {p : ℝ × (ℝ × ℝ) | -x < p.1 ∧ p.1 < x ∧ 0 < p.2.1 ∧ p.2.1 < (x + p.1) / 2 ∧
      0 < p.2.2 ∧ p.2.2 < (x - p.1) / 2}
  have hU_open : IsOpen U := by
    dsimp only [U]
    simp only [Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
          ((isOpen_lt (continuous_fst.comp continuous_snd)
              (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) ↦ (x + p.1) / 2)).inter
            ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
              (isOpen_lt (continuous_snd.comp continuous_snd)
                (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) ↦ (x - p.1) / 2))))))
  let Φ (p : ℝ × (ℝ × ℝ)) : ℂ := Set.indicator (Icc (-x) x) f p.1 * G₀ p.2
  have hΦ_int : Integrable (U.indicator Φ) (volume.prod (volume.prod volume)) :=
    (hf_int.mul_prod hG₀_int).indicator hU_open.measurableSet
  have hleft : (∫ p, U.indicator Φ p ∂volume.prod (volume.prod volume)) =
      ∫ t in (-x)..x, (∫ α in (0 : ℝ)..((x + t) / 2), ∫ β in (0 : ℝ)..((x - t) / 2),
        G (α, β)) * f t := by
    rw [integral_prod _ hΦ_int,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-x) x)]
    · rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxt1 : 0 ≤ (x + t) / 2 := by linarith [ht.1]
      have hxt2 : 0 ≤ (x - t) / 2 := by linarith [ht.2]
      have htx : t ∈ Icc (-x) x := ⟨ht.1.le, ht.2.le⟩
      let S_t : Set (ℝ × ℝ) := Ioo 0 ((x + t) / 2) ×ˢ Ioo 0 ((x - t) / 2)
      have hS_sub : S_t ⊆ Ioc 0 l ×ˢ Ioc 0 l := fun p hp ↦
        ⟨⟨hp.1.1, by linarith [hp.1.2, ht.2, hx.2]⟩, ⟨hp.2.1, by linarith [hp.2.2, ht.1, hx.2]⟩⟩
      have hS_int : Integrable (S_t.indicator G) (volume.prod volume) :=
        (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).2
          (hG_on.mono_set hS_sub)
      have hind_t : (fun p ↦ U.indicator Φ (t, p)) = fun p ↦ f t * S_t.indicator G p := by
        ext p
        by_cases hp : p ∈ S_t
        · have hm : (t, p) ∈ U := ⟨ht.1, ht.2, hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hp]
          simp [Φ, G₀, Set.indicator_of_mem htx, Set.indicator_of_mem (hS_sub hp)]
        · have hnm : (t, p) ∉ U := by
            rintro ⟨_, _, h1, h2, h3, h4⟩
            exact hp ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          simp [hnm, hp]
      rw [hind_t, integral_const_mul, integral_prod _ hS_int,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 ((x + t) / 2))]
      · rw [intervalIntegral.integral_of_le hxt1, integral_Ioc_eq_integral_Ioo, mul_comm]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
        have hind_β : (fun β ↦ S_t.indicator G (α, β)) =
            Set.indicator (Ioo 0 ((x - t) / 2)) (fun β ↦ G (α, β)) := by
          ext β
          by_cases hβ : β ∈ Ioo 0 ((x - t) / 2)
          · have hmem : (α, β) ∈ S_t := ⟨hα, hβ⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hβ]
          · simp [show (α, β) ∉ S_t from fun hm ↦ hβ hm.2, hβ]
        rw [hind_β, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hxt2,
          integral_Ioc_eq_integral_Ioo]
      · intro α hα
        have hzero : (fun β ↦ S_t.indicator G (α, β)) = 0 := by
          ext β; simp [show (α, β) ∉ S_t from fun hm ↦ hα hm.1]
        rw [hzero]; simp
    · intro t ht
      have hzero : (fun p ↦ U.indicator Φ (t, p)) = 0 := by
        ext p; simp [show (t, p) ∉ U from fun hm ↦ ht ⟨hm.1, hm.2.1⟩]
      rw [hzero]; simp
  let Tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < x - p.1}
  have hTri_sub : Tri ⊆ Ioc 0 l ×ˢ Ioc 0 l := fun p hp ↦
    ⟨⟨hp.1, hp.2.1.le.trans hx.2⟩, ⟨hp.2.2.1, by linarith [hp.1, hp.2.2.2, hx.2]⟩⟩
  let ψ (p : ℝ × ℝ) : ℂ := G p * ∫ t in (2 * p.1 - x)..(x - 2 * p.2), f t
  have hinner : (fun p : ℝ × ℝ ↦ ∫ t, U.indicator Φ (t, p)) = Tri.indicator ψ := by
    ext p
    by_cases hp : p ∈ Tri
    · have hlo : 2 * p.1 - x ≤ x - 2 * p.2 := by linarith [hp.2.2.2]
      have hind_t : (fun t ↦ U.indicator Φ (t, p)) =
          Set.indicator (Ioo (2 * p.1 - x) (x - 2 * p.2)) (fun t ↦ f t * G p) := by
        ext t
        by_cases ht : t ∈ Ioo (2 * p.1 - x) (x - 2 * p.2)
        · have hm : (t, p) ∈ U := ⟨by linarith [hp.1, ht.1], by linarith [hp.2.2.1, ht.2],
            hp.1, by linarith [ht.1], hp.2.2.1, by linarith [ht.2]⟩
          have htx : t ∈ Icc (-x) x := ⟨by linarith [hp.1, ht.1], by linarith [hp.2.2.1, ht.2]⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
          simp [Φ, G₀, Set.indicator_of_mem htx, Set.indicator_of_mem (hTri_sub hp)]
        · have hnm : (t, p) ∉ U := by
            rintro ⟨_, _, _, h4, _, h6⟩
            exact ht ⟨by linarith, by linarith⟩
          simp [hnm, ht]
      rw [Set.indicator_of_mem hp, hind_t, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo,
        intervalIntegral.integral_mul_const]
      dsimp only [ψ]; ring
    · rw [Set.indicator_of_notMem hp]
      have hzero : (fun t ↦ U.indicator Φ (t, p)) = 0 := by
        ext t
        have hnm : (t, p) ∉ U := by
          rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact hp ⟨h3, by linarith, h5, by linarith⟩
        simp [hnm]
      rw [hzero]; simp
  have hTri_int : Integrable (Tri.indicator ψ) (volume.prod volume) := by
    rw [← hinner]; exact hΦ_int.integral_prod_right
  have hright : (∫ p, U.indicator Φ p ∂volume.prod (volume.prod volume)) =
      ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), ψ (α, β) := by
    rw [integral_prod_symm _ hΦ_int, hinner, integral_tri_eq hx.1 hTri_int]
  exact hleft.symm.trans hright

private lemma fubini_goursat_part2_first {l : ℝ} (hl : 0 ≤ l) {q f : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf : ContinuousOn f (Icc (-l) l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    2 * ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α),
        (Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β) *
          (((x - (α + β) : ℝ) : ℂ) * f (α - β)) =
      ∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) *
        (q τ * ∫ η in (-τ)..τ, transmutationKernel l q τ η * f η) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  let q₀ : ℝ → ℂ := Set.indicator (Ioc 0 l) q
  have hshift_α : ∀ α ∈ Ioo 0 x,
      ∫ β in (0 : ℝ)..(x - α), (q₀ (α + β) * transmutationGoursat l q α β) *
          (((x - (α + β) : ℝ) : ℂ) * f (α - β)) =
        ∫ τ in α..x, q τ *
          (transmutationGoursat l q α (τ - α) * (((x - τ : ℝ) : ℂ) * f (2 * α - τ))) := by
    intro α hα
    let g (τ : ℝ) : ℂ :=
      q₀ τ * transmutationGoursat l q α (τ - α) * (((x - τ : ℝ) : ℂ) * f (2 * α - τ))
    have hcomp := intervalIntegral.integral_comp_add_left (f := g) α (a := 0) (b := x - α)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [show (fun β ↦ (q₀ (α + β) * transmutationGoursat l q α β) *
          (((x - (α + β) : ℝ) : ℂ) * f (α - β))) = fun β ↦ g (α + β) by
        ext β; simp only [g]; ring_nf, hcomp]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with τ hτ
    rw [uIoc_of_le hα.2.le] at hτ
    have hτl : τ ∈ Ioc 0 l := ⟨hα.1.trans hτ.1, hτ.2.trans hx.2⟩
    dsimp only [g, q₀]
    rw [Set.indicator_of_mem hτl]; ring
  rw [intervalIntegral.integral_congr_uIoo (fun α hα ↦ hshift_α α (uIoo_of_le hx.1 ▸ hα))]
  let W (p : ℝ × ℝ) : ℂ :=
    transmutationGoursat l q p.1 (p.2 - p.1) * (((x - p.2 : ℝ) : ℂ) * f (2 * p.1 - p.2))
  have hW_c : ContinuousOn W {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ x} := by
    refine ((continuousOn_transmutationGoursat hl hq).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1)).continuousOn ?_).mul
      (((Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ x - p.2)).continuousOn).mul
        (hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * p.1 - p.2).continuousOn ?_))
    · intro p hp
      exact ⟨⟨hp.1, (hp.2.1.trans hp.2.2).trans hx.2⟩,
        ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2, hx.2]⟩⟩
    · intro p hp
      exact ⟨by linarith [hp.1, hp.2.1, hp.2.2, hx.2], by linarith [hp.1, hp.2.1, hp.2.2, hx.2]⟩
  have hq_x : IntervalIntegrable q volume 0 x :=
    (intervalIntegrable_complex_of_memLp hl hq).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx))
  have hEq := (integral_upperTri_eq_and_swap hx.1 (u := fun _ : ℝ ↦ (1 : ℂ))
    intervalIntegrable_const hq_x hW_c).2
  have hL : ∫ α in (0 : ℝ)..x, (1 : ℂ) * ∫ τ in α..x, q τ * W (α, τ) =
      ∫ α in (0 : ℝ)..x, ∫ τ in α..x,
        q τ * (transmutationGoursat l q α (τ - α) * (((x - τ : ℝ) : ℂ) * f (2 * α - τ))) := by
    refine intervalIntegral.integral_congr fun α _ ↦ by simp [W]
  have hR : ∫ τ in (0 : ℝ)..x, q τ * ∫ α in (0 : ℝ)..τ, (1 : ℂ) * W (α, τ) =
      ∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) * (q τ *
        ∫ α in (0 : ℝ)..τ, transmutationGoursat l q α (τ - α) * f (2 * α - τ)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [show (fun α ↦ (1 : ℂ) * W (α, τ)) =
        fun α ↦ ((x - τ : ℝ) : ℂ) * (transmutationGoursat l q α (τ - α) * f (2 * α - τ)) by
      ext α; simp only [W]; ring,
      intervalIntegral.integral_const_mul]
    ring
  rw [← hL, hEq, hR, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
  rw [uIoo_of_le hx.1] at hτ
  let g (α : ℝ) : ℂ := transmutationGoursat l q α (τ - α) * f (2 * α - τ)
  have hcomp := intervalIntegral.integral_comp_add_div
    (f := g) two_ne_zero (τ / 2) (a := -τ) (b := τ)
  simp only [show τ / 2 + -τ / 2 = (0 : ℝ) by ring, show τ / 2 + τ / 2 = τ by ring,
    Complex.real_smul] at hcomp
  have hsub_eq : (fun η : ℝ ↦ transmutationKernel l q τ η * f η) = fun η ↦ g (τ / 2 + η / 2) := by
    ext η; simp only [g, transmutationKernel_apply, show (τ + η) / 2 = τ / 2 + η / 2 by ring,
      show (τ - η) / 2 = τ - (τ / 2 + η / 2) by ring, show 2 * (τ / 2 + η / 2) - τ = η by ring]
  rw [hsub_eq, hcomp]
  push_cast; ring

private lemma fubini_goursat_part2_second {l : ℝ} (hl : 0 ≤ l) {q f'' : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (hf'' : ContinuousOn f'' (Icc (-l) l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    Integrable (({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < x - p.1}).indicator
      (fun p ↦ (Set.indicator (Ioc 0 l) q (p.1 + p.2) * transmutationGoursat l q p.1 p.2) *
        ∫ r in (p.1 + p.2)..x, ((x - r : ℝ) : ℂ) * ∫ s in (2 * p.1 - r)..(r - 2 * p.2), f'' s))
      (volume.prod volume) ∧
    (∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α),
        (Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β) *
          ∫ r in (α + β)..x, ((x - r : ℝ) : ℂ) * ∫ s in (2 * α - r)..(r - 2 * β), f'' s =
      ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) *
        ∫ α in (0 : ℝ)..r, ∫ β in (0 : ℝ)..(r - α),
          (Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β) *
            ∫ s in (2 * α - r)..(r - 2 * β), f'' s) := by
  let Tri (u : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < u ∧ 0 < p.2 ∧ p.2 < u - p.1}
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · have htri0 : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 0 ∧ 0 < p.2 ∧ p.2 < -p.1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by linarith [hp.1, hp.2.1]
    simp only [zero_sub, intervalIntegral.integral_same]
    rw [htri0, Set.indicator_empty']
    exact ⟨integrable_zero _ _ _, by simp⟩
  let G (p : ℝ × ℝ) : ℂ :=
    Set.indicator (Ioc 0 l) q (p.1 + p.2) * transmutationGoursat l q p.1 p.2
  have hG_on : IntegrableOn G (Ioc 0 l ×ˢ Ioc 0 l) (volume.prod volume) :=
    integrableOn_goursat_mul hl hq
  let G₀ : ℝ × ℝ → ℂ := (Ioc 0 l ×ˢ Ioc 0 l).indicator G
  have hG₀_int : Integrable G₀ (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).2 hG_on
  have hw_int : Integrable (Set.indicator (Ioc 0 x) (fun _ : ℝ ↦ (1 : ℂ))) volume :=
    integrable_setIndicator_const measurableSet_Ioc
      (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top.ne)
  have hf''_full : Integrable (Set.indicator (Icc (-l) l) f'') volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hf''.integrableOn_Icc
  let F'' (u : ℝ) : ℂ := ∫ s in (-l)..u, Set.indicator (Icc (-l) l) f'' s
  have hF''_c : Continuous F'' :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hf''_full.intervalIntegrable) (-l)
  let B (q : (ℝ × ℝ) × ℝ) : ℂ :=
    ((x - q.2 : ℝ) : ℂ) * (F'' (q.2 - 2 * q.1.2) - F'' (2 * q.1.1 - q.2))
  have hB_c : Continuous B :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
      ((hF''_c.comp (continuous_snd.sub
          (continuous_const.mul (continuous_snd.comp continuous_fst)))).sub
        (hF''_c.comp ((continuous_const.mul
          (continuous_fst.comp continuous_fst)).sub continuous_snd)))
  let Kset : Set ((ℝ × ℝ) × ℝ) := (Icc 0 x ×ˢ Icc 0 x) ×ˢ Icc 0 x
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn
      hB_c.continuousOn
  let B₀ : (ℝ × ℝ) × ℝ → ℂ := Kset.indicator B
  have hB₀_meas : AEStronglyMeasurable B₀ ((volume.prod volume).prod volume) :=
    hB_c.aestronglyMeasurable.indicator
      ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc)
  have hB₀_bd : ∀ᵐ q ∂((volume.prod volume).prod volume), ‖B₀ q‖ ≤ max M 0 :=
    Eventually.of_forall fun q ↦ by
      dsimp only [B₀]
      by_cases hq' : q ∈ Kset
      · rw [Set.indicator_of_mem hq']; exact (hM q hq').trans (le_max_left M 0)
      · rw [Set.indicator_of_notMem hq', norm_zero]; exact le_max_right M 0
  let U : Set ((ℝ × ℝ) × ℝ) :=
    {q : (ℝ × ℝ) × ℝ | 0 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.1 + q.1.2 < q.2 ∧ q.2 < x}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ))
        (continuous_fst.comp continuous_fst)).inter
      ((isOpen_lt (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ))
          (continuous_snd.comp continuous_fst)).inter
        ((isOpen_lt ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst))
          continuous_snd).inter
          (isOpen_lt continuous_snd (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ x))))
  let Φ (q : (ℝ × ℝ) × ℝ) : ℂ := B₀ q * (G₀ q.1 * Set.indicator (Ioc 0 x) 1 q.2)
  have hΦ_int : Integrable (U.indicator Φ) ((volume.prod volume).prod volume) :=
    ((hG₀_int.mul_prod hw_int).bdd_mul hB₀_meas hB₀_bd).indicator hU_open.measurableSet
  have hB_eq : ∀ q ∈ U, B q =
      ((x - q.2 : ℝ) : ℂ) * ∫ s in (2 * q.1.1 - q.2)..(q.2 - 2 * q.1.2), f'' s := fun q hq' ↦ by
    dsimp only [B]
    congr 1
    have hlo : 2 * q.1.1 - q.2 ≤ q.2 - 2 * q.1.2 := by linarith [hq'.2.2.1]
    have h1 : 2 * q.1.1 - q.2 ∈ Icc (-l) l :=
      ⟨by linarith [hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2, hx.2],
        by linarith [hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2, hx.2]⟩
    have h2 : q.2 - 2 * q.1.2 ∈ Icc (-l) l :=
      ⟨by linarith [hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2, hx.2],
        by linarith [hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2, hx.2]⟩
    have hint_diff : ∫ s in (2 * q.1.1 - q.2)..(q.2 - 2 * q.1.2),
          Set.indicator (Icc (-l) l) f'' s = F'' (q.2 - 2 * q.1.2) - F'' (2 * q.1.1 - q.2) :=
      (intervalIntegral.integral_interval_sub_left hf''_full.intervalIntegrable
        hf''_full.intervalIntegrable).symm
    rw [← hint_diff]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hlo] at hs
    have hs_mem : s ∈ Icc (-l) l := ⟨h1.1.trans hs.1, hs.2.trans h2.2⟩
    exact Set.indicator_of_mem hs_mem f''
  have hTri_open (u : ℝ) : IsOpen (Tri u) := by
    dsimp only [Tri]
    simp only [Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd (by fun_prop : Continuous fun p : ℝ × ℝ ↦ u - p.1))))
  have hTri_sub (u : ℝ) (hu : u ≤ l) : Tri u ⊆ Ioc 0 l ×ˢ Ioc 0 l := fun p hp ↦
    ⟨⟨hp.1, hp.2.1.le.trans hu⟩, ⟨hp.2.2.1, by linarith [hp.1, hp.2.2.2, hu]⟩⟩
  let ψ (p : ℝ × ℝ) : ℂ := G p * ∫ r in (p.1 + p.2)..x,
    ((x - r : ℝ) : ℂ) * ∫ s in (2 * p.1 - r)..(r - 2 * p.2), f'' s
  have houter : (fun p : ℝ × ℝ ↦ ∫ r, U.indicator Φ (p, r)) = (Tri x).indicator ψ := by
    ext p
    by_cases hp : p ∈ Tri x
    · have hp_ab : p.1 + p.2 ≤ x := by linarith [hp.2.2.2]
      have hind_r : (fun r ↦ U.indicator Φ (p, r)) = Set.indicator (Ioo (p.1 + p.2) x)
          (fun r ↦ G p * (((x - r : ℝ) : ℂ) * ∫ s in (2 * p.1 - r)..(r - 2 * p.2), f'' s)) := by
        ext r
        by_cases hr : r ∈ Ioo (p.1 + p.2) x
        · have hm : (p, r) ∈ U := ⟨hp.1, hp.2.2.1, hr.1, hr.2⟩
          have hmK : (p, r) ∈ Kset :=
            ⟨⟨⟨hp.1.le, hp.2.1.le⟩, ⟨hp.2.2.1.le, by linarith [hp.1, hp.2.2.2]⟩⟩,
              ⟨by linarith [hp.1, hp.2.2.1, hr.1], hr.2.le⟩⟩
          have hr_ioc : r ∈ Ioc 0 x := ⟨by linarith [hp.1, hp.2.2.1, hr.1], hr.2.le⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hr]
          simp only [Φ, B₀, G₀, Set.indicator_of_mem hmK, Set.indicator_of_mem (hTri_sub x hx.2 hp),
            Set.indicator_of_mem hr_ioc, Pi.one_apply, mul_one]
          rw [hB_eq (p, r) hm]; ring
        · simp [show (p, r) ∉ U from fun hm ↦ hr ⟨hm.2.2.1, hm.2.2.2⟩, hr]
      rw [Set.indicator_of_mem hp, hind_r, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp_ab,
        intervalIntegral.integral_const_mul]
    · rw [Set.indicator_of_notMem hp]
      have hzero : (fun r ↦ U.indicator Φ (p, r)) = 0 := by
        ext r; simp [show (p, r) ∉ U from fun hm ↦ hp
          ⟨hm.1, by linarith [hm.2.1, hm.2.2.1, hm.2.2.2], hm.2.1,
            by linarith [hm.2.2.1, hm.2.2.2]⟩]
      rw [hzero]; simp
  have hTri_int : Integrable ((Tri x).indicator ψ) (volume.prod volume) := by
    rw [← houter]; exact hΦ_int.integral_prod_left
  have hleft : (∫ q, U.indicator Φ q ∂(volume.prod volume).prod volume) =
      ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), ψ (α, β) := by
    rw [integral_prod _ hΦ_int, houter, integral_tri_eq hx.1 hTri_int]
  have hright : (∫ q, U.indicator Φ q ∂(volume.prod volume).prod volume) =
      ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * ∫ α in (0 : ℝ)..r, ∫ β in (0 : ℝ)..(r - α),
        G (α, β) * ∫ s in (2 * α - r)..(r - 2 * β), f'' s := by
    rw [integral_prod_symm _ hΦ_int,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 x)]
    · rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hr_ioc : r ∈ Ioc 0 x := Ioo_subset_Ioc_self hr
      have hr_le_l : r ≤ l := hr.2.le.trans hx.2
      let ξ (p : ℝ × ℝ) : ℂ :=
        ((x - r : ℝ) : ℂ) * (G p * ∫ s in (2 * p.1 - r)..(r - 2 * p.2), f'' s)
      have hind_p : (fun p ↦ U.indicator Φ (p, r)) = (Tri r).indicator ξ := by
        ext p
        by_cases hp : p ∈ Tri r
        · have hm : (p, r) ∈ U := ⟨hp.1, hp.2.2.1, by linarith [hp.2.2.2], hr.2⟩
          have hmK : (p, r) ∈ Kset :=
            ⟨⟨⟨hp.1.le, hp.2.1.le.trans hr.2.le⟩,
                ⟨hp.2.2.1.le, by linarith [hp.1, hp.2.2.2, hr.2]⟩⟩, Ioo_subset_Icc_self hr⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hp]
          simp only [Φ, B₀, G₀, Set.indicator_of_mem hmK,
            Set.indicator_of_mem (hTri_sub r hr_le_l hp), Set.indicator_of_mem hr_ioc,
            Pi.one_apply, mul_one]
          rw [hB_eq (p, r) hm]; dsimp only [ξ]; ring
        · rw [Set.indicator_of_notMem hp]
          simp [show (p, r) ∉ U from fun hm ↦
            hp ⟨hm.1, by linarith [hm.2.1, hm.2.2.1], hm.2.1, by linarith [hm.2.2.1]⟩]
      have hTri_r_int : Integrable ((Tri r).indicator ξ) (volume.prod volume) := by
        let Br (p : ℝ × ℝ) : ℂ := B (p, r)
        have hBr_meas : AEStronglyMeasurable ((Icc 0 x ×ˢ Icc 0 x).indicator Br)
            (volume.prod volume) :=
          (hB_c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.indicator
            (measurableSet_Icc.prod measurableSet_Icc)
        have hBr_bd : ∀ᵐ p ∂(volume.prod volume),
            ‖(Icc 0 x ×ˢ Icc 0 x).indicator Br p‖ ≤ max M 0 :=
          Eventually.of_forall fun p ↦ by
            by_cases hp : p ∈ Icc 0 x ×ˢ Icc 0 x
            · rw [Set.indicator_of_mem hp]
              exact (hM (p, r) ⟨hp, Ioo_subset_Icc_self hr⟩).trans (le_max_left M 0)
            · rw [Set.indicator_of_notMem hp, norm_zero]; exact le_max_right M 0
        refine ((hG₀_int.bdd_mul hBr_meas hBr_bd).indicator (hTri_open r).measurableSet).congr
          (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ Tri r
        · have hpK : p ∈ Icc 0 x ×ˢ Icc 0 x :=
            ⟨⟨hp.1.le, hp.2.1.le.trans hr.2.le⟩, ⟨hp.2.2.1.le, by linarith [hp.1, hp.2.2.2, hr.2]⟩⟩
          have hm : (p, r) ∈ U := ⟨hp.1, hp.2.2.1, by linarith [hp.2.2.2], hr.2⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hpK]
          simp only [Br, G₀, Set.indicator_of_mem (hTri_sub r hr_le_l hp), hB_eq (p, r) hm, ξ]
          ring
        · simp [hp]
      rw [hind_p, integral_tri_eq hr.1.le hTri_r_int]
      calc ∫ α in (0 : ℝ)..r, ∫ β in (0 : ℝ)..(r - α), ξ (α, β)
          = ∫ α in (0 : ℝ)..r, ((x - r : ℝ) : ℂ) * ∫ β in (0 : ℝ)..(r - α),
              G (α, β) * ∫ s in (2 * α - r)..(r - 2 * β), f'' s := by
            refine intervalIntegral.integral_congr fun α _ ↦ ?_
            exact intervalIntegral.integral_const_mul _ _
        _ = ((x - r : ℝ) : ℂ) * ∫ α in (0 : ℝ)..r, ∫ β in (0 : ℝ)..(r - α),
              G (α, β) * ∫ s in (2 * α - r)..(r - 2 * β), f'' s :=
            intervalIntegral.integral_const_mul _ _
    · intro r hr
      have hzero : (fun p ↦ U.indicator Φ (p, r)) = 0 := by
        ext p; simp [show (p, r) ∉ U from fun hm ↦
          hr ⟨by linarith [hm.1, hm.2.1, hm.2.2.1], hm.2.2.2⟩]
      rw [hzero]; simp
  exact ⟨hTri_int, hleft.symm.trans hright⟩

/-! ### Universal Volterra Theorem and Specializations -/

/-- Universal Volterra Sturm–Liouville representation for `transmutationOperator`:
for any `q ∈ L²(0, l)` (`0 ≤ l`) and any `f ∈ C²([-l, l]; ℂ)`, `T[f]` solves the inhomogeneous
Volterra Sturm–Liouville equation `(T[f])'' - q T[f] = T[f'']` on `[0, l]` with `T[f](0) = f(0)`
and `(T[f])'(0) = f'(0)`. -/
theorem transmutationOperator_isVolterraSLSol {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {f f' f'' : ℝ → ℂ}
    (hf_c : ContinuousOn f (Icc (-l) l)) (hf'_c : ContinuousOn f' (Icc (-l) l))
    (hf''_c : ContinuousOn f'' (Icc (-l) l))
    (hf1 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f (f' s) (Icc (-l) l) s)
    (hf2 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f' (f'' s) (Icc (-l) l) s) :
    IsVolterraSLSol l q (transmutationOperator l q f'') (f 0) (f' 0)
      (transmutationOperator l q f) := by
  rw [isVolterraSLSol_iff]
  refine ⟨hl, continuousOn_transmutationOperator hl hq hf_c, fun x hx ↦ ?_⟩
  let q₀ : ℝ → ℂ := Set.indicator (Ioc 0 l) q
  let H : ℝ × ℝ → ℂ := fun p ↦ transmutationGoursat l q p.1 p.2
  let P₁ (g : ℝ → ℂ) (u : ℝ) : ℂ :=
    ∫ t in (-u)..u, ((1 / 2 : ℂ) * ∫ τ in (0 : ℝ)..((u + t) / 2), q τ) * g t
  let P₂ (g : ℝ → ℂ) (u : ℝ) : ℂ :=
    ∫ t in (-u)..u, (∫ α in (0 : ℝ)..((u + t) / 2), ∫ β in (0 : ℝ)..((u - t) / 2),
      q₀ (α + β) * H (α, β)) * g t
  have hq_int : IntervalIntegrable q volume 0 l := intervalIntegrable_complex_of_memLp hl hq
  have hprim_c : ContinuousOn (fun s ↦ (1 / 2 : ℂ) * ∫ τ in (0 : ℝ)..s, q τ) (Icc 0 l) :=
    continuousOn_const.mul (uIcc_of_le hl ▸
      intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc)
  have hK_split (g : ℝ → ℂ) (hg_c : ContinuousOn g (Icc (-l) l)) {u : ℝ} (hu : u ∈ Icc 0 l) :
      ∫ t in (-u)..u, transmutationKernel l q u t * g t = P₁ g u + P₂ g u := by
    have hK_c : ContinuousOn (fun t ↦ transmutationKernel l q u t) (Icc (-u) u) :=
      (continuousOn_transmutationKernel hl hq).comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨hu, ht⟩
    have hg_u : ContinuousOn g (Icc (-u) u) := hg_c.mono (Icc_subset_Icc (by linarith [hu.2]) hu.2)
    have hP₁_c : ContinuousOn (fun t ↦ ((1 / 2 : ℂ) * ∫ τ in (0 : ℝ)..((u + t) / 2), q τ) * g t)
        (Icc (-u) u) :=
      (hprim_c.comp (by fun_prop : Continuous fun t : ℝ ↦ (u + t) / 2).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩).mul hg_u
    have h1 : IntervalIntegrable (fun t ↦ transmutationKernel l q u t * g t) volume (-u) u :=
      (hK_c.mul hg_u).intervalIntegrable_of_Icc (by linarith [hu.1])
    have h2 : IntervalIntegrable
        (fun t ↦ ((1 / 2 : ℂ) * ∫ τ in (0 : ℝ)..((u + t) / 2), q τ) * g t) volume (-u) u :=
      hP₁_c.intervalIntegrable_of_Icc (by linarith [hu.1])
    have hP₂_eq : P₂ g u =
        ∫ t in (-u)..u, (transmutationKernel l q u t * g t -
          ((1 / 2 : ℂ) * ∫ τ in (0 : ℝ)..((u + t) / 2), q τ) * g t) := by
      dsimp only [P₂]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith [hu.1] : -u ≤ u)] at ht
      have hgv := transmutationGoursat_eq_of_add_le hl hq (u := (u + t) / 2) (v := (u - t) / 2)
        ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩
        ⟨by linarith [ht.2], by linarith [ht.1, hu.2]⟩ (by linarith [hu.2])
      rw [← transmutationKernel_apply l q u t] at hgv
      have hsub_int :
          (∫ α in (0 : ℝ)..((u + t) / 2), ∫ β in (0 : ℝ)..((u - t) / 2),
              q₀ (α + β) * H (α, β)) =
            ∫ α in (0 : ℝ)..((u + t) / 2), ∫ β in (0 : ℝ)..((u - t) / 2),
              q (α + β) * transmutationGoursat l q α β := by
        refine intervalIntegral.integral_congr_uIoo fun α hα ↦ ?_
        rw [uIoo_of_le (by linarith [ht.1] : 0 ≤ (u + t) / 2)] at hα
        refine intervalIntegral.integral_congr_uIoo fun β hβ ↦ ?_
        rw [uIoo_of_le (by linarith [ht.2] : 0 ≤ (u - t) / 2)] at hβ
        have hmem : α + β ∈ Ioc 0 l := ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2, hu.2]⟩
        dsimp only [q₀, H]
        rw [Set.indicator_of_mem hmem]
      rw [hsub_int, hgv]; ring
    rw [hP₂_eq, intervalIntegral.integral_sub h1 h2]; ring
  have hP₁_eq : P₁ f x =
      (∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) * (q τ * f τ)) +
        ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * P₁ f'' r := by
    dsimp only [P₁]
    rw [fubini_triangle_part1 hl hq hf_c hx]
    have hcongr_τ : ∀ τ ∈ uIoo 0 x, q τ * ((1 / 2 : ℂ) * ∫ t in (2 * τ - x)..x, f t) =
        q τ * (((x - τ : ℝ) : ℂ) * f τ) +
          q τ * ∫ r in τ..x, ((x - r : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ s in (2 * τ - r)..r, f'' s) := by
      intro τ hτ
      rw [uIoo_of_le hx.1] at hτ
      have hdal := dalembert_integral_identity hτ.1.le hτ.2.le hx.2
        ⟨by linarith [hτ.1], le_rfl⟩ hf_c hf'_c hf''_c hf1 hf2 (τ := τ) (X := x) (η := τ)
      rw [show τ - (x - τ) = 2 * τ - x by ring, show τ + (x - τ) = x by ring] at hdal
      rw [hdal, mul_add]
      congr 2; refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [show τ - (r - τ) = 2 * τ - r by ring, show τ + (r - τ) = r by ring]
    have hA : IntervalIntegrable (fun τ ↦ q τ * (((x - τ : ℝ) : ℂ) * f τ)) volume 0 x := by
      have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
      have hfc : ContinuousOn (fun τ ↦ ((x - τ : ℝ) : ℂ) * f τ) (uIcc 0 x) :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
          (hf_c.mono fun τ hτ ↦ by
            rw [uIcc_of_le hx.1] at hτ
            exact ⟨by linarith [hl, hτ.1], hτ.2.trans hx.2⟩)
      exact (hq_int.mono_set hsub).mul_continuousOn hfc
    obtain ⟨hB, hSwap⟩ := fubini_triangle_part1_swap hl hq hf''_c hx
    rw [intervalIntegral.integral_congr_uIoo hcongr_τ, intervalIntegral.integral_add hA hB, hSwap]
    congr 1
    · refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hx.1] at hr
      rw [← fubini_triangle_part1 hl hq hf''_c ⟨hr.1, hr.2.trans hx.2⟩]
  have hP₂_eq : P₂ f x =
      (∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) *
        (q τ * ∫ η in (-τ)..τ, transmutationKernel l q τ η * f η)) +
        ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * P₂ f'' r := by
    dsimp only [P₂]
    rw [fubini_goursat_part2_swap hl hq hf_c hx]
    let Tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < x - p.1}
    let G (p : ℝ × ℝ) : ℂ := q₀ (p.1 + p.2) * H p
    let φ₁ (p : ℝ × ℝ) : ℂ := 2 * (G p * (((x - (p.1 + p.2) : ℝ) : ℂ) * f (p.1 - p.2)))
    let φ₂ (p : ℝ × ℝ) : ℂ :=
      G p * ∫ r in (p.1 + p.2)..x, ((x - r : ℝ) : ℂ) * ∫ s in (2 * p.1 - r)..(r - 2 * p.2), f'' s
    have hG_on : IntegrableOn G (Ioc 0 l ×ˢ Ioc 0 l) (volume.prod volume) :=
      integrableOn_goursat_mul hl hq
    have hG₀_int : Integrable ((Ioc 0 l ×ˢ Ioc 0 l).indicator G) (volume.prod volume) :=
      (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).2 hG_on
    let W₁ (p : ℝ × ℝ) : ℂ := 2 * (((x - (p.1 + p.2) : ℝ) : ℂ) * f (p.1 - p.2))
    have hW₁_c : ContinuousOn W₁ (Icc 0 x ×ˢ Icc 0 x) :=
      continuousOn_const.mul
        ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_fst.add continuous_snd))).continuousOn.mul
          (hf_c.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦
            ⟨by linarith [hp.1.1, hp.2.2, hx.2], by linarith [hp.1.2, hp.2.1, hx.2]⟩))
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hW₁_c
    have hW₁_meas :
        AEStronglyMeasurable ((Icc 0 x ×ˢ Icc 0 x).indicator W₁) (volume.prod volume) :=
      (aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
        (hW₁_c.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))
    have hW₁_bd : ∀ᵐ p ∂(volume.prod volume),
        ‖(Icc 0 x ×ˢ Icc 0 x).indicator W₁ p‖ ≤ max M₁ 0 :=
      Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Icc 0 x ×ˢ Icc 0 x
        · rw [Set.indicator_of_mem hp]; exact (hM₁ p hp).trans (le_max_left M₁ 0)
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact le_max_right M₁ 0
    have hTri_open : IsOpen Tri := by
      dsimp only [Tri]
      simp only [Set.ofPred_and]
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd (by fun_prop : Continuous fun p : ℝ × ℝ ↦ x - p.1))))
    have hTri_sub : Tri ⊆ Ioc 0 l ×ˢ Ioc 0 l := fun p hp ↦
      ⟨⟨hp.1, hp.2.1.le.trans hx.2⟩, ⟨hp.2.2.1, by linarith [hp.1, hp.2.2.2, hx.2]⟩⟩
    have hφ₁_int : Integrable (Tri.indicator φ₁) (volume.prod volume) := by
      refine ((hG₀_int.bdd_mul hW₁_meas hW₁_bd).indicator hTri_open.measurableSet).congr
        (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ Tri
      · have hpK : p ∈ Icc 0 x ×ˢ Icc 0 x := ⟨⟨hp.1.le, hp.2.1.le⟩,
          ⟨hp.2.2.1.le, by linarith [hp.1, hp.2.2.2]⟩⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hpK,
          Set.indicator_of_mem (hTri_sub hp)]
        dsimp only [φ₁, W₁]; ring
      · simp [hp]
    obtain ⟨hφ₂_int, hSecond⟩ := fubini_goursat_part2_second hl hq hf''_c hx
    have hsum_eq :
        ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α),
            G (α, β) * ∫ t in (2 * α - x)..(x - 2 * β), f t =
          ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), (φ₁ (α, β) + φ₂ (α, β)) := by
      refine intervalIntegral.integral_congr_uIoo fun α hα ↦ ?_
      rw [uIoo_of_le hx.1] at hα
      refine intervalIntegral.integral_congr_uIoo fun β hβ ↦ ?_
      rw [uIoo_of_le (by linarith [hα.2] : 0 ≤ x - α)] at hβ
      have hdal := dalembert_integral_identity (by linarith [hα.1, hβ.1])
        (by linarith [hβ.2]) hx.2 ⟨by linarith [hα.1], by linarith [hβ.1]⟩
        hf_c hf'_c hf''_c hf1 hf2 (τ := α + β) (X := x) (η := α - β)
      have h2 := congrArg (2 * ·) hdal
      rw [show (α - β) - (x - (α + β)) = 2 * α - x by ring,
        show (α - β) + (x - (α + β)) = x - 2 * β by ring,
        ← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul, mul_add,
        ← intervalIntegral.integral_const_mul] at h2
      have h2' : ∫ t in (2 * α - x)..(x - 2 * β), f t =
          2 * (((x - (α + β) : ℝ) : ℂ) * f (α - β)) +
            ∫ r in (α + β)..x, ((x - r : ℝ) : ℂ) * ∫ s in (2 * α - r)..(r - 2 * β), f'' s := by
        rw [h2]; congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [show (α - β) - (r - (α + β)) = 2 * α - r by ring,
          show (α - β) + (r - (α + β)) = r - 2 * β by ring]
        ring
      rw [h2']; dsimp only [φ₁, φ₂]; ring
    have hind_sum_pt : ∀ p, Tri.indicator φ₁ p + Tri.indicator φ₂ p =
        Tri.indicator (fun q ↦ φ₁ q + φ₂ q) p := fun p ↦ by
      by_cases hp : p ∈ Tri <;> simp [hp]
    have hsum_int : Integrable (Tri.indicator (fun p ↦ φ₁ p + φ₂ p)) (volume.prod volume) :=
      (hφ₁_int.add hφ₂_int).congr (Eventually.of_forall hind_sum_pt)
    have hsplit_dbl :
        ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), (φ₁ (α, β) + φ₂ (α, β)) =
          (∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), φ₁ (α, β)) +
            (∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), φ₂ (α, β)) := by
      calc ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), (φ₁ (α, β) + φ₂ (α, β))
          = ∫ p : ℝ × ℝ, Tri.indicator (fun q ↦ φ₁ q + φ₂ q) p ∂volume.prod volume :=
            (integral_tri_eq hx.1 hsum_int).symm
        _ = ∫ p : ℝ × ℝ, (Tri.indicator φ₁ p + Tri.indicator φ₂ p) ∂volume.prod volume :=
            integral_congr_ae (Eventually.of_forall fun p ↦ (hind_sum_pt p).symm)
        _ = (∫ p : ℝ × ℝ, Tri.indicator φ₁ p ∂volume.prod volume) +
              (∫ p : ℝ × ℝ, Tri.indicator φ₂ p ∂volume.prod volume) :=
            integral_add hφ₁_int hφ₂_int
        _ = (∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), φ₁ (α, β)) +
              (∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), φ₂ (α, β)) := by
            rw [integral_tri_eq hx.1 hφ₁_int, integral_tri_eq hx.1 hφ₂_int]
    have hFirst := fubini_goursat_part2_first hl hq hf_c hx
    have hFirst' : (∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), φ₁ (α, β)) =
        ∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) *
          (q τ * ∫ η in (-τ)..τ, transmutationKernel l q τ η * f η) := by
      calc ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), φ₁ (α, β)
          = ∫ α in (0 : ℝ)..x, 2 * ∫ β in (0 : ℝ)..(x - α),
              (Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β) *
                (((x - (α + β) : ℝ) : ℂ) * f (α - β)) := by
            refine intervalIntegral.integral_congr fun α _ ↦ ?_
            exact intervalIntegral.integral_const_mul _ _
        _ = 2 * ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α),
              (Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β) *
                (((x - (α + β) : ℝ) : ℂ) * f (α - β)) :=
            intervalIntegral.integral_const_mul _ _
        _ = _ := hFirst
    have hSecond' : (∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α), φ₂ (α, β)) =
        ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * P₂ f'' r := by
      rw [hSecond]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hx.1] at hr
      congr 1
      exact (fubini_goursat_part2_swap hl hq hf''_c ⟨hr.1, hr.2.trans hx.2⟩).symm
    rw [hsum_eq, hsplit_dbl, hFirst', hSecond']
  have hT_eq : transmutationOperator l q f x = f x + P₁ f x + P₂ f x := by
    rw [transmutationOperator_apply, hK_split f hf_c hx]; ring
  have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hI₀ : IntervalIntegrable (fun τ ↦ ((x - τ : ℝ) : ℂ) * f'' τ) volume 0 x :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
      (hf''_c.mono (Icc_subset_Icc (by linarith [hl]) hx.2))).intervalIntegrable_of_Icc hx.1
  have hI₁ : IntervalIntegrable (fun τ ↦ ((x - τ : ℝ) : ℂ) * (q τ * f τ)) volume 0 x := by
    have hfc : ContinuousOn (fun τ ↦ ((x - τ : ℝ) : ℂ) * f τ) (uIcc 0 x) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
        (hf_c.mono fun τ hτ ↦ by
          rw [uIcc_of_le hx.1] at hτ
          exact ⟨by linarith [hl, hτ.1], hτ.2.trans hx.2⟩)
    convert (hq_int.mono_set hsub).mul_continuousOn hfc using 1
    ext τ; ring
  have hI₂ : IntervalIntegrable (fun τ ↦ ((x - τ : ℝ) : ℂ) *
      (q τ * ∫ η in (-τ)..τ, transmutationKernel l q τ η * f η)) volume 0 x := by
    have hdiff_c : ContinuousOn (fun τ ↦ transmutationOperator l q f τ - f τ) (Icc 0 l) :=
      (continuousOn_transmutationOperator hl hq hf_c).sub
        (hf_c.mono (Icc_subset_Icc (by linarith) le_rfl))
    have hprod_c : ContinuousOn
        (fun τ ↦ ((x - τ : ℝ) : ℂ) * (transmutationOperator l q f τ - f τ)) (uIcc 0 x) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
        (hdiff_c.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2))
    convert (hq_int.mono_set hsub).mul_continuousOn hprod_c using 1
    ext τ; simp only [transmutationOperator_apply]; ring
  have hP₁_f''_c : ContinuousOn (P₁ f'') (Icc 0 l) := by
    refine continuousOn_symmetricIntervalIntegral
      ((hprim_c.comp ((continuous_fst.add continuous_snd).div_const (2 : ℝ)).continuousOn ?_).mul
        (hf''_c.comp continuousOn_snd ?_))
    · intro p hp
      change (p.1 + p.2) / 2 ∈ Icc 0 l
      exact ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
    · intro p hp
      exact ⟨by linarith [hp.1.2, hp.2.1], hp.2.2.trans hp.1.2⟩
  have hI₃ : IntervalIntegrable (fun r ↦ ((x - r : ℝ) : ℂ) * P₁ f'' r) volume 0 x :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
      (hP₁_f''_c.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
  have hI₄ : IntervalIntegrable (fun r ↦ ((x - r : ℝ) : ℂ) * P₂ f'' r) volume 0 x := by
    have hP₂_f''_c : ContinuousOn (P₂ f'') (Icc 0 l) := by
      have hdiff : ContinuousOn (fun r ↦ transmutationOperator l q f'' r - f'' r - P₁ f'' r)
          (Icc 0 l) :=
        ((continuousOn_transmutationOperator hl hq hf''_c).sub
          (hf''_c.mono (Icc_subset_Icc (by linarith) le_rfl))).sub hP₁_f''_c
      refine hdiff.congr fun r hr ↦ ?_
      dsimp only
      rw [transmutationOperator_apply, hK_split f'' hf''_c hr]; ring
    exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).mul
      (hP₂_f''_c.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
  have hTaylor := complex_taylor_volterra hl hf_c hf'_c hf''_c hf1 hf2 hx
  rw [hT_eq, hTaylor, hP₁_eq, hP₂_eq]
  have hcomb :
      ((∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * f'' r) +
        ((∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) * (q τ * f τ)) +
          ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * P₁ f'' r)) +
        ((∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) *
            (q τ * ∫ η in (-τ)..τ, transmutationKernel l q τ η * f η)) +
          ∫ r in (0 : ℝ)..x, ((x - r : ℝ) : ℂ) * P₂ f'' r) =
      ∫ τ in (0 : ℝ)..x, ((x - τ : ℝ) : ℂ) *
        (q τ * transmutationOperator l q f τ + transmutationOperator l q f'' τ) := by
    rw [← intervalIntegral.integral_add hI₁ hI₃, ← intervalIntegral.integral_add hI₀ (hI₁.add hI₃),
      ← intervalIntegral.integral_add hI₂ hI₄,
      ← intervalIntegral.integral_add (hI₀.add (hI₁.add hI₃)) (hI₂.add hI₄)]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hx.1] at hτ
    have hτl : τ ∈ Icc 0 l := ⟨hτ.1, hτ.2.trans hx.2⟩
    rw [transmutationOperator_apply l q f τ, transmutationOperator_apply l q f'' τ,
      hK_split f'' hf''_c hτl]
    ring
  linear_combination hcomb

/-- The transmuted cosine function `φ(ρ, x)` solves `y'' - (q - ρ²) y = 0` in the Volterra sense
on `[0, l]` with `φ(ρ, 0) = 1` and `φ'(ρ, 0) = 0`. -/
theorem isVolterraSLSol_transmutedCos {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) :
    IsVolterraSLSol l (fun t ↦ q t - ρ ^ 2) 0 1 0 (transmutedCos l q ρ) := by
  let f (t : ℝ) : ℂ := Complex.cos (ρ * (t : ℂ))
  let f' (t : ℝ) : ℂ := -ρ * Complex.sin (ρ * (t : ℂ))
  let f'' (t : ℝ) : ℂ := -(ρ ^ 2) * f t
  have hf1 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f (f' s) (Icc (-l) l) s := fun s _ ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ ρ * (t : ℂ)) ρ s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul ρ
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.cos (ρ * (t : ℂ)))
        (-Complex.sin (ρ * (s : ℂ)) * ρ) s := by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_cos (ρ * (s : ℂ))).comp s harg
    exact (hd.congr_deriv (by dsimp only [f']; ring)).hasDerivWithinAt
  have hf2 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f' (f'' s) (Icc (-l) l) s := fun s _ ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ ρ * (t : ℂ)) ρ s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul ρ
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.sin (ρ * (t : ℂ)))
        (Complex.cos (ρ * (s : ℂ)) * ρ) s := by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_sin (ρ * (s : ℂ))).comp s harg
    exact ((hd.const_mul (-ρ)).congr_deriv (by dsimp only [f'', f]; ring)).hasDerivWithinAt
  have hf_c : ContinuousOn f (Icc (-l) l) :=
    (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hf'_c : ContinuousOn f' (Icc (-l) l) :=
    (continuous_const.mul (Complex.continuous_sin.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  have hf''_c : ContinuousOn f'' (Icc (-l) l) := continuousOn_const.mul hf_c
  have hvol := transmutationOperator_isVolterraSLSol hl hq hf_c hf'_c hf''_c hf1 hf2
  have heq_f : transmutationOperator l q f = transmutedCos l q ρ :=
    (transmutedCos_def l q ρ).symm
  have heq_f'' : transmutationOperator l q f'' =
      fun τ ↦ (0 : ℝ → ℂ) τ - ρ ^ 2 * transmutedCos l q ρ τ := by
    ext τ
    dsimp only [f'']
    rw [transmutationOperator_const_mul, ← transmutedCos_def]
    simp
  have hf0 : f 0 = 1 := by simp [f]
  have hf'0 : f' 0 = 0 := by simp [f']
  rw [hf0, hf'0, heq_f, heq_f''] at hvol
  exact (isVolterraSLSol_sub_spectral_iff l q 0 (ρ ^ 2) 1 0 (transmutedCos l q ρ)).mpr hvol

/-- The transmuted entire sinc function `S(ρ, x)` solves `y'' - (q - ρ²) y = 0` in the Volterra
sense on `[0, l]` with `S(ρ, 0) = 0` and `S'(ρ, 0) = 1`. -/
theorem isVolterraSLSol_transmutedSinc {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) :
    IsVolterraSLSol l (fun t ↦ q t - ρ ^ 2) 0 0 1 (transmutedSinc l q ρ) := by
  let f (t : ℝ) : ℂ := (t : ℂ) * dslope Complex.sin 0 (ρ * (t : ℂ))
  let f' (t : ℝ) : ℂ := Complex.cos (ρ * (t : ℂ))
  let f'' (t : ℝ) : ℂ := -(ρ ^ 2) * f t
  have hds_c : Continuous (dslope Complex.sin 0) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (Complex.analyticOnNhd_sin.dslope 0).continuousOn.continuousAt Filter.univ_mem
  have hf_c : ContinuousOn f (Icc (-l) l) :=
    (Complex.continuous_ofReal.mul
      (hds_c.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  have hf'_c : ContinuousOn f' (Icc (-l) l) :=
    (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hf''_c : ContinuousOn f'' (Icc (-l) l) := continuousOn_const.mul hf_c
  have hf1 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f (f' s) (Icc (-l) l) s := fun s _ ↦ by
    by_cases hρ : ρ = 0
    · subst hρ
      simpa [f, f'] using (hasDerivAt_id s).ofReal_comp.hasDerivWithinAt
    · have hfeq : f = fun t : ℝ ↦ Complex.sin (ρ * (t : ℂ)) / ρ := by
        ext t
        by_cases ht : (t : ℂ) = 0
        · simp [f, ht]
        · dsimp only [f]
          rw [dslope_of_ne _ (mul_ne_zero hρ ht), slope_def_field]
          simp only [Complex.sin_zero, sub_zero]; field_simp [hρ, ht]
      rw [hfeq]
      have harg : HasDerivAt (fun t : ℝ ↦ ρ * (t : ℂ)) ρ s := by
        simpa using ((hasDerivAt_id s).ofReal_comp).const_mul ρ
      have hd : HasDerivAt (fun t : ℝ ↦ Complex.sin (ρ * (t : ℂ)) / ρ)
          (Complex.cos (ρ * (s : ℂ)) * ρ / ρ) s := by
        simpa only [Function.comp_def] using
          ((Complex.hasDerivAt_sin (ρ * (s : ℂ))).comp s harg).div_const ρ
      exact (hd.congr_deriv (by dsimp only [f']; field_simp [hρ])).hasDerivWithinAt
  have hf2 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f' (f'' s) (Icc (-l) l) s := fun s _ ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ ρ * (t : ℂ)) ρ s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul ρ
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.cos (ρ * (t : ℂ)))
        (-Complex.sin (ρ * (s : ℂ)) * ρ) s := by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_cos (ρ * (s : ℂ))).comp s harg
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    by_cases hρ : ρ = 0
    · subst hρ; simp [f'']
    · by_cases hs : (s : ℂ) = 0
      · simp [f'', f, hs]
      · dsimp only [f'', f]
        rw [dslope_of_ne _ (mul_ne_zero hρ hs), slope_def_field]
        simp only [Complex.sin_zero, sub_zero]; field_simp [hρ, hs]
  have hvol := transmutationOperator_isVolterraSLSol hl hq hf_c hf'_c hf''_c hf1 hf2
  have heq_f : transmutationOperator l q f = transmutedSinc l q ρ :=
    (transmutedSinc_def l q ρ).symm
  have heq_f'' : transmutationOperator l q f'' =
      fun τ ↦ (0 : ℝ → ℂ) τ - ρ ^ 2 * transmutedSinc l q ρ τ := by
    ext τ
    dsimp only [f'']
    rw [transmutationOperator_const_mul, ← transmutedSinc_def]
    simp
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : f' 0 = 1 := by simp [f']
  rw [hf0, hf'0, heq_f, heq_f''] at hvol
  exact (isVolterraSLSol_sub_spectral_iff l q 0 (ρ ^ 2) 0 1 (transmutedSinc l q ρ)).mpr hvol

/-- The zeroth transmuted monomial `χ₀(x) = T[1](x)` solves `y'' - q y = 0` with `y(0) = 1`,
`y'(0) = 0`. -/
theorem isVolterraSLSol_transmutedMonomial_zero {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    IsVolterraSLSol l q 0 1 0 (transmutedMonomial l q 0) := by
  have hfun : transmutedMonomial l q 0 = transmutedCos l q 0 :=
    funext (transmutedMonomial_zero_index l q)
  have hq0 : (fun t ↦ q t - (0 : ℂ) ^ 2) = q := by ext t; simp
  have hcos := isVolterraSLSol_transmutedCos hl hq 0
  rw [hfun]
  exact (congrArg (fun p ↦ IsVolterraSLSol l p 0 1 0 (transmutedCos l q 0)) hq0).mp hcos

/-- The first transmuted monomial `χ₁(x) = T[t](x)` solves `y'' - q y = 0` with `y(0) = 0`,
`y'(0) = 1`. -/
theorem isVolterraSLSol_transmutedMonomial_one {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    IsVolterraSLSol l q 0 0 1 (transmutedMonomial l q 1) := by
  have hfun : transmutedMonomial l q 1 = transmutedSinc l q 0 :=
    funext (transmutedMonomial_one_index l q)
  have hq0 : (fun t ↦ q t - (0 : ℂ) ^ 2) = q := by ext t; simp
  have hsinc := isVolterraSLSol_transmutedSinc hl hq 0
  rw [hfun]
  exact (congrArg (fun p ↦ IsVolterraSLSol l p 0 0 1 (transmutedSinc l q 0)) hq0).mp hsinc

/-- The shifted transmuted monomial hierarchy (`(χ_{j+2})'' - q χ_{j+2} = (j+2)(j+1) χ_j`) on
`[0, l]` with `χ_{j+2}(0) = 0`, `χ_{j+2}'(0) = 0`. -/
theorem isVolterraSLSol_transmutedMonomial_succ_succ {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (j : ℕ) :
    IsVolterraSLSol l q
      (fun τ ↦ ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * transmutedMonomial l q j τ) 0 0
      (transmutedMonomial l q (j + 2)) := by
  let f (t : ℝ) : ℂ := (t : ℂ) ^ (j + 2)
  let f' (t : ℝ) : ℂ := ((j + 2 : ℕ) : ℂ) * (t : ℂ) ^ (j + 1)
  let f'' (t : ℝ) : ℂ := ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * (t : ℂ) ^ j
  have hf1 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f (f' s) (Icc (-l) l) s := fun s _ ↦
    (((hasDerivAt_pow (j + 2) (s : ℂ)).comp_ofReal).congr_deriv
      (by dsimp only [f']; push_cast; ring)).hasDerivWithinAt
  have hf2 : ∀ s ∈ Icc (-l) l, HasDerivWithinAt f' (f'' s) (Icc (-l) l) s := fun s _ ↦
    ((((hasDerivAt_pow (j + 1) (s : ℂ)).comp_ofReal).const_mul ((j + 2 : ℕ) : ℂ)).congr_deriv
      (by dsimp only [f'']; push_cast; ring)).hasDerivWithinAt
  have hf_c : ContinuousOn f (Icc (-l) l) := (Complex.continuous_ofReal.pow (j + 2)).continuousOn
  have hf'_c : ContinuousOn f' (Icc (-l) l) :=
    (continuous_const.mul (Complex.continuous_ofReal.pow (j + 1))).continuousOn
  have hf''_c : ContinuousOn f'' (Icc (-l) l) :=
    (continuous_const.mul (Complex.continuous_ofReal.pow j)).continuousOn
  have hvol := transmutationOperator_isVolterraSLSol hl hq hf_c hf'_c hf''_c hf1 hf2
  have heq_f : transmutationOperator l q f = transmutedMonomial l q (j + 2) :=
    (transmutedMonomial_def l q (j + 2)).symm
  have heq_f'' : transmutationOperator l q f'' =
      fun τ ↦ ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * transmutedMonomial l q j τ := by
    ext τ; dsimp only [f'']; rw [transmutationOperator_const_mul, ← transmutedMonomial_def]
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : f' 0 = 0 := by simp [f']
  rw [hf0, hf'0, heq_f, heq_f''] at hvol
  exact hvol

/-- For any real-valued potential `q ∈ L²(0, l)` (`0 ≤ l`), the transmuted cosine solution
`transmutedCos l (fun t ↦ (q t : ℂ)) ρ` agrees identically on `[0, l]` with the Savchuk–Shkalikov
fundamental cosine solution `fundC l (fun s ↦ ∫₀ˢ q(t) dt) · (ρ²)`. -/
theorem transmutedCos_eq_fundC {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    transmutedCos l (fun t ↦ (q t : ℂ)) ρ x =
      fundC l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x (ρ ^ 2) := by
  have hqc : MemLp (fun t ↦ (q t : ℂ)) 2 (volume.restrict (Ioc 0 l)) := hq.ofReal
  have hlin := eq_linear_comb_fund_of_isVolterraSLSol hq (isVolterraSLSol_transmutedCos hl hqc ρ) hx
  simpa using hlin

/-- For any real-valued potential `q ∈ L²(0, l)` (`0 ≤ l`), the transmuted entire sinc solution
`transmutedSinc l (fun t ↦ (q t : ℂ)) ρ` agrees identically on `[0, l]` with the Savchuk–Shkalikov
fundamental sine solution `fundS l (fun s ↦ ∫₀ˢ q(t) dt) · (ρ²)`. -/
theorem transmutedSinc_eq_fundS {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    transmutedSinc l (fun t ↦ (q t : ℂ)) ρ x =
      fundS l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x (ρ ^ 2) := by
  have hqc : MemLp (fun t ↦ (q t : ℂ)) 2 (volume.restrict (Ioc 0 l)) := hq.ofReal
  have hlin :=
    eq_linear_comb_fund_of_isVolterraSLSol hq (isVolterraSLSol_transmutedSinc hl hqc ρ) hx
  simpa using hlin

end

end SingularSturmLiouville
