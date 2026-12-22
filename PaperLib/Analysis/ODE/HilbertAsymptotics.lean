/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Hilbert-Space Regularity, Shifted Global Flows, Asymptotic Limits, and Continuous-Time Opial

This module develops four reusable components for asymptotic analysis of ordinary differential
equations and evolution curves in arbitrary (possibly infinite-dimensional) Hilbert and Banach
spaces:

1. **Infinite-dimensional Hilbert-space Lipschitz & AC-to-integral regularity**:
   - `ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn` and
     `ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici`: every continuous
     monotone real function differentiable in the interior is absolutely continuous;
   - `ODE.absolutelyContinuousOnInterval_of_deriv_le_mul_div`: a differentiable function on
     `[t₀, ∞)` (`t₀ > 0`) satisfying `derivWithin g (Ici t₀) t ≤ (C / t) * g t` is locally
     absolutely continuous on `[t₀, ∞)`;
   - `ODE.exists_intervalIntegrable_ae_hasDerivAt_of_lipschitzOnWith`: on an arbitrary complete real
     inner product space `H` (without separability or finite dimensionality), every `K`-Lipschitz
     curve on `[a, b]` admits an interval-integrable Bochner velocity `v` recovering `γ` by
     integration and satisfying `HasDerivAt γ (v t) t` and `‖v t‖ ≤ K` a.e.;
   - `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le`,
     `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_monotoneOn_differentiableOn`, and
     `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_abs_sub`: curves in `H`
     controlled by an absolutely continuous monotone clock `μ` (or variation of an AC scalar
     function) are absolutely continuous with Bochner integral representation and a.e. derivative.
2. **Shifted global nonautonomous Cauchy–Lipschitz–Picard ODE theory on `[t₀, ∞)`**:
   - `ODE.IsGlobalODESolutionIciOn` and its full evaluation, differentiation, Picard integral,
     time-shift equivalence (`ODE.isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift`),
     global uniqueness (`ODE.eqOn_of_isGlobalODESolutionIciOn`), and global existence-uniqueness
     (`ODE.exists_isGlobalODESolutionIciOn`, `ODE.existsUnique_isGlobalODESolutionIciOn`).
3. **First-order linear asymptotic limit lemma**:
   - `ODE.tendsto_of_add_div_mul_hasDerivWithinAt`: on an arbitrary real Banach space `E`, if
     `0 < t₀`, `0 < α`, `x'` is continuous on `[t₀, ∞)`, and `x t + (t / α) • x' t → L`, then
     `x t → L`.
4. **Continuous-time Opial's lemma**:
   - `ODE.eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm` and
     `ODE.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm`: on an arbitrary complete real
     inner product space `H`, anchor-distance convergence on `S` together with weak-cluster
     membership in `S` implies weak convergence of `x t` to a unique point of `S`.
5. **Non-vacuity and sharpness witnesses**:
   - infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2` and scalar `ℝ` witnesses covering positive
     realizations and hypothesis sharpness for each main theorem.

## Main declarations

- `ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn`,
  `ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici`,
  `ODE.absolutelyContinuousOnInterval_of_deriv_le_mul_div`,
  `ODE.exists_intervalIntegrable_ae_hasDerivAt_of_lipschitzOnWith`,
  `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le`,
  `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_monotoneOn_differentiableOn`,
  `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_abs_sub`.
- `ODE.IsGlobalODESolutionIciOn`, `ODE.isGlobalODESolutionIciOn_def`,
  `ODE.isGlobalODESolutionIciOn_iff`, `ODE.IsGlobalODESolutionIciOn.continuousOn`,
  `ODE.IsGlobalODESolutionIciOn.continuousOn_Icc`, `ODE.IsGlobalODESolutionIciOn.apply_init`,
  `ODE.IsGlobalODESolutionIciOn.hasDerivWithinAt`,
  `ODE.IsGlobalODESolutionIciOn.hasDerivWithinAt_Ici`,
  `ODE.IsGlobalODESolutionIciOn.hasDerivWithinAt_Icc`, `ODE.IsGlobalODESolutionIciOn.hasDerivAt`,
  `ODE.IsGlobalODESolutionIciOn.eq_add_intervalIntegral`,
  `ODE.isGlobalODESolutionIciOn_of_eq_add_intervalIntegral`,
  `ODE.isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift`,
  `ODE.eqOn_of_isGlobalODESolutionIciOn`, `ODE.exists_isGlobalODESolutionIciOn`,
  `ODE.existsUnique_isGlobalODESolutionIciOn`.
- `ODE.tendsto_of_add_div_mul_hasDerivWithinAt`.
- `ODE.eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm`,
  `ODE.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm`.
- `ODE.tendsto_of_add_div_mul_hasDerivWithinAt_lp_witness`,
  `ODE.not_tendsto_of_add_div_mul_neg_alpha_witness`,
  `ODE.isGlobalODESolutionIciOn_lp_witness`, `ODE.opial_lp_weak_not_strong_witness`,
  `ODE.opial_sharpness_without_norm_conv_witness`,
  `ODE.opial_sharpness_without_cluster_mem_witness`.

## References

* Radu Ioan Boț, Mikhail A. Karapetyants, *A fast continuous time approach with time scaling for
  nonsmooth convex optimization*, arXiv:2203.00711 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology InnerProductSpace

namespace ODE

/-! ## 1. Hilbert-Space Lipschitz & AC-to-Integral Regularity -/

section ACRegularity

/-- A real function that is continuous and monotone on `[a, b]` (`a ≤ b`) and differentiable on
`(a, b)` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : MonotoneOn f (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t) :
    AbsolutelyContinuousOnInterval f a b := by
  have hderiv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt f (deriv f t) t := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun t ht ↦ (hdiff t ht).hasDerivAt
  have hnonneg : ∀ t ∈ Ioo (min a b) (max a b), 0 ≤ deriv f t := by
    rw [min_eq_left hab, max_eq_right hab]
    intro t ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hmono.derivWithin_nonneg
  have hint : IntervalIntegrable (deriv f) volume a b :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (by rwa [uIcc_of_le hab]) hderiv hnonneg
  have hrep : ∀ t ∈ uIcc a b, f t = f a + ∫ s in a..t, deriv f s := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hsub_uIcc : uIcc a t ⊆ uIcc a b :=
      uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
    have hftc : ∫ s in a..t, deriv f s = f t - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hcont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hdiff s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt)
        (hint.mono_set hsub_uIcc)
    linarith
  have hac_int : AbsolutelyContinuousOnInterval (fun t ↦ f a + ∫ s in a..t, deriv f s) a b :=
    (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hint.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  exact hac_int.congr fun t ht ↦ (hrep t ht).symm

/-- Half-line variant of `ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn`:
if `f : ℝ → ℝ` is monotone and differentiable on `[t₀, ∞)`, then `f` is locally absolutely
continuous on `[t₀, ∞)`. -/
theorem absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici
    {f : ℝ → ℝ} {t₀ : ℝ} (hmono : MonotoneOn f (Ici t₀))
    (hdiff : DifferentiableOn ℝ f (Ici t₀)) :
    ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b := by
  intro a b ha hab
  have hsub : Icc a b ⊆ Ici t₀ := fun _ ht ↦ ha.trans ht.1
  refine absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn hab
    (hdiff.continuousOn.mono hsub) (hmono.mono hsub) fun t ht ↦ ?_
  have ht₀ : t₀ < t := ha.trans_lt ht.1
  exact (hdiff t ht₀.le).differentiableAt (Ici_mem_nhds ht₀)

/-- If `0 < t₀` and `g : ℝ → ℝ` is differentiable on `[t₀, ∞)` with
`derivWithin g (Ici t₀) t ≤ (C / t) * g t` for all `t ∈ Ici t₀`, then `g` is locally absolutely
continuous on `[t₀, ∞)`. -/
theorem absolutelyContinuousOnInterval_of_deriv_le_mul_div
    {t₀ C : ℝ} (ht₀ : 0 < t₀) {g : ℝ → ℝ} (hg_diff : DifferentiableOn ℝ g (Ici t₀))
    (hle : ∀ t ∈ Ici t₀, derivWithin g (Ici t₀) t ≤ (C / t) * g t) :
    ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval g a b := by
  let h : ℝ → ℝ := fun t ↦ -(t ^ (-C) * g t)
  have hh_diff : DifferentiableOn ℝ h (Ici t₀) := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hrpow : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (-C)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).differentiableAt
    exact (hrpow.differentiableWithinAt.mul (hg_diff t ht)).neg
  have hh_mono : MonotoneOn h (Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hh_diff.continuousOn
      (f' := fun t ↦ t ^ (-C) * ((C / t) * g t - derivWithin g (Ici t₀) t)) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht₀.trans ht
      have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ (-C)) (-C * t ^ (-C - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      have hg_d : HasDerivAt g (derivWithin g (Ici t₀) t) t := by
        have hdg : HasDerivWithinAt g (derivWithin g (Ici t₀) t) (Ici t₀) t :=
          (hg_diff t ht.le).hasDerivWithinAt
        exact hdg.hasDerivAt (Ici_mem_nhds ht)
      have hprod : HasDerivAt h (t ^ (-C) * ((C / t) * g t - derivWithin g (Ici t₀) t)) t := by
        refine ((hpow_d.mul hg_d).neg).congr_deriv ?_
        have hpow_eq : t ^ (-C - 1) = t ^ (-C) / t := by
          rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one, div_eq_mul_inv]
        rw [hpow_eq]
        ring
      exact hprod.hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht₀.trans ht
      exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (sub_nonneg.mpr (hle t ht.le))
  have hh_ac := absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici hh_mono hh_diff
  intro a b ha hab
  have hpow_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ -(t ^ C)) a b := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      (f' := fun t ↦ -(C * t ^ (C - 1))) ?_ countable_empty ?_ ?_
    · rw [uIcc_of_le hab]
      have hid : ContinuousOn (fun t : ℝ ↦ t ^ C) (Icc a b) :=
        ContinuousOn.rpow_const (continuousOn_id (s := Icc a b)) fun t ht ↦
          Or.inl (ht₀.trans_le (ha.trans ht.1)).ne'
      exact hid.neg
    · intro t ht
      rw [min_eq_left hab, max_eq_right hab] at ht
      have ht_pos : 0 < t := ht₀.trans_le (ha.trans ht.1.1.le)
      exact (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).neg
    · have hcont : ContinuousOn (fun t : ℝ ↦ -(C * t ^ (C - 1))) (uIcc a b) := by
        rw [uIcc_of_le hab]
        have hrp : ContinuousOn (fun t : ℝ ↦ t ^ (C - 1)) (Icc a b) :=
          ContinuousOn.rpow_const (continuousOn_id (s := Icc a b)) fun t ht ↦
            Or.inl (ht₀.trans_le (ha.trans ht.1)).ne'
        exact (continuousOn_const.mul hrp).neg
      exact hcont.intervalIntegrable
  refine (hpow_ac.fun_mul (hh_ac a b ha hab)).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  have ht_pos : 0 < t := ht₀.trans_le (ha.trans ht.1)
  dsimp only [h]
  calc -(t ^ C) * -(t ^ (-C) * g t)
    _ = (t ^ C * t ^ (-C)) * g t := by ring
    _ = g t := by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma ae_hasDerivAt_of_eq_add_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {γ v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (v t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hae_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hae_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hv.ae_hasDerivAt_integral, hae_a, hae_b] with t ht hta htb htmem
  have hmem_u : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have hderiv : HasDerivAt (fun x ↦ γ a + ∫ s in a..x, v s) (v t) t := by
    convert (hasDerivAt_const t (γ a)).add (ht hmem_u a left_mem_uIcc) using 1
    simp
  have hIoo : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds (htmem.1.lt_of_ne' hta) (htmem.2.lt_of_ne htb)
  exact hderiv.congr_of_eventuallyEq
    (Filter.mem_of_superset hIoo fun x hx ↦ hrep x (Ioo_subset_Icc_self hx))

/-- **Infinite-dimensional Hilbert-space Lipschitz-to-Bochner-AC theorem**: on an arbitrary complete
real inner product space `H` (without separability or finite dimensionality), every `K`-Lipschitz
curve `γ : ℝ → H` on `[a, b]` (`a ≤ b`) admits an interval-integrable velocity `v : ℝ → H`
such that `γ t = γ a + ∫ s in a..t, v s` for all `t ∈ [a, b]` and
`HasDerivAt γ (v t) t ∧ ‖v t‖ ≤ K` for almost every `t ∈ [a, b]`. -/
theorem exists_intervalIntegrable_ae_hasDerivAt_of_lipschitzOnWith
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∃ v : ℝ → H, IntervalIntegrable v volume a b ∧
      (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (v t) t ∧ ‖v t‖ ≤ K) := by
  classical
  obtain ⟨w, b_hilb, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨c, hc_count, hγc⟩ := (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isSeparable
  have hc_supp : ∀ x : H, (Function.support (fun i : w ↦ ⟪b_hilb i, x⟫_ℝ)).Countable := fun x ↦ by
    have hsum : Summable (fun i : w ↦ ⟪x, b_hilb i⟫_ℝ * ⟪b_hilb i, x⟫_ℝ) :=
      (b_hilb.hasSum_inner_mul_inner x x).summable
    have hsupp : Function.support (fun i : w ↦ ⟪b_hilb i, x⟫_ℝ) =
        Function.support (fun i : w ↦ ⟪x, b_hilb i⟫_ℝ * ⟪b_hilb i, x⟫_ℝ) := by
      ext i
      simp [Function.mem_support, real_inner_comm x (b_hilb i)]
    rw [hsupp]
    exact hsum.countable_support
  let W₀ : Set w := ⋃ x ∈ c, Function.support (fun i : w ↦ ⟪b_hilb i, x⟫_ℝ)
  have hW₀_count : W₀.Countable := hc_count.biUnion fun x _ ↦ hc_supp x
  have hzero_off : ∀ j : w, j ∉ W₀ → ∀ t ∈ Icc a b, ⟪b_hilb j, γ t⟫_ℝ = 0 := by
    intro j hj t ht
    have hsub : c ⊆ (innerSL ℝ (b_hilb j)) ⁻¹' {0} := by
      intro x hx
      by_contra hne
      exact hj (mem_biUnion hx (by simpa [Function.mem_support] using hne))
    have hcl : closure c ⊆ (innerSL ℝ (b_hilb j)) ⁻¹' {0} :=
      closure_minimal hsub (isClosed_singleton.preimage (innerSL ℝ (b_hilb j)).continuous)
    exact hcl (hγc (mem_image_of_mem γ ht))
  let φ : w → ℝ → ℝ := fun i t ↦ ⟪b_hilb i, γ t⟫_ℝ
  have hφ_lip : ∀ i : w, LipschitzOnWith K (φ i) (uIcc a b) := fun i ↦ by
    rw [uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have h1 : dist (φ i s) (φ i t) = ‖⟪b_hilb i, γ s - γ t⟫_ℝ‖ := by
      rw [Real.dist_eq, ← Real.norm_eq_abs]; dsimp only [φ]; rw [← inner_sub_right]
    have h2 : ‖⟪b_hilb i, γ s - γ t⟫_ℝ‖ ≤ ‖b_hilb i‖ * ‖γ s - γ t‖ := norm_inner_le_norm _ _
    have hnorm1 : ‖b_hilb i‖ = 1 := b_hilb.orthonormal.norm_eq_one i
    rw [← h1, hnorm1, one_mul, ← dist_eq_norm] at h2
    exact h2.trans (lipschitzOnWith_iff_dist_le_mul.mp hγ s hs t ht)
  have hφ_ac : ∀ i : w, AbsolutelyContinuousOnInterval (φ i) a b := fun i ↦
    (hφ_lip i).absolutelyContinuousOnInterval
  have : Countable W₀ := hW₀_count.to_subtype
  have hae_diff : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i : W₀, DifferentiableAt ℝ (φ i.val) t := by
    rw [ae_all_iff]
    intro i
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(hφ_ac i.val).ae_differentiableAt] with t ht htab
    exact ht (by rwa [uIcc_of_le hab])
  let e : W₀ → H := fun i ↦ b_hilb i.val
  have he_ortho : Orthonormal ℝ e := b_hilb.orthonormal.comp Subtype.val Subtype.val_injective
  have hsum_sq_le : ∀ t ∈ Ioo a b, (∀ i : W₀, DifferentiableAt ℝ (φ i.val) t) →
      ∀ F : Finset W₀, ∑ i ∈ F, (deriv (φ i.val) t) ^ 2 ≤ (K : ℝ) ^ 2 := by
    intro t ht hdiff F
    have hlim : Tendsto (fun s : ℝ ↦ ∑ i ∈ F, ((φ i.val s - φ i.val t) / (s - t)) ^ 2)
        (𝓝[≠] t) (𝓝 (∑ i ∈ F, (deriv (φ i.val) t) ^ 2)) := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih =>
        simp only [Finset.sum_insert ha]
        have hslope : Tendsto (fun s : ℝ ↦ (φ a.val s - φ a.val t) / (s - t))
            (𝓝[≠] t) (𝓝 (deriv (φ a.val) t)) :=
          (hasDerivAt_iff_tendsto_slope.mp (hdiff a).hasDerivAt).congr
            fun s ↦ slope_def_field (φ a.val) t s
        exact (hslope.pow 2).add ih
    refine le_of_tendsto hlim ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2), self_mem_nhdsWithin]
      with s hs hst
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
    have hbes := he_ortho.sum_inner_products_le (γ s - γ t) (s := F)
    have hlip_st : ‖γ s - γ t‖ ^ 2 ≤ ((K : ℝ) * |s - t|) ^ 2 := by
      have hdist := lipschitzOnWith_iff_dist_le_mul.mp hγ s (Ioo_subset_Icc_self hs)
        t (Ioo_subset_Icc_self ht)
      rw [dist_eq_norm, Real.dist_eq] at hdist
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hsum_eq : ∑ i ∈ F, ((φ i.val s - φ i.val t) / (s - t)) ^ 2 =
        (∑ i ∈ F, ‖⟪e i, γ s - γ t⟫_ℝ‖ ^ 2) / (s - t) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [φ, e]
      rw [← inner_sub_right, Real.norm_eq_abs, sq_abs, div_pow]
    rw [hsum_eq, div_le_iff₀ (sq_pos_of_ne_zero hne)]
    calc ∑ i ∈ F, ‖⟪e i, γ s - γ t⟫_ℝ‖ ^ 2
      _ ≤ ‖γ s - γ t‖ ^ 2 := hbes
      _ ≤ ((K : ℝ) * |s - t|) ^ 2 := hlip_st
      _ = (K : ℝ) ^ 2 * (s - t) ^ 2 := by rw [mul_pow, sq_abs]
  have hsab : ∀ t ∈ Ioo a b, (∀ i : W₀, DifferentiableAt ℝ (φ i.val) t) →
      Summable (fun i : W₀ ↦ deriv (φ i.val) t • e i) := by
    intro t ht hdiff
    have hrew : (fun i : W₀ ↦ deriv (φ i.val) t • e i) =
        fun i ↦ LinearIsometry.toSpanSingleton ℝ H (he_ortho.1 i) (deriv (φ i.val) t) := rfl
    rw [hrew, he_ortho.orthogonalFamily.summable_iff_norm_sq_summable]
    refine summable_of_sum_le (c := (K : ℝ) ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ ?_
    simpa only [Real.norm_eq_abs, sq_abs] using hsum_sq_le t ht hdiff F
  let v : ℝ → H := fun t ↦ ∑' i : W₀, deriv (φ i.val) t • e i
  have hv_ae_prop : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖v t‖ ≤ (K : ℝ) ∧
        (∀ j : w, (hj : j ∈ W₀) → ⟪b_hilb j, v t⟫_ℝ = deriv (φ j) t) ∧
        (∀ j : w, j ∉ W₀ → ⟪b_hilb j, v t⟫_ℝ = 0) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ i : W₀, DifferentiableAt ℝ (φ i.val) t :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_diff
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_Ioo] with t ht hdiff
    have hsum_v : HasSum (fun i : W₀ ↦ deriv (φ i.val) t • e i) (v t) :=
      (hsab t ht hdiff).hasSum
    have hnorm_le : ‖v t‖ ≤ (K : ℝ) := by
      have hlim : Tendsto (fun F : Finset W₀ ↦ ‖∑ i ∈ F, deriv (φ i.val) t • e i‖)
          atTop (𝓝 ‖v t‖) := (continuous_norm.tendsto _).comp hsum_v
      refine le_of_tendsto hlim (Eventually.of_forall fun F ↦ ?_)
      have hsq : ‖∑ i ∈ F, deriv (φ i.val) t • e i‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
        have hor := he_ortho.orthogonalFamily.norm_sum (fun i ↦ deriv (φ i.val) t) F
        simp only [LinearIsometry.toSpanSingleton_apply] at hor
        have hsum_sq :
            ∑ i ∈ F, ‖deriv (φ i.val) t‖ ^ 2 = ∑ i ∈ F, (deriv (φ i.val) t) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        exact (hor.trans hsum_sq).trans_le (hsum_sq_le t ht hdiff F)
      exact le_of_sq_le_sq hsq K.val_nonneg
    refine ⟨hnorm_le, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hinner_sum : HasSum (fun i : W₀ ↦ ⟪b_hilb j, deriv (φ i.val) t • e i⟫_ℝ)
          ⟪b_hilb j, v t⟫_ℝ := (innerSL ℝ (b_hilb j)).hasSum hsum_v
      have hsingle : HasSum (fun i : W₀ ↦ ⟪b_hilb j, deriv (φ i.val) t • e i⟫_ℝ)
          (deriv (φ j) t) := by
        have hfn : (fun i : W₀ ↦ ⟪b_hilb j, deriv (φ i.val) t • e i⟫_ℝ) =
            fun i ↦ if i = ⟨j, hj⟩ then deriv (φ j) t else 0 := by
          ext i
          rw [inner_smul_right, orthonormal_iff_ite.mp b_hilb.orthonormal j i.val]
          by_cases hij : i = ⟨j, hj⟩
          · subst hij; simp
          · have hne : j ≠ i.val := fun heq ↦ hij (Subtype.ext heq.symm)
            rw [ite_eq_right (fun h ↦ absurd h hij), ite_eq_right (fun h ↦ absurd h hne),
              mul_zero]
        rw [hfn]
        exact hasSum_ite_eq (⟨j, hj⟩ : W₀) (deriv (φ j) t)
      exact hinner_sum.unique hsingle
    · have hinner_sum : HasSum (fun i : W₀ ↦ ⟪b_hilb j, deriv (φ i.val) t • e i⟫_ℝ)
          ⟪b_hilb j, v t⟫_ℝ := (innerSL ℝ (b_hilb j)).hasSum hsum_v
      have hzero_term : (fun i : W₀ ↦ ⟪b_hilb j, deriv (φ i.val) t • e i⟫_ℝ) = fun _ ↦ 0 := by
        ext i
        have hne : j ≠ i.val := fun heq ↦ hj (heq ▸ i.property)
        rw [inner_smul_right, orthonormal_iff_ite.mp b_hilb.orthonormal j i.val,
          ite_eq_right (fun h ↦ absurd h hne), mul_zero]
      rw [hzero_term] at hinner_sum
      exact hinner_sum.unique hasSum_zero
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc a b)) := by
    obtain ⟨ι, hι⟩ := exists_injective_nat W₀
    let s : ℕ → Finset W₀ := fun N ↦
      (Set.Finite.preimage hι.injOn (Finset.finite_toSet (Finset.range N))).toFinset
    have hs_tend : Tendsto s atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro F
      refine ⟨F.sup (fun i ↦ ι i + 1), fun n hn i hi ↦ ?_⟩
      rw [Set.Finite.mem_toFinset, mem_preimage, Finset.mem_coe, Finset.mem_range]
      exact (Nat.lt_succ_self _).trans_le ((Finset.le_sup hi).trans hn)
    let vN : ℕ → ℝ → H := fun N t ↦ ∑ i ∈ s N, deriv (φ i.val) t • e i
    have hvN_sm : ∀ N, StronglyMeasurable (vN N) := fun N ↦
      Finset.stronglyMeasurable_fun_sum (s N) fun i _ ↦
        (stronglyMeasurable_deriv (φ i.val)).smul_const (e i)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hvN_sm N).aestronglyMeasurable) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ i : W₀, DifferentiableAt ℝ (φ i.val) t :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_diff
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_Ioo] with t ht hdiff
    exact (hsab t ht hdiff).hasSum.comp hs_tend
  have hv_int : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact IntegrableOn.of_bound measure_Icc_lt_top hv_meas (K : ℝ)
      (hv_ae_prop.mono fun _ h ↦ h.1)
  have hrep : ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s := by
    intro t ht
    apply b_hilb.repr.injective
    apply lp.ext
    funext j
    have hv_at : IntervalIntegrable v volume a t :=
      hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab]))
    rw [map_add, FunLike.coe_add, Pi.add_apply, b_hilb.repr_apply_apply, b_hilb.repr_apply_apply,
      b_hilb.repr_apply_apply]
    rw [← innerSL_apply_apply (𝕜 := ℝ) (b_hilb j) (∫ s in a..t, v s),
      ← (innerSL ℝ (b_hilb j)).intervalIntegral_comp_comm hv_at]
    have hae_uIoc : ∀ᵐ s, s ∈ uIoc a t →
        ⟪b_hilb j, v s⟫_ℝ = if j ∈ W₀ then deriv (φ j) s else 0 := by
      have hsub_Icc : uIoc a t ⊆ Icc a b :=
        uIoc_subset_uIcc.trans (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      rw [ae_restrict_iff' measurableSet_Icc] at hv_ae_prop
      filter_upwards [hv_ae_prop] with s hs hmem
      obtain ⟨_, hmem_W₀, hnot_W₀⟩ := hs (hsub_Icc hmem)
      by_cases hj : j ∈ W₀
      · rw [ite_eq_left hj, hmem_W₀ j hj]
      · rw [ite_eq_right hj, hnot_W₀ j hj]
    by_cases hj : j ∈ W₀
    · have hcongr : ∫ s in a..t, (innerSL ℝ (b_hilb j)) (v s) = ∫ s in a..t, deriv (φ j) s :=
        intervalIntegral.integral_congr_ae
          (hae_uIoc.mono fun s hs hmem ↦ by simpa [hj] using hs hmem)
      have hsub_uIcc : uIcc a t ⊆ uIcc a b :=
        uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
      rw [hcongr, ((hφ_ac j).mono hsub_uIcc).integral_deriv_eq_sub]
      dsimp only [φ]
      ring
    · have hcongr : ∫ s in a..t, (innerSL ℝ (b_hilb j)) (v s) = ∫ _ in a..t, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae
          (hae_uIoc.mono fun s hs hmem ↦ by simpa [hj] using hs hmem)
      rw [hcongr, intervalIntegral.integral_zero, add_zero,
        hzero_off j hj t ht, hzero_off j hj a ⟨le_rfl, hab⟩]
  refine ⟨v, hv_int, hrep, ?_⟩
  filter_upwards [ae_hasDerivAt_of_eq_add_intervalIntegral hab hv_int hrep, hv_ae_prop]
    with t hdt hprop
  exact ⟨hdt, hprop.1⟩

/-- **Monotone-clock absolute continuity and Bochner velocity theorem** on an arbitrary complete
real inner product space `H`: if `a ≤ b`, `μ : ℝ → ℝ` is absolutely continuous and monotone on
`[a, b]`, `0 ≤ C₁`, `0 ≤ C₂`, and `γ : ℝ → H` satisfies
`‖γ s - γ t‖ ≤ C₁ * |μ s - μ t| + C₂ * |s - t|` on `[a, b]`, then `γ` is absolutely continuous on
`[a, b]` and admits an interval-integrable velocity `v : ℝ → H` with
`γ t = γ a + ∫ s in a..t, v s` on `[a, b]` and `HasDerivAt γ (v t) t` a.e. on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {μ : ℝ → ℝ} {C₁ C₂ a b : ℝ} (hab : a ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hμ_ac : AbsolutelyContinuousOnInterval μ a b) (hμ_mono : MonotoneOn μ (Icc a b))
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖γ s - γ t‖ ≤ C₁ * |μ s - μ t| + C₂ * |s - t|) :
    AbsolutelyContinuousOnInterval γ a b ∧
      ∃ v : ℝ → H, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (v t) t := by
  classical
  let σ : ℝ → ℝ := fun t ↦ C₁ * (μ t - μ a) + (C₂ + 1) * (t - a)
  have hσ_a : σ a = 0 := by simp [σ]
  let B : ℝ := σ b
  have hσ_cont : ContinuousOn σ (Icc a b) := by
    have hμ_cont : ContinuousOn μ (Icc a b) := by
      simpa only [uIcc_of_le hab] using hμ_ac.continuousOn
    exact (continuousOn_const.mul (hμ_cont.sub continuousOn_const)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hσ_ac : AbsolutelyContinuousOnInterval σ a b := by
    have hlin_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ (C₂ + 1) * (t - a) - C₁ * μ a) (uIcc a b) := by
      fun_prop
    exact ((hμ_ac.const_mul C₁).add hlin_cd.absolutelyContinuousOnInterval).congr fun t _ ↦ by
      dsimp [σ]; ring
  have hσ_gap : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t - s ≤ σ t - σ s := by
    intro s hs t ht hst
    have hμ_le : μ s ≤ μ t := hμ_mono hs ht hst
    have h1 : 0 ≤ C₁ * (μ t - μ s) := mul_nonneg hC₁ (sub_nonneg.mpr hμ_le)
    have h2 : 0 ≤ C₂ * (t - s) := mul_nonneg hC₂ (sub_nonneg.mpr hst)
    dsimp only [σ]
    linarith
  have hσ_mono : MonotoneOn σ (Icc a b) := fun s hs t ht hst ↦ by
    linarith [hσ_gap s hs t ht hst, sub_nonneg.mpr hst]
  have hσ_strict : StrictMonoOn σ (Icc a b) := fun s hs t ht hst ↦ by
    linarith [hσ_gap s hs t ht hst.le]
  have hB_nn : 0 ≤ B := hσ_a ▸ hσ_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  let τ : ℝ → ℝ := fun u ↦ sInf {t ∈ Icc a b | u ≤ σ t}
  have hτ_prop : ∀ u ∈ Icc 0 B, τ u ∈ Icc a b ∧ σ (τ u) = u := by
    intro u hu
    let S : Set ℝ := {t ∈ Icc a b | u ≤ σ t}
    have hS_ne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hu.2⟩
    have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S := hσ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hmem : τ u ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩
    by_contra hgt
    push Not at hgt
    have ha_lt : a < τ u := lt_of_le_of_ne hmem.1.1 fun heq ↦ by
      rw [← heq, hσ_a] at hgt
      linarith [hu.1]
    have hIcc_cont : ContinuousWithinAt σ (Icc a (τ u)) (τ u) :=
      (hσ_cont (τ u) hmem.1).mono (Icc_subset_Icc_right hmem.1.2)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp hIcc_cont (σ (τ u) - u) (sub_pos.mpr hgt)
    let t' : ℝ := max a (τ u - δ / 2)
    have ht'_mem : t' ∈ Icc a (τ u) := ⟨le_max_left _ _, max_le hmem.1.1 (by linarith)⟩
    have ht'_lt : t' < τ u := max_lt ha_lt (by linarith)
    have ht'_dist : dist t' (τ u) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
      linarith [le_max_right a (τ u - δ / 2)]
    have hclose := hδ ht'_mem ht'_dist
    rw [Real.dist_eq] at hclose
    have ht'_S : t' ∈ S := ⟨⟨ht'_mem.1, ht'_mem.2.trans hmem.1.2⟩, by
      linarith [(abs_lt.mp hclose).1]⟩
    exact not_le_of_gt ht'_lt (csInf_le hS_bdd ht'_S)
  have hτ_mono : MonotoneOn τ (Icc 0 B) := by
    intro u hu v hv huv
    by_contra hlt
    push Not at hlt
    have hsig := hσ_strict (hτ_prop v hv).1 (hτ_prop u hu).1 hlt
    rw [(hτ_prop v hv).2, (hτ_prop u hu).2] at hsig
    linarith
  have hτ_left_inv : ∀ t ∈ Icc a b, τ (σ t) = t := fun t ht ↦ by
    have hσt_mem : σ t ∈ Icc 0 B :=
      ⟨hσ_a ▸ hσ_mono ⟨le_rfl, hab⟩ ht ht.1, hσ_mono ht ⟨hab, le_rfl⟩ ht.2⟩
    rcases lt_trichotomy (τ (σ t)) t with hlt | heq | hgt
    · have := hσ_strict (hτ_prop _ hσt_mem).1 ht hlt
      rw [(hτ_prop _ hσt_mem).2] at this
      exact False.elim (lt_irrefl _ this)
    · exact heq
    · have := hσ_strict ht (hτ_prop _ hσt_mem).1 hgt
      rw [(hτ_prop _ hσt_mem).2] at this
      exact False.elim (lt_irrefl _ this)
  let η : ℝ → H := fun u ↦ γ (τ u)
  have hη_lip : LipschitzOnWith 1 η (Icc 0 B) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · simpa only [dist_comm] using this v hv u hu (le_of_not_ge huv)
    have htu := (hτ_prop u hu).1
    have htv := (hτ_prop v hv).1
    have htuv : τ u ≤ τ v := hτ_mono hu hv huv
    have hμuv : μ (τ u) ≤ μ (τ v) := hμ_mono htu htv htuv
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    dsimp only [η]
    calc ‖γ (τ u) - γ (τ v)‖
      _ ≤ C₁ * |μ (τ u) - μ (τ v)| + C₂ * |τ u - τ v| := hbound (τ u) htu (τ v) htv
      _ = C₁ * (μ (τ v) - μ (τ u)) + C₂ * (τ v - τ u) := by
          rw [abs_sub_comm (μ (τ u)), abs_sub_comm (τ u),
            abs_of_nonneg (sub_nonneg.mpr hμuv), abs_of_nonneg (sub_nonneg.mpr htuv)]
      _ ≤ σ (τ v) - σ (τ u) := by
          have hnn : 0 ≤ τ v - τ u := sub_nonneg.mpr htuv
          dsimp only [σ]
          linarith
      _ = v - u := by rw [(hτ_prop v hv).2, (hτ_prop u hu).2]
  obtain ⟨w, hw_int, hw_rep, -⟩ :=
    exists_intervalIntegrable_ae_hasDerivAt_of_lipschitzOnWith hB_nn hη_lip
  let v : ℝ → H := fun t ↦ deriv σ t • w (σ t)
  have hv_int : IntervalIntegrable v volume a b := by
    refine hσ_ac.intervalIntegrable_deriv_smul_comp_of_monotoneOn hab hσ_mono ?_
    simpa only [hσ_a] using hw_int
  have hrep : ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s := by
    intro t ht
    have hsub_uIcc : uIcc a t ⊆ uIcc a b :=
      uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
    have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hσt_mem : σ t ∈ Icc 0 B :=
      ⟨hσ_a ▸ hσ_mono ⟨le_rfl, hab⟩ ht ht.1, hσ_mono ht ⟨hab, le_rfl⟩ ht.2⟩
    have hw_at : IntervalIntegrable w volume (σ a) (σ t) := by
      rw [hσ_a]
      exact hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hB_nn]))
    have hchg := (hσ_ac.mono hsub_uIcc).integral_deriv_smul_comp_of_monotoneOn ht.1
      (hσ_mono.mono hsub_Icc) hw_at
    change ∫ s in a..t, v s = ∫ u in σ a..σ t, w u at hchg
    have hη_0 : η 0 = γ a := by
      dsimp only [η]; rw [← hσ_a, hτ_left_inv a ⟨le_rfl, hab⟩]
    have hη_t : η (σ t) = γ t := by
      dsimp only [η]; rw [hτ_left_inv t ht]
    rw [hchg, hσ_a, ← hη_t, hw_rep (σ t) hσt_mem, hη_0]
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b := by
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ γ a + ∫ s in a..t, v s) a b :=
      (LipschitzWith.const (γ a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hv_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
    exact hac.congr fun t ht ↦ (hrep t (by rwa [uIcc_of_le hab] at ht)).symm
  exact ⟨hγ_ac, v, hv_int, hrep, ae_hasDerivAt_of_eq_add_intervalIntegral hab hv_int hrep⟩

/-- Differentiable-monotone-clock specialization of
`ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le`. -/
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_monotoneOn_differentiableOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {μ : ℝ → ℝ} {C₁ C₂ a b : ℝ} (hab : a ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hμ_cont : ContinuousOn μ (Icc a b)) (hμ_mono : MonotoneOn μ (Icc a b))
    (hμ_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ μ t)
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖γ s - γ t‖ ≤ C₁ * |μ s - μ t| + C₂ * |s - t|) :
    AbsolutelyContinuousOnInterval γ a b ∧
      ∃ v : ℝ → H, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (v t) t :=
  absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le hab hC₁ hC₂
    (absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn hab hμ_cont hμ_mono hμ_diff)
    hμ_mono hbound

/-- Arbitrary-AC-scalar-clock corollary of
`ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le`: if `lam : ℝ → ℝ` is
absolutely continuous on `[a, b]` (`a ≤ b`) and `‖γ s - γ t‖ ≤ C₁ * |lam s - lam t| + C₂ * |s - t|`
on `[a, b]`, then `γ` is absolutely continuous on `[a, b]` and admits an interval-integrable
velocity `v : ℝ → H` with `γ t = γ a + ∫ s in a..t, v s` and `HasDerivAt γ (v t) t` a.e. on
`[a, b]`, obtained by setting `μ t := ∫ s in a..t, ‖deriv lam s‖`. -/
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_abs_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {lam : ℝ → ℝ} {C₁ C₂ a b : ℝ} (hab : a ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hlam : AbsolutelyContinuousOnInterval lam a b)
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖γ s - γ t‖ ≤ C₁ * |lam s - lam t| + C₂ * |s - t|) :
    AbsolutelyContinuousOnInterval γ a b ∧
      ∃ v : ℝ → H, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (v t) t := by
  let μ : ℝ → ℝ := fun t ↦ ∫ s in a..t, ‖deriv lam s‖
  have hderiv_int : IntervalIntegrable (deriv lam) volume a b := hlam.intervalIntegrable_deriv
  have hnorm_int : IntervalIntegrable (fun s ↦ ‖deriv lam s‖) volume a b := hderiv_int.norm
  have hμ_ac : AbsolutelyContinuousOnInterval μ a b :=
    hnorm_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hμ_mono : MonotoneOn μ (Icc a b) :=
    TauCeti.intervalIntegral.monotoneOn_primitive_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int
  have h_abs : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |lam s - lam t| ≤ |μ s - μ t| := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm (lam s), abs_sub_comm (μ s)]
      exact this t ht s hs (le_of_not_ge hst)
    have hsub_uIcc : uIcc s t ⊆ uIcc a b := by
      rw [uIcc_of_le hst, uIcc_of_le hab]
      exact Icc_subset_Icc hs.1 ht.2
    have hftc : lam t - lam s = ∫ u in s..t, deriv lam u :=
      ((hlam.mono hsub_uIcc).integral_deriv_eq_sub).symm
    have hnorm_le : |lam t - lam s| ≤ ∫ u in s..t, ‖deriv lam u‖ := by
      rw [hftc, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm hst
    have hsub_int : (∫ u in s..t, ‖deriv lam u‖) = μ t - μ s := by
      dsimp only [μ]
      exact (intervalIntegral.integral_interval_sub_left
        (hnorm_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])))
        (hnorm_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])))).symm
    rw [abs_sub_comm (lam s) (lam t), abs_sub_comm (μ s) (μ t),
      abs_of_nonneg (sub_nonneg.mpr (hμ_mono hs ht hst))]
    linarith
  refine absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le hab hC₁ hC₂
    hμ_ac hμ_mono fun s hs t ht ↦ ?_
  exact (hbound s hs t ht).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h_abs s hs t ht) hC₁) le_rfl)

end ACRegularity

/-! ## 2. Shifted Global Nonautonomous Cauchy–Lipschitz–Picard ODE on `[t₀, ∞)` -/

section ShiftedGlobalRay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **global ODE solution on `[t₀, ∞)`** for the time-dependent vector
field `f : ℝ → E → E` with initial value `x₀ : E` at time `t₀` if `x` is continuous on `Set.Ici t₀`,
satisfies `x t₀ = x₀`, and has derivative `f t (x t)` within `Set.Ici t₀` at every `t ∈ Set.Ici t₀`.
-/
def IsGlobalODESolutionIciOn (t₀ : ℝ) (f : ℝ → E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t

/-- Defining equality for `ODE.IsGlobalODESolutionIciOn`. -/
theorem isGlobalODESolutionIciOn_def (t₀ : ℝ) (f : ℝ → E → E) (x₀ : E) (x : ℝ → E) :
    IsGlobalODESolutionIciOn t₀ f x₀ x =
      (ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t) :=
  rfl

/-- Characterization of `ODE.IsGlobalODESolutionIciOn` by continuity, initial condition, and
within-half-line differentiability. -/
@[grind =]
theorem isGlobalODESolutionIciOn_iff {t₀ : ℝ} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E} :
    IsGlobalODESolutionIciOn t₀ f x₀ x ↔
      ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t :=
  Iff.rfl

variable {t₀ : ℝ} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}

/-- A global ODE solution on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem IsGlobalODESolutionIciOn.continuousOn (hx : IsGlobalODESolutionIciOn t₀ f x₀ x) :
    ContinuousOn x (Ici t₀) :=
  hx.1

/-- A global ODE solution on `[t₀, ∞)` is continuous on every compact interval `[t₀, T]`. -/
theorem IsGlobalODESolutionIciOn.continuousOn_Icc (hx : IsGlobalODESolutionIciOn t₀ f x₀ x)
    (T : ℝ) : ContinuousOn x (Icc t₀ T) :=
  hx.1.mono Icc_subset_Ici_self

/-- A global ODE solution on `[t₀, ∞)` satisfies the initial condition `x t₀ = x₀`. -/
theorem IsGlobalODESolutionIciOn.apply_init (hx : IsGlobalODESolutionIciOn t₀ f x₀ x) :
    x t₀ = x₀ :=
  hx.2.1

/-- A global ODE solution on `[t₀, ∞)` has derivative `f t (x t)` within `Set.Ici t₀` at every
`t ≥ t₀`. -/
theorem IsGlobalODESolutionIciOn.hasDerivWithinAt (hx : IsGlobalODESolutionIciOn t₀ f x₀ x)
    {t : ℝ} (ht : t ∈ Ici t₀) : HasDerivWithinAt x (f t (x t)) (Ici t₀) t :=
  hx.2.2 t ht

/-- A global ODE solution on `[t₀, ∞)` has right derivative `f t (x t)` within `Set.Ici t` at every
`t ≥ t₀`. -/
theorem IsGlobalODESolutionIciOn.hasDerivWithinAt_Ici (hx : IsGlobalODESolutionIciOn t₀ f x₀ x)
    {t : ℝ} (ht : t ∈ Ici t₀) : HasDerivWithinAt x (f t (x t)) (Ici t) t :=
  (hx.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)

/-- A global ODE solution on `[t₀, ∞)` has derivative `f t (x t)` within `[t₀, T]` at every
`t ∈ [t₀, T]`. -/
theorem IsGlobalODESolutionIciOn.hasDerivWithinAt_Icc (hx : IsGlobalODESolutionIciOn t₀ f x₀ x)
    (T : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) : HasDerivWithinAt x (f t (x t)) (Icc t₀ T) t :=
  (hx.hasDerivWithinAt ht.1).mono Icc_subset_Ici_self

/-- At every strictly larger time `t₀ < t`, a global ODE solution on `[t₀, ∞)` has two-sided
derivative `f t (x t)`. -/
theorem IsGlobalODESolutionIciOn.hasDerivAt (hx : IsGlobalODESolutionIciOn t₀ f x₀ x)
    {t : ℝ} (ht : t₀ < t) : HasDerivAt x (f t (x t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Time-shift equivalence** relating `ODE.IsGlobalODESolutionIciOn t₀ f x₀ x` on `[t₀, ∞)` to
`ODE.IsGlobalODESolutionIci (fun s u ↦ f (t₀ + s) u) x₀ (fun s ↦ x (t₀ + s))` on `[0, ∞)`. -/
theorem isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift :
    IsGlobalODESolutionIciOn t₀ f x₀ x ↔
      IsGlobalODESolutionIci (fun s u ↦ f (t₀ + s) u) x₀ (fun s ↦ x (t₀ + s)) := by
  have hmap_add : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun s hs ↦ by
    change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs]
  have hmap_sub : MapsTo (fun t : ℝ ↦ t - t₀) (Ici t₀) (Ici 0) := fun t ht ↦
    sub_nonneg.mpr ht
  constructor
  · intro hx
    refine ⟨hx.continuousOn.comp (continuousOn_const.add continuousOn_id) hmap_add,
      by simpa only [add_zero] using hx.apply_init, fun s hs ↦ ?_⟩
    have hadd : HasDerivWithinAt (fun τ : ℝ ↦ t₀ + τ) 1 (Ici 0) s :=
      ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
    simpa only [Function.comp_def, one_smul] using
      (hx.hasDerivWithinAt (hmap_add hs)).scomp s hadd hmap_add
  · intro hy
    refine ⟨?_, ?_, fun t ht ↦ ?_⟩
    · exact (hy.continuousOn.comp (continuousOn_id.sub continuousOn_const) hmap_sub).congr
        fun s _ ↦ by dsimp only [Function.comp_def, Pi.sub_apply, id_eq]; rw [add_sub_cancel]
    · simpa only [add_zero] using hy.apply_zero
    · have hsub : HasDerivWithinAt (fun τ : ℝ ↦ τ - t₀) 1 (Ici t₀) t :=
        ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
      have hc := (hy.hasDerivWithinAt (hmap_sub ht)).scomp t hsub hmap_sub
      simp only [Function.comp_def, add_sub_cancel, one_smul] at hc
      exact hc

/-- **Integral equation for a global ODE solution on `[t₀, ∞)`**: on a real Banach space `E`, if
`t ↦ f t (x t)` is continuous on `[t₀, ∞)`, then `x t = x₀ + ∫ s in t₀..t, f s (x s)` for all
`t ≥ t₀`. -/
theorem IsGlobalODESolutionIciOn.eq_add_intervalIntegral [CompleteSpace E]
    (hx : IsGlobalODESolutionIciOn t₀ f x₀ x) (hfx : ContinuousOn (fun t ↦ f t (x t)) (Ici t₀))
    {t : ℝ} (ht : t ∈ Ici t₀) :
    x t = x₀ + ∫ s in t₀..t, f s (x s) := by
  have hy := isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift.mp hx
  have hfy : ContinuousOn (fun s ↦ f (t₀ + s) (x (t₀ + s))) (Ici 0) :=
    hfx.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ by
      change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs]
  have heq := hy.eq_add_intervalIntegral hfy (sub_nonneg.mpr ht)
  rw [add_sub_cancel] at heq
  have hcomp : ∫ s in (0 : ℝ)..(t - t₀), f (t₀ + s) (x (t₀ + s)) = ∫ s in t₀..t, f s (x s) := by
    simpa only [add_zero, add_sub_cancel] using
      intervalIntegral.integral_comp_add_left (fun s ↦ f s (x s)) t₀ (a := 0) (b := t - t₀)
  rwa [hcomp] at heq

/-- **Converse integral characterization on `[t₀, ∞)`**: on a real Banach space `E`, a continuous
curve `x` on `[t₀, ∞)` with continuous composition `t ↦ f t (x t)` on `[t₀, ∞)` satisfying
`x t = x₀ + ∫ s in t₀..t, f s (x s)` for all `t ≥ t₀` is a global ODE solution on `[t₀, ∞)`. -/
theorem isGlobalODESolutionIciOn_of_eq_add_intervalIntegral [CompleteSpace E]
    (hx : ContinuousOn x (Ici t₀)) (hfx : ContinuousOn (fun t ↦ f t (x t)) (Ici t₀))
    (hint_eq : ∀ t ∈ Ici t₀, x t = x₀ + ∫ s in t₀..t, f s (x s)) :
    IsGlobalODESolutionIciOn t₀ f x₀ x := by
  rw [isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift]
  refine isGlobalODESolutionIci_of_eq_add_intervalIntegral
    (hx.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ by
      change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs])
    (hfx.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ by
      change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs])
    fun s hs ↦ ?_
  have hcomp : ∫ u in (0 : ℝ)..s, f (t₀ + u) (x (t₀ + u)) = ∫ u in t₀..(t₀ + s), f u (x u) := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (fun u ↦ f u (x u)) t₀ (a := 0) (b := s)
  rw [hcomp]
  exact hint_eq (t₀ + s) (by change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs])

/-- **Shifted global forward uniqueness on `[t₀, ∞)`**: if `f : ℝ → E → E` is spatially Lipschitz on
`Set.Ici t₀` with a continuous Lipschitz envelope `L : ℝ → ℝ`, then any two global ODE solutions on
`[t₀, ∞)` with the same initial value `x₀` at `t₀` coincide on `Set.Ici t₀`. -/
theorem eqOn_of_isGlobalODESolutionIciOn {t₀ : ℝ} {f : ℝ → E → E} {L : ℝ → ℝ} {x₀ : E}
    {x y : ℝ → E} (hL : ContinuousOn L (Ici t₀))
    (hf_lip : ∀ t ∈ Ici t₀, ∀ u v : E, ‖f t u - f t v‖ ≤ L t * ‖u - v‖)
    (hx : IsGlobalODESolutionIciOn t₀ f x₀ x) (hy : IsGlobalODESolutionIciOn t₀ f x₀ y) :
    EqOn x y (Ici t₀) := by
  have hL' : ContinuousOn (fun s ↦ L (t₀ + s)) (Ici 0) :=
    hL.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ by
      change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs]
  have hf_lip' :
      ∀ s ∈ Ici (0 : ℝ), ∀ u v : E, ‖f (t₀ + s) u - f (t₀ + s) v‖ ≤ L (t₀ + s) * ‖u - v‖ :=
    fun s hs u v ↦ hf_lip (t₀ + s) (by change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs]) u v
  have heq := eqOn_of_isGlobalODESolutionIci hL' hf_lip'
    (isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift.mp hx)
    (isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift.mp hy)
  intro t ht
  simpa only [add_sub_cancel] using heq (sub_nonneg.mpr ht)

/-- **Shifted global Cauchy–Lipschitz–Picard existence theorem on `[t₀, ∞)`**: on a real Banach
space `E`, if `f : ℝ → E → E` is continuous in time on `[t₀, ∞)` for every state `u : E` and
spatially Lipschitz with a continuous Lipschitz envelope `L : ℝ → ℝ` on `[t₀, ∞)`, then for every
initial value `x₀ : E` there exists a global ODE solution `x : ℝ → E` on `[t₀, ∞)`. -/
theorem exists_isGlobalODESolutionIciOn [CompleteSpace E] {t₀ : ℝ} {f : ℝ → E → E} {L : ℝ → ℝ}
    (hL : ContinuousOn L (Ici t₀))
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Ici t₀))
    (hf_lip : ∀ t ∈ Ici t₀, ∀ u v : E, ‖f t u - f t v‖ ≤ L t * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalODESolutionIciOn t₀ f x₀ x := by
  have hmap : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun s hs ↦ by
    change t₀ ≤ t₀ + s; linarith [mem_Ici.mp hs]
  have hL' : ContinuousOn (fun s ↦ L (t₀ + s)) (Ici 0) :=
    hL.comp (continuousOn_const.add continuousOn_id) hmap
  have hf' : ∀ u : E, ContinuousOn (fun s ↦ f (t₀ + s) u) (Ici 0) := fun u ↦
    (hf_cont u).comp (continuousOn_const.add continuousOn_id) hmap
  obtain ⟨y, hy⟩ := exists_isGlobalODESolutionIci hL' hf'
    (fun s hs u v ↦ hf_lip (t₀ + s) (hmap hs) u v) x₀
  refine ⟨fun t ↦ y (t - t₀), isGlobalODESolutionIciOn_iff_isGlobalODESolutionIci_shift.mpr ?_⟩
  simpa only [add_sub_cancel_left] using hy

/-- **Shifted global Cauchy–Lipschitz–Picard existence and uniqueness on `[t₀, ∞)`**: under the
hypotheses of `ODE.exists_isGlobalODESolutionIciOn`, there exists a global ODE solution `x` on
`[t₀, ∞)` and every other global ODE solution with the same initial value at `t₀` coincides with
`x` on `Set.Ici t₀`. -/
theorem existsUnique_isGlobalODESolutionIciOn [CompleteSpace E] {t₀ : ℝ} {f : ℝ → E → E}
    {L : ℝ → ℝ} (hL : ContinuousOn L (Ici t₀))
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Ici t₀))
    (hf_lip : ∀ t ∈ Ici t₀, ∀ u v : E, ‖f t u - f t v‖ ≤ L t * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalODESolutionIciOn t₀ f x₀ x ∧
      ∀ y : ℝ → E, IsGlobalODESolutionIciOn t₀ f x₀ y → EqOn y x (Ici t₀) := by
  obtain ⟨x, hx⟩ := exists_isGlobalODESolutionIciOn hL hf_cont hf_lip x₀
  exact ⟨x, hx, fun y hy ↦ eqOn_of_isGlobalODESolutionIciOn hL hf_lip hy hx⟩

end ShiftedGlobalRay

/-! ## 3. First-Order Linear Asymptotic Limit Lemma -/

section FirstOrderAsymptotic

/-- **First-order linear asymptotic limit lemma**: on any complete real normed space `E`, if
`0 < t₀`, `0 < α`, `x'` is continuous on `[t₀, ∞)`, `x` has derivative `x' t` within `[t₀, ∞)` for
all `t ≥ t₀`, and `x t + (t / α) • x' t → L` as `t → +∞`, then `x t → L` as `t → +∞`. -/
theorem tendsto_of_add_div_mul_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ α : ℝ} {x x' : ℝ → E} {L : E}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hx'_cont : ContinuousOn x' (Ici t₀))
    (hx_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (x' t) (Ici t₀) t)
    (hlim : Tendsto (fun t ↦ x t + (t / α) • x' t) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  let g : ℝ → E := fun t ↦ x t + (t / α) • x' t
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici t₀) :=
    hx_cont.add ((continuousOn_id.div_const α).smul hx'_cont)
  have hrep : ∀ t ∈ Ici t₀,
      x t - L = (t₀ / t) ^ α • (x t₀ - L) +
        t ^ (-α) • ∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L) := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hsub : Icc t₀ t ⊆ Ici t₀ := Icc_subset_Ici_self
    have hw_cont : ContinuousOn (fun s : ℝ ↦ α * s ^ (α - 1)) (Icc t₀ t) :=
      continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id (s := Icc t₀ t)) fun s hs ↦
        Or.inl (ht₀.trans_le hs.1).ne')
    have hint_g : IntervalIntegrable (fun s ↦ (α * s ^ (α - 1)) • (g s - L)) volume t₀ t :=
      (hw_cont.smul ((hg_cont.mono hsub).sub continuousOn_const)).intervalIntegrable_of_Icc ht
    have hint_L : IntervalIntegrable (fun s ↦ (α * s ^ (α - 1)) • L) volume t₀ t :=
      (hw_cont.smul continuousOn_const).intervalIntegrable_of_Icc ht
    have hftc_x : ∫ s in t₀..t, (α * s ^ (α - 1)) • g s = t ^ α • x t - t₀ ^ α • x t₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s ↦ s ^ α • x s) ht ?_ ?_ ?_
      · exact (ContinuousOn.rpow_const (continuousOn_id (s := Icc t₀ t)) fun s hs ↦
          Or.inl (ht₀.trans_le hs.1).ne').smul (hx_cont.mono hsub)
      · intro s hs
        have hs_pos : 0 < s := ht₀.trans hs.1
        have hpow : HasDerivAt (fun r : ℝ ↦ r ^ α) (α * s ^ (α - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
        have hx_d : HasDerivAt x (x' s) s := (hx_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        refine (hpow.smul hx_d).congr_deriv ?_
        have hpow_eq : α * s ^ (α - 1) * (s / α) = s ^ α := by
          calc α * s ^ (α - 1) * (s / α)
            _ = (α / α) * (s ^ (α - 1) * s) := by ring
            _ = 1 * (s ^ (α - 1) * s ^ (1 : ℝ)) := by rw [div_self hα.ne', Real.rpow_one]
            _ = s ^ α := by rw [one_mul, ← Real.rpow_add hs_pos, sub_add_cancel]
        dsimp only [g]
        rw [smul_add, smul_smul, hpow_eq, add_comm]
      · exact (hw_cont.smul (hg_cont.mono hsub)).intervalIntegrable_of_Icc ht
    have hftc_L : ∫ s in t₀..t, (α * s ^ (α - 1)) • L = (t ^ α - t₀ ^ α) • L := by
      rw [sub_smul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s ↦ s ^ α • L) ht ?_ ?_ hint_L
      · exact (ContinuousOn.rpow_const (continuousOn_id (s := Icc t₀ t)) fun s hs ↦
          Or.inl (ht₀.trans_le hs.1).ne').smul continuousOn_const
      · intro s hs
        have hs_pos : 0 < s := ht₀.trans hs.1
        exact (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).smul_const L
    have hsplit : ∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L) =
        (t ^ α • x t - t₀ ^ α • x t₀) - (t ^ α - t₀ ^ α) • L := by
      have hsub_fn : (fun s ↦ (α * s ^ (α - 1)) • (g s - L)) =
          fun s ↦ (α * s ^ (α - 1)) • g s - (α * s ^ (α - 1)) • L := by
        ext s; exact smul_sub _ _ _
      have hint_sub : ∫ s in t₀..t, ((α * s ^ (α - 1)) • g s - (α * s ^ (α - 1)) • L) =
          (∫ s in t₀..t, (α * s ^ (α - 1)) • g s) - ∫ s in t₀..t, (α * s ^ (α - 1)) • L :=
        intervalIntegral.integral_sub
          ((hw_cont.smul (hg_cont.mono hsub)).intervalIntegrable_of_Icc ht) hint_L
      rw [hsub_fn, hint_sub, hftc_x, hftc_L]
    have hscale : t ^ (-α) • ((t ^ α • x t - t₀ ^ α • x t₀) - (t ^ α - t₀ ^ α) • L) =
        x t - L - (t₀ / t) ^ α • (x t₀ - L) := by
      have hc1 : t ^ (-α) * t ^ α = 1 := by
        rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
      have hc2 : t ^ (-α) * t₀ ^ α = (t₀ / t) ^ α := by
        rw [Real.div_rpow ht₀.le ht_pos.le, div_eq_mul_inv, Real.rpow_neg ht_pos.le, mul_comm]
      rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, hc1, hc2, one_smul, sub_smul,
        smul_sub, smul_smul, smul_smul, hc1, hc2, one_smul]
      abel
    rw [hsplit, hscale]
    abel
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hlim0 : Tendsto (fun t ↦ ‖g t - L‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hlim.sub_const L).norm
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim0.eventually (Iio_mem_nhds (half_pos hε)))
  let T : ℝ := max t₀ T₁
  have hT_ge : t₀ ≤ T := le_max_left _ _
  have hT_pos : 0 < T := ht₀.trans_le hT_ge
  let C₀ : ℝ := ‖∫ s in t₀..T, (α * s ^ (α - 1)) • (g s - L)‖
  have hpow_zero : Tendsto (fun t : ℝ ↦ (t₀ / t) ^ α * ‖x t₀ - L‖ + t ^ (-α) * C₀)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t₀ / t) ^ α) atTop (𝓝 0) := by
      have heq : (fun t : ℝ ↦ (t₀ / t) ^ α) =ᶠ[atTop] (fun t : ℝ ↦ t₀ ^ α * t ^ (-α)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.div_rpow ht₀.le ht.le, div_eq_mul_inv, Real.rpow_neg ht.le]
      rw [tendsto_congr' heq]
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul (t₀ ^ α)
    simpa only [zero_mul, add_zero] using
      (h1.mul_const ‖x t₀ - L‖).add ((tendsto_rpow_neg_atTop hα).mul_const C₀)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hpow_zero.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max T T₂, fun t ht ↦ ?_⟩
  have hTt : T ≤ t := (le_max_left T T₂).trans ht
  have hT₂t : T₂ ≤ t := (le_max_right T T₂).trans ht
  have ht₀t : t₀ ≤ t := hT_ge.trans hTt
  have ht_pos : 0 < t := ht₀.trans_le ht₀t
  have hsub_t₀T : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  have hsub_Tt : Icc T t ⊆ Ici t₀ := fun _ hs ↦ hT_ge.trans hs.1
  have hw_cont_Ici : ContinuousOn (fun s : ℝ ↦ α * s ^ (α - 1)) (Ici t₀) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (ht₀.trans_le hs).ne')
  have hint_t₀T : IntervalIntegrable (fun s ↦ (α * s ^ (α - 1)) • (g s - L)) volume t₀ T :=
    ((hw_cont_Ici.mono hsub_t₀T).smul
      ((hg_cont.mono hsub_t₀T).sub continuousOn_const)).intervalIntegrable_of_Icc hT_ge
  have hint_Tt : IntervalIntegrable (fun s ↦ (α * s ^ (α - 1)) • (g s - L)) volume T t :=
    ((hw_cont_Ici.mono hsub_Tt).smul
      ((hg_cont.mono hsub_Tt).sub continuousOn_const)).intervalIntegrable_of_Icc hTt
  have hsplit_int : ∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L) =
      (∫ s in t₀..T, (α * s ^ (α - 1)) • (g s - L)) +
        ∫ s in T..t, (α * s ^ (α - 1)) • (g s - L) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_t₀T hint_Tt).symm
  have htail : ‖∫ s in T..t, (α * s ^ (α - 1)) • (g s - L)‖ ≤ (ε / 2) * t ^ α := by
    have hpt : ∀ s ∈ Ioc T t, ‖(α * s ^ (α - 1)) • (g s - L)‖ ≤ (ε / 2) * (α * s ^ (α - 1)) := by
      intro s hs
      have hs_pos : 0 < s := hT_pos.trans hs.1
      have hw_nn : 0 ≤ α * s ^ (α - 1) := mul_nonneg hα.le (Real.rpow_nonneg hs_pos.le _)
      have hgs : ‖g s - L‖ ≤ ε / 2 := by
        simpa [dist_zero_right] using (hT₁ s ((le_max_right t₀ T₁).trans hs.1.le)).le
      rw [norm_smul, Real.norm_of_nonneg hw_nn, mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left hgs hw_nn
    have hw_int_Tt : IntervalIntegrable (fun s : ℝ ↦ α * s ^ (α - 1)) volume T t :=
      (hw_cont_Ici.mono hsub_Tt).intervalIntegrable_of_Icc hTt
    have hftc_w : ∫ s in T..t, α * s ^ (α - 1) = t ^ α - T ^ α :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hT_pos.trans_le
          ((uIcc_of_le hTt).symm ▸ hs).1).ne')) hw_int_Tt
    calc ‖∫ s in T..t, (α * s ^ (α - 1)) • (g s - L)‖
      _ ≤ ∫ s in T..t, (ε / 2) * (α * s ^ (α - 1)) :=
          intervalIntegral.norm_integral_le_of_norm_le hTt (Eventually.of_forall hpt)
            (hw_int_Tt.const_mul (ε / 2))
      _ = (ε / 2) * (t ^ α - T ^ α) := by rw [intervalIntegral.integral_const_mul, hftc_w]
      _ ≤ (ε / 2) * t ^ α := by
          have hTpow : 0 ≤ T ^ α := Real.rpow_nonneg hT_pos.le _
          nlinarith [half_pos hε]
  have hnorm_rem : t ^ (-α) * ‖∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L)‖ ≤
      t ^ (-α) * C₀ + ε / 2 := by
    have h1 : ‖∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L)‖ ≤ C₀ + (ε / 2) * t ^ α := by
      rw [hsplit_int]
      exact (norm_add_le _ _).trans (add_le_add le_rfl htail)
    have hpow_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le _
    have hcancel : t ^ (-α) * ((ε / 2) * t ^ α) = ε / 2 := by
      calc t ^ (-α) * ((ε / 2) * t ^ α)
        _ = (ε / 2) * (t ^ (-α) * t ^ α) := by ring
        _ = ε / 2 := by rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc t ^ (-α) * ‖∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L)‖
      _ ≤ t ^ (-α) * (C₀ + (ε / 2) * t ^ α) := mul_le_mul_of_nonneg_left h1 hpow_nn
      _ = t ^ (-α) * C₀ + ε / 2 := by rw [mul_add, hcancel]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hrep t ht₀t]
  calc ‖(t₀ / t) ^ α • (x t₀ - L) + t ^ (-α) • ∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L)‖
    _ ≤ ‖(t₀ / t) ^ α • (x t₀ - L)‖ +
        ‖t ^ (-α) • ∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L)‖ := norm_add_le _ _
    _ = (t₀ / t) ^ α * ‖x t₀ - L‖ +
        t ^ (-α) * ‖∫ s in t₀..t, (α * s ^ (α - 1)) • (g s - L)‖ := by
        have h1_nn : 0 ≤ (t₀ / t) ^ α := Real.rpow_nonneg (div_nonneg ht₀.le ht_pos.le) _
        have h2_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1_nn, Real.norm_of_nonneg h2_nn]
    _ ≤ (t₀ / t) ^ α * ‖x t₀ - L‖ + t ^ (-α) * C₀ + ε / 2 := by linarith
    _ < ε / 2 + ε / 2 := by linarith [hT₂ t hT₂t]
    _ = ε := add_halves ε

end FirstOrderAsymptotic

/-! ## 4. Continuous-Time Opial's Lemma -/

section ContinuousOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Uniqueness of weak cluster points in `S` under anchor-distance convergence**: if
`‖x t - z‖` converges for every `z ∈ S` as `t → +∞`, and `x (t₁ k) ⇀ z₁ ∈ S`, `x (t₂ k) ⇀ z₂ ∈ S`
along sequences `t₁ k → +∞`, `t₂ k → +∞`, then `z₁ = z₂`. -/
theorem eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm
    {S : Set H} {x : ℝ → H}
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    {t₁ t₂ : ℕ → ℝ} (ht₁ : Tendsto t₁ atTop atTop) (ht₂ : Tendsto t₂ atTop atTop)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t₁ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t₂ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hnorm z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hnorm z₂ hz₂
  have hdiff : Tendsto (fun t ↦ ‖x t - z₁‖ ^ 2 - ‖x t - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have h1_lhs := hdiff.comp ht₁
  have h2_lhs := hdiff.comp ht₂
  have h1_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (t₁ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have h2_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (t₂ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have h1_rhs : Tendsto (fun k ↦ ‖x (t₁ k) - z₁‖ ^ 2 - ‖x (t₁ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (h1_inner.const_mul 2)).congr fun k ↦ (hid (x (t₁ k))).symm
  have h2_rhs : Tendsto (fun k ↦ ‖x (t₂ k) - z₁‖ ^ 2 - ‖x (t₂ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (h2_inner.const_mul 2)).congr fun k ↦ (hid (x (t₂ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique h1_lhs h1_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique h2_lhs h2_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Continuous-time Opial's lemma**: on any complete real inner product space `H`, given a
nonempty set `S : Set H` and a curve `x : ℝ → H` such that
(1) `‖x t - z‖` converges to a finite real limit as `t → +∞` for every `z ∈ S`, and
(2) every weak limit of `x (t k)` along a strictly increasing sequence `t k → +∞` belongs to `S`,
there exists a unique `x_star ∈ S` such that `x t` converges weakly to `x_star` as `t → +∞`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hcluster : ∀ (t : ℕ → ℝ) (z : H), StrictMono t → Tendsto t atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (t k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hnorm z₀ hz₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hl₀.eventually (Iio_mem_nhds (lt_add_one l₀)))
  have hbdd_tail : ∀ t ≥ T₀, ‖x t‖ ≤ l₀ + 1 + ‖z₀‖ := fun t ht ↦ by
    have hlt : ‖x t - z₀‖ < l₀ + 1 := hT₀ t ht
    calc ‖x t‖ = ‖(x t - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖x t - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ l₀ + 1 + ‖z₀‖ := by linarith
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  let t₀ : ℕ → ℝ := fun k ↦ max T₀ 0 + k
  have ht₀_strict : StrictMono t₀ := fun _ _ hij ↦ by dsimp only [t₀]; gcongr
  have ht₀_top : Tendsto t₀ atTop atTop :=
    tendsto_atTop_add_const_left atTop (max T₀ 0) tendsto_natCast_atTop_atTop
  have ht₀_bdd : Bornology.IsBounded (range fun k ↦ x (t₀ k)) :=
    isBounded_iff_forall_norm_le.mpr ⟨l₀ + 1 + ‖z₀‖, by
      rintro _ ⟨k, rfl⟩
      exact hbdd_tail (t₀ k) (by
        dsimp only [t₀]; linarith [le_max_left T₀ 0, Nat.cast_nonneg (α := ℝ) k])⟩
  obtain ⟨x_star, σ₀, hσ₀, hlim₀⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl ht₀_bdd) (fun k ↦ mem_range_self k)
  have hx_star_mem : x_star ∈ S :=
    hcluster (t₀ ∘ σ₀) x_star (ht₀_strict.comp hσ₀) (ht₀_top.comp hσ₀.tendsto_atTop) hlim₀
  have hfull : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∀ T : ℝ, ∃ t ≥ T, ε ≤ dist (f (x t)) (f x_star) := fun T ↦ hfreq T
    choose next hnext_ge hnext_dist using hfreq'
    let t : ℕ → ℝ := Nat.rec (next (max T₀ 0)) (fun k prev ↦ next (max (prev + 1) (k + 1)))
    have ht_step : ∀ k, max (t k + 1) (k + 1) ≤ t (k + 1) := fun k ↦ hnext_ge _
    have ht_ge : ∀ k, T₀ ≤ t k := fun k ↦ by
      induction k with
      | zero => exact (le_max_left T₀ 0).trans (hnext_ge (max T₀ 0))
      | succ k ih => exact ih.trans (by linarith [le_max_left (t k + 1) (k + 1), ht_step k])
    have ht_strict : StrictMono t :=
      strictMono_nat_of_lt_succ fun k ↦ by linarith [le_max_left (t k + 1) (k + 1), ht_step k]
    have ht_top : Tendsto t atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      cases k with
      | zero =>
        dsimp only [t]
        simpa using (le_max_right T₀ 0).trans (hnext_ge (max T₀ 0))
      | succ k =>
        simpa [Nat.cast_add, Nat.cast_one] using
          (le_max_right (t k + 1) ((k : ℝ) + 1)).trans (ht_step k)
    have ht_dist : ∀ k, ε ≤ dist (f (x (t k))) (f x_star) := fun k ↦ by
      cases k with
      | zero => exact hnext_dist (max T₀ 0)
      | succ k => exact hnext_dist (max (t k + 1) (k + 1))
    have ht_bdd : Bornology.IsBounded (range fun k ↦ x (t k)) :=
      isBounded_iff_forall_norm_le.mpr ⟨l₀ + 1 + ‖z₀‖, by
        rintro _ ⟨k, rfl⟩; exact hbdd_tail (t k) (ht_ge k)⟩
    obtain ⟨z, σ, hσ, hz_lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl ht_bdd) (fun k ↦ mem_range_self k)
    have hz_mem : z ∈ S :=
      hcluster (t ∘ σ) z (ht_strict.comp hσ) (ht_top.comp hσ.tendsto_atTop) hz_lim
    have hz_eq : z = x_star :=
      eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm hnorm
        (ht_top.comp hσ.tendsto_atTop) (ht₀_top.comp hσ₀.tendsto_atTop) hz_mem hx_star_mem
        hz_lim hlim₀
    have hf_lim : Tendsto (fun k ↦ f (x (t (σ k)))) atTop (𝓝 (f x_star)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz_eq ▸ hz_lim)) f
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hf_lim ε hε
    exact not_lt_of_ge (ht_dist (σ K)) (hK K le_rfl)
  refine ⟨x_star, ⟨hx_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end ContinuousOpial

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_add_two_pi_mul (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c + (k : ℝ) * (2 * Real.pi)) atTop atTop :=
  tendsto_atTop_add_const_left atTop c
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))

private lemma tendsto_nat_floor_max_zero :
    Tendsto (fun t : ℝ ↦ ⌊max t 0⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨N, fun t ht ↦ ?_⟩
  exact Nat.le_floor (ht.trans (le_max_left t 0))

private lemma lp_single_two_norm_one (n : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

/-- Positive active witness for `ODE.tendsto_of_add_div_mul_hasDerivWithinAt` on the
infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`:
`x t = e₀ + (1 / t) • e₁` satisfies `x t + (t / 2) • x' t → e₀` and `x t → e₀` with `e₀ ≠ 0`. -/
theorem tendsto_of_add_div_mul_hasDerivWithinAt_lp_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let L : H := lp.single 2 0 (1 : ℝ)
    let v : H := lp.single 2 1 (1 : ℝ)
    let x : ℝ → H := fun t ↦ L + (1 / t) • v
    let x' : ℝ → H := fun t ↦ (-(1 / t ^ 2)) • v
    L ≠ 0 ∧ ContinuousOn x' (Ici 1) ∧
      (∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (x' t) (Ici 1) t) ∧
      Tendsto (fun t ↦ x t + (t / 2) • x' t) atTop (𝓝 L) ∧
      Tendsto x atTop (𝓝 L) := by
  intro H L v x x'
  have hL_ne : L ≠ 0 := by
    intro h0
    have h1 := lp_single_two_norm_one 0
    rw [show lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) = L from rfl, h0, norm_zero] at h1
    norm_num at h1
  have hx'_cont : ContinuousOn x' (Ici (1 : ℝ)) := by
    have hs : ContinuousOn (fun t : ℝ ↦ -(1 / t ^ 2)) (Ici (1 : ℝ)) :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
        (pow_pos (lt_of_lt_of_le zero_lt_one ht) 2).ne').neg
    exact hs.smul continuousOn_const
  have hx_deriv : ∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (x' t) (Ici 1) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / t ^ 2)) t := by
      simpa only [one_div] using hasDerivAt_inv ht_pos.ne'
    exact ((hinv.smul_const v).const_add L).hasDerivWithinAt
  have hlim : Tendsto (fun t ↦ x t + (t / 2) • x' t) atTop (𝓝 L) := by
    have heq : (fun t ↦ x t + (t / 2) • x' t) =ᶠ[atTop] fun t ↦ L + (1 / (2 * t)) • v := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_ne : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht).ne'
      dsimp only [x, x']
      rw [add_assoc, smul_smul, ← add_smul]
      congr 2
      field_simp [ht_ne]
      ring
    rw [tendsto_congr' heq]
    have hinv0 : Tendsto (fun t : ℝ ↦ 1 / (2 * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hinv0.smul_const v)
  exact ⟨hL_ne, hx'_cont, hx_deriv, hlim,
    tendsto_of_add_div_mul_hasDerivWithinAt zero_lt_one (by norm_num) hx'_cont hx_deriv hlim⟩

/-- Sharpness (negative) witness for `0 < α` in `ODE.tendsto_of_add_div_mul_hasDerivWithinAt`:
on `ℝ` with `t₀ = 1` and `α = -1 < 0`, the linear trajectory `x t = t` satisfies
`x t + (t / (-1)) * x' t = 0 → 0`, yet `x` diverges and has no real limit. -/
theorem not_tendsto_of_add_div_mul_neg_alpha_witness :
    let x : ℝ → ℝ := fun t ↦ t
    let x' : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn x' (Ici 1) ∧
      (∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (x' t) (Ici 1) t) ∧
      Tendsto (fun t ↦ x t + (t / (-1 : ℝ)) • x' t) atTop (𝓝 0) ∧
      ¬ ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
  intro x x'
  refine ⟨continuousOn_const, fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt, ?_, ?_⟩
  · have heq : (fun t : ℝ ↦ x t + (t / (-1 : ℝ)) • x' t) = fun _ ↦ 0 := by
      ext t; dsimp [x, x']; ring
    rw [heq]
    exact tendsto_const_nhds
  · rintro ⟨L, hL⟩
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hL.eventually (Iio_mem_nhds (lt_add_one L)))
    have hlt := hT (max T (L + 2)) (le_max_left _ _)
    linarith [le_max_right T (L + 2)]

/-- Positive and negative witnesses for `ODE.IsGlobalODESolutionIciOn` and
`ODE.eqOn_of_isGlobalODESolutionIciOn` on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`: `t ↦ (1 / t) • e₀` is the unique global solution on `[1, ∞)` of
`x'(t) = -(1 / t) • x(t)` with `x 1 = e₀`, while the constant curve `e₀` is not a solution. -/
theorem isGlobalODESolutionIciOn_lp_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    let f : ℝ → H → H := fun t u ↦ (-(1 / t)) • u
    let x : ℝ → H := fun t ↦ (1 / t) • x₀
    IsGlobalODESolutionIciOn 1 f x₀ x ∧
      ¬ IsGlobalODESolutionIciOn 1 f x₀ (fun _ ↦ x₀) ∧
      ∀ y : ℝ → H, IsGlobalODESolutionIciOn 1 f x₀ y → EqOn y x (Ici 1) := by
  intro H x₀ f x
  have hx_sol : IsGlobalODESolutionIciOn 1 f x₀ x := by
    refine ⟨?_, by simp [x], fun t ht ↦ ?_⟩
    · exact (continuousOn_const.div continuousOn_id fun t ht ↦
        (lt_of_lt_of_le zero_lt_one ht).ne').smul continuousOn_const
    · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / t ^ 2)) t := by
        simpa only [one_div] using hasDerivAt_inv ht_pos.ne'
      refine (hinv.smul_const x₀).hasDerivWithinAt.congr_deriv ?_
      dsimp only [f, x]
      rw [smul_smul]
      congr 1
      field_simp [ht_pos.ne']
  have hnot : ¬ IsGlobalODESolutionIciOn 1 f x₀ (fun _ ↦ x₀) := by
    intro h
    have hd1 : HasDerivAt (fun _ : ℝ ↦ x₀) (f 2 x₀) 2 := h.hasDerivAt (by norm_num)
    have hd0 : HasDerivAt (fun _ : ℝ ↦ x₀) 0 2 := hasDerivAt_const 2 x₀
    have heq : f 2 x₀ = 0 := hd1.unique hd0
    have hnorm : ‖f 2 x₀‖ = 0 := by rw [heq, norm_zero]
    dsimp only [f] at hnorm
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num),
      show x₀ = lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) from rfl,
      lp_single_two_norm_one 0, mul_one] at hnorm
    norm_num at hnorm
  have hL : ContinuousOn (fun t : ℝ ↦ |1 / t|) (Ici 1) :=
    continuous_abs.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le zero_lt_one ht).ne')
  have hlip : ∀ t ∈ Ici (1 : ℝ), ∀ u v : H, ‖f t u - f t v‖ ≤ |1 / t| * ‖u - v‖ := by
    intro t _ u v
    dsimp only [f]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
  exact ⟨hx_sol, hnot, fun y hy ↦ eqOn_of_isGlobalODESolutionIciOn hL hlip hy hx_sol⟩

/-- Positive infinite-dimensional witness for
`ODE.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm` on `lp (fun _ : ℕ ↦ ℝ) 2`:
`x t = lp.single 2 ⌊max t 0⌋₊ 1` satisfies all hypotheses of continuous-time Opial's lemma with
`S = {0}` and converges weakly to `0`, while failing strong convergence since `‖x t‖ = 1`
everywhere. -/
theorem opial_lp_weak_not_strong_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let S : Set H := {0}
    let x : ℝ → H := fun t ↦ lp.single 2 ⌊max t 0⌋₊ (1 : ℝ)
    S.Nonempty ∧
      (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      (∀ (t : ℕ → ℝ) (z : H), StrictMono t → Tendsto t atTop atTop →
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (t k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) ∧
      (∃! x_star : H, x_star ∈ S ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star))) ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  intro H S x
  have hx_norm : ∀ t : ℝ, ‖x t‖ = 1 := fun t ↦ lp_single_two_norm_one ⌊max t 0⌋₊
  have hx_weak : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    TauCeti.tendsto_toWeakSpace_lp_single_two.comp tendsto_nat_floor_max_zero
  have hS_ne : S.Nonempty := singleton_nonempty 0
  have hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) := by
    rintro z rfl
    refine ⟨1, tendsto_const_nhds.congr fun t ↦ ?_⟩
    rw [sub_zero, hx_norm t]
  have hcluster : ∀ (t : ℕ → ℝ) (z : H), StrictMono t → Tendsto t atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (t k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S := by
    intro t z _ ht_top hlim
    have h0 : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t k))) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
      hx_weak.comp ht_top
    exact Set.mem_singleton_iff.mpr ((toWeakSpace ℝ H).injective (tendsto_nhds_unique hlim h0))
  have hnot_strong : ¬ Tendsto x atTop (𝓝 0) := by
    intro hstr
    have hnorm_lim : Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 ‖(0 : H)‖) := hstr.norm
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [hx_norm, norm_zero] using hnorm_lim
    exact zero_ne_one (tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ))))
  exact ⟨hS_ne, hnorm, hcluster,
    existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm hS_ne hnorm hcluster, hnot_strong⟩

/-- Sharpness (negative) witness for hypothesis `(1)` (anchor-distance convergence) in
`ODE.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm`: on `ℝ`, `x = Real.sin` has all
weak cluster points inside `S = [-1, 1]`, yet `|sin t - z|` does not converge and `sin` has no
weak limit. -/
theorem opial_sharpness_without_norm_conv_witness :
    let S : Set ℝ := Icc (-1) 1
    let x : ℝ → ℝ := Real.sin
    S.Nonempty ∧
      (∀ (t : ℕ → ℝ) (z : ℝ), StrictMono t → Tendsto t atTop atTop →
        Tendsto (fun k ↦ toWeakSpace ℝ ℝ (x (t k))) atTop (𝓝 (toWeakSpace ℝ ℝ z)) → z ∈ S) ∧
      (¬ ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      ¬ ∃ x_star : ℝ, x_star ∈ S ∧
        Tendsto (fun t ↦ toWeakSpace ℝ ℝ (x t)) atTop (𝓝 (toWeakSpace ℝ ℝ x_star)) := by
  intro S x
  have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
  have hcluster : ∀ (t : ℕ → ℝ) (z : ℝ), StrictMono t → Tendsto t atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ ℝ (x (t k))) atTop (𝓝 (toWeakSpace ℝ ℝ z)) → z ∈ S := by
    intro t z _ _ hlim
    have hz_real : Tendsto (fun k ↦ Real.sin (t k)) atTop (𝓝 z) := by
      simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
        (ContinuousLinearMap.id ℝ ℝ)
    exact isClosed_Icc.mem_of_tendsto hz_real
      (Eventually.of_forall fun k ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  have hnot_weak : ¬ ∃ x_star : ℝ, x_star ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ ℝ (x t)) atTop (𝓝 (toWeakSpace ℝ ℝ x_star)) := by
    rintro ⟨x_star, _, hlim⟩
    have hreal : Tendsto Real.sin atTop (𝓝 x_star) := by
      simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
        (ContinuousLinearMap.id ℝ ℝ)
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 x_star) :=
      (hreal.comp (tendsto_add_two_pi_mul (Real.pi / 2))).congr fun k ↦ by
        simp [Real.sin_add_nat_mul_two_pi]
    have h2 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 x_star) :=
      (hreal.comp (tendsto_add_two_pi_mul (-(Real.pi / 2)))).congr fun k ↦ by
        simp [Real.sin_add_nat_mul_two_pi]
    linarith [tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ))),
      tendsto_nhds_unique h2 (tendsto_const_nhds (x := (-1 : ℝ)))]
  have hnot_norm : ¬ ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) := by
    intro h
    obtain ⟨l, hl⟩ := h 0 (by simp [S])
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 l) :=
      (hl.comp (tendsto_add_two_pi_mul (Real.pi / 2))).congr fun k ↦ by
        simp [x, Real.sin_add_nat_mul_two_pi]
    have h2 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 l) :=
      (hl.comp (tendsto_add_two_pi_mul 0)).congr fun k ↦ by
        dsimp only [Function.comp_def, x]
        rw [Real.sin_add_nat_mul_two_pi]
        simp
    linarith [tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ))),
      tendsto_nhds_unique h2 (tendsto_const_nhds (x := (0 : ℝ)))]
  exact ⟨hS_ne, hcluster, hnot_norm, hnot_weak⟩

/-- Sharpness (negative) witness for hypothesis `(2)` (weak-cluster membership in `S`) in
`ODE.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm` on `lp (fun _ : ℕ ↦ ℝ) 2`:
taking `S = {e₀}` and `x t = lp.single 2 ⌊max t 0⌋₊ 1`, `‖x t - e₀‖ → √2` for all `z ∈ S`,
yet `x t ⇀ 0 ∉ S`, so `x` does not converge weakly to any element of `S`. -/
theorem opial_sharpness_without_cluster_mem_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let S : Set H := {e₀}
    let x : ℝ → H := fun t ↦ lp.single 2 ⌊max t 0⌋₊ (1 : ℝ)
    S.Nonempty ∧
      (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      ¬ ∃ x_star : H, x_star ∈ S ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  intro H e₀ S x
  have hS_ne : S.Nonempty := singleton_nonempty e₀
  have hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) := by
    rintro z (rfl : z = e₀)
    refine ⟨Real.sqrt 2, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hfl : 1 ≤ ⌊max t 0⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using ht.trans (le_max_left t 0))
    have hne : ⌊max t 0⌋₊ ≠ 0 := by omega
    have hsq : ‖x t - e₀‖ ^ 2 = 2 := by
      have hinner0 : ⟪x t, e₀⟫_ℝ = 0 := by
        dsimp only [x, e₀]
        rw [lp.inner_single_left, lp.single_apply_ne (hij := hne), inner_zero_right]
      rw [norm_sub_sq_real, lp_single_two_norm_one, lp_single_two_norm_one, hinner0]
      norm_num
    exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq)).symm
  have hnot_weak : ¬ ∃ x_star : H, x_star ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    rintro ⟨x_star, hx_mem, hlim⟩
    rw [Set.mem_singleton_iff] at hx_mem
    subst hx_mem
    have h0 : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
      TauCeti.tendsto_toWeakSpace_lp_single_two.comp tendsto_nat_floor_max_zero
    have heq : (e₀ : H) = 0 := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hlim h0)
    have h1 := lp_single_two_norm_one 0
    rw [show lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) = e₀ from rfl, heq, norm_zero] at h1
    norm_num at h1
  exact ⟨hS_ne, hnorm, hnot_weak⟩

end Witnesses

end ODE
