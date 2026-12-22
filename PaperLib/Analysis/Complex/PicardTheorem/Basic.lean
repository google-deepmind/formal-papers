module

public import PaperLib.Analysis.Complex.PicardTheorem.ModularCover
public import TauCeti.Analysis.Complex.RiemannSurface.SphereMap

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Picard's Little Theorem and Great Picard's Theorem

This module proves **Picard's Little Theorem**, **Great Picard's Theorem**, and the **Picard
exceptional-value theorem** at an essential singularity at infinity, using the modular `j`-covering
of `ℂ \ {0, 1728}` built in `PaperLib.Analysis.Complex.PicardTheorem.ModularCover` and
TauCeti's modular invariant `j`.

1. **Picard's Little Theorem**:
   - `Complex.eq_const_of_differentiable_omits_two`: an entire function `f : ℂ → ℂ` omitting two
     distinct finite values is constant.
   - `Complex.sphereMap_eq_const_of_meromorphic_omits_three`: a globally meromorphic function
     `f : ℂ → ℂ` whose sphere map `TauCeti.RiemannSurface.sphereMap f : ℂ → OnePoint ℂ` omits three
     distinct values in `OnePoint ℂ` has constant `sphereMap f`.
   - `Complex.eq_const_of_meromorphicNF_omits_three`: if `f` is globally in meromorphic normal
     form and its `sphereMap` omits three distinct values in `OnePoint ℂ`, then `f` is constant.
2. **Great Picard's Theorem**:
   - `Complex.meromorphicAt_zero_of_differentiableOn_omits_zero_1728`: normalized form on
     `Metric.ball 0 r \ {0}` for holomorphic functions omitting `0` and `1728`.
   - `Complex.meromorphicAt_of_differentiableOn_puncturedBall_omits_two`: holomorphic functions
     on a punctured ball `Metric.ball c r \ {c}` omitting two distinct finite values are
     meromorphic at `c`.
   - `Complex.meromorphicAt_toMeromorphicNFOn_of_omits_three`: for any `MeromorphicOn f
     (Metric.ball c r \ {c})` whose `sphereMap f` omits three distinct values in `OnePoint ℂ` on
     `Metric.ball c r \ {c}`, its normal form `toMeromorphicNFOn f (Metric.ball c r \ {c})` is
     meromorphic at `c`.
   - `Complex.meromorphicAt_of_meromorphicNFOn_puncturedBall_omits_three`: if `f` is in meromorphic
     normal form on `Metric.ball c r \ {c}` and `sphereMap f` omits three distinct values in
     `OnePoint ℂ`, then `MeromorphicAt f c`.
3. **Picard exceptional values at infinity and power compositions**:
   - `Complex.picardExceptionalSphere`: values in `OnePoint ℂ` with finite `sphereMap`-preimage.
   - `Complex.encard_picardExceptionalSphere_le_two` and
     `Complex.encard_picardExceptionalSphere_le_two_of_meromorphicNF`: at most two Picard
     exceptional values in `OnePoint ℂ` for meromorphic functions with an essential singularity at
     infinity.
   - `Complex.picardExceptional`: finite values not attained at analytic points along any sequence
     tending to infinity in norm.
   - `Complex.encard_picardExceptional_toMeromorphicNFOn_le_two`,
     `Complex.encard_picardExceptional_le_two_of_meromorphicNF`, and
     `Complex.encard_picardExceptional_le_two_of_differentiable`: `encard ≤ 2` bounds.
   - `Complex.exists_tendsto_norm_atTop_analyticAt_eq_of_three_distinct`: given any three distinct
     complex values, at least one is attained by `f` at points of analyticity along a sequence
     tending to infinity in norm.
   - `Complex.meromorphic_comp_pow`, `Complex.meromorphicNFOn_comp_pow`, and
     `Complex.not_meromorphicAt_inv_zero_comp_pow`: precomposition `z ↦ f (z ^ m)` (`1 ≤ m`)
     preserves global meromorphicity, meromorphic normal form, and essential singularity at `∞`.
4. **Sharpness and non-vacuity witnesses**: `Complex.exp` is entire, has an essential singularity
   at infinity, omits `0` and `∞`, and attains every nonzero complex value along an unbounded
   sequence (`Complex.exp_picard_sharpness_witness`).

## Main declarations

* `Complex.eq_const_of_differentiable_omits_two`: Picard's Little Theorem for entire functions.
* `Complex.sphereMap_eq_const_of_meromorphic_omits_three`: Picard's Little Theorem for meromorphic
  functions (sphere-map form).
* `Complex.eq_const_of_meromorphicNF_omits_three`: Picard's Little Theorem for meromorphic functions
  in normal form.
* `Complex.meromorphicAt_zero_of_differentiableOn_omits_zero_1728`: normalized Great Picard Theorem.
* `Complex.meromorphicAt_of_differentiableOn_puncturedBall_omits_two`: Great Picard Theorem for
  holomorphic functions on a punctured ball.
* `Complex.meromorphicAt_toMeromorphicNFOn_of_omits_three`: Great Picard Theorem for arbitrary
  `MeromorphicOn` functions (conclusion on the normal form).
* `Complex.meromorphicAt_of_meromorphicNFOn_puncturedBall_omits_three`: Great Picard Theorem for
  `MeromorphicNFOn` functions on a punctured ball.
* `Complex.picardExceptionalSphere`, `Complex.encard_picardExceptionalSphere_le_two`,
  `Complex.encard_picardExceptionalSphere_le_two_of_meromorphicNF`: sphere-valued Picard
  exceptional set and its cardinality bound `≤ 2`.
* `Complex.picardExceptional`, `Complex.encard_picardExceptional_toMeromorphicNFOn_le_two`,
  `Complex.encard_picardExceptional_le_two_of_meromorphicNF`,
  `Complex.encard_picardExceptional_le_two_of_differentiable`,
  `Complex.exists_tendsto_norm_atTop_analyticAt_eq_of_three_distinct`: finite Picard exceptional
  set and unbounded analytic preimage theorems.
* `Complex.meromorphic_comp_pow`, `Complex.meromorphicNFOn_comp_pow`,
  `Complex.not_meromorphicAt_inv_zero_comp_pow`: preservation under `z ↦ f (z ^ m)` (`1 ≤ m`).
* `Complex.exp_picard_sharpness_witness`: sharpness witness via `Complex.exp`.

## References

* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Matrix Metric OnePoint Set Topology UpperHalfPlane
  TauCeti TauCeti.ModularForm TauCeti.ModularGroup TauCeti.RiemannSurface
open scoped ContDiff Manifold MatrixGroups Real

namespace Complex

/-! ### 1. Picard's Little Theorem (Entire Case) -/

/-- Normalized Picard's Little Theorem: an entire function omitting `0` and `1728` is constant. -/
private theorem eq_const_of_differentiable_omits_zero_1728 {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : ∀ z, g z ≠ 0) (hg1728 : ∀ z, g z ≠ 1728) :
    ∀ z w : ℂ, g z = g w := by
  obtain ⟨H, -, hH_diff, -, hH_j⟩ :=
    exists_differentiableOn_lift_j_of_convex isOpen_univ convex_univ ⟨0, mem_univ 0⟩
      hg.differentiableOn (fun z _ ↦ hg0 z) (fun z _ ↦ hg1728 z)
  let c : ℂ → ℂ := fun z ↦ ((H z : ℂ) - I) / ((H z : ℂ) + I)
  have hc_diff : Differentiable ℂ c := fun z ↦ by
    have hHz := hH_diff.differentiableAt (isOpen_univ.mem_nhds (mem_univ z))
    exact (hHz.sub (differentiableAt_const I)).div (hHz.add (differentiableAt_const I))
      (TauCeti.add_I_ne_zero_of_im_nonneg (H z).im_pos.le)
  have hc_bdd : Bornology.IsBounded (range c) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact le_of_lt ((TauCeti.norm_sub_I_div_add_I_lt_one_iff
      (TauCeti.add_I_ne_zero_of_im_nonneg (H z).im_pos.le)).mpr (H z).im_pos)
  intro z w
  have hHzw : (H z : ℂ) = (H w : ℂ) :=
    TauCeti.injOn_sub_I_div_add_I
      (TauCeti.add_I_ne_zero_of_im_nonneg (H z).im_pos.le)
      (TauCeti.add_I_ne_zero_of_im_nonneg (H w).im_pos.le)
      (hc_diff.apply_eq_apply_of_bounded hc_bdd z w)
  rw [← hH_j z (mem_univ z), ← hH_j w (mem_univ w), UpperHalfPlane.ext hHzw]

/-- **Picard's Little Theorem (entire functions)**: an entire function `f : ℂ → ℂ` that omits two
distinct complex values `a ≠ b` is constant. -/
theorem eq_const_of_differentiable_omits_two {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b : ℂ} (hab : a ≠ b) (ha : ∀ z, f z ≠ a) (hb : ∀ z, f z ≠ b) :
    ∀ z w : ℂ, f z = f w := by
  let g : ℂ → ℂ := fun z ↦ 1728 * (f z - a) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hg : Differentiable ℂ g := ((hf.sub_const a).const_mul 1728).div_const (b - a)
  have hg0 : ∀ z, g z ≠ 0 := fun z ↦
    div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ha z))) hba
  have hg1728 : ∀ z, g z ≠ 1728 := fun z h ↦ by
    have hmul : 1728 * (f z - a) = 1728 * (b - a) := (div_eq_iff hba).mp h
    have hsub : f z - a = b - a := mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hmul
    exact hb z (by linear_combination hsub)
  have hconst := eq_const_of_differentiable_omits_zero_1728 hg hg0 hg1728
  intro z w
  have hzw := hconst z w
  dsimp only [g] at hzw
  have hmul : 1728 * (f z - a) = 1728 * (f w - a) :=
    mul_right_cancel₀ hba ((div_eq_div_iff hba hba).mp hzw)
  have hsub : f z - a = f w - a := mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hmul
  linear_combination hsub

/-! ### 2. Great Picard's Theorem (Normalized and Holomorphic Punctured-Disc Cases) -/

/-- **Great Picard's Theorem (normalized form)**: if `g : ℂ → ℂ` is holomorphic on the punctured
open ball `Metric.ball 0 r \ {0}` (`0 < r`) and omits both `0` and `1728`, then `g` is meromorphic
at `0`. -/
theorem meromorphicAt_zero_of_differentiableOn_omits_zero_1728 {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 r \ {0}))
    (hg0 : ∀ z ∈ ball 0 r \ {0}, g z ≠ 0) (hg1728 : ∀ z ∈ ball 0 r \ {0}, g z ≠ 1728) :
    _root_.MeromorphicAt g 0 := by
  let L : Set ℂ := {w : ℂ | w.re < Real.log r}
  have hL_open : IsOpen L := isOpen_lt Complex.continuous_re continuous_const
  have hL_conv : Convex ℝ L := by
    intro x hx y hy s t hs ht hst
    change (s • x + t • y).re < Real.log r
    have hx' : x.re < Real.log r := hx
    have hy' : y.re < Real.log r := hy
    have hre : (s • x + t • y).re = s * x.re + t * y.re := by
      simp [add_re, real_smul]
    rw [hre]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · have h1 : s * x.re < s * Real.log r := mul_lt_mul_of_pos_left hx' hs_pos
      have h2 : t * y.re ≤ t * Real.log r := mul_le_mul_of_nonneg_left hy'.le ht
      have h3 : s * Real.log r + t * Real.log r = Real.log r := by
        rw [← add_mul, hst, one_mul]
      linarith
  have hL_ne : L.Nonempty := ⟨((Real.log r - 1 : ℝ) : ℂ), by simp [L]⟩
  have hexp_maps : MapsTo Complex.exp L (ball 0 r \ {0}) := fun w hw ↦ by
    refine ⟨?_, Complex.exp_ne_zero w⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr)
  obtain ⟨H, hH_cont, hH_diff, hH_free, hH_j⟩ :=
    exists_differentiableOn_lift_j_of_convex hL_open hL_conv hL_ne
      (hg.comp Complex.differentiable_exp.differentiableOn hexp_maps)
      (fun w hw ↦ hg0 _ (hexp_maps hw)) (fun w hw ↦ hg1728 _ (hexp_maps hw))
  have hshift_maps : MapsTo (fun w : ℂ ↦ w + 2 * π * I) L L := fun w hw ↦ by
    change (w + 2 * π * I).re < Real.log r
    have hw' : w.re < Real.log r := hw
    simpa [add_re, mul_re] using hw'
  have hHshift_cont : ContinuousOn (fun w ↦ H (w + 2 * π * I)) L :=
    hH_cont.comp (continuous_id.add continuous_const).continuousOn hshift_maps
  obtain ⟨A, hA⟩ := exists_sl2z_smul_eq_of_j_comp_eq hL_conv.isPreconnected hL_ne hH_cont
    hHshift_cont hH_free (fun w hw ↦ hH_free _ (hshift_maps hw))
    (fun w hw ↦ by
      rw [hH_j w hw, hH_j _ (hshift_maps hw), Function.comp_apply, Function.comp_apply,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  rcases lt_or_eq_of_le (abs_trace_le_two_of_period_smul hH_diff hA) with htr_lt | htr_eq
  · exact meromorphicAt_zero_of_elliptic_lift hr hg hH_diff hH_j hA htr_lt
  · exact meromorphicAt_zero_of_parabolic_lift hr hH_diff hH_j hA htr_eq

/-- **Great Picard's Theorem (holomorphic punctured-ball form)**: if `f : ℂ → ℂ` is holomorphic on
`Metric.ball c r \ {c}` (`0 < r`) and omits two distinct finite values `a ≠ b`, then `f` is
meromorphic at `c`. -/
theorem meromorphicAt_of_differentiableOn_puncturedBall_omits_two {c : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball c r \ {c}))
    {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ z ∈ ball c r \ {c}, f z ≠ a) (hb : ∀ z ∈ ball c r \ {c}, f z ≠ b) :
    _root_.MeromorphicAt f c := by
  let g : ℂ → ℂ := fun w ↦ 1728 * (f (w + c) - a) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hmaps : MapsTo (fun w : ℂ ↦ w + c) (ball 0 r \ {0}) (ball c r \ {c}) := fun w hw ↦
    ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hw.1, fun h ↦ by
      have hwc : w + c = c := h
      exact hw.2 (mem_singleton_iff.mpr (by linear_combination hwc))⟩
  have hg_diff : DifferentiableOn ℂ g (ball 0 r \ {0}) :=
    (((hf.comp (differentiableOn_id.add (differentiableOn_const c)) hmaps).sub
      (differentiableOn_const a)).const_mul 1728).div_const (b - a)
  have hg0 : ∀ w ∈ ball 0 r \ {0}, g w ≠ 0 := fun w hw ↦
    div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ha _ (hmaps hw)))) hba
  have hg1728 : ∀ w ∈ ball 0 r \ {0}, g w ≠ 1728 := fun w hw h ↦ by
    have hmul : 1728 * (f (w + c) - a) = 1728 * (b - a) := (div_eq_iff hba).mp h
    have hsub : f (w + c) - a = b - a := mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hmul
    exact hb _ (hmaps hw) (by linear_combination hsub)
  have hg_mero := meromorphicAt_zero_of_differentiableOn_omits_zero_1728 hr hg_diff hg0 hg1728
  have hf_shift : _root_.MeromorphicAt (f ∘ fun w ↦ w + c) 0 := by
    have hlin : _root_.MeromorphicAt (fun w ↦ g w * (b - a) / 1728 + a) 0 :=
      ((hg_mero.mul (_root_.MeromorphicAt.const (b - a) 0)).div
        (_root_.MeromorphicAt.const 1728 0)).add (_root_.MeromorphicAt.const a 0)
    refine hlin.congr (EventuallyEq.of_eq (funext fun w ↦ ?_))
    dsimp only [g, Function.comp_apply]
    field_simp
    ring
  simpa using (_root_.meromorphicAt_comp_add_const_iff_meromorphicAt (c := c) (x := 0)).mp hf_shift

/-! ### 3. General Meromorphic Picard Theorems (Little & Great) -/

private theorem rsMeromorphicAt_iff {f : ℂ → ℂ} {z : ℂ} :
    TauCeti.RiemannSurface.MeromorphicAt f z ↔ _root_.MeromorphicAt f z := by
  rw [TauCeti.RiemannSurface.meromorphicAt_def]; simp [chartAt_self_eq]

private theorem rsMeromorphicOrderAt_eq {f : ℂ → ℂ} {z : ℂ} :
    TauCeti.RiemannSurface.meromorphicOrderAt f z = _root_.meromorphicOrderAt f z := by
  rw [TauCeti.RiemannSurface.meromorphicOrderAt_def]; simp [chartAt_self_eq]

private def mobiusFun (M : GL (Fin 2) ℂ) (g : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ (M 0 0 * g z + M 0 1) / (M 1 0 * g z + M 1 1)

private theorem mobiusFun_meromorphicAt (M : GL (Fin 2) ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hg : _root_.MeromorphicAt g z) :
    _root_.MeromorphicAt (mobiusFun M g) z :=
  ((_root_.MeromorphicAt.const (M 0 0) z |>.mul hg).add (_root_.MeromorphicAt.const (M 0 1) z)).div
    ((_root_.MeromorphicAt.const (M 1 0) z |>.mul hg).add (_root_.MeromorphicAt.const (M 1 1) z))

/-- **Picard's Little Theorem (meromorphic functions, sphere-map form)**: if `f : ℂ → ℂ` is
meromorphic on `ℂ` and `sphereMap f : ℂ → OnePoint ℂ` omits three pairwise distinct values
`a₁, a₂, a₃ : OnePoint ℂ`, then `sphereMap f` is constant. -/
theorem sphereMap_eq_const_of_meromorphic_omits_three {f : ℂ → ℂ} (hf : Meromorphic f)
    {a₁ a₂ a₃ : OnePoint ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : ∀ z : ℂ, sphereMap f z ≠ a₁) (h2 : ∀ z : ℂ, sphereMap f z ≠ a₂)
    (h3 : ∀ z : ℂ, sphereMap f z ≠ a₃) :
    ∀ z w : ℂ, sphereMap f z = sphereMap f w := by
  obtain ⟨M₀, hM₀0, hM₀1, hM₀inf⟩ := OnePoint.exists_smul_zero_one_infty_eq h12 h13 h23
  let M : GL (Fin 2) ℂ := M₀⁻¹
  have hMa₁ : M • a₁ = ((0 : ℂ) : OnePoint ℂ) := by rw [← hM₀0, inv_smul_smul]
  have hMa₂ : M • a₂ = ((1 : ℂ) : OnePoint ℂ) := by rw [← hM₀1, inv_smul_smul]
  have hMa₃ : M • a₃ = (∞ : OnePoint ℂ) := by rw [← hM₀inf, inv_smul_smul]
  have hne_inf : ∀ z : ℂ, M • sphereMap f z ≠ (∞ : OnePoint ℂ) := fun z h ↦
    h3 z (by rw [← hMa₃] at h; exact MulAction.injective M h)
  let g : ℂ → ℂ := fun z ↦ OnePoint.affineChart (M • sphereMap f z)
  have hg_coe : ∀ z : ℂ, ((g z : ℂ) : OnePoint ℂ) = M • sphereMap f z := fun z ↦ by
    cases hval : M • sphereMap f z using OnePoint.rec with
    | infty => exact absurd hval (hne_inf z)
    | coe w => simp [g, hval]
  have hg_diff : Differentiable ℂ g := fun z ↦ by
    have hsf := TauCeti.RiemannSurface.mdifferentiableAt_sphereMap (rsMeromorphicAt_iff.mpr (hf z))
    have hM := (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) M).mdifferentiable (by simp)
      (sphereMap f z) |>.comp z hsf
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart (M • sphereMap f z) :=
      mdifferentiableAt_atlas (I := 𝓘(ℂ)) (Or.inl rfl) (by simpa using hne_inf z)
    exact mdifferentiableAt_iff_differentiableAt.mp (haff.comp z hM)
  have hg_const := eq_const_of_differentiable_omits_two hg_diff zero_ne_one
    (fun z h ↦ h1 z (MulAction.injective M (show M • sphereMap f z = M • a₁ by
      rw [← hg_coe z, h, hMa₁])))
    (fun z h ↦ h2 z (MulAction.injective M (show M • sphereMap f z = M • a₂ by
      rw [← hg_coe z, h, hMa₂])))
  intro z w
  exact MulAction.injective M (show M • sphereMap f z = M • sphereMap f w by
    rw [← hg_coe z, ← hg_coe w, hg_const z w])

/-- **Picard's Little Theorem (meromorphic normal-form version)**: if `f : ℂ → ℂ` is globally in
meromorphic normal form and `sphereMap f` omits three pairwise distinct values in `OnePoint ℂ`,
then `f` is constant. -/
theorem eq_const_of_meromorphicNF_omits_three {f : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ)
    {a₁ a₂ a₃ : OnePoint ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : ∀ z : ℂ, sphereMap f z ≠ a₁) (h2 : ∀ z : ℂ, sphereMap f z ≠ a₂)
    (h3 : ∀ z : ℂ, sphereMap f z ≠ a₃) :
    ∀ z w : ℂ, f z = f w := by
  have hmero : Meromorphic f := fun z ↦ (hf (mem_univ z)).meromorphicAt
  have hconst := sphereMap_eq_const_of_meromorphic_omits_three hmero h12 h13 h23 h1 h2 h3
  have h0_ne_inf : sphereMap f 0 ≠ (∞ : OnePoint ℂ) := fun hinf ↦ by
    obtain ⟨w, hw⟩ := (TauCeti.RiemannSurface.eventually_sphereMap_eq
      (rsMeromorphicAt_iff.mpr (hmero 0))).exists
    rw [hconst w 0, hinf] at hw
    exact OnePoint.coe_ne_infty (f w) hw.symm
  cases hval : sphereMap f 0 using OnePoint.rec with
  | infty => exact absurd hval h0_ne_inf
  | coe c₀ =>
    have hf_eq : ∀ z : ℂ, f z = c₀ := fun z ↦ by
      have hsfz : sphereMap f z = (c₀ : OnePoint ℂ) := (hconst z 0).trans hval
      have htend : Tendsto f (𝓝[≠] z) (𝓝 c₀) :=
        (TauCeti.RiemannSurface.sphereMap_eq_coe_iff (rsMeromorphicAt_iff.mpr (hmero z))).mp hsfz
      have hnonneg : 0 ≤ _root_.meromorphicOrderAt f z := by
        rw [← rsMeromorphicOrderAt_eq]
        exact not_lt.mp fun hlt ↦ OnePoint.coe_ne_infty c₀ <|
          hsfz.symm.trans ((TauCeti.RiemannSurface.sphereMap_eq_infty_iff
            (rsMeromorphicAt_iff.mpr (hmero z))).mpr hlt)
      have han := (hf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hnonneg
      exact tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) htend
    intro z w; rw [hf_eq z, hf_eq w]

/-- **Great Picard's Theorem (general meromorphic form, normal-form conclusion)**: if `f : ℂ → ℂ`
is meromorphic on `Metric.ball c r \ {c}` (`0 < r`) and `sphereMap f` omits three pairwise distinct
values `a₁, a₂, a₃ : OnePoint ℂ` on `Metric.ball c r \ {c}`, then the meromorphic normal form
`toMeromorphicNFOn f (Metric.ball c r \ {c})` is meromorphic at `c`. -/
theorem meromorphicAt_toMeromorphicNFOn_of_omits_three {c : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : MeromorphicOn f (ball c r \ {c}))
    {a₁ a₂ a₃ : OnePoint ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : ∀ z ∈ ball c r \ {c}, sphereMap f z ≠ a₁)
    (h2 : ∀ z ∈ ball c r \ {c}, sphereMap f z ≠ a₂)
    (h3 : ∀ z ∈ ball c r \ {c}, sphereMap f z ≠ a₃) :
    _root_.MeromorphicAt (toMeromorphicNFOn f (ball c r \ {c})) c := by
  let U : Set ℂ := ball c r \ {c}
  obtain ⟨M₀, hM₀0, hM₀1, hM₀inf⟩ := OnePoint.exists_smul_zero_one_infty_eq h12 h13 h23
  let M : GL (Fin 2) ℂ := M₀⁻¹
  have hMa₁ : M • a₁ = ((0 : ℂ) : OnePoint ℂ) := by rw [← hM₀0, inv_smul_smul]
  have hMa₂ : M • a₂ = ((1 : ℂ) : OnePoint ℂ) := by rw [← hM₀1, inv_smul_smul]
  have hMa₃ : M • a₃ = (∞ : OnePoint ℂ) := by rw [← hM₀inf, inv_smul_smul]
  have hne_inf : ∀ z ∈ U, M • sphereMap f z ≠ (∞ : OnePoint ℂ) := fun z hz h ↦
    h3 z hz (by rw [← hMa₃] at h; exact MulAction.injective M h)
  let g : ℂ → ℂ := fun z ↦ OnePoint.affineChart (M • sphereMap f z)
  have hg_coe : ∀ z ∈ U, ((g z : ℂ) : OnePoint ℂ) = M • sphereMap f z := fun z hz ↦ by
    cases hval : M • sphereMap f z using OnePoint.rec with
    | infty => exact absurd hval (hne_inf z hz)
    | coe w => simp [g, hval]
  have hg_diff : DifferentiableOn ℂ g U := fun z hz ↦ by
    have hsf := TauCeti.RiemannSurface.mdifferentiableAt_sphereMap
      (rsMeromorphicAt_iff.mpr (hf z hz))
    have hM := (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) M).mdifferentiable (by simp)
      (sphereMap f z) |>.comp z hsf
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart (M • sphereMap f z) :=
      mdifferentiableAt_atlas (I := 𝓘(ℂ)) (Or.inl rfl) (by simpa using hne_inf z hz)
    exact (mdifferentiableAt_iff_differentiableAt.mp (haff.comp z hM)).differentiableWithinAt
  have hg_mero : _root_.MeromorphicAt g c :=
    meromorphicAt_of_differentiableOn_puncturedBall_omits_two hr hg_diff zero_ne_one
      (fun z hz h ↦ h1 z hz (MulAction.injective M (show M • sphereMap f z = M • a₁ by
        rw [← hg_coe z hz, h, hMa₁])))
      (fun z hz h ↦ h2 z hz (MulAction.injective M (show M • sphereMap f z = M • a₂ by
        rw [← hg_coe z hz, h, hMa₂])))
  have hden_mero : _root_.MeromorphicAt (fun z ↦ M₀ 1 0 * g z + M₀ 1 1) c :=
    ((_root_.MeromorphicAt.const (M₀ 1 0) c).mul hg_mero).add
      (_root_.MeromorphicAt.const (M₀ 1 1) c)
  have hU_mem : U ∈ 𝓝[≠] c :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hr)) self_mem_nhdsWithin
  have hden_ne : ∀ᶠ z in 𝓝[≠] c, M₀ 1 0 * g z + M₀ 1 1 ≠ 0 := by
    rcases hden_mero.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hU_mem hzero)
      let z₁ : ℂ := c + ((δ / 2 : ℝ) : ℂ)
      have hz₁_mem : z₁ ∈ ball c δ \ {c} := by
        refine ⟨?_, fun h ↦ ?_⟩
        · rw [mem_ball, dist_eq_norm, show z₁ - c = ((δ / 2 : ℝ) : ℂ) by simp [z₁],
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith
        · have h1 : z₁ = c := h
          have h2 : ((δ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x ↦ x - c) h1
            simpa [z₁] using this
          rw [Complex.ofReal_eq_zero] at h2; linarith
      have hsf_eq := TauCeti.RiemannSurface.eventually_sphereMap_eq
        (rsMeromorphicAt_iff.mpr (hf z₁ (hδ_sub hz₁_mem).1))
      have hball_nhds : ∀ᶠ w in 𝓝[≠] z₁, w ∈ ball c δ \ {c} :=
        mem_nhdsWithin_of_mem_nhds ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz₁_mem)
      obtain ⟨w, hw_ball, hsf_w⟩ := (hball_nhds.and hsf_eq).exists
      have hw_zero : M₀ 1 0 * g w + M₀ 1 1 = 0 := (hδ_sub hw_ball).2
      have hM₀gw : M₀ • ((g w : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
        rw [OnePoint.smul_some_eq_ite, ite_eq_left hw_zero]
      rw [hg_coe w (hδ_sub hw_ball).1, smul_inv_smul, hsf_w] at hM₀gw
      exact OnePoint.coe_ne_infty (f w) hM₀gw
    · exact hne
  refine (mobiusFun_meromorphicAt M₀ hg_mero).congr ?_
  filter_upwards [hU_mem, hden_ne] with z hz hden
  have hsf_val : sphereMap f z = ((mobiusFun M₀ g z : ℂ) : OnePoint ℂ) := by
    have h1 : M₀ • ((g z : ℂ) : OnePoint ℂ) = sphereMap f z := by
      rw [hg_coe z hz, smul_inv_smul]
    rw [← h1, OnePoint.smul_some_eq_ite, ite_eq_right hden]; rfl
  have htend : Tendsto f (𝓝[≠] z) (𝓝 (mobiusFun M₀ g z)) :=
    (TauCeti.RiemannSurface.sphereMap_eq_coe_iff (rsMeromorphicAt_iff.mpr (hf z hz))).mp hsf_val
  have hnonneg : 0 ≤ _root_.meromorphicOrderAt f z := by
    rw [← rsMeromorphicOrderAt_eq]
    exact not_lt.mp fun hlt ↦ OnePoint.coe_ne_infty (mobiusFun M₀ g z) <|
      hsf_val.symm.trans ((TauCeti.RiemannSurface.sphereMap_eq_infty_iff
        (rsMeromorphicAt_iff.mpr (hf z hz))).mpr hlt)
  have han := (hf z hz).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hnonneg
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf hz]
  exact (tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (htend.congr' (hf z hz).eq_nhdsNE_toMeromorphicNFAt)).symm

/-- **Great Picard's Theorem (meromorphic normal-form punctured-ball version)**: if `f : ℂ → ℂ` is
in meromorphic normal form on `Metric.ball c r \ {c}` (`0 < r`) and `sphereMap f` omits three
pairwise distinct values `a₁, a₂, a₃ : OnePoint ℂ` on `Metric.ball c r \ {c}`, then `f` is
meromorphic at `c`. -/
theorem meromorphicAt_of_meromorphicNFOn_puncturedBall_omits_three {c : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : MeromorphicNFOn f (ball c r \ {c}))
    {a₁ a₂ a₃ : OnePoint ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : ∀ z ∈ ball c r \ {c}, sphereMap f z ≠ a₁)
    (h2 : ∀ z ∈ ball c r \ {c}, sphereMap f z ≠ a₂)
    (h3 : ∀ z ∈ ball c r \ {c}, sphereMap f z ≠ a₃) :
    _root_.MeromorphicAt f c := by
  have hmero := meromorphicAt_toMeromorphicNFOn_of_omits_three hr hf.meromorphicOn
    h12 h13 h23 h1 h2 h3
  rwa [toMeromorphicNFOn_eq_self.mpr hf] at hmero

/-! ### 4. Picard Exceptional Values at Infinity and Power Compositions -/

/-- The set of values `a : OnePoint ℂ` whose preimage under `sphereMap f` is finite. -/
def picardExceptionalSphere (f : ℂ → ℂ) : Set (OnePoint ℂ) :=
  {a : OnePoint ℂ | (sphereMap f ⁻¹' {a}).Finite}

/-- Definitional unfolding of `Complex.picardExceptionalSphere`. -/
theorem picardExceptionalSphere_def (f : ℂ → ℂ) :
    picardExceptionalSphere f = {a : OnePoint ℂ | (sphereMap f ⁻¹' {a}).Finite} := by
  rfl

@[simp, grind =]
theorem mem_picardExceptionalSphere_iff {f : ℂ → ℂ} {a : OnePoint ℂ} :
    a ∈ picardExceptionalSphere f ↔ (sphereMap f ⁻¹' {a}).Finite :=
  Iff.rfl

/-- The set of finite values `a : ℂ` NOT attained by `f` at points of analyticity along any
sequence tending to infinity in norm. -/
def picardExceptional (f : ℂ → ℂ) : Set ℂ :=
  {a : ℂ | ¬ ∃ z : ℕ → ℂ, Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
    ∀ n, AnalyticAt ℂ f (z n) ∧ f (z n) = a}

/-- Definitional unfolding of `Complex.picardExceptional`. -/
theorem picardExceptional_def (f : ℂ → ℂ) :
    picardExceptional f = {a : ℂ | ¬ ∃ z : ℕ → ℂ, Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
      ∀ n, AnalyticAt ℂ f (z n) ∧ f (z n) = a} := by
  rfl

@[simp, grind =]
theorem mem_picardExceptional_iff {f : ℂ → ℂ} {a : ℂ} :
    a ∈ picardExceptional f ↔ ¬ ∃ z : ℕ → ℂ, Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
      ∀ n, AnalyticAt ℂ f (z n) ∧ f (z n) = a :=
  Iff.rfl

private theorem sphereMap_comp_inv {f : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hf : _root_.MeromorphicAt f w⁻¹) :
    sphereMap (fun u : ℂ ↦ f u⁻¹) w = sphereMap f w⁻¹ := by
  have hmap : Tendsto (fun u : ℂ ↦ u⁻¹) (𝓝[≠] w) (𝓝[≠] w⁻¹) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_inv₀ hw).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hu ↦ inv_injective.ne hu⟩
  have hsf := TauCeti.RiemannSurface.mdifferentiableAt_sphereMap (rsMeromorphicAt_iff.mpr hf)
  have htend_f : Tendsto (fun z : ℂ ↦ (f z : OnePoint ℂ)) (𝓝[≠] w⁻¹) (𝓝 (sphereMap f w⁻¹)) :=
    (hsf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((TauCeti.RiemannSurface.eventually_sphereMap_eq (rsMeromorphicAt_iff.mpr hf)).mono
        fun _ hz ↦ hz)
  exact sphereMap_eq_of_tendsto (htend_f.comp hmap)

private theorem meromorphicAt_toMeromorphicNFOn_inv_zero_of_omits_three_outside
    {f : ℂ → ℂ} (hf : Meromorphic f) {R : ℝ}
    {a₁ a₂ a₃ : OnePoint ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : ∀ z : ℂ, R < ‖z‖ → sphereMap f z ≠ a₁)
    (h2 : ∀ z : ℂ, R < ‖z‖ → sphereMap f z ≠ a₂)
    (h3 : ∀ z : ℂ, R < ‖z‖ → sphereMap f z ≠ a₃) :
    _root_.MeromorphicAt (fun w : ℂ ↦ toMeromorphicNFOn f Set.univ w⁻¹) 0 := by
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hr_pos : 0 < R₀⁻¹ := inv_pos.mpr hR₀_pos
  let F : ℂ → ℂ := toMeromorphicNFOn f Set.univ
  have hF_nf : MeromorphicNFOn F Set.univ := meromorphicNFOn_toMeromorphicNFOn f Set.univ
  have hF_mero : Meromorphic F := fun z ↦ (hF_nf (mem_univ z)).meromorphicAt
  have hF_sphere : ∀ z : ℂ, sphereMap F z = sphereMap f z := fun z ↦ by
    have hsf := TauCeti.RiemannSurface.mdifferentiableAt_sphereMap (rsMeromorphicAt_iff.mpr (hf z))
    refine sphereMap_eq_of_eventuallyEq ?_ hsf.continuousAt
    filter_upwards [(hf.meromorphicOn (s := Set.univ)).toMeromorphicNFOn_eq_self_on_nhdsNE
        (mem_univ z),
      TauCeti.RiemannSurface.eventually_sphereMap_eq (rsMeromorphicAt_iff.mpr (hf z))]
      with w hw hsw
    change ((toMeromorphicNFOn f Set.univ w : ℂ) : OnePoint ℂ) = sphereMap f w
    rw [hw, ← hsw]
  have hFinv_nf : MeromorphicNFOn (fun w : ℂ ↦ F w⁻¹) (ball 0 R₀⁻¹ \ {0}) := fun w hw ↦
    (hF_nf (mem_univ w⁻¹)).comp_analyticAt (analyticAt_id.inv hw.2)
  have hnorm_gt : ∀ w ∈ ball (0 : ℂ) R₀⁻¹ \ {0}, R < ‖w⁻¹‖ := fun w hw ↦ by
    rw [norm_inv]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
    have hR₀_lt : R₀ < ‖w‖⁻¹ :=
      (lt_inv_comm₀ hR₀_pos hw_pos).mpr (mem_ball_zero_iff.mp hw.1)
    exact lt_of_le_of_lt (le_max_left R 1) hR₀_lt
  refine meromorphicAt_of_meromorphicNFOn_puncturedBall_omits_three hr_pos hFinv_nf h12 h13 h23
    (fun w hw ↦ by
      rw [sphereMap_comp_inv hw.2 (hF_mero w⁻¹), hF_sphere]; exact h1 _ (hnorm_gt w hw))
    (fun w hw ↦ by
      rw [sphereMap_comp_inv hw.2 (hF_mero w⁻¹), hF_sphere]; exact h2 _ (hnorm_gt w hw))
    (fun w hw ↦ by
      rw [sphereMap_comp_inv hw.2 (hF_mero w⁻¹), hF_sphere]; exact h3 _ (hnorm_gt w hw))

private theorem encard_le_two_of_forall_three {α : Type*} {S : Set α}
    (h : ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ a₃ ∈ S, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → False) :
    S.encard ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hne₁ : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.encard_empty] at hgt
    exact not_lt_of_ge (by simp : (0 : ℕ∞) ≤ 2) hgt
  obtain ⟨a₁, ha₁⟩ := hne₁
  have h1 : (S \ {a₁}).encard + 1 = S.encard := by
    rw [← Set.encard_insert_of_notMem (by simp : a₁ ∉ S \ {a₁})]
    congr 1; exact Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem ha₁)
  have hgt₁ : 1 < (S \ {a₁}).encard := by
    by_contra hle; push Not at hle
    have hle' : S.encard ≤ 2 := by
      rw [← h1]
      exact (add_le_add_left hle 1).trans (by norm_num)
    exact not_lt_of_ge hle' hgt
  have hne₂ : (S \ {a₁}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.encard_empty] at hgt₁
    exact not_lt_of_ge (by simp : (0 : ℕ∞) ≤ 1) hgt₁
  obtain ⟨a₂, ha₂S, ha₂ne⟩ := hne₂
  have h2 : ((S \ {a₁}) \ {a₂}).encard + 1 = (S \ {a₁}).encard := by
    rw [← Set.encard_insert_of_notMem (by simp : a₂ ∉ (S \ {a₁}) \ {a₂})]
    congr 1; exact Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem ⟨ha₂S, ha₂ne⟩)
  have hgt₂ : 0 < ((S \ {a₁}) \ {a₂}).encard := by
    by_contra hle; push Not at hle
    rw [nonpos_iff_eq_zero.mp hle, zero_add] at h2
    exact (ne_of_lt hgt₁) h2
  have hne₃ : ((S \ {a₁}) \ {a₂}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.encard_empty] at hgt₂
    exact lt_irrefl 0 hgt₂
  obtain ⟨a₃, ⟨ha₃S, ha₃ne₁⟩, ha₃ne₂⟩ := hne₃
  exact h a₁ ha₁ a₂ ha₂S a₃ ha₃S (Ne.symm ha₂ne) (Ne.symm ha₃ne₁) (Ne.symm ha₃ne₂)

/-- **Great Picard's Theorem at infinity (Riemann sphere form)**: if `f : ℂ → ℂ` is meromorphic on
`ℂ` and its normal form has an essential singularity at infinity
(`¬ MeromorphicAt (fun w ↦ toMeromorphicNFOn f Set.univ w⁻¹) 0`), then at most two values in
`OnePoint ℂ` have finite preimage under `sphereMap f`. -/
theorem encard_picardExceptionalSphere_le_two {f : ℂ → ℂ} (hf : Meromorphic f)
    (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ toMeromorphicNFOn f Set.univ w⁻¹) 0) :
    (picardExceptionalSphere f).encard ≤ 2 := by
  refine encard_le_two_of_forall_three fun a₁ ha₁ a₂ ha₂ a₃ ha₃ h12 h13 h23 ↦ ?_
  obtain ⟨R, hR⟩ := ((ha₁.union ha₂).union ha₃).isBounded.subset_closedBall (0 : ℂ)
  refine hess (meromorphicAt_toMeromorphicNFOn_inv_zero_of_omits_three_outside hf (R := R)
    h12 h13 h23 ?_ ?_ ?_)
  · intro z hz h; linarith [mem_closedBall_zero_iff.mp (hR (Or.inl (Or.inl h)))]
  · intro z hz h; linarith [mem_closedBall_zero_iff.mp (hR (Or.inl (Or.inr h)))]
  · intro z hz h; linarith [mem_closedBall_zero_iff.mp (hR (Or.inr h))]

/-- Corollary for functions in meromorphic normal form: if `MeromorphicNFOn f Set.univ` and
`¬ MeromorphicAt (fun w ↦ f w⁻¹) 0`, then `(picardExceptionalSphere f).encard ≤ 2`. -/
theorem encard_picardExceptionalSphere_le_two_of_meromorphicNF {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ f w⁻¹) 0) :
    (picardExceptionalSphere f).encard ≤ 2 := by
  refine encard_picardExceptionalSphere_le_two (fun z ↦ (hf (mem_univ z)).meromorphicAt) ?_
  rwa [toMeromorphicNFOn_eq_self.mpr hf]

private theorem exists_sphereMap_ne_of_not_meromorphicAt_inv_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ toMeromorphicNFOn f Set.univ w⁻¹) 0) :
    ∃ z₁ z₂ : ℂ, sphereMap f z₁ ≠ sphereMap f z₂ := by
  by_contra hconst
  push Not at hconst
  have h0_ne_inf : sphereMap f 0 ≠ (∞ : OnePoint ℂ) := fun hinf ↦ by
    obtain ⟨w, hw⟩ := (TauCeti.RiemannSurface.eventually_sphereMap_eq
      (rsMeromorphicAt_iff.mpr (hf 0))).exists
    rw [hconst w 0, hinf] at hw
    exact OnePoint.coe_ne_infty (f w) hw.symm
  cases hval : sphereMap f 0 using OnePoint.rec with
  | infty => exact absurd hval h0_ne_inf
  | coe c₀ =>
    have hF_const : ∀ z : ℂ, toMeromorphicNFOn f Set.univ z = c₀ := fun z ↦ by
      have hsfz : sphereMap f z = (c₀ : OnePoint ℂ) := (hconst z 0).trans hval
      have htend := (TauCeti.RiemannSurface.sphereMap_eq_coe_iff
        (rsMeromorphicAt_iff.mpr (hf z))).mp hsfz
      have hnonneg : 0 ≤ _root_.meromorphicOrderAt f z := by
        rw [← rsMeromorphicOrderAt_eq]
        exact not_lt.mp fun hlt ↦ OnePoint.coe_ne_infty c₀ <|
          hsfz.symm.trans ((TauCeti.RiemannSurface.sphereMap_eq_infty_iff
            (rsMeromorphicAt_iff.mpr (hf z))).mpr hlt)
      have han := (hf z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hnonneg
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn (mem_univ z)]
      exact tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (htend.congr' (hf z).eq_nhdsNE_toMeromorphicNFAt)
    apply hess
    rw [show (fun w : ℂ ↦ toMeromorphicNFOn f Set.univ w⁻¹) = fun _ ↦ c₀ from
      funext fun w ↦ hF_const w⁻¹]
    exact _root_.MeromorphicAt.const c₀ 0

private theorem exists_tendsto_norm_atTop_of_infinite_sphereMap_preimage {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnc : ∃ z₁ z₂ : ℂ, sphereMap f z₁ ≠ sphereMap f z₂)
    {a : ℂ} (hinf : (sphereMap f ⁻¹' {(a : OnePoint ℂ)}).Infinite) :
    ∃ z : ℕ → ℂ, Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
      ∀ n, sphereMap f (z n) = (a : OnePoint ℂ) := by
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (sphereMap f) :=
    TauCeti.RiemannSurface.mdifferentiable_sphereMap fun z ↦ rsMeromorphicAt_iff.mpr (hf z)
  obtain ⟨z₁, z₂, hne⟩ := hnc
  have hnot_ec : ∀ z : ℂ, ¬ EventuallyConst (sphereMap f) (𝓝 z) := fun z ↦
    TauCeti.RiemannSurface.not_eventuallyConst_of_ne hmd hne z
  have hdiscrete : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, sphereMap f w ≠ (a : OnePoint ℂ) := by
    intro z
    by_cases hsfz : sphereMap f z = (a : OnePoint ℂ)
    · have hnonneg : 0 ≤ _root_.meromorphicOrderAt f z := by
        rw [← rsMeromorphicOrderAt_eq]
        exact not_lt.mp fun hlt ↦ OnePoint.coe_ne_infty a <|
          hsfz.symm.trans ((TauCeti.RiemannSurface.sphereMap_eq_infty_iff
            (rsMeromorphicAt_iff.mpr (hf z))).mpr hlt)
      have han : AnalyticAt ℂ (fun w ↦ toMeromorphicNFAt f z w - a) z :=
        ((hf z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hnonneg).sub
          analyticAt_const
      rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hne0
      · exfalso
        apply hnot_ec z
        rw [eventuallyConst_iff_exists_eventuallyEq]
        refine ⟨(a : OnePoint ℂ), ?_⟩
        have hsf_ev : ∀ᶠ w in 𝓝[≠] z, sphereMap f w = (a : OnePoint ℂ) := by
          filter_upwards [TauCeti.RiemannSurface.eventually_sphereMap_eq
              (rsMeromorphicAt_iff.mpr (hf z)),
            (hf z).eq_nhdsNE_toMeromorphicNFAt, nhdsWithin_le_nhds hzero] with w hsw hnf hza
          rw [hsw, hnf, sub_eq_zero.mp hza]
        rw [eventually_nhdsWithin_iff] at hsf_ev
        filter_upwards [hsf_ev] with w hw
        rcases eq_or_ne w z with rfl | hwz
        · exact hsfz
        · exact hw hwz
      · filter_upwards [hne0, TauCeti.RiemannSurface.eventually_sphereMap_eq
            (rsMeromorphicAt_iff.mpr (hf z)), (hf z).eq_nhdsNE_toMeromorphicNFAt]
          with w hne hsw hnf
        rw [hsw, hnf]
        exact fun heq ↦ hne (sub_eq_zero.mpr (OnePoint.coe_injective heq))
    · exact nhdsWithin_le_nhds ((hmd z).continuousAt.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds hsfz))
  have hfin_ball : ∀ R : ℝ, ((sphereMap f ⁻¹' {(a : OnePoint ℂ)}) ∩ closedBall 0 R).Finite := by
    intro R
    by_contra hinf_b
    have hinf_set : ((sphereMap f ⁻¹' {(a : OnePoint ℂ)}) ∩ closedBall 0 R).Infinite := hinf_b
    obtain ⟨z₀, _, hz₀_acc⟩ :=
      hinf_set.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℂ) R) inter_subset_right
    have hfreq : ∃ᶠ w in 𝓝[≠] z₀, sphereMap f w = (a : OnePoint ℂ) :=
      (accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun _ hw ↦ hw.1
    exact (hfreq.and_eventually (hdiscrete z₀)).exists.elim fun _ h ↦ h.2 h.1
  have hex : ∀ n : ℕ, ∃ z : ℂ, (n : ℝ) < ‖z‖ ∧ sphereMap f z = (a : OnePoint ℂ) := fun n ↦ by
    obtain ⟨z, hz_pre, hz_out⟩ := (hinf.sdiff (hfin_ball n)).nonempty
    have hnot_cl : z ∉ closedBall (0 : ℂ) (n : ℝ) := fun hcl ↦ hz_out ⟨hz_pre, hcl⟩
    exact ⟨z, not_le.mp (by simpa [mem_closedBall_zero_iff] using hnot_cl), hz_pre⟩
  choose z hz_norm hz_eq using hex
  refine ⟨z, tendsto_atTop_atTop.mpr fun B ↦ ?_, hz_eq⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  exact ⟨N, fun n hn ↦ by linarith [hz_norm n, (Nat.cast_le (α := ℝ)).mpr hn]⟩

/-- **Picard's infinite-preimage theorem at infinity (analytic-point form)**: if the normal form of
`f : ℂ → ℂ` on `Set.univ` has an essential singularity at infinity
(`¬ MeromorphicAt (fun w ↦ toMeromorphicNFOn f Set.univ w⁻¹) 0`), then at most two finite values
`a : ℂ` fail to be attained by `toMeromorphicNFOn f Set.univ` at points of analyticity along a
sequence tending to infinity in norm. -/
theorem encard_picardExceptional_toMeromorphicNFOn_le_two {f : ℂ → ℂ}
    (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ toMeromorphicNFOn f Set.univ w⁻¹) 0) :
    (picardExceptional (toMeromorphicNFOn f Set.univ)).encard ≤ 2 := by
  let F : ℂ → ℂ := toMeromorphicNFOn f Set.univ
  have hF_nf : MeromorphicNFOn F Set.univ := meromorphicNFOn_toMeromorphicNFOn f Set.univ
  have hF_mero : Meromorphic F := fun z ↦ (hF_nf (mem_univ z)).meromorphicAt
  have hF_ess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ toMeromorphicNFOn F Set.univ w⁻¹) 0 := by
    rwa [toMeromorphicNFOn_eq_self.mpr hF_nf]
  have hnc := exists_sphereMap_ne_of_not_meromorphicAt_inv_zero hF_mero hF_ess
  have hsub : ((↑) : ℂ → OnePoint ℂ) '' picardExceptional F ⊆ picardExceptionalSphere F := by
    rintro _ ⟨a, ha, rfl⟩
    by_contra hinf
    obtain ⟨z, hz_tend, hz_sf⟩ :=
      exists_tendsto_norm_atTop_of_infinite_sphereMap_preimage hF_mero hnc hinf
    refine ha ⟨z, hz_tend, fun n ↦ ?_⟩
    have hnonneg : 0 ≤ _root_.meromorphicOrderAt F (z n) := by
      rw [← rsMeromorphicOrderAt_eq]
      exact not_lt.mp fun hlt ↦ OnePoint.coe_ne_infty a <|
        (hz_sf n).symm.trans ((TauCeti.RiemannSurface.sphereMap_eq_infty_iff
          (rsMeromorphicAt_iff.mpr (hF_mero (z n)))).mpr hlt)
    have han := (hF_nf (mem_univ (z n))).meromorphicOrderAt_nonneg_iff_analyticAt.mp hnonneg
    exact ⟨han, OnePoint.coe_injective
      ((TauCeti.RiemannSurface.sphereMap_of_continuousAt han.continuousAt).symm.trans (hz_sf n))⟩
  calc (picardExceptional F).encard
      = (((↑) : ℂ → OnePoint ℂ) '' picardExceptional F).encard :=
        (OnePoint.coe_injective.encard_image _).symm
    _ ≤ (picardExceptionalSphere F).encard := Set.encard_le_encard hsub
    _ ≤ 2 := encard_picardExceptionalSphere_le_two hF_mero hF_ess

/-- **Picard's infinite-preimage theorem at infinity (normal-form / analytic-point version)**: if
`f : ℂ → ℂ` is globally in meromorphic normal form (`MeromorphicNFOn f Set.univ`) and has an
essential singularity at infinity (`¬ MeromorphicAt (fun w ↦ f w⁻¹) 0`), then
`(picardExceptional f).encard ≤ 2`. -/
theorem encard_picardExceptional_le_two_of_meromorphicNF {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ f w⁻¹) 0) :
    (picardExceptional f).encard ≤ 2 := by
  have h := encard_picardExceptional_toMeromorphicNFOn_le_two
    (by rwa [toMeromorphicNFOn_eq_self.mpr hf])
  rwa [toMeromorphicNFOn_eq_self.mpr hf] at h

/-- **Picard's infinite-preimage theorem for entire transcendental functions**: if `f : ℂ → ℂ` is
entire (`Differentiable ℂ f`) and has an essential singularity at infinity
(`¬ MeromorphicAt (fun w ↦ f w⁻¹) 0`), then `(picardExceptional f).encard ≤ 2`. -/
theorem encard_picardExceptional_le_two_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ f w⁻¹) 0) :
    (picardExceptional f).encard ≤ 2 :=
  encard_picardExceptional_le_two_of_meromorphicNF
    (fun z _ ↦ (hf.analyticAt z).meromorphicNFAt) hess

/-- **Three-value unbounded-preimage theorem**: if `f : ℂ → ℂ` is in meromorphic normal form on `ℂ`
with an essential singularity at infinity (`¬ MeromorphicAt (fun w ↦ f w⁻¹) 0`), then among any
three pairwise distinct complex numbers `a₁, a₂, a₃`, at least one is attained by `f` at points of
analyticity along a sequence tending to infinity in norm. -/
theorem exists_tendsto_norm_atTop_analyticAt_eq_of_three_distinct {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ f w⁻¹) 0)
    {a₁ a₂ a₃ : ℂ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    (∃ z : ℕ → ℂ, Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
      ∀ n, AnalyticAt ℂ f (z n) ∧ f (z n) = a₁) ∨
    (∃ z : ℕ → ℂ, Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
      ∀ n, AnalyticAt ℂ f (z n) ∧ f (z n) = a₂) ∨
    (∃ z : ℕ → ℂ, Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
      ∀ n, AnalyticAt ℂ f (z n) ∧ f (z n) = a₃) := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3⟩
  have hsub : ({a₁, a₂, a₃} : Set ℂ) ⊆ picardExceptional f := by
    intro a ha
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact fun ⟨z, ht, hf'⟩ ↦ h1 z ht |> fun ⟨n, hn⟩ ↦ hn (hf' n).1 (hf' n).2
    · exact fun ⟨z, ht, hf'⟩ ↦ h2 z ht |> fun ⟨n, hn⟩ ↦ hn (hf' n).1 (hf' n).2
    · exact fun ⟨z, ht, hf'⟩ ↦ h3 z ht |> fun ⟨n, hn⟩ ↦ hn (hf' n).1 (hf' n).2
  have h3card : ({a₁, a₂, a₃} : Set ℂ).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [h12, h13]),
      Set.encard_insert_of_notMem (by simp [h23]), Set.encard_singleton]; norm_num
  have hle := (Set.encard_le_encard hsub).trans
    (encard_picardExceptional_le_two_of_meromorphicNF hf hess)
  rw [h3card] at hle
  exact absurd hle (by decide)

/-- Precomposing a meromorphic function with `z ↦ z ^ m` preserves global meromorphicity. -/
theorem meromorphic_comp_pow {f : ℂ → ℂ} (hf : Meromorphic f) (m : ℕ) :
    Meromorphic (fun z : ℂ ↦ f (z ^ m)) := fun z ↦
  (hf (z ^ m)).comp_analyticAt (g := fun u : ℂ ↦ u ^ m) (analyticAt_id.pow m)

/-- Precomposing a globally normal-form meromorphic function with `z ↦ z ^ m` preserves global
meromorphic normal form. -/
theorem meromorphicNFOn_comp_pow {f : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ) (m : ℕ) :
    MeromorphicNFOn (fun z : ℂ ↦ f (z ^ m)) Set.univ := fun z _ ↦
  (hf (mem_univ (z ^ m))).comp_analyticAt (g := fun u : ℂ ↦ u ^ m) (analyticAt_id.pow m)

/-- **Preservation of essential singularity at infinity under power precomposition**: if
`f : ℂ → ℂ` satisfies `¬ MeromorphicAt (fun w ↦ f w⁻¹) 0` and `1 ≤ m`, then `F(z) = f(z ^ m)`
also satisfies `¬ MeromorphicAt (fun w ↦ F w⁻¹) 0`. -/
theorem not_meromorphicAt_inv_zero_comp_pow {f : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hess : ¬ _root_.MeromorphicAt (fun w : ℂ ↦ f w⁻¹) 0) :
    ¬ _root_.MeromorphicAt (fun w : ℂ ↦ f ((w⁻¹) ^ m)) 0 := by
  intro hF
  have hF_ev_an : ∀ᶠ w in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (fun u : ℂ ↦ f ((u⁻¹) ^ m)) w :=
    _root_.MeromorphicAt.eventually_analyticAt hF
  obtain ⟨N, hh_an⟩ := hF
  let h : ℂ → ℂ := fun w ↦ (w - 0) ^ N • f ((w⁻¹) ^ m)
  obtain ⟨r₂, hr₂_pos, hr₂_bdd⟩ : ∃ r₂ > 0, ∀ w ∈ ball (0 : ℂ) r₂, ‖h w‖ ≤ ‖h 0‖ + 1 := by
    refine Metric.eventually_nhds_iff_ball.mp ?_
    filter_upwards [hh_an.continuousAt.eventually (Metric.ball_mem_nhds (h 0) zero_lt_one)]
      with w hw
    have hdist : ‖h w - h 0‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    linarith [norm_sub_norm_le (h w) (h 0)]
  obtain ⟨r₃, hr₃_pos, hr₃_an⟩ := Metric.mem_nhdsWithin_iff.mp hF_ev_an
  let r : ℝ := min r₂ (min r₃ 1)
  have hr_pos : 0 < r := lt_min hr₂_pos (lt_min hr₃_pos zero_lt_one)
  let ρ : ℝ := r ^ m
  have hρ_pos : 0 < ρ := pow_pos hr_pos m
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hroot : ∀ ζ ∈ ball (0 : ℂ) ρ \ {0}, ∃ w ∈ ball (0 : ℂ) r \ {0}, w ^ m = ζ := fun ζ hζ ↦ by
    let w : ℂ := Complex.exp (Complex.log ζ / (m : ℂ))
    have hwm : w ^ m = ζ := by
      rw [← exp_natCast_mul, mul_div_cancel₀ _ hm_ne, Complex.exp_log hζ.2]
    have hw_ball : w ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      have hnorm_pow : ‖w‖ ^ m < r ^ m := by
        rw [← norm_pow, hwm]; exact mem_ball_zero_iff.mp hζ.1
      by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ hr_pos.le hge m]
    exact ⟨w, ⟨hw_ball, Complex.exp_ne_zero _⟩, hwm⟩
  have hfinv_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ f ζ⁻¹) (ball 0 ρ \ {0}) := fun ζ hζ ↦ by
    obtain ⟨w, hw, hwm⟩ := hroot ζ hζ
    have hF_an_w : AnalyticAt ℂ (fun u : ℂ ↦ f ((u⁻¹) ^ m)) w :=
      hr₃_an ⟨Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw.1, hw.2⟩
    have hpow_deriv := hasStrictDerivAt_pow m w
    have hpow_ne : (m : ℂ) * w ^ (m - 1) ≠ 0 := mul_ne_zero hm_ne (pow_ne_zero _ hw.2)
    let L := hpow_deriv.localInverse (fun u : ℂ ↦ u ^ m) _ w hpow_ne
    have hL_diff : DifferentiableAt ℂ L ζ := by
      rw [← hwm]; exact (hpow_deriv.to_localInverse hpow_ne).hasStrictFDerivAt.differentiableAt
    have hL_right : (fun u : ℂ ↦ u ^ m) ∘ L =ᶠ[𝓝 ζ] id := by
      rw [← hwm]; exact (hpow_deriv.hasStrictFDerivAt_equiv hpow_ne).eventually_right_inverse
    have hL_val : L ζ = w := by
      rw [← hwm]
      exact (hpow_deriv.hasStrictFDerivAt_equiv hpow_ne).eventually_left_inverse.self_of_nhds
    have hcomp_diff : DifferentiableAt ℂ (fun u : ℂ ↦ f ((L u)⁻¹ ^ m)) ζ :=
      (by rw [hL_val]; exact hF_an_w.differentiableAt :
        DifferentiableAt ℂ (fun u : ℂ ↦ f ((u⁻¹) ^ m)) (L ζ)).comp ζ hL_diff
    have hev_eq : (fun u : ℂ ↦ f u⁻¹) =ᶠ[𝓝 ζ] (fun u : ℂ ↦ f ((L u)⁻¹ ^ m)) := by
      filter_upwards [hL_right] with u hu
      have hLm : (L u) ^ m = u := hu
      rw [inv_pow, hLm]
    exact (hcomp_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  have hprod_bdd : BddAbove (norm ∘ (fun ζ : ℂ ↦ ζ ^ N * f ζ⁻¹) '' (ball 0 ρ \ {0})) := by
    refine ⟨‖h 0‖ + 1, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨w, hw, hwm⟩ := hroot ζ hζ
    have hw_lt_one : ‖w‖ < 1 := mem_ball_zero_iff.mp
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw.1)
    have hhw : w ^ N * f ζ⁻¹ = h w := by
      simp only [h, sub_zero, smul_eq_mul, inv_pow, hwm]
    have hpow_le : ‖ζ‖ ^ N ≤ ‖w‖ ^ N := by
      rw [← hwm, norm_pow]
      have hwm_le : ‖w‖ ^ m ≤ ‖w‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg w) hw_lt_one.le hm
      exact pow_le_pow_left₀ (by positivity) hwm_le N
    change ‖ζ ^ N * f ζ⁻¹‖ ≤ _
    calc ‖ζ ^ N * f ζ⁻¹‖ = ‖ζ‖ ^ N * ‖f ζ⁻¹‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖w‖ ^ N * ‖f ζ⁻¹‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = ‖h w‖ := by rw [← hhw, norm_mul, norm_pow]
      _ ≤ ‖h 0‖ + 1 := hr₂_bdd w (Metric.ball_subset_ball (min_le_left _ _) hw.1)
  let G : ℂ → ℂ := Function.update (fun ζ : ℂ ↦ ζ ^ N * f ζ⁻¹) 0
    (limUnder (𝓝[≠] 0) (fun ζ : ℂ ↦ ζ ^ N * f ζ⁻¹))
  have hG_an : AnalyticAt ℂ G 0 :=
    (differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hρ_pos)
      ((differentiableOn_id.pow N).mul hfinv_diff) hprod_bdd).analyticAt
      (Metric.ball_mem_nhds 0 hρ_pos)
  apply hess
  refine (_root_.MeromorphicAt.congr (f := fun ζ : ℂ ↦ (ζ - 0) ^ (-(N : ℤ)) • G ζ) ?_ ?_)
  · exact ((_root_.MeromorphicAt.id 0).sub (_root_.MeromorphicAt.const 0 0) |>.zpow _).mul
      hG_an.meromorphicAt
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have hζ0 : ζ ≠ 0 := hζ
    simp only [sub_zero, smul_eq_mul, G, Function.update_of_ne hζ0, _root_.zpow_neg, zpow_natCast]
    field_simp

/-! ### 5. Sharpness and Non-Vacuity Witnesses (`Complex.exp`) -/

private lemma not_meromorphicAt_exp_inv_zero :
    ¬ _root_.MeromorphicAt (fun w : ℂ ↦ Complex.exp w⁻¹) 0 := by
  intro hmero
  obtain ⟨N, hg_an⟩ := hmero
  let g : ℂ → ℂ := fun w ↦ (w - 0) ^ N • Complex.exp w⁻¹
  obtain ⟨δ, hδ_pos, hδ_bdd⟩ : ∃ δ > 0, ∀ w ∈ ball (0 : ℂ) δ, ‖g w‖ ≤ ‖g 0‖ + 1 := by
    refine Metric.eventually_nhds_iff_ball.mp ?_
    filter_upwards [hg_an.continuousAt.eventually (Metric.ball_mem_nhds (g 0) zero_lt_one)]
      with w hw
    have hdist : ‖g w - g 0‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    linarith [norm_sub_norm_le (g w) (g 0)]
  have hex_t : ∃ t : ℝ, 1 / δ < t ∧ (‖g 0‖ + 1) * t ^ N < Real.exp t := by
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp t / t ^ N) atTop atTop := by
      simpa using Real.tendsto_exp_div_pow_atTop N
    obtain ⟨t, ht₁, ht₂, ht₃⟩ :=
      ((eventually_gt_atTop (1 / δ)).and
        ((hlim.eventually (eventually_gt_atTop (‖g 0‖ + 1))).and
          (eventually_gt_atTop (0 : ℝ)))).exists
    exact ⟨t, ht₁, (lt_div_iff₀ (pow_pos ht₃ N)).mp ht₂⟩
  obtain ⟨t, ht_big, ht_exp⟩ := hex_t
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 1 / δ) ht_big
  let w : ℂ := ((t⁻¹ : ℝ) : ℂ)
  have hw_norm : ‖w‖ = t⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
  have hw_δ : w ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, hw_norm]
    have h1 := (div_lt_iff₀ hδ_pos).mp ht_big
    exact (inv_lt_iff_one_lt_mul₀ ht_pos).mpr (by linarith)
  have hnorm_gw : ‖g w‖ = Real.exp t / t ^ N := by
    simp only [g, sub_zero, smul_eq_mul, norm_mul, norm_pow, hw_norm, inv_pow, Complex.norm_exp,
      show (w⁻¹).re = t by simp [w, ← Complex.ofReal_inv], div_eq_inv_mul]
  have hle' : Real.exp t ≤ (‖g 0‖ + 1) * t ^ N :=
    (div_le_iff₀ (pow_pos ht_pos N)).mp (hnorm_gw ▸ hδ_bdd w hw_δ)
  linarith

/-- **Sharpness of Picard's Theorems via `Complex.exp`**:
1. `Complex.exp` is entire with an essential singularity at infinity.
2. Its Riemann-sphere exceptional set is `{0, ∞}` of exact cardinality `2`.
3. Its finite exceptional set is `{0}` of exact cardinality `1` (every `a ≠ 0` is attained along an
   unbounded sequence `n ↦ log a + 2πi n`). -/
theorem exp_picard_sharpness_witness :
    Differentiable ℂ Complex.exp ∧
    ¬ _root_.MeromorphicAt (fun w : ℂ ↦ Complex.exp w⁻¹) 0 ∧
    picardExceptionalSphere Complex.exp = {((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} ∧
    picardExceptional Complex.exp = {(0 : ℂ)} := by
  refine ⟨Complex.differentiable_exp, not_meromorphicAt_exp_inv_zero, ?_, ?_⟩
  · ext y
    simp only [mem_picardExceptionalSphere_iff, mem_insert_iff, mem_singleton_iff]
    cases y using OnePoint.rec with
    | infty =>
      simp only [or_true, iff_true]
      have hempty : sphereMap Complex.exp ⁻¹' {(∞ : OnePoint ℂ)} = ∅ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt Complex.continuous_exp.continuousAt]
        exact OnePoint.coe_ne_infty _
      rw [hempty]; exact Set.finite_empty
    | coe a =>
      simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
      constructor
      · intro hfin
        by_contra ha0
        refine (Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ ↦ Complex.log a + (n : ℂ) * (2 * π * I)) ?_ ?_) hfin
        · intro n m hnm
          have hsub : ((n : ℂ) - (m : ℂ)) * (2 * π * I) = 0 := by linear_combination hnm
          have h2pi : (2 : ℂ) * π * I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero
          have hnm' : (n : ℂ) = (m : ℂ) :=
            sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right h2pi)
          exact_mod_cast hnm'
        · intro n
          simp only [mem_preimage, mem_singleton_iff]
          rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt Complex.continuous_exp.continuousAt,
            Complex.exp_add, Complex.exp_log ha0, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      · rintro rfl
        have hempty : sphereMap Complex.exp ⁻¹' {((0 : ℂ) : OnePoint ℂ)} = ∅ := by
          ext z
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt Complex.continuous_exp.continuousAt,
            OnePoint.coe_eq_coe]
          exact Complex.exp_ne_zero z
        rw [hempty]; exact Set.finite_empty
  · ext a
    simp only [mem_picardExceptional_iff, mem_singleton_iff]
    constructor
    · intro ha
      by_contra ha0
      let z : ℕ → ℂ := fun n ↦ Complex.log a + (n : ℂ) * (2 * π * I)
      refine ha ⟨z, tendsto_atTop_atTop.mpr fun B ↦ ?_,
        fun n ↦ ⟨Complex.differentiable_exp.analyticAt _, ?_⟩⟩
      · have h2pi_pos : 0 < 2 * π := by positivity
        obtain ⟨N, hN⟩ := exists_nat_gt ((B + ‖Complex.log a‖) / (2 * π))
        refine ⟨N, fun n hn ↦ ?_⟩
        have htri : ‖(n : ℂ) * (2 * π * I)‖ - ‖Complex.log a‖ ≤ ‖z n‖ := by
          have := norm_sub_le (z n) (Complex.log a)
          rw [show z n - Complex.log a = (n : ℂ) * (2 * π * I) by simp [z]] at this
          linarith
        have hnorm_n : ‖(n : ℂ) * (2 * π * I)‖ = (n : ℝ) * (2 * π) := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hB : B + ‖Complex.log a‖ < (N : ℝ) * (2 * π) := (div_lt_iff₀ h2pi_pos).mp hN
        nlinarith
      · simp only [z, Complex.exp_add, Complex.exp_log ha0,
          Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    · rintro rfl ⟨z, -, hz⟩
      exact Complex.exp_ne_zero (z 0) (hz 0).2

end Complex
