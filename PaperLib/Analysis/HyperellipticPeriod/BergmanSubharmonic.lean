module

public import PaperLib.Analysis.HyperellipticPeriod.PeriodBVariation
public import PaperLib.Analysis.Matrix.SiegelSubharmonic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.Analysis.Complex.LeviForm.RealTrace

/-!
# Griffiths–Berndtsson Subharmonicity of Hyperelliptic Bergman Kernels

This module proves the unconditional plurisubharmonicity of the logarithms of the canonical
hyperelliptic Bergman kernels `bergmanKernelX` and `bergmanKernelZ` along arbitrary holomorphic
families of smooth odd-degree hyperelliptic curves `y² = c(w) ∏_k (x - r_k(w))` with pairwise
distinct branch points `r_k(w)` (`Function.Injective (r w)`), without requiring any global modulus
ordering or slit-plane restriction on `c` or `r`.

## Proof strategy

1. **Permutation invariance (`bergmanKernelX_comp_equiv`)**:
   reordering the branch points by `σ : Equiv.Perm (Fin (2 * g + 1))` preserves `evalPoly`,
   `gramIntegrand`, `gramMatrix`, and `bergmanKernelX`.
2. **Local gauge reduction to the ordered slit-plane regime**:
   around any base point `w₀ ∈ U`, choose an affine shift `s₀ ∈ ℂ` so that all shifted branch points
   `r w₀ k - s₀` lie in the open right half-plane (`⊆ Complex.slitPlane`) and have pairwise distinct
   moduli; sort them via `Tuple.sort` to obtain `σ : Equiv.Perm (Fin (2 * g + 1))`, and rescale
   `c_s w = (c w₀)⁻¹ * c w` so `c_s w₀ = 1 ∈ Complex.slitPlane`. By continuity, the shifted,
   sorted, rescaled family satisfies `IsOrderedModuli`, `r_ord w k ∈ Complex.slitPlane`, and
   `c_s w ∈ Complex.slitPlane` on an open ball `V = ball w₀ δ ⊆ U`.
3. **Log-Bergman decomposition & Levi positivity**:
   by `bergmanKernelX_smul`, `bergmanKernelX_shift`, `bergmanKernelX_comp_equiv`, and
   `bergmanKernelX_eq_siegelQuadForm`, on `V` we have
   `Real.log (bergmanKernelX (c w) (r w) (x w)) =`
   `Real.log (Matrix.siegelQuadForm (τ_ord w) (v w)) -`
   `Real.log ‖evalPoly (c_s w) (r_ord w) (x w - s₀)‖`,
   where `τ_ord w = normalizedPeriodMatrix (c_s w) (r_ord w)` is holomorphic and Siegel-valued on
   `V` (`differentiableOn_normalizedPeriodMatrix`, `isSiegelUpperHalf_normalizedPeriodMatrix`),
   `v w = (periodA (c_s w) (r_ord w))⁻¹ *ᵥ monomialVec g (x w - s₀)` is holomorphic and
   nowhere-vanishing on `V` (`differentiableOn_periodA`, `isUnit_det_periodA`,
   `monomialVec_ne_zero`), and the subtracted `Real.log ‖f w‖` of a nowhere-vanishing holomorphic
   function is locally `C²` and pluriharmonic (`TauCeti.leviForm = 0`). Combining
   `Complex.contDiffOn_log_siegelQuadForm`, `Complex.re_leviForm_log_siegelQuadForm_nonneg`, and
   `Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg` yields plurisubharmonicity on `U`.
4. **`z`-coordinate kernel and concrete genus-1 family witness**:
   since `bergmanKernelZ c r z = 4 * ‖z‖ ^ 2 * bergmanKernelX c r (z ^ 2)` and `Real.log 4 +`
   `2 * Real.log ‖z w‖` is pluriharmonic on `z w ≠ 0`, `Real.log (bergmanKernelZ ...)` is
   plurisubharmonic on `U`. We instantiate the result on the explicit Legendre-type genus-1 family
   `y² = x (x - 1) (x - (2 + w))` over `ball 0 (1 / 2)` at `z = 3`.

## Main declarations

- `Hyperelliptic.bergmanKernelX_comp_equiv`: invariance of `bergmanKernelX` under branch-point
  permutations.
- `Hyperelliptic.isPlurisubharmonicOn_log_bergmanKernelX`: unconditional Griffiths–Berndtsson
  plurisubharmonicity of `w ↦ Real.log (bergmanKernelX (c w) (r w) (x w))`.
- `Hyperelliptic.isPlurisubharmonicOn_log_bergmanKernelZ`: unconditional Griffiths–Berndtsson
  plurisubharmonicity of `w ↦ Real.log (bergmanKernelZ (c w) (r w) (z w))`.
- `Hyperelliptic.isPlurisubharmonicOn_log_bergmanKernelZ_family_witness`: concrete genus-1 family
  witness on `ball (0 : ℂ) (1 / 2)`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise Topology

namespace Hyperelliptic

/-! ### 1. Permutation invariance of `bergmanKernelX` -/

section PermutationInvariance

/-- Permutation invariance of `evalPoly`: permuting the branch points `r` by
`σ : Equiv.Perm (Fin (2 * g + 1))` leaves `evalPoly c r x` unchanged. -/
private lemma evalPoly_comp_equiv {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ)
    (σ : Equiv.Perm (Fin (2 * g + 1))) (x : ℂ) :
    evalPoly c (r ∘ σ) x = evalPoly c r x := by
  simp only [evalPoly_def, Function.comp_apply]
  congr 1
  exact Equiv.prod_comp σ (fun k ↦ x - r k)

/-- Permutation invariance of `gramMatrix`: permuting the branch points `r` by
`σ : Equiv.Perm (Fin (2 * g + 1))` leaves `gramMatrix c r` unchanged. -/
private lemma gramMatrix_comp_equiv {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ)
    (σ : Equiv.Perm (Fin (2 * g + 1))) :
    gramMatrix c (r ∘ σ) = gramMatrix c r := by
  ext i j
  simp only [gramMatrix_apply, gramIntegrand_apply, evalPoly_comp_equiv]

/-- **Permutation invariance of `bergmanKernelX`**: reordering the branch points `r` by any
permutation `σ : Equiv.Perm (Fin (2 * g + 1))` leaves `bergmanKernelX c r x` invariant. -/
theorem bergmanKernelX_comp_equiv {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ)
    (σ : Equiv.Perm (Fin (2 * g + 1))) (x : ℂ) :
    bergmanKernelX c (r ∘ σ) x = bergmanKernelX c r x := by
  simp only [bergmanKernelX_def, gramMatrix_comp_equiv, evalPoly_comp_equiv]

end PermutationInvariance

/-! ### 2. Local shift-and-sort reduction and pluriharmonicity of `log ‖f‖` -/

section LocalGaugeAndLevi

/-- Given an injective branch-point tuple `r₀ : Fin (2 * g + 1) → ℂ`, there exist a translation
`s₀ : ℂ` and a permutation `σ : Equiv.Perm (Fin (2 * g + 1))` such that every shifted point
`r₀ (σ k) - s₀` has strictly positive real part (hence lies in `Complex.slitPlane`) and their
moduli are strictly increasing (`IsOrderedModuli`). -/
private lemma exists_shift_re_pos_and_isOrderedModuli {g : ℕ}
    {r₀ : Fin (2 * g + 1) → ℂ} (hr₀ : Function.Injective r₀) :
    ∃ (s₀ : ℂ) (σ : Equiv.Perm (Fin (2 * g + 1))),
      (∀ k, 0 < (r₀ (σ k) - s₀).re) ∧
      IsOrderedModuli (fun k ↦ r₀ (σ k) - s₀) := by
  classical
  -- Step 1: Choose `α : ℝ` so that `Re(r₀ j - r₀ k) + α * Im(r₀ j - r₀ k) ≠ 0` for all `j ≠ k`.
  let S_α : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image fun p : Fin (2 * g + 1) × Fin (2 * g + 1) ↦
      -((r₀ p.1 - r₀ p.2).re) / (r₀ p.1 - r₀ p.2).im
  have hS_α_ne : S_α.Nonempty := by
    refine ⟨_, Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩
  let α : ℝ := S_α.sup' hS_α_ne id + 1
  have hα_not : α ∉ S_α := fun hmem ↦ by
    have hle : α ≤ S_α.sup' hS_α_ne id := Finset.le_sup' id hmem
    dsimp only [α] at hle; linarith
  have hdir_ne : ∀ j k : Fin (2 * g + 1), j ≠ k →
      (r₀ j - r₀ k).re + α * (r₀ j - r₀ k).im ≠ 0 := fun j k hjk h0 ↦ by
    by_cases him : (r₀ j - r₀ k).im = 0
    · have hre : (r₀ j - r₀ k).re = 0 := by rw [him, mul_zero, add_zero] at h0; exact h0
      have hsub : r₀ j - r₀ k = 0 := Complex.ext hre him
      exact hjk (hr₀ (sub_eq_zero.mp hsub))
    · have hα_eq : α = -((r₀ j - r₀ k).re) / (r₀ j - r₀ k).im := by
        rw [eq_div_iff him]; linarith
      exact hα_not (Finset.mem_image.mpr ⟨(j, k),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hα_eq.symm⟩)
  -- Step 2: Along `s(t) = -(M + t) - (t * α) * I` (`t > 0`), all shifted real parts are positive
  -- and each difference `‖r₀ j - s(t)‖² - ‖r₀ k - s(t)‖²` (`j ≠ k`) is nonconstant affine in `t`.
  let M : ℝ := (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k ↦ ‖r₀ k‖) + 1
  let S_t : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image fun p : Fin (2 * g + 1) × Fin (2 * g + 1) ↦
      -(‖r₀ p.1 + (M : ℂ)‖ ^ 2 - ‖r₀ p.2 + (M : ℂ)‖ ^ 2) /
        (2 * ((r₀ p.1 - r₀ p.2).re + α * (r₀ p.1 - r₀ p.2).im))
  have hS_t_ne : S_t.Nonempty := by
    refine ⟨_, Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩
  let t : ℝ := max 1 (S_t.sup' hS_t_ne id + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ht_not : t ∉ S_t := fun hmem ↦ by
    have hle : t ≤ S_t.sup' hS_t_ne id := Finset.le_sup' id hmem
    have hge : S_t.sup' hS_t_ne id + 1 ≤ t := le_max_right _ _
    linarith
  let s₀ : ℂ := -((M : ℂ) + (t : ℂ) * (1 + (α : ℂ) * Complex.I))
  have hre_pos : ∀ k : Fin (2 * g + 1), 0 < (r₀ k - s₀).re := fun k ↦ by
    have hle : ‖r₀ k‖ ≤ M - 1 := by
      have := Finset.le_sup' (f := fun j ↦ ‖r₀ j‖) (Finset.mem_univ k)
      dsimp only [M]; linarith
    have habs : |(r₀ k).re| ≤ ‖r₀ k‖ := Complex.abs_re_le_norm (r₀ k)
    have hre_s : (r₀ k - s₀).re = (r₀ k).re + M + t := by
      simp [s₀, Complex.sub_re, Complex.add_re, Complex.mul_re]
      ring
    rw [hre_s]
    linarith [(abs_le.mp habs).1, ht_pos]
  have hnorm_inj : Function.Injective (fun k : Fin (2 * g + 1) ↦ ‖r₀ k - s₀‖) := by
    intro j k hnorm_eq
    by_contra hjk
    have hsq_eq : ‖r₀ j - s₀‖ ^ 2 - ‖r₀ k - s₀‖ ^ 2 = 0 := by
      dsimp only at hnorm_eq; rw [hnorm_eq, sub_self]
    have hexp : ∀ z : ℂ, ‖z - s₀‖ ^ 2 =
        ‖z + (M : ℂ)‖ ^ 2 + 2 * t * ((z + (M : ℂ)).re + α * (z + (M : ℂ)).im) +
          t ^ 2 * (1 + α ^ 2) := fun z ↦ by
      have hz : z - s₀ = (z + (M : ℂ)) + ((t : ℂ) + ((t * α : ℝ) : ℂ) * Complex.I) := by
        dsimp only [s₀]; push_cast; ring
      rw [hz, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hdiff : ‖r₀ j - s₀‖ ^ 2 - ‖r₀ k - s₀‖ ^ 2 =
        (‖r₀ j + (M : ℂ)‖ ^ 2 - ‖r₀ k + (M : ℂ)‖ ^ 2) +
          2 * t * ((r₀ j - r₀ k).re + α * (r₀ j - r₀ k).im) := by
      rw [hexp (r₀ j), hexp (r₀ k)]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hdiff] at hsq_eq
    have hden_ne : 2 * ((r₀ j - r₀ k).re + α * (r₀ j - r₀ k).im) ≠ 0 :=
      mul_ne_zero two_ne_zero (hdir_ne j k hjk)
    have ht_eq : t = -(‖r₀ j + (M : ℂ)‖ ^ 2 - ‖r₀ k + (M : ℂ)‖ ^ 2) /
        (2 * ((r₀ j - r₀ k).re + α * (r₀ j - r₀ k).im)) := by
      rw [eq_div_iff hden_ne]; linarith
    exact ht_not (Finset.mem_image.mpr ⟨(j, k),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ht_eq.symm⟩)
  -- Step 3: Sort the branch points by modulus using `Tuple.sort`.
  let σ : Equiv.Perm (Fin (2 * g + 1)) := Tuple.sort fun k ↦ ‖r₀ k - s₀‖
  refine ⟨s₀, σ, fun k ↦ hre_pos (σ k), ?_⟩
  have hmono : Monotone (fun k ↦ ‖r₀ (σ k) - s₀‖) := Tuple.monotone_sort fun k ↦ ‖r₀ k - s₀‖
  exact hmono.strictMono_of_injective (hnorm_inj.comp σ.injective)

/-- A real constant function on `ℂ` has identically vanishing Levi form. -/
private lemma leviForm_const_eq_zero (c : ℝ) (w : ℂ) :
    TauCeti.leviForm (fun _ : ℂ ↦ c) w = 0 := by
  have hc : ContDiffAt ℂ 2 (fun _ : ℂ ↦ (c : ℂ)) w := contDiffAt_const
  simp

/-- For a holomorphic function `f : ℂ → ℂ` on an open set `U` that does not vanish at `w₀ ∈ U`,
the function `w ↦ Real.log ‖f w‖` is `C²` at `w₀` and pluriharmonic there
(`TauCeti.leviForm = 0`). -/
private lemma contDiffAt_and_leviForm_log_norm_eq_zero {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {w₀ : ℂ} (hw₀ : w₀ ∈ U) (hf₀ : f w₀ ≠ 0) :
    ContDiffAt ℝ 2 (fun w ↦ Real.log ‖f w‖) w₀ ∧
      TauCeti.leviForm (fun w ↦ Real.log ‖f w‖) w₀ = 0 := by
  have hf_c2 : ContDiffAt ℂ 2 f w₀ :=
    ((hf.contDiffOn hU).contDiffAt (hU.mem_nhds hw₀)).of_le le_top
  have hq_c2 : ContDiffAt ℂ 2 (fun w ↦ f w / f w₀) w₀ := hf_c2.div_const (f w₀)
  have hlog_c2 : ContDiffAt ℂ 2 Complex.log 1 := by
    have hdiff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz ↦
      (differentiableAt_id.clog hz).differentiableWithinAt
    exact ((hdiff.contDiffOn Complex.isOpen_slitPlane).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)).of_le le_top
  have hcomp_c2 : ContDiffAt ℂ 2 (fun w ↦ Complex.log (f w / f w₀)) w₀ := by
    have hlog_at : ContDiffAt ℂ 2 Complex.log (f w₀ / f w₀) := by
      rw [div_self hf₀]; exact hlog_c2
    exact hlog_at.comp w₀ hq_c2
  have hre_part_c2 : ContDiffAt ℝ 2 (fun w ↦ (Complex.log (f w / f w₀)).re) w₀ :=
    Complex.reCLM.contDiff.contDiffAt.comp w₀ (hcomp_c2.restrict_scalars ℝ)
  have hre_c2 : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖f w₀‖ + (Complex.log (f w / f w₀)).re) w₀ :=
    contDiffAt_const.add hre_part_c2
  have hev_ne : ∀ᶠ w in 𝓝 w₀, f w ≠ 0 :=
    ((hf.continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)).eventually_ne hf₀
  have heq : (fun w ↦ Real.log ‖f w‖) =ᶠ[𝓝 w₀]
      fun w ↦ Real.log ‖f w₀‖ + (Complex.log (f w / f w₀)).re := by
    filter_upwards [hev_ne] with w hw
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hf₀)]
    ring
  refine ⟨hre_c2.congr_of_eventuallyEq heq, ?_⟩
  rw [TauCeti.leviForm_congr_of_eventuallyEq heq]
  have hadd : (fun w ↦ Real.log ‖f w₀‖ + (Complex.log (f w / f w₀)).re) =
      (fun _ ↦ Real.log ‖f w₀‖) + fun w ↦ (Complex.log (f w / f w₀)).re := rfl
  rw [hadd, TauCeti.leviForm_add contDiffAt_const hre_part_c2, leviForm_const_eq_zero,
    TauCeti.leviForm_re_eq_zero hcomp_c2, add_zero]

/-- Local `C²` regularity and nonnegative Levi diagonal of
`w ↦ Real.log (bergmanKernelX (c w) (r w) (x w))` at any point `w₀ ∈ U`. -/
private lemma contDiffAt_and_re_leviForm_log_bergmanKernelX {g : ℕ} (hg : 1 ≤ g)
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_inj : ∀ w ∈ U, Function.Injective (r w))
    {x : ℂ → ℂ} (hx : DifferentiableOn ℂ x U)
    (hx_ne : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), x w ≠ r w k)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    ContDiffAt ℝ 2 (fun w ↦ Real.log (bergmanKernelX (c w) (r w) (x w))) w₀ ∧
      0 ≤ (TauCeti.leviForm (fun w ↦ Real.log (bergmanKernelX (c w) (r w) (x w))) w₀ 1 1).re := by
  have hc₀ : c w₀ ≠ 0 := hc_ne w₀ hw₀
  obtain ⟨s₀, σ, hre₀, hord₀⟩ := exists_shift_re_pos_and_isOrderedModuli (hr_inj w₀ hw₀)
  let c_s : ℂ → ℂ := fun w ↦ (c w₀)⁻¹ * c w
  let r_ord : ℂ → Fin (2 * g + 1) → ℂ := fun w k ↦ r w (σ k) - s₀
  let x_s : ℂ → ℂ := fun w ↦ x w - s₀
  have hc_s_diff : DifferentiableOn ℂ c_s U := (differentiableOn_const _).mul hc
  have hr_ord_diff : ∀ k, DifferentiableOn ℂ (fun w ↦ r_ord w k) U := fun k ↦
    (hr (σ k)).sub (differentiableOn_const s₀)
  have hx_s_diff : DifferentiableOn ℂ x_s U := hx.sub (differentiableOn_const s₀)
  -- Open neighborhood of `w₀` where `c_s w ∈ slitPlane`, `r_ord w k ∈ slitPlane`, and
  -- `IsOrderedModuli (r_ord w)` all hold simultaneously.
  have hev_c : {w : ℂ | c_s w ∈ Complex.slitPlane} ∈ 𝓝 w₀ := by
    have hcont : ContinuousAt c_s w₀ :=
      (hc_s_diff.continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
    have h1 : c_s w₀ = 1 := inv_mul_cancel₀ hc₀
    exact hcont.eventually (Complex.isOpen_slitPlane.mem_nhds (h1 ▸ Complex.one_mem_slitPlane))
  have hev_slit : {w : ℂ | ∀ k : Fin (2 * g + 1), r_ord w k ∈ Complex.slitPlane} ∈ 𝓝 w₀ := by
    have hmem : ∀ k : Fin (2 * g + 1), {w : ℂ | r_ord w k ∈ Complex.slitPlane} ∈ 𝓝 w₀ := fun k ↦ by
      have hcont : ContinuousAt (fun w ↦ r_ord w k) w₀ :=
        ((hr_ord_diff k).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
      exact hcont.eventually
        (Complex.isOpen_slitPlane.mem_nhds (Complex.mem_slitPlane_iff.mpr (Or.inl (hre₀ k))))
    exact Filter.mem_of_superset (Filter.iInter_mem.mpr hmem) fun w hw k ↦ Set.mem_iInter.mp hw k
  have hev_ord : {w : ℂ | IsOrderedModuli (r_ord w)} ∈ 𝓝 w₀ := by
    have hpair : ∀ k : Fin (2 * g),
        {w : ℂ | ‖r_ord w k.castSucc‖ < ‖r_ord w k.succ‖} ∈ 𝓝 w₀ := fun k ↦ by
      have h1 : ContinuousAt (fun w ↦ ‖r_ord w k.castSucc‖) w₀ :=
        (((hr_ord_diff k.castSucc).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)).norm
      have h2 : ContinuousAt (fun w ↦ ‖r_ord w k.succ‖) w₀ :=
        (((hr_ord_diff k.succ).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)).norm
      have hlt : ‖r_ord w₀ k.castSucc‖ < ‖r_ord w₀ k.succ‖ := hord₀ Fin.castSucc_lt_succ
      exact (h2.sub h1).eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt))
        |>.mono fun w hw ↦ sub_pos.mp hw
    exact Filter.mem_of_superset (Filter.iInter_mem.mpr hpair) fun w hw ↦
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ Set.mem_iInter.mp hw k
  obtain ⟨δ, hδ_pos, hV_all⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hw₀)
      (Filter.inter_mem hev_c (Filter.inter_mem hev_slit hev_ord)))
  let V : Set ℂ := ball w₀ δ
  have hV_open : IsOpen V := isOpen_ball
  have hw₀_V : w₀ ∈ V := Metric.mem_ball_self hδ_pos
  have hV_U : V ⊆ U := fun w hw ↦ (hV_all hw).1
  have hV_c_slit : ∀ w ∈ V, c_s w ∈ Complex.slitPlane := fun w hw ↦ (hV_all hw).2.1
  have hV_c_ne : ∀ w ∈ V, c_s w ≠ 0 := fun w hw ↦ Complex.slitPlane_ne_zero (hV_c_slit w hw)
  have hV_r_slit : ∀ w ∈ V, ∀ k : Fin (2 * g + 1), r_ord w k ∈ Complex.slitPlane :=
    fun w hw ↦ (hV_all hw).2.2.1
  have hV_r_ord : ∀ w ∈ V, IsOrderedModuli (r_ord w) := fun w hw ↦ (hV_all hw).2.2.2
  -- Holomorphicity of `A`, `A⁻¹`, `τ`, and `v = A⁻¹ *ᵥ monomialVec g (x_s w)` on `V`.
  let A : ℂ → Matrix (Fin g) (Fin g) ℂ := fun w ↦ periodA (c_s w) (r_ord w)
  let τ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun w ↦ normalizedPeriodMatrix (c_s w) (r_ord w)
  let v : ℂ → Fin g → ℂ := fun w ↦ (A w)⁻¹ *ᵥ monomialVec g (x_s w)
  have hA_diff : DifferentiableOn ℂ A V :=
    differentiableOn_periodA hV_open (hc_s_diff.mono hV_U) hV_c_slit
      (fun k ↦ (hr_ord_diff k).mono hV_U) hV_r_ord (fun w hw k _ ↦ hV_r_slit w hw k)
  have hτ_diff : DifferentiableOn ℂ τ V :=
    differentiableOn_normalizedPeriodMatrix hV_open (hc_s_diff.mono hV_U) hV_c_ne
      (fun k ↦ (hr_ord_diff k).mono hV_U) hV_r_ord (fun w hw k _ ↦ hV_r_slit w hw k)
  have hτ_siegel : ∀ w ∈ V, (τ w).IsSiegelUpperHalf := fun w hw ↦
    isSiegelUpperHalf_normalizedPeriodMatrix (hV_c_ne w hw) (hV_r_ord w hw)
  have hv_diff : DifferentiableOn ℂ v V := fun w hw ↦ by
    have hA_at : DifferentiableAt ℂ A w := (hA_diff w hw).differentiableAt (hV_open.mem_nhds hw)
    have hA_unit : IsUnit (A w).det := isUnit_det_periodA (hV_c_ne w hw) (hV_r_ord w hw)
    have hA_inv_at : DifferentiableAt ℂ (fun ζ ↦ (A ζ)⁻¹) w := by
      have hdet_at : DifferentiableAt ℂ (fun ζ ↦ (A ζ).det) w := by
        have h : (fun ζ ↦ (A ζ).det) = fun ζ ↦ ∑ π : Equiv.Perm (Fin g),
            (Equiv.Perm.sign π : ℂ) * ∏ i : Fin g, A ζ (π i) i := by
          ext ζ; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
        rw [h]
        exact DifferentiableAt.fun_sum fun π _ ↦ (differentiableAt_const _).mul
          (DifferentiableAt.fun_finsetProd fun i _ ↦
            differentiableAt_pi.mp (differentiableAt_pi.mp hA_at (π i)) i)
      have hadj_at : DifferentiableAt ℂ (fun ζ ↦ (A ζ).adjugate) w := by
        change DifferentiableAt ℂ (fun ζ : ℂ ↦ fun i j ↦ (A ζ).adjugate i j) w
        rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
        have h : (fun ζ ↦ (A ζ).adjugate i j) = fun ζ ↦ ∑ π : Equiv.Perm (Fin g),
            (Equiv.Perm.sign π : ℂ) *
              ∏ k : Fin g, (Matrix.updateRow (A ζ) j (Pi.single i (1 : ℂ))) (π k) k := by
          ext ζ; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
        rw [h]
        refine DifferentiableAt.fun_sum fun π _ ↦ (differentiableAt_const _).mul
          (DifferentiableAt.fun_finsetProd fun k _ ↦ ?_)
        by_cases hk : π k = j
        · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact differentiableAt_const _
        · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
          exact differentiableAt_pi.mp (differentiableAt_pi.mp hA_at (π k)) k
      have heq_inv : (fun ζ ↦ (A ζ)⁻¹) = fun ζ ↦ (A ζ).det⁻¹ • (A ζ).adjugate := by
        funext ζ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq_inv]
      exact (hdet_at.inv hA_unit.ne_zero).smul hadj_at
    have hx_at : DifferentiableAt ℂ x_s w :=
      ((hx_s_diff.mono hV_U) w hw).differentiableAt (hV_open.mem_nhds hw)
    have hv_at : DifferentiableAt ℂ v w := by
      change DifferentiableAt ℂ
        (fun ζ : ℂ ↦ fun i : Fin g ↦ ((A ζ)⁻¹ *ᵥ monomialVec g (x_s ζ)) i) w
      rw [differentiableAt_pi]; intro i
      have hm : (fun ζ ↦ ((A ζ)⁻¹ *ᵥ monomialVec g (x_s ζ)) i) =
          fun ζ ↦ ∑ j : Fin g, (A ζ)⁻¹ i j * (x_s ζ) ^ j.val := by
        funext ζ; simp [Matrix.mulVec, dotProduct, monomialVec_apply]
      rw [hm]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_pi.mp (differentiableAt_pi.mp hA_inv_at i) j).mul (hx_at.pow j.val)
    exact hv_at.differentiableWithinAt
  have hv_ne : ∀ w ∈ V, v w ≠ 0 := fun w hw hv0 ↦ by
    have hmul : A w *ᵥ v w = monomialVec g (x_s w) := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_det_periodA (hV_c_ne w hw) (hV_r_ord w hw)),
        Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at hmul
    exact monomialVec_ne_zero hg (x_s w) hmul.symm
  -- Holomorphicity and nonvanishing of `P w = evalPoly (c_s w) (r_ord w) (x_s w)` on `V`.
  let P : ℂ → ℂ := fun w ↦ evalPoly (c_s w) (r_ord w) (x_s w)
  have hP_diff : DifferentiableOn ℂ P V := fun w hw ↦ by
    have heq : P = fun ζ ↦ c_s ζ * ∏ k : Fin (2 * g + 1), (x_s ζ - r_ord ζ k) :=
      funext fun ζ ↦ evalPoly_def _ _ _
    rw [heq]
    have hc_at : DifferentiableAt ℂ c_s w :=
      ((hc_s_diff.mono hV_U) w hw).differentiableAt (hV_open.mem_nhds hw)
    have hprod_at : DifferentiableAt ℂ
        (fun ζ ↦ ∏ k : Fin (2 * g + 1), (x_s ζ - r_ord ζ k)) w :=
      DifferentiableAt.fun_finsetProd fun k _ ↦
        (((hx_s_diff.mono hV_U) w hw).differentiableAt (hV_open.mem_nhds hw)).sub
          (((hr_ord_diff k).mono hV_U w hw).differentiableAt (hV_open.mem_nhds hw))
    exact (hc_at.mul hprod_at).differentiableWithinAt
  have hP_ne : ∀ w ∈ V, P w ≠ 0 := fun w hw ↦ by
    rw [evalPoly_ne_zero_iff]
    exact ⟨hV_c_ne w hw, fun k heq ↦ hx_ne w (hV_U hw) (σ k) (sub_left_inj.mp heq)⟩
  -- Local identity: `log (bergmanKernelX ...) = log (siegelQuadForm (τ w) (v w)) - log ‖P w‖`.
  let φ_siegel : ℂ → ℝ := fun w ↦ Real.log (Matrix.siegelQuadForm (τ w) (v w))
  let φ_poly : ℂ → ℝ := fun w ↦ Real.log ‖P w‖
  have heq_V : (fun w ↦ Real.log (bergmanKernelX (c w) (r w) (x w))) =ᶠ[𝓝 w₀]
      fun w ↦ φ_siegel w - φ_poly w := by
    filter_upwards [hV_open.mem_nhds hw₀_V] with w hw
    have hr_inj_w : Function.Injective (r w) := hr_inj w (hV_U hw)
    have hK_eq : bergmanKernelX (c w) (r w) (x w) =
        Matrix.siegelQuadForm (τ w) (v w) / ‖P w‖ := by
      have h1 : bergmanKernelX (c w) (r w) (x w) = bergmanKernelX (c_s w) (r w) (x w) :=
        (bergmanKernelX_smul (inv_ne_zero hc₀) (hc_ne w (hV_U hw)) hr_inj_w (x w)).symm
      have h2 : bergmanKernelX (c_s w) (r w) (x w) =
          bergmanKernelX (c_s w) (r w ∘ σ) (x w) :=
        (bergmanKernelX_comp_equiv (c_s w) (r w) σ (x w)).symm
      have h3 : bergmanKernelX (c_s w) (r w ∘ σ) (x w) =
          bergmanKernelX (c_s w) (r_ord w) (x_s w) :=
        (bergmanKernelX_shift (hV_c_ne w hw) (hr_inj_w.comp σ.injective) s₀ (x w)).symm
      rw [h1, h2, h3]
      exact bergmanKernelX_eq_siegelQuadForm (hV_c_ne w hw) (hV_r_ord w hw) (x_s w)
    rw [hK_eq, Real.log_div (Matrix.siegelQuadForm_pos (hτ_siegel w hw) (hv_ne w hw)).ne'
      (norm_ne_zero_iff.mpr (hP_ne w hw))]
  have hφs_c2 : ContDiffAt ℝ 2 φ_siegel w₀ :=
    (Complex.contDiffOn_log_siegelQuadForm hV_open hτ_diff hτ_siegel hv_diff hv_ne).contDiffAt
      (hV_open.mem_nhds hw₀_V)
  have hφs_levi : 0 ≤ (TauCeti.leviForm φ_siegel w₀ 1 1).re :=
    Complex.re_leviForm_log_siegelQuadForm_nonneg hV_open hτ_diff hτ_siegel hv_diff hv_ne w₀ hw₀_V
  obtain ⟨hφp_c2, hφp_levi⟩ := contDiffAt_and_leviForm_log_norm_eq_zero hV_open hP_diff hw₀_V
    (hP_ne w₀ hw₀_V)
  change ContDiffAt ℝ 2 φ_poly w₀ at hφp_c2
  change TauCeti.leviForm φ_poly w₀ = 0 at hφp_levi
  refine ⟨(hφs_c2.sub hφp_c2).congr_of_eventuallyEq heq_V, ?_⟩
  rw [TauCeti.leviForm_congr_of_eventuallyEq heq_V]
  have hsub : (fun w ↦ φ_siegel w - φ_poly w) = φ_siegel + (-φ_poly) := by
    funext w; simp [sub_eq_add_neg]
  have hneg_c2 : ContDiffAt ℝ 2 (-φ_poly) w₀ := hφp_c2.neg
  rw [hsub, TauCeti.leviForm_add hφs_c2 hneg_c2, TauCeti.leviForm_neg, hφp_levi, neg_zero,
    add_zero]
  exact hφs_levi

end LocalGaugeAndLevi

/-! ### 3. Unconditional Griffiths–Berndtsson subharmonicity and genus-1 witness -/

section BergmanSubharmonicity

/-- **Griffiths–Berndtsson plurisubharmonicity of `log (bergmanKernelX)`**:
for any genus `g ≥ 1`, open set `U ⊆ ℂ`, holomorphic nonvanishing leading coefficient `c`,
holomorphic pairwise-distinct branch points `r : ℂ → Fin (2 * g + 1) → ℂ`, and holomorphic section
`x : ℂ → ℂ` avoiding all branch points on `U`, the function
`w ↦ (Real.log (bergmanKernelX (c w) (r w) (x w)) : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_log_bergmanKernelX {g : ℕ} (hg : 1 ≤ g)
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_inj : ∀ w ∈ U, Function.Injective (r w))
    {x : ℂ → ℂ} (hx : DifferentiableOn ℂ x U)
    (hx_ne : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), x w ≠ r w k) :
    Complex.IsPlurisubharmonicOn
      (fun w ↦ (Real.log (bergmanKernelX (c w) (r w) (x w)) : EReal)) U := by
  have hloc : ∀ w ∈ U,
      ContDiffAt ℝ 2 (fun ζ ↦ Real.log (bergmanKernelX (c ζ) (r ζ) (x ζ))) w ∧
        0 ≤ (TauCeti.leviForm (fun ζ ↦ Real.log (bergmanKernelX (c ζ) (r ζ) (x ζ))) w 1 1).re :=
    fun w hw ↦ contDiffAt_and_re_leviForm_log_bergmanKernelX hg hU hc hc_ne hr hr_inj hx hx_ne hw
  have hc2 : ContDiffOn ℝ 2 (fun w ↦ Real.log (bergmanKernelX (c w) (r w) (x w))) U :=
    fun w hw ↦ (hloc w hw).1.contDiffWithinAt
  refine (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hc2).2 fun w hw ξ ↦ ?_
  have hscale :
      TauCeti.leviForm (fun ζ ↦ Real.log (bergmanKernelX (c ζ) (r ζ) (x ζ))) w ξ ξ =
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          TauCeti.leviForm (fun ζ ↦ Real.log (bergmanKernelX (c ζ) (r ζ) (x ζ))) w 1 1 := by
    have hξ : ξ = ξ • (1 : ℂ) := by simp
    conv_lhs => rw [hξ]
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hscale, Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg _) (hloc w hw).2

/-- **Griffiths–Berndtsson plurisubharmonicity of `log (bergmanKernelZ)`**:
for any genus `g ≥ 1`, open set `U ⊆ ℂ`, holomorphic nonvanishing leading coefficient `c`,
holomorphic pairwise-distinct branch points `r : ℂ → Fin (2 * g + 1) → ℂ`, and holomorphic
nowhere-vanishing section `z : ℂ → ℂ` whose square avoids all branch points on `U`, the function
`w ↦ (Real.log (bergmanKernelZ (c w) (r w) (z w)) : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_log_bergmanKernelZ {g : ℕ} (hg : 1 ≤ g)
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_inj : ∀ w ∈ U, Function.Injective (r w))
    {z : ℂ → ℂ} (hz : DifferentiableOn ℂ z U) (hz_ne : ∀ w ∈ U, z w ≠ 0)
    (hz_br : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), z w ^ 2 ≠ r w k) :
    Complex.IsPlurisubharmonicOn
      (fun w ↦ (Real.log (bergmanKernelZ (c w) (r w) (z w)) : EReal)) U := by
  have hx_diff : DifferentiableOn ℂ (fun w ↦ z w ^ 2) U := hz.pow 2
  have hloc : ∀ w ∈ U,
      ContDiffAt ℝ 2 (fun ζ ↦ Real.log (bergmanKernelZ (c ζ) (r ζ) (z ζ))) w ∧
        0 ≤ (TauCeti.leviForm (fun ζ ↦ Real.log (bergmanKernelZ (c ζ) (r ζ) (z ζ))) w 1 1).re :=
    fun w hw ↦ by
      obtain ⟨hX_c2, hX_levi⟩ :=
        contDiffAt_and_re_leviForm_log_bergmanKernelX hg hU hc hc_ne hr hr_inj hx_diff hz_br hw
      obtain ⟨hz_c2, hz_levi⟩ := contDiffAt_and_leviForm_log_norm_eq_zero hU hz hw (hz_ne w hw)
      have heq : (fun ζ ↦ Real.log (bergmanKernelZ (c ζ) (r ζ) (z ζ))) =ᶠ[𝓝 w]
          fun ζ ↦ Real.log 4 + (2 : ℝ) • Real.log ‖z ζ‖ +
            Real.log (bergmanKernelX (c ζ) (r ζ) (z ζ ^ 2)) := by
        filter_upwards [hU.mem_nhds hw] with ζ hζ
        have hK_pos : 0 < bergmanKernelX (c ζ) (r ζ) (z ζ ^ 2) :=
          bergmanKernelX_pos hg (hc_ne ζ hζ) (hr_inj ζ hζ)
            ((evalPoly_ne_zero_iff (c ζ) (r ζ) (z ζ ^ 2)).mpr ⟨hc_ne ζ hζ, hz_br ζ hζ⟩)
        have hzn_pos : 0 < ‖z ζ‖ := norm_pos_iff.mpr (hz_ne ζ hζ)
        rw [bergmanKernelZ_def, Real.log_mul (by positivity) hK_pos.ne',
          Real.log_mul (by norm_num) (sq_pos_of_pos hzn_pos).ne', Real.log_pow]
        simp [smul_eq_mul]
      have hsmul_c2 : ContDiffAt ℝ 2 ((2 : ℝ) • fun ζ ↦ Real.log ‖z ζ‖) w :=
        hz_c2.const_smul (2 : ℝ)
      have h12_c2 : ContDiffAt ℝ 2
          ((fun _ ↦ Real.log 4) + (2 : ℝ) • fun ζ ↦ Real.log ‖z ζ‖) w :=
        contDiffAt_const.add hsmul_c2
      have hc2_rhs : ContDiffAt ℝ 2 (fun ζ ↦ Real.log 4 + (2 : ℝ) • Real.log ‖z ζ‖ +
          Real.log (bergmanKernelX (c ζ) (r ζ) (z ζ ^ 2))) w :=
        h12_c2.add hX_c2
      refine ⟨hc2_rhs.congr_of_eventuallyEq heq, ?_⟩
      rw [TauCeti.leviForm_congr_of_eventuallyEq heq]
      have hsplit : (fun ζ ↦ Real.log 4 + (2 : ℝ) • Real.log ‖z ζ‖ +
            Real.log (bergmanKernelX (c ζ) (r ζ) (z ζ ^ 2))) =
          ((fun _ ↦ Real.log 4) + (2 : ℝ) • fun ζ ↦ Real.log ‖z ζ‖) +
            fun ζ ↦ Real.log (bergmanKernelX (c ζ) (r ζ) (z ζ ^ 2)) := rfl
      rw [hsplit, TauCeti.leviForm_add h12_c2 hX_c2,
        TauCeti.leviForm_add contDiffAt_const hsmul_c2, leviForm_const_eq_zero,
        TauCeti.leviForm_smul, hz_levi, smul_zero, add_zero, zero_add]
      exact hX_levi
  have hc2 : ContDiffOn ℝ 2 (fun w ↦ Real.log (bergmanKernelZ (c w) (r w) (z w))) U :=
    fun w hw ↦ (hloc w hw).1.contDiffWithinAt
  refine (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hc2).2 fun w hw ξ ↦ ?_
  have hscale :
      TauCeti.leviForm (fun ζ ↦ Real.log (bergmanKernelZ (c ζ) (r ζ) (z ζ))) w ξ ξ =
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          TauCeti.leviForm (fun ζ ↦ Real.log (bergmanKernelZ (c ζ) (r ζ) (z ζ))) w 1 1 := by
    have hξ : ξ = ξ • (1 : ℂ) := by simp
    conv_lhs => rw [hξ]
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hscale, Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg _) (hloc w hw).2

/-- Concrete genus-1 family witness: for the moving elliptic family
`y² = x (x - 1) (x - (2 + w))` over `ball (0 : ℂ) (1 / 2)` evaluated at `z = 3`,
`w ↦ (Real.log (bergmanKernelZ 1 ![0, 1, 2 + w] 3) : EReal)` is plurisubharmonic on
`ball (0 : ℂ) (1 / 2)`. -/
theorem isPlurisubharmonicOn_log_bergmanKernelZ_family_witness :
    Complex.IsPlurisubharmonicOn
      (fun w : ℂ ↦ (Real.log (bergmanKernelZ (g := 1) 1 ![0, 1, 2 + w] 3) : EReal))
      (ball (0 : ℂ) (1 / 2)) := by
  refine isPlurisubharmonicOn_log_bergmanKernelZ (g := 1) le_rfl isOpen_ball
    (differentiableOn_const 1) (fun _ _ ↦ one_ne_zero)
    (fun k ↦ by
      fin_cases k
      · exact differentiableOn_const 0
      · exact differentiableOn_const 1
      · exact (differentiableOn_const 2).add differentiableOn_id)
    (fun w hw ↦ by
      have hw_lt : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      intro i j hij
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals dsimp at hij
      · norm_num at hij
      · have : ‖w‖ = 2 := by rw [show w = -2 by linear_combination -hij]; norm_num
        linarith
      · norm_num at hij
      · have : ‖w‖ = 1 := by rw [show w = -1 by linear_combination -hij]; norm_num
        linarith
      · have : ‖w‖ = 2 := by rw [show w = -2 by linear_combination hij]; norm_num
        linarith
      · have : ‖w‖ = 1 := by rw [show w = -1 by linear_combination hij]; norm_num
        linarith)
    (differentiableOn_const 3) (fun _ _ ↦ by norm_num)
    (fun w hw k ↦ by
      have hw_lt : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      fin_cases k <;> dsimp
      · norm_num
      · norm_num
      · intro h
        have : ‖w‖ = 7 := by rw [show w = 7 by linear_combination -h]; norm_num
        linarith)

end BergmanSubharmonicity

end Hyperelliptic

end
