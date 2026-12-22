/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nonsmooth Strongly Convex Two-Block Alternating Minimization

This module develops Beck–Tetruashvili geometric convergence for convex and strongly convex
two-block alternating minimization on `WithLp 2 (E₁ × E₂)`, where the first block `x ∈ E₁` is
**nonsmooth** and only the second block `z ∈ E₂` has an `L₂`-Lipschitz partial gradient `g₂`:

1. **Nonsmooth subdifferential strong-convexity bridges**: paraboloid minorant
   `Optimization.hilbertSubdiff_add_half_mul_norm_sq_le` without differentiability, subdifferential
   strong monotonicity (`Optimization.mul_norm_sq_le_inner_sub_of_mem_hilbertSubdiff`,
   `Optimization.mul_norm_le_norm_sub_of_mem_hilbertSubdiff`), gradient distance bound at a global
   minimizer (`Optimization.norm_sub_le_div_of_mem_hilbertSubdiff_of_isMinOn`), and global minimizer
   uniqueness (`Optimization.eq_of_isMinOn_univ_of_strongConvexOn`).
2. **Coordinate-slice lifting and partial-optimality subgradients**: slice strong convexity
   (`Optimization.strongConvexOn_fst_of_strongConvexOn`,
   `Optimization.strongConvexOn_snd_of_strongConvexOn`),
   `Optimization.sigma_le_lip_of_nontrivial`, joint subgradient lift from first-block optimality
   and second-block Fréchet differentiability (`Optimization.toLp_zero_mem_hilbertSubdiff`),
   half-step dual gap upper bound (`Optimization.sub_le_norm_sq_div_two_mul_of_strongConvexOn`),
   and smooth-block sufficient decrease (`Optimization.div_two_mul_le_sub_of_hasLipschitzGrad`).
3. **Alternating minimization sequences, monotone descent, and geometric convergence**:
   `Optimization.IsBlockAltMinSeq`, `Optimization.blockAltMinHalf`,
   `Optimization.blockAltMinFull`, monotone descent along half and full steps, explicit
   `(1 - σ / L₂) ^ k` geometric rates for values, squared distances, gradients, and
   `x k - wStar.fst`, `[Nontrivial E₂]` and `[Subsingleton E₂]` specializations, and
   unconditional global convergence on arbitrary real inner product spaces.
4. **Finite-dimensional existence and concrete witnesses**: constructive existence and uniqueness
   (`Optimization.existsUnique_isMinOn_prod_of_strongConvexOn`,
   `Optimization.exists_isBlockAltMinSeq_of_strongConvexOn`,
   `Optimization.IsBlockAltMinSeq.eq_of_snd_zero_eq`,
   `Optimization.exists_isBlockAltMinSeq_and_tendsto_of_strongConvexOn`), a genuinely nonsmooth
   `(σ = 1, L₂ = 3)` witness on `WithLp 2 (ℝ × ℝ)`
   (`Optimization.nonsmooth_blockAltMin_witness`), and a `σ = 0` sharpness witness
   (`Optimization.sigma_zero_blockAltMin_sharpness_witness`).

## Main declarations

* `Optimization.hilbertSubdiff_add_half_mul_norm_sq_le`,
  `Optimization.mul_norm_sq_le_inner_sub_of_mem_hilbertSubdiff`,
  `Optimization.mul_norm_le_norm_sub_of_mem_hilbertSubdiff`,
  `Optimization.norm_sub_le_div_of_mem_hilbertSubdiff_of_isMinOn`,
  `Optimization.eq_of_isMinOn_univ_of_strongConvexOn`.
* `Optimization.strongConvexOn_fst_of_strongConvexOn`,
  `Optimization.strongConvexOn_snd_of_strongConvexOn`,
  `Optimization.sigma_le_lip_of_nontrivial`, `Optimization.toLp_zero_mem_hilbertSubdiff`,
  `Optimization.sub_le_norm_sq_div_two_mul_of_strongConvexOn`,
  `Optimization.div_two_mul_le_sub_of_hasLipschitzGrad`.
* `Optimization.IsBlockAltMinSeq`, `Optimization.isBlockAltMinSeq_def`,
  `Optimization.isBlockAltMinSeq_iff`, `Optimization.blockAltMinHalf`,
  `Optimization.blockAltMinHalf_def`, `Optimization.blockAltMinHalf_apply`,
  `Optimization.blockAltMinFull`, `Optimization.blockAltMinFull_def`,
  `Optimization.blockAltMinFull_apply`, `Optimization.IsBlockAltMinSeq.apply_half_le_full`,
  `Optimization.IsBlockAltMinSeq.apply_full_succ_le_half`,
  `Optimization.IsBlockAltMinSeq.antitone_full`, `Optimization.IsBlockAltMinSeq.antitone_half`.
* `Optimization.IsBlockAltMinSeq.sub_half_succ_le_mul`,
  `Optimization.IsBlockAltMinSeq.sub_half_le_pow_mul`,
  `Optimization.IsBlockAltMinSeq.sub_full_le_pow_mul`,
  `Optimization.IsBlockAltMinSeq.sub_full_le_pow_pred_mul`,
  `Optimization.IsBlockAltMinSeq.norm_half_sub_sq_le_pow_mul`,
  `Optimization.IsBlockAltMinSeq.norm_grad_half_sq_le_pow_mul`,
  `Optimization.IsBlockAltMinSeq.norm_half_sub_le_sqrt_div`,
  `Optimization.IsBlockAltMinSeq.norm_fst_sub_sq_le_pow_pred_mul`,
  `Optimization.IsBlockAltMinSeq.norm_fst_sub_le_sqrt_div`,
  `Optimization.IsBlockAltMinSeq.sub_half_le_pow_mul_of_nontrivial`,
  `Optimization.IsBlockAltMinSeq.apply_half_eq_of_subsingleton`,
  `Optimization.IsBlockAltMinSeq.apply_full_eq_of_subsingleton`,
  `Optimization.IsBlockAltMinSeq.tendsto_apply_half`,
  `Optimization.IsBlockAltMinSeq.tendsto_apply_full`,
  `Optimization.IsBlockAltMinSeq.tendsto_half`, `Optimization.IsBlockAltMinSeq.tendsto_full`,
  `Optimization.IsBlockAltMinSeq.tendsto_fst`, `Optimization.IsBlockAltMinSeq.tendsto_snd`.
* `Optimization.existsUnique_isMinOn_prod_of_strongConvexOn`,
  `Optimization.exists_isBlockAltMinSeq_of_strongConvexOn`,
  `Optimization.IsBlockAltMinSeq.eq_of_snd_zero_eq`,
  `Optimization.exists_isBlockAltMinSeq_and_tendsto_of_strongConvexOn`,
  `Optimization.nonsmooth_blockAltMin_witness`,
  `Optimization.sigma_zero_blockAltMin_sharpness_witness`.

## References

* Neelkamal Bhuyan, Debankur Mukherjee, Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set TauCeti Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Nonsmooth subdifferential strong-convexity bridges -/

section SubdiffStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Paraboloid minorant for subgradients of strongly convex functions without differentiability:
if `StrongConvexOn Set.univ σ f` (for any `σ : ℝ`) and `p ∈ Optimization.hilbertSubdiff f w`,
then `f w + ⟪p, y - w⟫_ℝ + σ / 2 * ‖y - w‖ ^ 2 ≤ f y` for every `y : E`. -/
theorem hilbertSubdiff_add_half_mul_norm_sq_le {σ : ℝ} {f : E → ℝ} {w p : E}
    (hconv : StrongConvexOn Set.univ σ f) (hp : p ∈ Optimization.hilbertSubdiff f w) (y : E) :
    f w + ⟪p, y - w⟫_ℝ + σ / 2 * ‖y - w‖ ^ 2 ≤ f y := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hp
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪p, y - w⟫_ℝ + (1 - t) * (σ / 2 * ‖y - w‖ ^ 2) ≤ f y - f w := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsub := hp ((1 - t) • w + t • y)
    have hdiff : (1 - t) • w + t • y - w = t • (y - w) := by module
    rw [hdiff, real_inner_smul_right] at hsub
    have hsc := hconv.2 (mem_univ w) (mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev w y] at hsc
    have hmul : t * (⟪p, y - w⟫_ℝ + (1 - t) * (σ / 2 * ‖y - w‖ ^ 2)) ≤ t * (f y - f w) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ ⟪p, y - w⟫_ℝ + (1 - t) * (σ / 2 * ‖y - w‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (⟪p, y - w⟫_ℝ + (1 - 0) * (σ / 2 * ‖y - w‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim hev
  linarith

/-- Strong monotonicity of `Optimization.hilbertSubdiff` for `σ`-strongly convex functions:
`σ * ‖w - y‖ ^ 2 ≤ ⟪p - q, w - y⟫_ℝ` whenever `p ∈ ∂f(w)` and `q ∈ ∂f(y)`. -/
theorem mul_norm_sq_le_inner_sub_of_mem_hilbertSubdiff {σ : ℝ} {f : E → ℝ} {w y p q : E}
    (hconv : StrongConvexOn Set.univ σ f) (hp : p ∈ Optimization.hilbertSubdiff f w)
    (hq : q ∈ Optimization.hilbertSubdiff f y) :
    σ * ‖w - y‖ ^ 2 ≤ ⟪p - q, w - y⟫_ℝ := by
  have h1 := hilbertSubdiff_add_half_mul_norm_sq_le hconv hp y
  have h2 := hilbertSubdiff_add_half_mul_norm_sq_le hconv hq w
  rw [norm_sub_rev y w] at h1
  have hin : ⟪p - q, w - y⟫_ℝ = -⟪p, y - w⟫_ℝ - ⟪q, w - y⟫_ℝ := by
    rw [inner_sub_left, show y - w = -(w - y) by abel, inner_neg_right]
    ring
  linarith

/-- Coercivity bound `σ * ‖w - y‖ ≤ ‖p - q‖` for subgradients of a `σ`-strongly convex
function (valid for any `σ : ℝ`). -/
theorem mul_norm_le_norm_sub_of_mem_hilbertSubdiff {σ : ℝ} {f : E → ℝ} {w y p q : E}
    (hconv : StrongConvexOn Set.univ σ f) (hp : p ∈ Optimization.hilbertSubdiff f w)
    (hq : q ∈ Optimization.hilbertSubdiff f y) :
    σ * ‖w - y‖ ≤ ‖p - q‖ := by
  by_cases hwy : ‖w - y‖ = 0
  · rw [hwy, mul_zero]
    exact norm_nonneg _
  · have hpos : 0 < ‖w - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwy)
    have hcs : σ * ‖w - y‖ ^ 2 ≤ ‖p - q‖ * ‖w - y‖ :=
      (mul_norm_sq_le_inner_sub_of_mem_hilbertSubdiff hconv hp hq).trans
        (real_inner_le_norm (p - q) (w - y))
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos

/-- Gradient distance bound at a global minimizer `wStar`: if `0 < σ`,
`StrongConvexOn Set.univ σ f`, `p ∈ Optimization.hilbertSubdiff f w`, and
`IsMinOn f Set.univ wStar`, then `‖w - wStar‖ ≤ ‖p‖ / σ`. -/
theorem norm_sub_le_div_of_mem_hilbertSubdiff_of_isMinOn {σ : ℝ} {f : E → ℝ} {w wStar p : E}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ f)
    (hp : p ∈ Optimization.hilbertSubdiff f w) (hmin : IsMinOn f Set.univ wStar) :
    ‖w - wStar‖ ≤ ‖p‖ / σ := by
  have h0 : (0 : E) ∈ Optimization.hilbertSubdiff f wStar :=
    Optimization.zero_mem_hilbertSubdiff_iff.2 fun y ↦ hmin (mem_univ y)
  have hle := mul_norm_le_norm_sub_of_mem_hilbertSubdiff hconv hp h0
  rw [sub_zero] at hle
  exact (le_div_iff₀ hσ).2 (by linarith)

/-- Uniqueness of global minimizers for `σ`-strongly convex functions (`0 < σ`) on arbitrary real
inner product spaces. -/
theorem eq_of_isMinOn_univ_of_strongConvexOn {σ : ℝ} {f : E → ℝ} {x y : E} (hσ : 0 < σ)
    (hconv : StrongConvexOn Set.univ σ f) (hx : IsMinOn f Set.univ x)
    (hy : IsMinOn f Set.univ y) : x = y := by
  have hquad := hconv.half_mul_norm_sub_sq_le_of_isMin hy x
  have hle : f x ≤ f y := hx (mem_univ y)
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

end SubdiffStrongConvex

/-! ### Block-slice strong convexity, partial subgradient lift, and one-step gap bounds -/

section BlockCalculus

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Restricting a `σ`-strongly convex function on `WithLp 2 (E₁ × E₂)` to its first coordinate at
fixed `z : E₂` yields a `σ`-strongly convex function on `E₁`. -/
theorem strongConvexOn_fst_of_strongConvexOn {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    (hconv : StrongConvexOn Set.univ σ Ψ) (z : E₂) :
    StrongConvexOn Set.univ σ (fun x : E₁ ↦ Ψ (WithLp.toLp 2 (x, z))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsc := hconv.2 (mem_univ (WithLp.toLp 2 (x, z))) (mem_univ (WithLp.toLp 2 (y, z)))
    ha hb hab
  have hcomb : a • WithLp.toLp 2 (x, z) + b • WithLp.toLp 2 (y, z) =
      WithLp.toLp 2 (a • x + b • y, z) := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    change a • z + b • z = z
    rw [← add_smul, hab, one_smul]
  have hnorm : ‖WithLp.toLp 2 (x, z) - WithLp.toLp 2 (y, z)‖ = ‖x - y‖ := by
    have hdiff : WithLp.toLp 2 (x, z) - WithLp.toLp 2 (y, z) =
        WithLp.toLp 2 (x - y, (0 : E₂)) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (sub_self z))
    rw [hdiff, WithLp.norm_toLp_fst]
  simpa only [hcomb, hnorm] using hsc

/-- Restricting a `σ`-strongly convex function on `WithLp 2 (E₁ × E₂)` to its second coordinate at
fixed `x : E₁` yields a `σ`-strongly convex function on `E₂`. -/
theorem strongConvexOn_snd_of_strongConvexOn {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    (hconv : StrongConvexOn Set.univ σ Ψ) (x : E₁) :
    StrongConvexOn Set.univ σ (fun z : E₂ ↦ Ψ (WithLp.toLp 2 (x, z))) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hsc := hconv.2 (mem_univ (WithLp.toLp 2 (x, z₁))) (mem_univ (WithLp.toLp 2 (x, z₂)))
    ha hb hab
  have hcomb : a • WithLp.toLp 2 (x, z₁) + b • WithLp.toLp 2 (x, z₂) =
      WithLp.toLp 2 (x, a • z₁ + b • z₂) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
    change a • x + b • x = x
    rw [← add_smul, hab, one_smul]
  have hnorm : ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ := by
    have hdiff : WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂) =
        WithLp.toLp 2 ((0 : E₁), z₁ - z₂) :=
      WithLp.ofLp_injective 2 (Prod.ext (sub_self x) rfl)
    rw [hdiff, WithLp.norm_toLp_snd]
  simpa only [hcomb, hnorm] using hsc

/-- When the second block `E₂` is nontrivial, joint strong convexity parameter `σ` cannot exceed
the second-block gradient Lipschitz constant `L₂`. -/
theorem sigma_le_lip_of_nontrivial [Nontrivial E₂] {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {x : E₁} {g : E₂ → E₂} (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x, z'))) g) :
    σ ≤ L₂ :=
  (strongConvexOn_snd_of_strongConvexOn hconv x).le_of_hasLipschitzGrad hsmooth

/-- Joint subgradient lift: if `Ψ` is convex on `WithLp 2 (E₁ × E₂)`, `xOpt` minimizes the
(possibly nonsmooth) first-block slice at `z`, and the second-block slice at `xOpt` is Fréchet
differentiable at `z` with gradient `v₂`, then `(0, v₂)` is a joint Hilbert subgradient of `Ψ` at
`(xOpt, z)`. -/
theorem toLp_zero_mem_hilbertSubdiff {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {xOpt : E₁} {z v₂ : E₂}
    (hconv : ConvexOn ℝ Set.univ Ψ)
    (hmin : IsMinOn (fun x' : E₁ ↦ Ψ (WithLp.toLp 2 (x', z))) Set.univ xOpt)
    (hd : HasFDerivAt (fun z' : E₂ ↦ Ψ (WithLp.toLp 2 (xOpt, z'))) (innerSL ℝ v₂) z) :
    WithLp.toLp 2 ((0 : E₁), v₂) ∈ Optimization.hilbertSubdiff Ψ (WithLp.toLp 2 (xOpt, z)) := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro w
  let x' : E₁ := w.fst
  let z' : E₂ := w.snd
  have hin : ⟪WithLp.toLp 2 ((0 : E₁), v₂), w - WithLp.toLp 2 (xOpt, z)⟫_ℝ = ⟪v₂, z' - z⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp [z']
  rw [hin]
  let φ : ℝ → ℝ := fun r ↦ Ψ (WithLp.toLp 2 (xOpt, z + r • (z' - z)))
  have hpath : HasDerivAt (fun r : ℝ ↦ z + r • (z' - z)) (z' - z) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (z' - z)).const_add z using 1
    · rfl
    · rw [one_smul]
  have hφ_deriv : HasDerivAt φ ⟪v₂, z' - z⟫_ℝ 0 := by
    have hd0 : HasFDerivAt (fun u : E₂ ↦ Ψ (WithLp.toLp 2 (xOpt, u))) (innerSL ℝ v₂)
        (z + (0 : ℝ) • (z' - z)) := by
      simpa only [zero_smul, add_zero] using hd
    simpa [φ, Function.comp_def] using hd0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope_lim : Tendsto (slope φ 0) (𝓝[≠] 0) (𝓝 ⟪v₂, z' - z⟫_ℝ) := hφ_deriv.tendsto_slope
  have hneg_map : Tendsto (fun t : ℝ ↦ -(t / (1 - t))) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun t : ℝ ↦ -(t / (1 - t))) 0 := by
        refine ContinuousAt.neg ((continuousAt_id).div (continuousAt_const.sub continuousAt_id) ?_)
        norm_num
      have h0 : Tendsto (fun t : ℝ ↦ -(t / (1 - t))) (𝓝[>] 0) (𝓝 (-(0 / (1 - (0 : ℝ))))) :=
        hc.continuousWithinAt
      simpa using h0
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact neg_ne_zero.2 (div_pos ht.1 (sub_pos.2 ht.2)).ne'
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      slope φ 0 (-(t / (1 - t))) ≤ Ψ w - Ψ (WithLp.toLp 2 (xOpt, z)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    let u : E₂ := z - (t / (1 - t)) • (z' - z)
    have hcomb : (1 - t) • WithLp.toLp 2 (xOpt, u) + t • w =
        WithLp.toLp 2 ((1 - t) • xOpt + t • x', z) := by
      refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
      change (1 - t) • (z - (t / (1 - t)) • (z' - z)) + t • z' = z
      rw [smul_sub, smul_smul, mul_div_cancel₀ t ht1]
      module
    have hmin_t : Ψ (WithLp.toLp 2 (xOpt, z)) ≤ Ψ (WithLp.toLp 2 ((1 - t) • xOpt + t • x', z)) :=
      hmin (mem_univ _)
    have hconv_t := hconv.2 (mem_univ (WithLp.toLp 2 (xOpt, u))) (mem_univ w)
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [hcomb] at hconv_t
    simp only [smul_eq_mul] at hconv_t
    have hu_eq : u = z + (-(t / (1 - t))) • (z' - z) := by
      dsimp only [u]
      rw [neg_smul, sub_eq_add_neg]
    have hslope_eq : slope φ 0 (-(t / (1 - t))) =
        ((1 - t) / t) * (Ψ (WithLp.toLp 2 (xOpt, z)) - Ψ (WithLp.toLp 2 (xOpt, u))) := by
      rw [slope_def_field, sub_zero]
      dsimp only [φ]
      rw [zero_smul, add_zero, ← hu_eq]
      have ht0 : t ≠ 0 := ht.1.ne'
      field_simp
      ring
    rw [hslope_eq]
    have hdiff : (1 - t) * (Ψ (WithLp.toLp 2 (xOpt, z)) - Ψ (WithLp.toLp 2 (xOpt, u))) ≤
        t * (Ψ w - Ψ (WithLp.toLp 2 (xOpt, z))) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hdiff ht.1.le
    have hlhs : (1 - t) * (Ψ (WithLp.toLp 2 (xOpt, z)) - Ψ (WithLp.toLp 2 (xOpt, u))) / t =
        (1 - t) / t * (Ψ (WithLp.toLp 2 (xOpt, z)) - Ψ (WithLp.toLp 2 (xOpt, u))) := by
      ring
    have hrhs : t * (Ψ w - Ψ (WithLp.toLp 2 (xOpt, z))) / t =
        Ψ w - Ψ (WithLp.toLp 2 (xOpt, z)) := mul_div_cancel_left₀ _ ht.1.ne'
    linarith
  have hlim_comp : Tendsto (fun t : ℝ ↦ slope φ 0 (-(t / (1 - t)))) (𝓝[>] 0)
      (𝓝 ⟪v₂, z' - z⟫_ℝ) := hslope_lim.comp hneg_map
  have hle := le_of_tendsto hlim_comp hev
  linarith

/-- Quadratic dual gap upper bound at a first-block-optimal point `(xOpt, z)`: if `0 < σ`,
`StrongConvexOn Set.univ σ Ψ`, `xOpt` minimizes the first block at `z`, and the second block has
gradient `v₂` at `z`, then `Ψ (xOpt, z) - Ψ y ≤ ‖v₂‖ ^ 2 / (2 * σ)` for every `y`. -/
theorem sub_le_norm_sq_div_two_mul_of_strongConvexOn {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {xOpt : E₁} {z v₂ : E₂} (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hmin : IsMinOn (fun x' : E₁ ↦ Ψ (WithLp.toLp 2 (x', z))) Set.univ xOpt)
    (hd : HasFDerivAt (fun z' : E₂ ↦ Ψ (WithLp.toLp 2 (xOpt, z'))) (innerSL ℝ v₂) z)
    (y : WithLp 2 (E₁ × E₂)) :
    Ψ (WithLp.toLp 2 (xOpt, z)) - Ψ y ≤ ‖v₂‖ ^ 2 / (2 * σ) := by
  let w : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (xOpt, z)
  let p : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 ((0 : E₁), v₂)
  have hconv0 : ConvexOn ℝ Set.univ Ψ := strongConvexOn_zero.1 (hconv.mono hσ.le)
  have hp : p ∈ Optimization.hilbertSubdiff Ψ w := toLp_zero_mem_hilbertSubdiff hconv0 hmin hd
  have hpar := hilbertSubdiff_add_half_mul_norm_sq_le hconv hp y
  have hsq_nn : 0 ≤ σ / 2 * ‖(w - y) - (1 / σ) • p‖ ^ 2 := by positivity
  have hexp : ‖(w - y) - (1 / σ) • p‖ ^ 2 =
      ‖y - w‖ ^ 2 - 2 / σ * (-⟪p, y - w⟫_ℝ) + (1 / σ) ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hσ.le),
      real_inner_smul_right, norm_sub_rev w y]
    have hin : ⟪w - y, p⟫_ℝ = -⟪p, y - w⟫_ℝ := by
      rw [real_inner_comm, show w - y = -(y - w) by abel, inner_neg_right]
    rw [hin]
    ring
  rw [hexp] at hsq_nn
  have hp_norm : ‖p‖ = ‖v₂‖ := WithLp.norm_toLp_snd 2 E₁ E₂ v₂
  rw [hp_norm] at hsq_nn
  have hquad : -⟪p, y - w⟫_ℝ - σ / 2 * ‖y - w‖ ^ 2 ≤ ‖v₂‖ ^ 2 / (2 * σ) := by
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hmul : σ / 2 * (‖y - w‖ ^ 2 - 2 / σ * -⟪p, y - w⟫_ℝ + (1 / σ) ^ 2 * ‖v₂‖ ^ 2) =
        σ / 2 * ‖y - w‖ ^ 2 - (-⟪p, y - w⟫_ℝ) + ‖v₂‖ ^ 2 / (2 * σ) := by
      field_simp
    linarith
  linarith

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] in
/-- Sufficient decrease for exact minimization of an `L₂`-smooth function on `Set.univ` (valid for
all `L₂ ≥ 0`, including `L₂ = 0` under totalized real division). -/
theorem div_two_mul_le_sub_of_hasLipschitzGrad {L₂ : ℝ} {f : E₂ → ℝ} {g : E₂ → E₂}
    (hsmooth : HasLipschitzGrad L₂ f g) {zNext : E₂} (hmin : IsMinOn f Set.univ zNext)
    (z : E₂) :
    ‖g z‖ ^ 2 / (2 * L₂) ≤ f z - f zNext := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, div_zero]
    exact sub_nonneg.2 (hmin (mem_univ z))
  · exact (div_le_iff₀ (by positivity)).2 <| by
      linarith [hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin z]

end BlockCalculus

/-! ### Two-block alternating minimization sequences and monotone descent -/

section AltMinDefs

variable {E₁ E₂ : Type*}

/-- Sequence predicate for exact two-block alternating minimization of
`Ψ : WithLp 2 (E₁ × E₂) → ℝ`: at each step `k`, `x (k + 1)` globally minimizes the first block
given `z k`, and `z (k + 1)` globally minimizes the second block given `x (k + 1)`. -/
def IsBlockAltMinSeq (Ψ : WithLp 2 (E₁ × E₂) → ℝ) (x : ℕ → E₁) (z : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun x' : E₁ ↦ Ψ (WithLp.toLp 2 (x', z k))) Set.univ (x (k + 1)) ∧
    IsMinOn (fun z' : E₂ ↦ Ψ (WithLp.toLp 2 (x (k + 1), z'))) Set.univ (z (k + 1))

/-- Defining condition for `Optimization.IsBlockAltMinSeq`. -/
theorem isBlockAltMinSeq_def (Ψ : WithLp 2 (E₁ × E₂) → ℝ) (x : ℕ → E₁) (z : ℕ → E₂) :
    IsBlockAltMinSeq Ψ x z =
      (∀ k : ℕ,
        IsMinOn (fun x' : E₁ ↦ Ψ (WithLp.toLp 2 (x', z k))) Set.univ (x (k + 1)) ∧
        IsMinOn (fun z' : E₂ ↦ Ψ (WithLp.toLp 2 (x (k + 1), z'))) Set.univ (z (k + 1))) := by
  rfl

/-- Characterization of `Optimization.IsBlockAltMinSeq`. -/
@[simp, grind =]
theorem isBlockAltMinSeq_iff {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂} :
    IsBlockAltMinSeq Ψ x z ↔
      ∀ k : ℕ,
        IsMinOn (fun x' : E₁ ↦ Ψ (WithLp.toLp 2 (x', z k))) Set.univ (x (k + 1)) ∧
        IsMinOn (fun z' : E₂ ↦ Ψ (WithLp.toLp 2 (x (k + 1), z'))) Set.univ (z (k + 1)) := by rfl

/-- First-block slice optimality at step `k` along `IsBlockAltMinSeq Ψ x z`. -/
theorem IsBlockAltMinSeq.isMinOn_fst {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    IsMinOn (fun x' : E₁ ↦ Ψ (WithLp.toLp 2 (x', z k))) Set.univ (x (k + 1)) := (hseq k).1

/-- Second-block slice optimality at step `k` along `IsBlockAltMinSeq Ψ x z`. -/
theorem IsBlockAltMinSeq.isMinOn_snd {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    IsMinOn (fun z' : E₂ ↦ Ψ (WithLp.toLp 2 (x (k + 1), z'))) Set.univ (z (k + 1)) := (hseq k).2

/-- Half-step iterate `(x (k + 1), z k)` in `WithLp 2 (E₁ × E₂)`. -/
def blockAltMinHalf (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (x (k + 1), z k)

/-- Defining formula for `Optimization.blockAltMinHalf`. -/
theorem blockAltMinHalf_def (x : ℕ → E₁) (z : ℕ → E₂) :
    blockAltMinHalf x z = fun k ↦ WithLp.toLp 2 (x (k + 1), z k) := by rfl

/-- Evaluation of `Optimization.blockAltMinHalf` at index `k`. -/
@[simp, grind =]
theorem blockAltMinHalf_apply (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) :
    blockAltMinHalf x z k = WithLp.toLp 2 (x (k + 1), z k) := by rfl

/-- First coordinate of `Optimization.blockAltMinHalf`. -/
theorem fst_blockAltMinHalf (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) :
    (blockAltMinHalf x z k).fst = x (k + 1) := by rfl

/-- Second coordinate of `Optimization.blockAltMinHalf`. -/
theorem snd_blockAltMinHalf (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) :
    (blockAltMinHalf x z k).snd = z k := by rfl

/-- Full-step iterate `(x k, z k)` in `WithLp 2 (E₁ × E₂)`. -/
def blockAltMinFull (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (x k, z k)

/-- Defining formula for `Optimization.blockAltMinFull`. -/
theorem blockAltMinFull_def (x : ℕ → E₁) (z : ℕ → E₂) :
    blockAltMinFull x z = fun k ↦ WithLp.toLp 2 (x k, z k) := by rfl

/-- Evaluation of `Optimization.blockAltMinFull` at index `k`. -/
@[simp, grind =]
theorem blockAltMinFull_apply (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) :
    blockAltMinFull x z k = WithLp.toLp 2 (x k, z k) := by rfl

/-- First coordinate of `Optimization.blockAltMinFull`. -/
theorem fst_blockAltMinFull (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) :
    (blockAltMinFull x z k).fst = x k := by rfl

/-- Second coordinate of `Optimization.blockAltMinFull`. -/
theorem snd_blockAltMinFull (x : ℕ → E₁) (z : ℕ → E₂) (k : ℕ) :
    (blockAltMinFull x z k).snd = z k := by rfl

namespace IsBlockAltMinSeq

/-- Descent of the first-block update: `Ψ (blockAltMinHalf x z k) ≤ Ψ (blockAltMinFull x z k)`. -/
theorem apply_half_le_full {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinHalf x z k) ≤ Ψ (blockAltMinFull x z k) :=
  hseq.isMinOn_fst k (mem_univ (x k))

/-- Descent of the second-block update:
`Ψ (blockAltMinFull x z (k + 1)) ≤ Ψ (blockAltMinHalf x z k)`. -/
theorem apply_full_succ_le_half {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinFull x z (k + 1)) ≤ Ψ (blockAltMinHalf x z k) :=
  hseq.isMinOn_snd k (mem_univ (z k))

/-- One-step full-iterate descent:
`Ψ (blockAltMinFull x z (k + 1)) ≤ Ψ (blockAltMinFull x z k)`. -/
theorem apply_full_succ_le {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinFull x z (k + 1)) ≤ Ψ (blockAltMinFull x z k) :=
  (hseq.apply_full_succ_le_half k).trans (hseq.apply_half_le_full k)

/-- One-step half-iterate descent:
`Ψ (blockAltMinHalf x z (k + 1)) ≤ Ψ (blockAltMinHalf x z k)`. -/
theorem apply_half_succ_le {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinHalf x z (k + 1)) ≤ Ψ (blockAltMinHalf x z k) :=
  (hseq.apply_half_le_full (k + 1)).trans (hseq.apply_full_succ_le_half k)

/-- Monotone nonincreasing objective values along full steps. -/
theorem antitone_full {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) :
    Antitone (fun k ↦ Ψ (blockAltMinFull x z k)) :=
  antitone_nat_of_succ_le hseq.apply_full_succ_le

/-- Monotone nonincreasing objective values along half steps. -/
theorem antitone_half {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) :
    Antitone (fun k ↦ Ψ (blockAltMinHalf x z k)) :=
  antitone_nat_of_succ_le hseq.apply_half_succ_le

/-- Full-iterate objective values never exceed the initial objective `Ψ (blockAltMinFull x z 0)`. -/
theorem apply_full_le_zero {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinFull x z k) ≤ Ψ (blockAltMinFull x z 0) :=
  hseq.antitone_full (Nat.zero_le k)

/-- Half-iterate objective values never exceed the initial objective `Ψ (blockAltMinFull x z 0)`. -/
theorem apply_half_le_zero {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {x : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinHalf x z k) ≤ Ψ (blockAltMinFull x z 0) :=
  (hseq.antitone_half (Nat.zero_le k)).trans (hseq.apply_half_le_full 0)

/-- When `E₂` is subsingleton, every half step achieves the global minimum value `Ψ wStar`. -/
theorem apply_half_eq_of_subsingleton [Subsingleton E₂] {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)} (hseq : IsBlockAltMinSeq Ψ x z)
    (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    Ψ (blockAltMinHalf x z k) = Ψ wStar := by
  have hz : z k = wStar.snd := Subsingleton.elim _ _
  have hw : WithLp.toLp 2 (wStar.fst, z k) = wStar :=
    WithLp.ofLp_injective 2 (Prod.ext rfl hz)
  have hle : Ψ (blockAltMinHalf x z k) ≤ Ψ wStar := by
    have hmin : Ψ (WithLp.toLp 2 (x (k + 1), z k)) ≤ Ψ (WithLp.toLp 2 (wStar.fst, z k)) :=
      hseq.isMinOn_fst k (mem_univ wStar.fst)
    rwa [← blockAltMinHalf_apply, hw] at hmin
  exact le_antisymm hle (hstar (mem_univ _))

/-- When `E₂` is subsingleton, every full step `k ≥ 1` achieves the global minimum value
`Ψ wStar`. -/
theorem apply_full_eq_of_subsingleton [Subsingleton E₂] {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)} (hseq : IsBlockAltMinSeq Ψ x z)
    (hstar : IsMinOn Ψ Set.univ wStar) {k : ℕ} (hk : 1 ≤ k) :
    Ψ (blockAltMinFull x z k) = Ψ wStar := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz : z (m + 1) = z m := Subsingleton.elim _ _
  have hw : blockAltMinFull x z (m + 1) = blockAltMinHalf x z m :=
    WithLp.ofLp_injective 2 (Prod.ext rfl hz)
  rw [hw]
  exact hseq.apply_half_eq_of_subsingleton hstar m

end IsBlockAltMinSeq

end AltMinDefs

/-! ### Beck–Tetruashvili geometric contraction and unconditional global convergence -/

section GeometricRates

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

namespace IsBlockAltMinSeq

/-- Joint subgradient certificate `(0, g₂ (x (k + 1)) (z k)) ∈ ∂Ψ (blockAltMinHalf x z k)`. -/
theorem toLp_zero_grad_mem_hilbertSubdiff {L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂}
    (hconv : ConvexOn ℝ Set.univ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    WithLp.toLp 2 ((0 : E₁), g₂ (x (k + 1)) (z k)) ∈
      Optimization.hilbertSubdiff Ψ (blockAltMinHalf x z k) :=
  toLp_zero_mem_hilbertSubdiff hconv (hseq.isMinOn_fst k)
    ((hsmooth (x (k + 1))).hasFDerivAt (z k))

/-- Half-step optimality gap upper bound `Ψ (blockAltMinHalf x z k) - Ψ y ≤ ‖g₂‖ ^ 2 / (2 * σ)`
for `0 < σ` and `StrongConvexOn Set.univ σ Ψ`. -/
theorem sub_half_le_norm_grad_sq_div {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) (y : WithLp 2 (E₁ × E₂)) :
    Ψ (blockAltMinHalf x z k) - Ψ y ≤ ‖g₂ (x (k + 1)) (z k)‖ ^ 2 / (2 * σ) :=
  sub_le_norm_sq_div_two_mul_of_strongConvexOn hσ hconv (hseq.isMinOn_fst k)
    ((hsmooth (x (k + 1))).hasFDerivAt (z k)) y

/-- Half-step gradient distance bound `‖blockAltMinHalf x z k - wStar‖ ≤ ‖g₂‖ / σ`. -/
theorem norm_half_sub_le_norm_grad_div {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    ‖blockAltMinHalf x z k - wStar‖ ≤ ‖g₂ (x (k + 1)) (z k)‖ / σ := by
  have hp := hseq.toLp_zero_grad_mem_hilbertSubdiff
    (strongConvexOn_zero.1 (hconv.mono hσ.le)) hsmooth k
  have hle := norm_sub_le_div_of_mem_hilbertSubdiff_of_isMinOn hσ hconv hp hstar
  simpa only [WithLp.norm_toLp_snd] using hle

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] in
/-- Smooth second-block sufficient decrease along `IsBlockAltMinSeq`:
`‖g₂ (x (k + 1)) (z k)‖ ^ 2 / (2 * L₂) ≤`
`Ψ (blockAltMinHalf x z k) - Ψ (blockAltMinFull x z (k + 1))`. -/
theorem div_le_sub_full_succ {L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂}
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    ‖g₂ (x (k + 1)) (z k)‖ ^ 2 / (2 * L₂) ≤
      Ψ (blockAltMinHalf x z k) - Ψ (blockAltMinFull x z (k + 1)) :=
  div_two_mul_le_sub_of_hasLipschitzGrad (hsmooth (x (k + 1))) (hseq.isMinOn_snd k) (z k)

/-- One-step full-iterate contraction when `0 < σ` and `σ ≤ L₂`:
`Ψ (blockAltMinFull x z (k + 1)) - Ψ y ≤ (1 - σ / L₂) * (Ψ (blockAltMinHalf x z k) - Ψ y)`. -/
theorem sub_full_succ_le_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinFull x z (k + 1)) - Ψ y ≤
      (1 - σ / L₂) * (Ψ (blockAltMinHalf x z k) - Ψ y) := by
  have hL : 0 < L₂ := hσ.trans_le hσL
  have hgap := hseq.sub_half_le_norm_grad_sq_div hσ hconv hsmooth k y
  have hdec := hseq.div_le_sub_full_succ hsmooth k
  have hratio : (σ / L₂) * (Ψ (blockAltMinHalf x z k) - Ψ y) ≤
      ‖g₂ (x (k + 1)) (z k)‖ ^ 2 / (2 * L₂) := by
    have hmul := mul_le_mul_of_nonneg_left hgap (div_nonneg hσ.le hL.le)
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hL0 : L₂ ≠ 0 := hL.ne'
    have heq : (σ / L₂) * (‖g₂ (x (k + 1)) (z k)‖ ^ 2 / (2 * σ)) =
        ‖g₂ (x (k + 1)) (z k)‖ ^ 2 / (2 * L₂) := by
      field_simp
    linarith
  linarith

/-- One-step half-iterate contraction when `0 < σ` and `σ ≤ L₂`:
`Ψ (blockAltMinHalf x z (k + 1)) - Ψ y ≤ (1 - σ / L₂) * (Ψ (blockAltMinHalf x z k) - Ψ y)`. -/
theorem sub_half_succ_le_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinHalf x z (k + 1)) - Ψ y ≤
      (1 - σ / L₂) * (Ψ (blockAltMinHalf x z k) - Ψ y) :=
  (sub_le_sub_right (hseq.apply_half_le_full (k + 1)) _).trans
    (hseq.sub_full_succ_le_mul y hσ hσL hconv hsmooth k)

/-- Geometric objective contraction along half steps for all `k : ℕ` when `0 < σ` and `σ ≤ L₂`:
`Ψ (blockAltMinHalf x z k) - Ψ y ≤ (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ y)`. -/
theorem sub_half_le_pow_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinHalf x z k) - Ψ y ≤
      (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ y) := by
  have hL : 0 < L₂ := hσ.trans_le hσL
  have hq0 : 0 ≤ 1 - σ / L₂ := sub_nonneg.2 ((div_le_one hL).2 hσL)
  induction k with
  | zero =>
    simpa only [pow_zero, one_mul] using sub_le_sub_right (hseq.apply_half_le_full 0) _
  | succ k ih =>
    have hstep := hseq.sub_half_succ_le_mul y hσ hσL hconv hsmooth k
    rw [pow_succ']
    calc Ψ (blockAltMinHalf x z (k + 1)) - Ψ y
        ≤ (1 - σ / L₂) * (Ψ (blockAltMinHalf x z k) - Ψ y) := hstep
      _ ≤ (1 - σ / L₂) * ((1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ y)) :=
          mul_le_mul_of_nonneg_left ih hq0
      _ = (1 - σ / L₂) * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ y) := by ring

/-- Geometric objective contraction along full steps for all `k : ℕ` when `0 < σ` and `σ ≤ L₂`:
`Ψ (blockAltMinFull x z k) - Ψ y ≤ (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ y)`. -/
theorem sub_full_le_pow_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinFull x z k) - Ψ y ≤
      (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ y) := by
  cases k with
  | zero => simp
  | succ m =>
    have hL : 0 < L₂ := hσ.trans_le hσL
    have hq0 : 0 ≤ 1 - σ / L₂ := sub_nonneg.2 ((div_le_one hL).2 hσL)
    have hstep := hseq.sub_full_succ_le_mul y hσ hσL hconv hsmooth m
    have hhalf := hseq.sub_half_le_pow_mul y hσ hσL hconv hsmooth m
    rw [pow_succ']
    calc Ψ (blockAltMinFull x z (m + 1)) - Ψ y
        ≤ (1 - σ / L₂) * (Ψ (blockAltMinHalf x z m) - Ψ y) := hstep
      _ ≤ (1 - σ / L₂) * ((1 - σ / L₂) ^ m * (Ψ (blockAltMinFull x z 0) - Ψ y)) :=
          mul_le_mul_of_nonneg_left hhalf hq0
      _ = (1 - σ / L₂) * (1 - σ / L₂) ^ m * (Ψ (blockAltMinFull x z 0) - Ψ y) := by ring

/-- Weakened `k - 1` exponent form of full-iterate objective decay for `1 ≤ k`:
`Ψ (blockAltMinFull x z k) - Ψ y ≤ (1 - σ / L₂) ^ (k - 1) * (Ψ (blockAltMinFull x z 0) - Ψ y)`.
-/
theorem sub_full_le_pow_pred_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) {k : ℕ} (hk : 1 ≤ k) :
    Ψ (blockAltMinFull x z k) - Ψ y ≤
      (1 - σ / L₂) ^ (k - 1) * (Ψ (blockAltMinFull x z 0) - Ψ y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using
    (sub_le_sub_right (hseq.apply_full_succ_le_half m) _).trans
      (hseq.sub_half_le_pow_mul y hσ hσL hconv hsmooth m)

/-- Geometric squared distance decay at half steps:
`‖blockAltMinHalf x z k - wStar‖ ^ 2 ≤ (2 / σ) * (1 - σ / L₂) ^ k * (Ψ (w 0) - Ψ wStar)`. -/
theorem norm_half_sub_sq_le_pow_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    ‖blockAltMinHalf x z k - wStar‖ ^ 2 ≤
      (2 / σ) * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar) := by
  have hq := hconv.half_mul_norm_sub_sq_le_of_isMin hstar (blockAltMinHalf x z k)
  have hval := hseq.sub_half_le_pow_mul wStar hσ hσL hconv hsmooth k
  have hmul := mul_le_mul_of_nonneg_left (hq.trans hval) (div_nonneg zero_le_two hσ.le)
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hlhs : (2 / σ) * (σ / 2 * ‖blockAltMinHalf x z k - wStar‖ ^ 2) =
      ‖blockAltMinHalf x z k - wStar‖ ^ 2 := by
    field_simp
  linarith

/-- Geometric squared distance decay at full steps:
`‖blockAltMinFull x z k - wStar‖ ^ 2 ≤ (2 / σ) * (1 - σ / L₂) ^ k * (Ψ (w 0) - Ψ wStar)`. -/
theorem norm_full_sub_sq_le_pow_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    ‖blockAltMinFull x z k - wStar‖ ^ 2 ≤
      (2 / σ) * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar) := by
  have hq := hconv.half_mul_norm_sub_sq_le_of_isMin hstar (blockAltMinFull x z k)
  have hval := hseq.sub_full_le_pow_mul wStar hσ hσL hconv hsmooth k
  have hmul := mul_le_mul_of_nonneg_left (hq.trans hval) (div_nonneg zero_le_two hσ.le)
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hlhs : (2 / σ) * (σ / 2 * ‖blockAltMinFull x z k - wStar‖ ^ 2) =
      ‖blockAltMinFull x z k - wStar‖ ^ 2 := by
    field_simp
  linarith

/-- Geometric decay of the squared partial gradient norm at half steps:
`‖g₂ (x (k + 1)) (z k)‖ ^ 2 ≤ 2 * L₂ * (1 - σ / L₂) ^ k * (Ψ (w 0) - Ψ wStar)`. -/
theorem norm_grad_half_sq_le_pow_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    ‖g₂ (x (k + 1)) (z k)‖ ^ 2 ≤
      2 * L₂ * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar) := by
  have hL : 0 < L₂ := hσ.trans_le hσL
  have hdec := hseq.div_le_sub_full_succ hsmooth k
  have hmin : Ψ wStar ≤ Ψ (blockAltMinFull x z (k + 1)) := hstar (mem_univ _)
  have hval := hseq.sub_half_le_pow_mul wStar hσ hσL hconv hsmooth k
  have hle : ‖g₂ (x (k + 1)) (z k)‖ ^ 2 / (2 * L₂) ≤
      (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * L₂)
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  linarith

/-- Gradient-based geometric distance error bound at half steps:
`‖blockAltMinHalf x z k - wStar‖ ≤
Real.sqrt (2 * L₂ * (1 - σ / L₂) ^ k * (Ψ (w 0) - Ψ wStar)) / σ`. -/
theorem norm_half_sub_le_sqrt_div {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    ‖blockAltMinHalf x z k - wStar‖ ≤
      Real.sqrt (2 * L₂ * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) / σ := by
  have hdist := hseq.norm_half_sub_le_norm_grad_div hσ hconv hsmooth hstar k
  have hsq := hseq.norm_grad_half_sq_le_pow_mul hσ hσL hconv hsmooth hstar k
  have hsqrt : ‖g₂ (x (k + 1)) (z k)‖ ≤
      Real.sqrt (2 * L₂ * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) :=
    Real.le_sqrt_of_sq_le hsq
  exact hdist.trans (div_le_div_of_nonneg_right hsqrt hσ.le)

/-- Squared error bound for the nonsmooth first block `x k - wStar.fst` for `1 ≤ k`:
`‖x k - wStar.fst‖ ^ 2 ≤ (2 / σ) * (1 - σ / L₂) ^ (k - 1) * (Ψ (w 0) - Ψ wStar)`. -/
theorem norm_fst_sub_sq_le_pow_pred_mul {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) {k : ℕ} (hk : 1 ≤ k) :
    ‖x k - wStar.fst‖ ^ 2 ≤
      (2 / σ) * (1 - σ / L₂) ^ (k - 1) * (Ψ (blockAltMinFull x z 0) - Ψ wStar) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfst : ‖x (m + 1) - wStar.fst‖ ≤ ‖blockAltMinHalf x z m - wStar‖ :=
    WithLp.norm_fst_le (x := blockAltMinHalf x z m - wStar)
  have hsq : ‖x (m + 1) - wStar.fst‖ ^ 2 ≤ ‖blockAltMinHalf x z m - wStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfst 2
  simpa only [Nat.add_sub_cancel] using
    hsq.trans (hseq.norm_half_sub_sq_le_pow_mul hσ hσL hconv hsmooth hstar m)

/-- Gradient-based error bound for the nonsmooth first block `x k - wStar.fst` for `1 ≤ k`:
`‖x k - wStar.fst‖ ≤
Real.sqrt (2 * L₂ * (1 - σ / L₂) ^ (k - 1) * (Ψ (w 0) - Ψ wStar)) / σ`. -/
theorem norm_fst_sub_le_sqrt_div {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hσL : σ ≤ L₂) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) {k : ℕ} (hk : 1 ≤ k) :
    ‖x k - wStar.fst‖ ≤
      Real.sqrt (2 * L₂ * (1 - σ / L₂) ^ (k - 1) * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) / σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfst : ‖x (m + 1) - wStar.fst‖ ≤ ‖blockAltMinHalf x z m - wStar‖ :=
    WithLp.norm_fst_le (x := blockAltMinHalf x z m - wStar)
  simpa only [Nat.add_sub_cancel] using
    hfst.trans (hseq.norm_half_sub_le_sqrt_div hσ hσL hconv hsmooth hstar m)

section NontrivialCorollaries

variable [Nontrivial E₂]

/-- On nontrivial `E₂`, `σ ≤ L₂` holds automatically, yielding one-step half-iterate contraction
without an explicit `σ ≤ L₂` assumption. -/
theorem sub_half_succ_le_mul_of_nontrivial {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinHalf x z (k + 1)) - Ψ y ≤
      (1 - σ / L₂) * (Ψ (blockAltMinHalf x z k) - Ψ y) :=
  hseq.sub_half_succ_le_mul y hσ (sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))) hconv
    hsmooth k

/-- On nontrivial `E₂`, geometric half-step objective contraction holds without an explicit `σ ≤ L₂`
hypothesis. -/
theorem sub_half_le_pow_mul_of_nontrivial {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (k : ℕ) :
    Ψ (blockAltMinHalf x z k) - Ψ y ≤
      (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ y) :=
  hseq.sub_half_le_pow_mul y hσ (sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))) hconv hsmooth k

/-- On nontrivial `E₂`, geometric full-step objective contraction for `1 ≤ k` holds without an
explicit `σ ≤ L₂` hypothesis. -/
theorem sub_full_le_pow_pred_mul_of_nontrivial {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} (y : WithLp 2 (E₁ × E₂))
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) {k : ℕ} (hk : 1 ≤ k) :
    Ψ (blockAltMinFull x z k) - Ψ y ≤
      (1 - σ / L₂) ^ (k - 1) * (Ψ (blockAltMinFull x z 0) - Ψ y) :=
  hseq.sub_full_le_pow_pred_mul y hσ (sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))) hconv
    hsmooth hk

/-- On nontrivial `E₂`, geometric squared distance decay at half steps holds without an explicit
`σ ≤ L₂` hypothesis. -/
theorem norm_half_sub_sq_le_pow_mul_of_nontrivial {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    ‖blockAltMinHalf x z k - wStar‖ ^ 2 ≤
      (2 / σ) * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar) :=
  hseq.norm_half_sub_sq_le_pow_mul hσ (sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))) hconv
    hsmooth hstar k

/-- On nontrivial `E₂`, gradient-based distance error bound at half steps holds without an explicit
`σ ≤ L₂` hypothesis. -/
theorem norm_half_sub_le_sqrt_div_of_nontrivial {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    ‖blockAltMinHalf x z k - wStar‖ ≤
      Real.sqrt (2 * L₂ * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) / σ :=
  hseq.norm_half_sub_le_sqrt_div hσ (sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))) hconv hsmooth
    hstar k

/-- On nontrivial `E₂`, gradient-based first-block error bound for `1 ≤ k` holds without an
explicit `σ ≤ L₂` hypothesis. -/
theorem norm_fst_sub_le_sqrt_div_of_nontrivial {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {g₂ : E₁ → E₂ → E₂} {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) {k : ℕ} (hk : 1 ≤ k) :
    ‖x k - wStar.fst‖ ≤
      Real.sqrt (2 * L₂ * (1 - σ / L₂) ^ (k - 1) * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) / σ :=
  hseq.norm_fst_sub_le_sqrt_div hσ (sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))) hconv hsmooth
    hstar hk

end NontrivialCorollaries

section SubsingletonBlockTwo

variable [Subsingleton E₂]

/-- When `E₂` is subsingleton and `Ψ` is `σ`-strongly convex (`0 < σ`), every half step equals the
unique global minimizer `wStar`. -/
theorem half_eq_of_subsingleton_of_strongConvexOn {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ) (hseq : IsBlockAltMinSeq Ψ x z)
    (hstar : IsMinOn Ψ Set.univ wStar) (k : ℕ) :
    blockAltMinHalf x z k = wStar := by
  have heq : Ψ (blockAltMinHalf x z k) = Ψ wStar := hseq.apply_half_eq_of_subsingleton hstar k
  have hmin_half : IsMinOn Ψ Set.univ (blockAltMinHalf x z k) := fun y _ ↦
    heq.symm ▸ hstar (mem_univ y)
  exact eq_of_isMinOn_univ_of_strongConvexOn hσ hconv hmin_half hstar

/-- When `E₂` is subsingleton and `Ψ` is `σ`-strongly convex (`0 < σ`), every full step `k ≥ 1`
equals `wStar`. -/
theorem full_eq_of_subsingleton_of_strongConvexOn {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ) (hseq : IsBlockAltMinSeq Ψ x z)
    (hstar : IsMinOn Ψ Set.univ wStar) {k : ℕ} (hk : 1 ≤ k) :
    blockAltMinFull x z k = wStar := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz : z (m + 1) = z m := Subsingleton.elim _ _
  have hw : blockAltMinFull x z (m + 1) = blockAltMinHalf x z m :=
    WithLp.ofLp_injective 2 (Prod.ext rfl hz)
  rw [hw]
  exact hseq.half_eq_of_subsingleton_of_strongConvexOn hσ hconv hstar m

end SubsingletonBlockTwo

private lemma tendsto_geom_pow_of_lt_le {σ L₂ : ℝ} (hσ : 0 < σ) (hσL : σ ≤ L₂) :
    Tendsto (fun k : ℕ ↦ (1 - σ / L₂) ^ k) atTop (𝓝 0) := by
  have hL : 0 < L₂ := hσ.trans_le hσL
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 ((div_le_one hL).2 hσL))
    (sub_lt_self 1 (div_pos hσ hL))

/-- Unconditional convergence of half-step objective values to `Ψ wStar` (works for both
subsingleton and nontrivial `E₂`, without an extra `σ ≤ L₂` assumption). -/
theorem tendsto_apply_half {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) :
    Tendsto (fun k ↦ Ψ (blockAltMinHalf x z k)) atTop (𝓝 (Ψ wStar)) := by
  rcases subsingleton_or_nontrivial E₂ with _ | _
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
      (hseq.apply_half_eq_of_subsingleton hstar k).symm)
  · have hσL : σ ≤ L₂ := sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))
    have hlim : Tendsto (fun k : ℕ ↦ Ψ wStar +
        (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) atTop (𝓝 (Ψ wStar)) := by
      simpa only [zero_mul, add_zero] using
        ((tendsto_geom_pow_of_lt_le hσ hσL).mul_const
          (Ψ (blockAltMinFull x z 0) - Ψ wStar)).const_add (Ψ wStar)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ hstar (mem_univ _))
      (fun k ↦ by linarith [hseq.sub_half_le_pow_mul wStar hσ hσL hconv hsmooth k])

/-- Unconditional convergence of full-step objective values to `Ψ wStar`. -/
theorem tendsto_apply_full {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) :
    Tendsto (fun k ↦ Ψ (blockAltMinFull x z k)) atTop (𝓝 (Ψ wStar)) := by
  rcases subsingleton_or_nontrivial E₂ with _ | _
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    exact (hseq.apply_full_eq_of_subsingleton hstar hk).symm
  · have hσL : σ ≤ L₂ := sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))
    have hlim : Tendsto (fun k : ℕ ↦ Ψ wStar +
        (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) atTop (𝓝 (Ψ wStar)) := by
      simpa only [zero_mul, add_zero] using
        ((tendsto_geom_pow_of_lt_le hσ hσL).mul_const
          (Ψ (blockAltMinFull x z 0) - Ψ wStar)).const_add (Ψ wStar)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ hstar (mem_univ _))
      (fun k ↦ by linarith [hseq.sub_full_le_pow_mul wStar hσ hσL hconv hsmooth k])

/-- Unconditional norm convergence of half-step iterates `blockAltMinHalf x z k → wStar`. -/
theorem tendsto_half {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) :
    Tendsto (blockAltMinHalf x z) atTop (𝓝 wStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖blockAltMinHalf x z k - wStar‖ ^ 2) atTop (𝓝 0) := by
    rcases subsingleton_or_nontrivial E₂ with _ | _
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [hseq.half_eq_of_subsingleton_of_strongConvexOn hσ hconv hstar k, sub_self, norm_zero,
        sq, mul_zero]
    · have hσL : σ ≤ L₂ := sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))
      have hlim : Tendsto (fun k : ℕ ↦
          (2 / σ) * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          (((tendsto_geom_pow_of_lt_le hσ hσL).const_mul (2 / σ)).mul_const
            (Ψ (blockAltMinFull x z 0) - Ψ wStar))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun k ↦ sq_nonneg _)
        (fun k ↦ hseq.norm_half_sub_sq_le_pow_mul hσ hσL hconv hsmooth hstar k)
  simpa using (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun k ↦
    Real.sqrt_sq (norm_nonneg _)

/-- Unconditional norm convergence of full-step iterates `blockAltMinFull x z k → wStar`. -/
theorem tendsto_full {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) :
    Tendsto (blockAltMinFull x z) atTop (𝓝 wStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖blockAltMinFull x z k - wStar‖ ^ 2) atTop (𝓝 0) := by
    rcases subsingleton_or_nontrivial E₂ with _ | _
    · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
      dsimp only
      rw [hseq.full_eq_of_subsingleton_of_strongConvexOn hσ hconv hstar hk, sub_self, norm_zero,
        sq, mul_zero]
    · have hσL : σ ≤ L₂ := sigma_le_lip_of_nontrivial hconv (hsmooth (x 0))
      have hlim : Tendsto (fun k : ℕ ↦
          (2 / σ) * (1 - σ / L₂) ^ k * (Ψ (blockAltMinFull x z 0) - Ψ wStar)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          (((tendsto_geom_pow_of_lt_le hσ hσL).const_mul (2 / σ)).mul_const
            (Ψ (blockAltMinFull x z 0) - Ψ wStar))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun k ↦ sq_nonneg _)
        (fun k ↦ hseq.norm_full_sub_sq_le_pow_mul hσ hσL hconv hsmooth hstar k)
  simpa using (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun k ↦
    Real.sqrt_sq (norm_nonneg _)

/-- Coordinate convergence of the nonsmooth first-block iterates `x k → wStar.fst`. -/
theorem tendsto_fst {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) :
    Tendsto x atTop (𝓝 wStar.fst) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ WithLp.norm_fst_le (x := blockAltMinFull x z k - wStar))
    (tendsto_iff_norm_sub_tendsto_zero.1 (hseq.tendsto_full hσ hconv hsmooth hstar))

/-- Coordinate convergence of the smooth second-block iterates `z k → wStar.snd`. -/
theorem tendsto_snd {σ L₂ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂}
    {x : ℕ → E₁} {z : ℕ → E₂} {wStar : WithLp 2 (E₁ × E₂)}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (hseq : IsBlockAltMinSeq Ψ x z) (hstar : IsMinOn Ψ Set.univ wStar) :
    Tendsto z atTop (𝓝 wStar.snd) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ WithLp.norm_snd_le (x := blockAltMinFull x z k - wStar))
    (tendsto_iff_norm_sub_tendsto_zero.1 (hseq.tendsto_full hσ hconv hsmooth hstar))

/-- Uniqueness of alternating minimization iterates when `0 < σ` and `StrongConvexOn Set.univ σ Ψ`:
two `IsBlockAltMinSeq` sequences with `z₁ 0 = z₂ 0` agree at all steps `k ≥ 1`. -/
theorem eq_of_snd_zero_eq {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    {x₁ x₂ : ℕ → E₁} {z₁ z₂ : ℕ → E₂} (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ)
    (hseq₁ : IsBlockAltMinSeq Ψ x₁ z₁) (hseq₂ : IsBlockAltMinSeq Ψ x₂ z₂)
    (hz0 : z₁ 0 = z₂ 0) :
    ∀ k : ℕ, x₁ (k + 1) = x₂ (k + 1) ∧ z₁ (k + 1) = z₂ (k + 1) := by
  intro k
  induction k with
  | zero =>
    have hx1 : x₁ 1 = x₂ 1 := by
      have h1 := hseq₁.isMinOn_fst 0
      have h2 := hz0 ▸ hseq₂.isMinOn_fst 0
      exact eq_of_isMinOn_univ_of_strongConvexOn hσ
        (strongConvexOn_fst_of_strongConvexOn hconv (z₁ 0)) h1 h2
    have hz1 : z₁ 1 = z₂ 1 := by
      have h1 := hseq₁.isMinOn_snd 0
      have h2 := hx1 ▸ hseq₂.isMinOn_snd 0
      exact eq_of_isMinOn_univ_of_strongConvexOn hσ
        (strongConvexOn_snd_of_strongConvexOn hconv (x₁ 1)) h1 h2
    exact ⟨hx1, hz1⟩
  | succ k ih =>
    have hx : x₁ (k + 2) = x₂ (k + 2) := by
      have h1 := hseq₁.isMinOn_fst (k + 1)
      have h2 := ih.2 ▸ hseq₂.isMinOn_fst (k + 1)
      exact eq_of_isMinOn_univ_of_strongConvexOn hσ
        (strongConvexOn_fst_of_strongConvexOn hconv (z₁ (k + 1))) h1 h2
    have hz : z₁ (k + 2) = z₂ (k + 2) := by
      have h1 := hseq₁.isMinOn_snd (k + 1)
      have h2 := hx ▸ hseq₂.isMinOn_snd (k + 1)
      exact eq_of_isMinOn_univ_of_strongConvexOn hσ
        (strongConvexOn_snd_of_strongConvexOn hconv (x₁ (k + 2))) h1 h2
    exact ⟨hx, hz⟩

end IsBlockAltMinSeq

end GeometricRates

/-! ### Finite-dimensional existence, uniqueness, and constructive convergence -/

section FiniteDimExistence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Global minimizer existence and uniqueness on finite-dimensional `WithLp 2 (E₁ × E₂)` for any
`σ`-strongly convex function with `0 < σ`. -/
theorem existsUnique_isMinOn_prod_of_strongConvexOn {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ) :
    ∃! wStar : WithLp 2 (E₁ × E₂), IsMinOn Ψ Set.univ wStar := by
  have hfd : FiniteDimensional ℝ (WithLp 2 (E₁ × E₂)) :=
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.finiteDimensional
  exact PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hσ hconv

/-- Constructive existence of a two-block alternating minimization sequence from any starting
pair `(x₀, z₀)` when `E₁` and `E₂` are finite-dimensional and `StrongConvexOn Set.univ σ Ψ` holds
with `0 < σ`. -/
theorem exists_isBlockAltMinSeq_of_strongConvexOn {σ : ℝ} {Ψ : WithLp 2 (E₁ × E₂) → ℝ}
    (hσ : 0 < σ) (hconv : StrongConvexOn Set.univ σ Ψ) (x₀ : E₁) (z₀ : E₂) :
    ∃ (x : ℕ → E₁) (z : ℕ → E₂), x 0 = x₀ ∧ z 0 = z₀ ∧ IsBlockAltMinSeq Ψ x z := by
  have hex₁ : ∀ zCur : E₂, ∃ xNext : E₁,
      IsMinOn (fun x' : E₁ ↦ Ψ (WithLp.toLp 2 (x', zCur))) Set.univ xNext := fun zCur ↦
    (PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hσ
      (strongConvexOn_fst_of_strongConvexOn hconv zCur)).exists
  have hex₂ : ∀ xCur : E₁, ∃ zNext : E₂,
      IsMinOn (fun z' : E₂ ↦ Ψ (WithLp.toLp 2 (xCur, z'))) Set.univ zNext := fun xCur ↦
    (PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hσ
      (strongConvexOn_snd_of_strongConvexOn hconv xCur)).exists
  let nextFst : E₂ → E₁ := fun zCur ↦ Classical.choose (hex₁ zCur)
  let nextSnd : E₁ → E₂ := fun xCur ↦ Classical.choose (hex₂ xCur)
  let seq : ℕ → E₁ × E₂ := Nat.rec (x₀, z₀) fun _ p ↦
    let xNext := nextFst p.2
    (xNext, nextSnd xNext)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, rfl, fun k ↦ ?_⟩
  exact ⟨Classical.choose_spec (hex₁ (seq k).2),
    Classical.choose_spec (hex₂ (nextFst (seq k).2))⟩

/-- Finite-dimensional existence, uniqueness, and unconditional global convergence theorem for
strongly convex two-block alternating minimization. -/
theorem exists_isBlockAltMinSeq_and_tendsto_of_strongConvexOn {σ L₂ : ℝ}
    {Ψ : WithLp 2 (E₁ × E₂) → ℝ} {g₂ : E₁ → E₂ → E₂} (hσ : 0 < σ)
    (hconv : StrongConvexOn Set.univ σ Ψ)
    (hsmooth : ∀ x' : E₁, HasLipschitzGrad L₂ (fun z' ↦ Ψ (WithLp.toLp 2 (x', z'))) (g₂ x'))
    (x₀ : E₁) (z₀ : E₂) :
    ∃ wStar : WithLp 2 (E₁ × E₂),
      IsMinOn Ψ Set.univ wStar ∧
      (∀ w' : WithLp 2 (E₁ × E₂), IsMinOn Ψ Set.univ w' → w' = wStar) ∧
      ∃ (x : ℕ → E₁) (z : ℕ → E₂),
        x 0 = x₀ ∧ z 0 = z₀ ∧ IsBlockAltMinSeq Ψ x z ∧
        Tendsto (blockAltMinHalf x z) atTop (𝓝 wStar) ∧
        Tendsto (blockAltMinFull x z) atTop (𝓝 wStar) := by
  obtain ⟨wStar, hstar, huniq⟩ := existsUnique_isMinOn_prod_of_strongConvexOn hσ hconv
  obtain ⟨x, z, hx0, hz0, hseq⟩ := exists_isBlockAltMinSeq_of_strongConvexOn hσ hconv x₀ z₀
  exact ⟨wStar, hstar, huniq, x, z, hx0, hz0, hseq,
    hseq.tendsto_half hσ hconv hsmooth hstar, hseq.tendsto_full hσ hconv hsmooth hstar⟩

end FiniteDimExistence

/-! ### Concrete nonsmooth non-vacuity and strong-convexity sharpness witnesses -/

section Witnesses

private lemma not_differentiableAt_abs_zero_real : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro hd
  have hr : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|)) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ ↦ |t|) 0)) :=
    hd.hasDerivAt.tendsto_slope_zero_right
  have hl : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|)) (𝓝[<] 0)
      (𝓝 (deriv (fun t : ℝ ↦ |t|) 0)) :=
    hd.hasDerivAt.tendsto_slope_zero_left
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add, abs_zero, sub_zero, smul_eq_mul, abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  have hneg1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|)) (𝓝[<] 0) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp only [zero_add, abs_zero, sub_zero, smul_eq_mul, abs_of_neg ht, mul_neg,
      inv_mul_cancel₀ ht.ne]
  have hd1 : deriv (fun t : ℝ ↦ |t|) 0 = 1 := tendsto_nhds_unique hr h1
  have hd2 : deriv (fun t : ℝ ↦ |t|) 0 = -1 := tendsto_nhds_unique hl hneg1
  linarith

/-- Non-vacuity witness on `WithLp 2 (ℝ × ℝ)` with a **nonsmooth** first block:
`Ψ w = |w.fst| + (1 / 2) * ‖w‖ ^ 2 + (w.fst - w.snd) ^ 2` is not differentiable in `w.fst` at `0`,
is `1`-strongly convex jointly, has `3`-Lipschitz second-block gradient `g₂ x z = 3 * z - 2 * x`,
and from `(1, 1)` admits an explicit nontrivial `IsBlockAltMinSeq` converging to `(0, 0)` with
explicit `(2 / 3) ^ k` geometric decay. -/
theorem nonsmooth_blockAltMin_witness :
    let Ψ : WithLp 2 (ℝ × ℝ) → ℝ := fun w ↦ |w.fst| + (1 / 2) * ‖w‖ ^ 2 + (w.fst - w.snd) ^ 2
    let g₂ : ℝ → ℝ → ℝ := fun x z ↦ 3 * z - 2 * x
    let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then 1 / 3 else 0
    let z : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then 2 / 9 else 0
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Ψ (WithLp.toLp 2 (t, (0 : ℝ)))) 0 ∧
      StrongConvexOn Set.univ 1 Ψ ∧
      (∀ u : ℝ, HasLipschitzGrad 3 (fun v : ℝ ↦ Ψ (WithLp.toLp 2 (u, v))) (g₂ u)) ∧
      IsMinOn Ψ Set.univ (0 : WithLp 2 (ℝ × ℝ)) ∧
      x 0 = 1 ∧ z 0 = 1 ∧ IsBlockAltMinSeq Ψ x z ∧ blockAltMinFull x z 1 ≠ 0 ∧
      (∀ k : ℕ,
        Ψ (blockAltMinHalf x z k) ≤ (2 / 3 : ℝ) ^ k * 2 ∧
        Ψ (blockAltMinFull x z k) ≤ (2 / 3 : ℝ) ^ k * 2 ∧
        ‖blockAltMinHalf x z k‖ ^ 2 ≤ 4 * (2 / 3 : ℝ) ^ k) ∧
      Tendsto (blockAltMinFull x z) atTop (𝓝 0) := by
  intro Ψ g₂ x z
  have hndiff : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Ψ (WithLp.toLp 2 (t, (0 : ℝ)))) 0 := by
    intro hd
    have hquad : DifferentiableAt ℝ (fun t : ℝ ↦ (3 / 2 : ℝ) * t ^ 2) 0 :=
      (differentiableAt_id.pow 2).const_mul (3 / 2 : ℝ)
    have habs_eq : (fun t : ℝ ↦ |t|) =
        fun t : ℝ ↦ Ψ (WithLp.toLp 2 (t, (0 : ℝ))) - (3 / 2 : ℝ) * t ^ 2 := by
      ext t
      have hnorm : ‖WithLp.toLp 2 (t, (0 : ℝ))‖ ^ 2 = t ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      dsimp only [Ψ]
      rw [WithLp.toLp_fst, WithLp.toLp_snd, hnorm]
      ring
    exact not_differentiableAt_abs_zero_real (habs_eq ▸ hd.sub hquad)
  have hconv : StrongConvexOn Set.univ 1 Ψ := by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    have hrem : ∀ w : WithLp 2 (ℝ × ℝ),
        Ψ w - (1 : ℝ) / 2 * ‖w‖ ^ 2 = |w.fst| + (w.fst - w.snd) ^ 2 := fun w ↦ by
      dsimp only [Ψ]
      ring
    dsimp only
    rw [hrem, hrem, hrem]
    have habs : |(a • w₁ + b • w₂).fst| ≤ a * |w₁.fst| + b * |w₂.fst| := by
      rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst, smul_eq_mul, smul_eq_mul]
      calc |a * w₁.fst + b * w₂.fst| ≤ |a * w₁.fst| + |b * w₂.fst| := abs_add_le _ _
        _ = a * |w₁.fst| + b * |w₂.fst| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq : ((a • w₁ + b • w₂).fst - (a • w₁ + b • w₂).snd) ^ 2 ≤
        a * (w₁.fst - w₁.snd) ^ 2 + b * (w₂.fst - w₂.snd) ^ 2 := by
      let d₁ : ℝ := w₁.fst - w₁.snd
      let d₂ : ℝ := w₂.fst - w₂.snd
      have hd : (a • w₁ + b • w₂).fst - (a • w₁ + b • w₂).snd = a * d₁ + b * d₂ := by
        simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
          smul_eq_mul, d₁, d₂]
        ring
      rw [hd]
      have hnn : 0 ≤ a * b * (d₁ - d₂) ^ 2 := by positivity
      have ha1 : a = 1 - b := by linarith
      nlinarith
    simp only [smul_eq_mul]
    linarith
  have hsmooth : ∀ u : ℝ, HasLipschitzGrad 3 (fun v : ℝ ↦ Ψ (WithLp.toLp 2 (u, v))) (g₂ u) := by
    intro u
    refine ⟨by norm_num, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · have hfn : (fun r : ℝ ↦ Ψ (WithLp.toLp 2 (u, r))) =
          fun r : ℝ ↦ |u| + (1 / 2) * (u ^ 2 + r ^ 2) + (u - r) ^ 2 := by
        ext r
        have hnorm : ‖WithLp.toLp 2 (u, r)‖ ^ 2 = u ^ 2 + r ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp
        dsimp only [Ψ]
        rw [WithLp.toLp_fst, WithLp.toLp_snd, hnorm]
      have hd1 : HasDerivAt (fun r : ℝ ↦ |u| + (1 / 2) * (u ^ 2 + r ^ 2) + (u - r) ^ 2)
          (g₂ u v) v := by
        have hp : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ 2 - 2 * u * r) (3 * v - 2 * u) v := by
          convert ((hasDerivAt_pow 2 v).const_mul (3 / 2 : ℝ)).fun_sub
            ((hasDerivAt_id v).const_mul (2 * u)) using 1
          · ext r
            simp
          · norm_num
            ring
        have hpoly := hp.add_const (|u| + (3 / 2 : ℝ) * u ^ 2)
        have hfn2 : (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ 2 - 2 * u * r + (|u| + (3 / 2 : ℝ) * u ^ 2)) =
            fun r : ℝ ↦ |u| + (1 / 2) * (u ^ 2 + r ^ 2) + (u - r) ^ 2 := by
          ext r
          ring
        rw [hfn2] at hpoly
        convert hpoly using 1
      rw [hfn]
      refine hd1.hasFDerivAt.congr_fderiv ?_
      ext
      simp
    · change ‖(3 * v₁ - 2 * u) - (3 * v₂ - 2 * u)‖ ≤ 3 * ‖v₁ - v₂‖
      rw [show (3 * v₁ - 2 * u) - (3 * v₂ - 2 * u) = 3 * (v₁ - v₂) by ring, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by norm_num), Real.norm_eq_abs]
  have hstar : IsMinOn Ψ Set.univ (0 : WithLp 2 (ℝ × ℝ)) := by
    intro w _
    have h0 : Ψ 0 = 0 := by simp [Ψ]
    rw [h0]
    change 0 ≤ |w.fst| + (1 / 2) * ‖w‖ ^ 2 + (w.fst - w.snd) ^ 2
    positivity
  have hseq : IsBlockAltMinSeq Ψ x z := by
    intro k
    have hval : ∀ u v : ℝ, Ψ (WithLp.toLp 2 (u, v)) =
        |u| + (1 / 2) * (u ^ 2 + v ^ 2) + (u - v) ^ 2 := fun u v ↦ by
      have hnorm : ‖WithLp.toLp 2 (u, v)‖ ^ 2 = u ^ 2 + v ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      dsimp only [Ψ]
      rw [WithLp.toLp_fst, WithLp.toLp_snd, hnorm]
    rcases k with _ | _ | k
    · constructor
      · intro x' _
        change Ψ (WithLp.toLp 2 (1 / 3, 1)) ≤ Ψ (WithLp.toLp 2 (x', 1))
        rw [hval, hval]
        have h1 : |x'| ≥ x' := le_abs_self x'
        have h2 : (0 : ℝ) ≤ (x' - 1 / 3) ^ 2 := sq_nonneg _
        norm_num
        nlinarith
      · intro z' _
        change Ψ (WithLp.toLp 2 (1 / 3, 2 / 9)) ≤ Ψ (WithLp.toLp 2 (1 / 3, z'))
        rw [hval, hval]
        have h1 : (0 : ℝ) ≤ (z' - 2 / 9) ^ 2 := sq_nonneg _
        norm_num
        nlinarith
    · constructor
      · intro x' _
        change Ψ (WithLp.toLp 2 (0, 2 / 9)) ≤ Ψ (WithLp.toLp 2 (x', 2 / 9))
        rw [hval, hval]
        have h1 : x' ≤ |x'| := le_abs_self x'
        have h2 : -x' ≤ |x'| := neg_le_abs x'
        have h3 : (0 : ℝ) ≤ x' ^ 2 := sq_nonneg _
        norm_num
        nlinarith
      · intro z' _
        change Ψ (WithLp.toLp 2 (0, 0)) ≤ Ψ (WithLp.toLp 2 (0, z'))
        rw [hval, hval]
        norm_num
        positivity
    · constructor
      · intro x' _
        change Ψ (WithLp.toLp 2 (0, 0)) ≤ Ψ (WithLp.toLp 2 (x', 0))
        rw [hval, hval]
        norm_num
        positivity
      · intro z' _
        change Ψ (WithLp.toLp 2 (0, 0)) ≤ Ψ (WithLp.toLp 2 (0, z'))
        rw [hval, hval]
        norm_num
        positivity
  have hw0 : Ψ (blockAltMinFull x z 0) = 2 := by
    have hnorm : ‖WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      norm_num
    simp only [blockAltMinFull_apply, x, z, ↓reduceIte, Ψ, WithLp.toLp_fst, WithLp.toLp_snd, hnorm]
    norm_num
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hne1 : blockAltMinFull x z 1 ≠ 0 := by
    intro h
    have hfst := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) h
    norm_num [x] at hfst
  refine ⟨hndiff, hconv, hsmooth, hstar, rfl, rfl, hseq, hne1, fun k ↦ ?_,
    hseq.tendsto_full zero_lt_one hconv hsmooth hstar⟩
  have hhalf := hseq.sub_half_le_pow_mul 0 zero_lt_one (by norm_num : (1 : ℝ) ≤ 3) hconv hsmooth k
  have hfull := hseq.sub_full_le_pow_mul 0 zero_lt_one (by norm_num : (1 : ℝ) ≤ 3) hconv hsmooth k
  have hdist := hseq.norm_half_sub_sq_le_pow_mul zero_lt_one (by norm_num : (1 : ℝ) ≤ 3) hconv
    hsmooth hstar k
  rw [hΨ0, hw0, sub_zero] at hhalf hfull hdist
  norm_num at hhalf hfull hdist
  refine ⟨hhalf, hfull, ?_⟩
  rw [blockAltMinHalf_apply]
  linarith

/-- Sharpness witness for `σ = 0` on `WithLp 2 (ℝ × ℝ)`:
`Ψ w = (w.fst - w.snd) ^ 2` is convex (`σ = 0`) with `2`-Lipschitz second-block gradient, attains
its global minimum `0` at `(0, 0)`, yet is not `σ`-strongly convex for any `σ > 0`, and the
constant sequence `(1, 1)` is a valid `IsBlockAltMinSeq` remaining at distance `√2 > 0` from
`(0, 0)`. -/
theorem sigma_zero_blockAltMin_sharpness_witness :
    let Ψ : WithLp 2 (ℝ × ℝ) → ℝ := fun w ↦ (w.fst - w.snd) ^ 2
    let g₂ : ℝ → ℝ → ℝ := fun x z ↦ 2 * (z - x)
    let x : ℕ → ℝ := fun _ ↦ 1
    let z : ℕ → ℝ := fun _ ↦ 1
    StrongConvexOn Set.univ 0 Ψ ∧
      (¬ ∃ σ : ℝ, 0 < σ ∧ StrongConvexOn Set.univ σ Ψ) ∧
      (∀ u : ℝ, HasLipschitzGrad 2 (fun v : ℝ ↦ Ψ (WithLp.toLp 2 (u, v))) (g₂ u)) ∧
      IsMinOn Ψ Set.univ (0 : WithLp 2 (ℝ × ℝ)) ∧
      IsBlockAltMinSeq Ψ x z ∧
      ∀ k : ℕ, ‖blockAltMinFull x z k - 0‖ = Real.sqrt 2 ∧ 0 < Real.sqrt 2 := by
  intro Ψ g₂ x z
  have hconv : StrongConvexOn Set.univ 0 Ψ := by
    rw [strongConvexOn_zero]
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    let d₁ : ℝ := w₁.fst - w₁.snd
    let d₂ : ℝ := w₂.fst - w₂.snd
    have hd : (a • w₁ + b • w₂).fst - (a • w₁ + b • w₂).snd = a * d₁ + b * d₂ := by
      simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
        smul_eq_mul, d₁, d₂]
      ring
    dsimp only [Ψ]
    rw [hd]
    have hnn : 0 ≤ a * b * (d₁ - d₂) ^ 2 := by positivity
    have ha1 : a = 1 - b := by linarith
    simp only [smul_eq_mul]
    nlinarith
  have hstar : IsMinOn Ψ Set.univ (0 : WithLp 2 (ℝ × ℝ)) := by
    intro w _
    have h0 : Ψ 0 = 0 := by simp [Ψ]
    rw [h0]
    exact sq_nonneg _
  have hnot_sc : ¬ ∃ σ : ℝ, 0 < σ ∧ StrongConvexOn Set.univ σ Ψ := by
    rintro ⟨σ, hσ, hsc⟩
    let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
    have hquad := hsc.half_mul_norm_sub_sq_le_of_isMin hstar w
    have hw0 : Ψ w = 0 := by simp [Ψ, w]
    have h0 : Ψ 0 = 0 := by simp [Ψ]
    have hnorm : ‖w - 0‖ ^ 2 = 2 := by
      rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
      norm_num [w]
    rw [hw0, h0, hnorm] at hquad
    linarith
  have hsmooth : ∀ u : ℝ, HasLipschitzGrad 2 (fun v : ℝ ↦ Ψ (WithLp.toLp 2 (u, v))) (g₂ u) := by
    intro u
    refine ⟨by norm_num, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · have hfn : (fun r : ℝ ↦ Ψ (WithLp.toLp 2 (u, r))) = fun r : ℝ ↦ (u - r) ^ 2 := by
        ext r
        simp [Ψ]
      have hd1 : HasDerivAt (fun r : ℝ ↦ (u - r) ^ 2) (g₂ u v) v := by
        have hq : HasDerivAt (fun r : ℝ ↦ r ^ 2 - 2 * u * r + u ^ 2) (2 * v - 2 * u) v := by
          simpa using ((hasDerivAt_pow 2 v).sub ((hasDerivAt_id v).const_mul (2 * u))).add_const
            (u ^ 2)
        have hfn2 : (fun r : ℝ ↦ r ^ 2 - 2 * u * r + u ^ 2) = fun r : ℝ ↦ (u - r) ^ 2 := by
          ext r
          ring
        rw [hfn2] at hq
        convert hq using 1
        dsimp only [g₂]
        ring
      rw [hfn]
      refine hd1.hasFDerivAt.congr_fderiv ?_
      ext
      simp
    · change ‖2 * (v₁ - u) - 2 * (v₂ - u)‖ ≤ 2 * ‖v₁ - v₂‖
      rw [show 2 * (v₁ - u) - 2 * (v₂ - u) = 2 * (v₁ - v₂) by ring, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num), Real.norm_eq_abs]
  have hseq : IsBlockAltMinSeq Ψ x z := fun _ ↦
    ⟨fun x' _ ↦ by simp [Ψ, x, z, sq_nonneg], fun z' _ ↦ by simp [Ψ, x, z, sq_nonneg]⟩
  refine ⟨hconv, hnot_sc, hsmooth, hstar, hseq, fun k ↦ ⟨?_, Real.sqrt_pos.2 (by norm_num)⟩⟩
  have hsq : ‖blockAltMinFull x z k - 0‖ ^ 2 = 2 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
    norm_num [x, z]
  calc ‖blockAltMinFull x z k - 0‖ = Real.sqrt (‖blockAltMinFull x z k - 0‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt 2 := by rw [hsq]

end Witnesses

end Optimization

end
