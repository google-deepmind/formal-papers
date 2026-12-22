module

public import PaperLib.Dynamics.AubryMather.Legendre
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Parametric Legendre–Fenchel Transform and Envelope Theorem

This module develops the parametric `C²` Legendre–Fenchel transform and envelope theorem for a
function `H : E × F → ℝ` on distinct real inner product spaces `E` and `F`, reusing
`Dynamics.IsLocallyUniformlyConvex`, `Dynamics.IsSuperlinear`, `Dynamics.fenchelDual`, and
`Dynamics.legendreInv` from `PaperLib.Dynamics.AubryMather.Legendre`.

## Main results

- **Strong gradient monotonicity criteria:**
  - `Convex.isLocallyUniformlyConvex_of_strongMono_gradient`: `C²` regularity plus strong
    monotonicity of `gradient g` implies `Dynamics.IsLocallyUniformlyConvex g`.
  - `Convex.isSuperlinear_of_strongMono_gradient`: differentiability plus strong monotonicity of
    `gradient g` implies `Dynamics.IsSuperlinear g`.
  - `Convex.strictConvexOn_of_isLocallyUniformlyConvex`: local uniform convexity implies
    `StrictConvexOn ℝ Set.univ g`.
  - `Convex.inner_gradient_sub_nonneg_of_convexOn`: differentiable convexity implies gradient
    monotonicity `0 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ`.
- **Global maximization and stationarity:**
  - `Convex.isMaxOn_inner_sub_iff_gradient_eq`, `Convex.unique_isMaxOn_inner_sub`,
    `Convex.inner_sub_eq_fenchelDual_iff_gradient_eq`,
    `Convex.inner_sub_eq_fenchelDual_iff_isMaxOn`,
    `Convex.isMaxOn_inner_sub_of_fenchelDual_eq`.
- **Parametric Legendre–Fenchel transform and envelope theorem on `E × F`:**
  - `Convex.parametricFenchel`, `Convex.parametricLegendreInv`,
    `Convex.parametricFenchel_eq_inner_sub`, `Convex.parametricFenchel_involutive`,
    `Convex.parametricFenchel_parametricFenchel`, `Convex.isMaxOn_parametricFenchel_dual`,
    `Convex.isMaxOn_parametricFenchel_dual_iff_gradient_eq`.
  - `Convex.contDiff_parametricLegendreInv`, `Convex.hasFDerivAt_parametricFenchel`,
    `Convex.fderiv_parametricFenchel_apply`, `Convex.contDiff_parametricFenchel`,
    `Convex.gradient_fst_parametricFenchel`, `Convex.gradient_snd_parametricFenchel`,
    `Convex.gradient_fst_eq_neg_parametricFenchel_of_gradient_snd`.
- **Witnesses and sharpness:**
  - `Convex.parametricFenchel_quad_fin2_fin3`: explicit distinct-space witness on
    `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)`.
  - `Convex.not_isSuperlinear_exp`, `Convex.not_bddAbove_fenchelRange_exp_neg_one`,
    `Convex.exp_strictConvexOn_not_superlinear_and_not_bddAbove`: sharpness counterexample
    showing that `C²` local uniform (and strict) convexity without superlinearity does not yield
    a bounded-above Fenchel range.

## References

* Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang, *A Novel Control Method for Solving
  High-Dimensional Hamiltonian Systems Through Deep Neural Networks*, arXiv:2111.02636 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Convex

open ContinuousLinearMap InnerProductSpace Topology
open scoped RealInnerProductSpace

/-! ### Strong gradient monotonicity, uniform convexity, and superlinearity -/

section Monotonicity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma contDiff_gradient_of_contDiff_two [CompleteSpace F] {g : F → ℝ}
    (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (gradient g) :=
  ((toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (hg.fderiv_right (m := 1) (by norm_num))

/-- **Strong gradient monotonicity implies local uniform convexity.** If `g : F → ℝ` is `C²` on a
finite-dimensional real inner product space and satisfies
`β ‖p - q‖² ≤ ⟪∇ g(p) - ∇ g(q), p - q⟫` for some `β > 0`, then `g` is locally uniformly convex
with uniform Hessian lower bound `β`. -/
theorem isLocallyUniformlyConvex_of_strongMono_gradient [FiniteDimensional ℝ F]
    {g : F → ℝ} {β : ℝ} (hg : ContDiff ℝ 2 g) (hβ : 0 < β)
    (hmono : ∀ p q : F, β * ‖p - q‖ ^ 2 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ) :
    Dynamics.IsLocallyUniformlyConvex g := by
  rw [Dynamics.isLocallyUniformlyConvex_iff]
  refine ⟨hg, fun _ _ ↦ ⟨β, hβ, fun p h _ ↦ ?_⟩⟩
  rw [← Dynamics.inner_fderiv_gradient_eq_iteratedFDeriv hg p h h]
  let φ : ℝ → ℝ := fun t ↦ ⟪gradient g (p + t • h), h⟫_ℝ
  have hγ : HasDerivAt (fun t : ℝ ↦ p + t • h) h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add p
  have hgrad_diff : DifferentiableAt ℝ (gradient g) p :=
    (contDiff_gradient_of_contDiff_two hg).differentiable one_ne_zero p
  have hcomp : HasDerivAt (fun t : ℝ ↦ gradient g (p + t • h))
      (fderiv ℝ (gradient g) p h) 0 := by
    have h0 : p + (0 : ℝ) • h = p := by simp
    have hd : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) p) (p + (0 : ℝ) • h) := by
      rw [h0]
      exact hgrad_diff.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hγ
  have hφ : HasDerivAt φ ⟪fderiv ℝ (gradient g) p h, h⟫_ℝ 0 := by
    simpa only [φ, inner_zero_right, zero_add] using hcomp.inner ℝ (hasDerivAt_const 0 h)
  have htend := hφ.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), β * ‖h‖ ^ 2 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 := hmono (p + t • h) p
    have hsub : p + t • h - p = t • h := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, inner_smul_right] at h1
    have hdiff : φ (0 + t) - φ 0 = ⟪gradient g (p + t • h) - gradient g p, h⟫_ℝ := by
      simp only [φ, zero_add, zero_smul, add_zero, inner_sub_left]
    rw [smul_eq_mul, hdiff]
    have h2 : β * (t * ‖h‖ ^ 2) ≤ ⟪gradient g (p + t • h) - gradient g p, h⟫_ℝ := by
      have : t * (β * (t * ‖h‖ ^ 2)) ≤ t * ⟪gradient g (p + t • h) - gradient g p, h⟫_ℝ := by
        linarith
      exact le_of_mul_le_mul_left this ht
    rw [le_inv_mul_iff₀ ht]
    linarith
  exact ge_of_tendsto htend hbound

/-- Quadratic Taylor lower bound from differentiability and strong gradient monotonicity. -/
private lemma quad_lower_bound_of_strongMono_gradient [CompleteSpace F] {g : F → ℝ} {β : ℝ}
    (hg : Differentiable ℝ g)
    (hmono : ∀ p q : F, β * ‖p - q‖ ^ 2 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ) (p : F) :
    g 0 + ⟪gradient g 0, p⟫_ℝ + (β / 2) * ‖p‖ ^ 2 ≤ g p := by
  let ψ : ℝ → ℝ :=
    fun t ↦ g (t • p) - g 0 - ⟪gradient g 0, p⟫_ℝ * t - (β / 2) * ‖p‖ ^ 2 * t ^ 2
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ (⟪gradient g (t • p) - gradient g 0, p⟫_ℝ - β * ‖p‖ ^ 2 * t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ s • p) p t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const p
    have hg_line : HasDerivAt (fun s : ℝ ↦ g (s • p)) ⟪gradient g (t • p), p⟫_ℝ t :=
      ((hg (t • p)).hasFDerivAt.comp_hasDerivAt t hline).congr_deriv inner_gradient_left.symm
    have hlin : HasDerivAt (fun s : ℝ ↦ ⟪gradient g 0, p⟫_ℝ * s) ⟪gradient g 0, p⟫_ℝ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul ⟪gradient g 0, p⟫_ℝ
    have hsq : HasDerivAt (fun s : ℝ ↦ (β / 2) * ‖p‖ ^ 2 * s ^ 2) (β * ‖p‖ ^ 2 * t) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hpow.const_mul ((β / 2) * ‖p‖ ^ 2)).congr_deriv (by ring)
    exact (((hg_line.sub_const (g 0)).sub hlin).sub hsq).congr_deriv (by rw [inner_sub_left])
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hψ_deriv t).deriv]
        have ht_pos : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht).1
        have h1 := hmono (t • p) 0
        rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, inner_smul_right] at h1
        have h2 : t * (β * ‖p‖ ^ 2 * t) ≤ t * ⟪gradient g (t • p) - gradient g 0, p⟫_ℝ := by
          linarith
        exact sub_nonneg.mpr (le_of_mul_le_mul_left h2 ht_pos)
  have h01 := hψ_mono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, zero_smul, one_smul, mul_zero, zero_pow two_ne_zero, mul_one, one_pow,
    sub_self] at h01
  linarith

/-- **Strong gradient monotonicity implies superlinearity.** Any differentiable function `g : F → ℝ`
on a real Hilbert space satisfying `β ‖p - q‖² ≤ ⟪∇ g(p) - ∇ g(q), p - q⟫` for some `β > 0` grows
at least quadratically and is therefore superlinear in the sense of `Dynamics.IsSuperlinear`. -/
theorem isSuperlinear_of_strongMono_gradient [CompleteSpace F] {g : F → ℝ} {β : ℝ}
    (hg : Differentiable ℝ g) (hβ : 0 < β)
    (hmono : ∀ p q : F, β * ‖p - q‖ ^ 2 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ) :
    Dynamics.IsSuperlinear g := by
  rw [Dynamics.isSuperlinear_iff]
  intro M
  set C : ℝ := max M 0 + ‖gradient g 0‖ + max (-g 0) 0
  set R : ℝ := max 1 (2 * C / β)
  refine ⟨R, lt_of_lt_of_le one_pos (le_max_left _ _), fun p hp ↦ ?_⟩
  have hquad := quad_lower_bound_of_strongMono_gradient hg hmono p
  have h1 : 1 ≤ ‖p‖ := le_trans (le_max_left _ _) hp
  have h2 : 2 * C / β ≤ ‖p‖ := le_trans (le_max_right _ _) hp
  have hC_le : C ≤ (β / 2) * ‖p‖ := by
    rw [div_le_iff₀ hβ] at h2
    linarith
  have hcs : -⟪gradient g 0, p⟫_ℝ ≤ ‖gradient g 0‖ * ‖p‖ := by
    simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-gradient g 0) p
  have hCp : C * ‖p‖ ≤ (β / 2) * ‖p‖ ^ 2 := by
    have : C * ‖p‖ ≤ ((β / 2) * ‖p‖) * ‖p‖ :=
      mul_le_mul_of_nonneg_right hC_le (norm_nonneg p)
    linarith
  have hmaxM : M * ‖p‖ ≤ max M 0 * ‖p‖ :=
    mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg p)
  have hmaxg : -g 0 ≤ max (-g 0) 0 * ‖p‖ :=
    (le_max_left (-g 0) 0).trans (le_mul_of_one_le_right (le_max_right (-g 0) 0) h1)
  have hC_exp : C * ‖p‖ = max M 0 * ‖p‖ + ‖gradient g 0‖ * ‖p‖ + max (-g 0) 0 * ‖p‖ := by
    dsimp only [C]; ring
  linarith

/-- **Local uniform convexity implies global strict convexity.** -/
theorem strictConvexOn_of_isLocallyUniformlyConvex [FiniteDimensional ℝ F] {g : F → ℝ}
    (hg : Dynamics.IsLocallyUniformlyConvex g) :
    StrictConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set z : F := a • x + b • y
  have hxz_eq : x - z = b • (x - y) := by
    have ha' : a = 1 - b := by linarith
    simp only [z, ha', sub_smul, one_smul, smul_sub]; abel
  have hyz_eq : y - z = a • (y - x) := by
    have hb' : b = 1 - a := by linarith
    simp only [z, hb', sub_smul, one_smul, smul_sub]; abel
  have hxz : x ≠ z := by
    intro h
    have h0 : b • (x - y) = 0 := by rw [← hxz_eq, h, sub_self]
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hb.ne'))
  have hyz : y ≠ z := by
    intro h
    have h0 : a • (y - x) = 0 := by rw [← hyz_eq, h, sub_self]
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ha.ne')).symm
  have hlt1 := hg.add_inner_gradient_lt hxz
  have hlt2 := hg.add_inner_gradient_lt hyz
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [hxz_eq, hyz_eq, smul_smul, smul_smul, mul_comm a b, ← smul_add,
      show x - y + (y - x) = 0 by abel, smul_zero]
  have hlin : a * ⟪gradient g z, x - z⟫_ℝ + b * ⟪gradient g z, y - z⟫_ℝ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  have hsum : a * (g z + ⟪gradient g z, x - z⟫_ℝ) + b * (g z + ⟪gradient g z, y - z⟫_ℝ) <
      a * g x + b * g y :=
    add_lt_add (mul_lt_mul_of_pos_left hlt1 ha) (mul_lt_mul_of_pos_left hlt2 hb)
  have hlhs : a * (g z + ⟪gradient g z, x - z⟫_ℝ) + b * (g z + ⟪gradient g z, y - z⟫_ℝ) =
      g z := by
    calc a * (g z + ⟪gradient g z, x - z⟫_ℝ) + b * (g z + ⟪gradient g z, y - z⟫_ℝ)
        = (a + b) * g z + (a * ⟪gradient g z, x - z⟫_ℝ + b * ⟪gradient g z, y - z⟫_ℝ) := by ring
      _ = g z := by rw [hab, one_mul, hlin, add_zero]
  simpa only [smul_eq_mul, hlhs] using hsum

/-- Supporting hyperplane inequality for a differentiable convex function on a real Hilbert
space. -/
private lemma inner_gradient_le_sub_of_convexOn [CompleteSpace F] {g : F → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hg : Differentiable ℝ g) (x y : F) :
    ⟪gradient g x, y - x⟫_ℝ ≤ g y - g x := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hφ : HasDerivAt φ ⟪gradient g x, y - x⟫_ℝ 0 := by
    have h0 : x + (0 : ℝ) • (y - x) = x := by simp
    have hd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (y - x)) := by
      rw [h0]
      exact (hg x).hasFDerivAt
    exact (hd.comp_hasDerivAt 0 hγ).congr_deriv inner_gradient_left.symm
  have htend := hφ.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hle
    rw [smul_eq_mul]
    simp only [φ, zero_add, zero_smul, add_zero, hpt]
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  exact le_of_tendsto htend hbound

/-- **Gradient monotonicity of differentiable convex functions.** If `g : F → ℝ` is convex and
differentiable on a real Hilbert space, then `0 ≤ ⟪∇ g(p) - ∇ g(q), p - q⟫` for all `p, q : F`. -/
theorem inner_gradient_sub_nonneg_of_convexOn [CompleteSpace F] {g : F → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hg : Differentiable ℝ g) (p q : F) :
    0 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ := by
  have h1 := inner_gradient_le_sub_of_convexOn hconv hg q p
  have h2 := inner_gradient_le_sub_of_convexOn hconv hg p q
  have h2' : -⟪gradient g p, p - q⟫_ℝ ≤ g q - g p := by
    have hsub : q - p = -(p - q) := by abel
    rw [hsub, inner_neg_right] at h2
    exact h2
  rw [inner_sub_left]
  linarith

end Monotonicity

/-! ### Global maximum and stationarity characterizations -/

section Stationarity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **First-order optimality characterization of the Fenchel maximizer.** For a locally uniformly
convex function `g : F → ℝ`, a point `p₀` globally maximizes `p ↦ ⟪p, v⟫ - g p` if and only if
`gradient g p₀ = v`. -/
theorem isMaxOn_inner_sub_iff_gradient_eq {g : F → ℝ}
    (hg : Dynamics.IsLocallyUniformlyConvex g) (p₀ v : F) :
    IsMaxOn (fun p ↦ ⟪p, v⟫_ℝ - g p) Set.univ p₀ ↔ gradient g p₀ = v := by
  refine ⟨fun hmax ↦ ?_, fun hgrad p _ ↦ ?_⟩
  · have hloc : IsLocalMax (fun p ↦ ⟪p, v⟫_ℝ - g p) p₀ := hmax.isLocalMax Filter.univ_mem
    have hlin : HasFDerivAt (fun p : F ↦ ⟪p, v⟫_ℝ) (toDual ℝ F v) p₀ := by
      rw [show (fun p : F ↦ ⟪p, v⟫_ℝ) = (toDual ℝ F v : F → ℝ) from
        funext (real_inner_comm v)]
      exact (toDual ℝ F v).hasFDerivAt
    have hfd : HasFDerivAt (fun p : F ↦ ⟪p, v⟫_ℝ - g p)
        (toDual ℝ F v - fderiv ℝ g p₀) p₀ :=
      hlin.sub ((hg.contDiff.differentiable (by norm_num)) p₀).hasFDerivAt
    have hzero : toDual ℝ F v - fderiv ℝ g p₀ = 0 :=
      hfd.fderiv.symm.trans hloc.fderiv_eq_zero
    exact (toDual ℝ F).injective (by rw [toDual_gradient]; exact (sub_eq_zero.mp hzero).symm)
  · have hsupp := hg.add_inner_gradient_le p₀ p
    rw [hgrad, inner_sub_right, real_inner_comm p v, real_inner_comm p₀ v] at hsupp
    change ⟪p, v⟫_ℝ - g p ≤ ⟪p₀, v⟫_ℝ - g p₀
    linarith

/-- **Uniqueness of the global Fenchel maximizer** for a locally uniformly convex function. -/
theorem unique_isMaxOn_inner_sub {g : F → ℝ} (hg : Dynamics.IsLocallyUniformlyConvex g)
    {v p₁ p₂ : F}
    (h₁ : IsMaxOn (fun p ↦ ⟪p, v⟫_ℝ - g p) Set.univ p₁)
    (h₂ : IsMaxOn (fun p ↦ ⟪p, v⟫_ℝ - g p) Set.univ p₂) : p₁ = p₂ :=
  hg.gradient_injective <|
    ((isMaxOn_inner_sub_iff_gradient_eq hg p₁ v).mp h₁).trans
      ((isMaxOn_inner_sub_iff_gradient_eq hg p₂ v).mp h₂).symm

/-- **Fenchel attainment equals stationarity.** For a locally uniformly convex superlinear function
`g : F → ℝ`, `⟪p₀, v⟫ - g p₀ = fenchelDual g v` holds if and only if `gradient g p₀ = v`. -/
theorem inner_sub_eq_fenchelDual_iff_gradient_eq {g : F → ℝ}
    (hg_conv : Dynamics.IsLocallyUniformlyConvex g) (hg_sup : Dynamics.IsSuperlinear g)
    (p₀ v : F) :
    ⟪p₀, v⟫_ℝ - g p₀ = Dynamics.fenchelDual g v ↔ gradient g p₀ = v := by
  rw [← Dynamics.inner_eq_add_fenchelDual_iff hg_conv hg_sup p₀ v]
  constructor <;> intro h <;> linarith

/-- **Fenchel attainment equals global maximization.** For a locally uniformly convex superlinear
function `g : F → ℝ`, `⟪p₀, v⟫ - g p₀ = fenchelDual g v` holds if and only if `p₀` globally
maximizes `p ↦ ⟪p, v⟫ - g p`. -/
theorem inner_sub_eq_fenchelDual_iff_isMaxOn {g : F → ℝ}
    (hg_conv : Dynamics.IsLocallyUniformlyConvex g) (hg_sup : Dynamics.IsSuperlinear g)
    (p₀ v : F) :
    ⟪p₀, v⟫_ℝ - g p₀ = Dynamics.fenchelDual g v ↔
      IsMaxOn (fun p ↦ ⟪p, v⟫_ℝ - g p) Set.univ p₀ :=
  (inner_sub_eq_fenchelDual_iff_gradient_eq hg_conv hg_sup p₀ v).trans
    (isMaxOn_inner_sub_iff_gradient_eq hg_conv p₀ v).symm

/-- Any point `p₀` attaining `⟪p₀, v⟫ - g p₀ = fenchelDual g v` is a global maximizer of
`p ↦ ⟪p, v⟫ - g p`. -/
theorem isMaxOn_inner_sub_of_fenchelDual_eq {g : F → ℝ}
    (hg_conv : Dynamics.IsLocallyUniformlyConvex g) (hg_sup : Dynamics.IsSuperlinear g)
    {p₀ v : F} (heq : ⟪p₀, v⟫_ℝ - g p₀ = Dynamics.fenchelDual g v) :
    IsMaxOn (fun p ↦ ⟪p, v⟫_ℝ - g p) Set.univ p₀ :=
  (inner_sub_eq_fenchelDual_iff_isMaxOn hg_conv hg_sup p₀ v).mp heq

end Stationarity

/-! ### Parametric Legendre–Fenchel transform on distinct spaces `E × F` -/

section ParametricDefs

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **parametric Legendre–Fenchel transform** of `H : E × F → ℝ` in the second variable:
`(x, v) ↦ sup_{p ∈ F} (⟪p, v⟫ - H(x, p))`. -/
noncomputable def parametricFenchel (H : E × F → ℝ) (xv : E × F) : ℝ :=
  Dynamics.fenchelDual (fun p ↦ H (xv.1, p)) xv.2

/-- Definitional unfolding of `Convex.parametricFenchel`. -/
lemma parametricFenchel_def (H : E × F → ℝ) :
    parametricFenchel H = fun xv ↦ Dynamics.fenchelDual (fun p ↦ H (xv.1, p)) xv.2 := by
  rfl

/-- Pointwise evaluation of `Convex.parametricFenchel`. -/
@[simp, grind =]
lemma parametricFenchel_apply (H : E × F → ℝ) (xv : E × F) :
    parametricFenchel H xv = Dynamics.fenchelDual (fun p ↦ H (xv.1, p)) xv.2 := by
  rfl

end ParametricDefs

section ParametricFiber

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The **parametric inverse Legendre map** of `H : E × F → ℝ` in the second variable:
`(x, v) ↦ (∇_p H(x, ·))⁻¹(v)`. -/
noncomputable def parametricLegendreInv (H : E × F → ℝ) (xv : E × F) : F :=
  Dynamics.legendreInv (fun p ↦ H (xv.1, p)) xv.2

/-- Definitional unfolding of `Convex.parametricLegendreInv`. -/
lemma parametricLegendreInv_def (H : E × F → ℝ) :
    parametricLegendreInv H = fun xv ↦ Dynamics.legendreInv (fun p ↦ H (xv.1, p)) xv.2 := by
  rfl

/-- Pointwise evaluation of `Convex.parametricLegendreInv`. -/
@[simp, grind =]
lemma parametricLegendreInv_apply (H : E × F → ℝ) (xv : E × F) :
    parametricLegendreInv H xv = Dynamics.legendreInv (fun p ↦ H (xv.1, p)) xv.2 := by
  rfl

/-- Exact attainment formula for the parametric Legendre–Fenchel transform on a fiber. -/
theorem parametricFenchel_eq_inner_sub {H : E × F → ℝ} {x : E}
    (hH_conv : Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : Dynamics.IsSuperlinear (fun p ↦ H (x, p))) (v : F) :
    parametricFenchel H (x, v) =
      ⟪parametricLegendreInv H (x, v), v⟫_ℝ - H (x, parametricLegendreInv H (x, v)) := by
  rw [parametricFenchel_apply, parametricLegendreInv_apply]
  exact Dynamics.fenchelDual_eq_inner_sub hH_conv hH_sup v

/-- **Fiberwise involutivity (biconjugacy)** of the parametric Legendre–Fenchel transform. -/
theorem parametricFenchel_involutive {H : E × F → ℝ} {x : E}
    (hH_conv : Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : Dynamics.IsSuperlinear (fun p ↦ H (x, p))) (p : F) :
    Dynamics.fenchelDual (fun v ↦ parametricFenchel H (x, v)) p = H (x, p) := by
  have heq : (fun v ↦ parametricFenchel H (x, v)) =
      Dynamics.fenchelDual (fun q ↦ H (x, q)) :=
    funext fun v ↦ parametricFenchel_apply H (x, v)
  rw [heq]
  exact Dynamics.fenchelDual_fenchelDual_apply hH_conv hH_sup p

/-- Applying `Convex.parametricFenchel` twice recovers `H` on every locally uniformly convex,
superlinear fiber. -/
theorem parametricFenchel_parametricFenchel {H : E × F → ℝ} {x : E}
    (hH_conv : Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : Dynamics.IsSuperlinear (fun p ↦ H (x, p))) (p : F) :
    parametricFenchel (parametricFenchel H) (x, p) = H (x, p) := by
  rw [parametricFenchel_apply]
  exact parametricFenchel_involutive hH_conv hH_sup p

/-- **Fiber gradient identity in the dual variable:**
`∇_v H^*(x, v) = parametricLegendreInv H (x, v)`. -/
theorem gradient_snd_parametricFenchel {H : E × F → ℝ} {x : E}
    (hH_conv : Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : Dynamics.IsSuperlinear (fun p ↦ H (x, p))) (v : F) :
    gradient (fun w ↦ parametricFenchel H (x, w)) v = parametricLegendreInv H (x, v) := by
  have heq : (fun w ↦ parametricFenchel H (x, w)) =
      Dynamics.fenchelDual (fun q ↦ H (x, q)) :=
    funext fun w ↦ parametricFenchel_apply H (x, w)
  rw [heq, parametricLegendreInv_apply]
  exact Dynamics.gradient_fenchelDual_apply hH_conv hH_sup v

/-- **Dual fiber maximization characterization via the dual gradient:**
`v₀` maximizes `v ↦ ⟪p, v⟫ - H^*(x, v)` if and only if `∇_v H^*(x, v₀) = p`. -/
theorem isMaxOn_parametricFenchel_dual_iff_gradient_eq {H : E × F → ℝ} {x : E}
    (hH_conv : Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : Dynamics.IsSuperlinear (fun p ↦ H (x, p))) (p v₀ : F) :
    IsMaxOn (fun v ↦ ⟪p, v⟫_ℝ - parametricFenchel H (x, v)) Set.univ v₀ ↔
      gradient (fun w ↦ parametricFenchel H (x, w)) v₀ = p := by
  have hdual_conv :
      Dynamics.IsLocallyUniformlyConvex (fun v ↦ parametricFenchel H (x, v)) := by
    simpa only [parametricFenchel_apply] using
      Dynamics.isLocallyUniformlyConvex_fenchelDual hH_conv hH_sup
  have hcomm : (fun v ↦ ⟪p, v⟫_ℝ - parametricFenchel H (x, v)) =
      fun v ↦ ⟪v, p⟫_ℝ - parametricFenchel H (x, v) :=
    funext fun v ↦ by rw [real_inner_comm]
  rw [hcomm]
  exact isMaxOn_inner_sub_iff_gradient_eq hdual_conv v₀ p

/-- **Dual fiber maximization characterization via the primal gradient:**
`v₀` maximizes `v ↦ ⟪p, v⟫ - H^*(x, v)` if and only if `v₀ = ∇_p H(x, p)`. -/
theorem isMaxOn_parametricFenchel_dual {H : E × F → ℝ} {x : E}
    (hH_conv : Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : Dynamics.IsSuperlinear (fun p ↦ H (x, p))) (p v₀ : F) :
    IsMaxOn (fun v ↦ ⟪p, v⟫_ℝ - parametricFenchel H (x, v)) Set.univ v₀ ↔
      v₀ = gradient (fun q ↦ H (x, q)) p := by
  rw [isMaxOn_parametricFenchel_dual_iff_gradient_eq hH_conv hH_sup p v₀,
    gradient_snd_parametricFenchel hH_conv hH_sup v₀, parametricLegendreInv_apply,
    Dynamics.legendreInv_eq_iff hH_conv hH_sup, eq_comm]

end ParametricFiber

/-! ### `C¹` / `C²` regularity and the parametric envelope theorem -/

section ParametricRegularity

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [CompleteSpace E] in
private lemma contDiff_fiberGradient {H : E × F → ℝ} (hH_cd : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (fun xp : E × F ↦ gradient (fun p' ↦ H (xp.1, p')) xp.2) := by
  have heq : (fun xp : E × F ↦ gradient (fun p' ↦ H (xp.1, p')) xp.2) =
      fun xp ↦ (toDual ℝ F).symm (((compL ℝ F (E × F) ℝ).flip (inr ℝ E F)) (fderiv ℝ H xp)) := by
    ext ⟨x, p⟩
    change (toDual ℝ F).symm (fderiv ℝ (fun p' ↦ H (x, p')) p) = _
    rw [TauCeti.fderiv_slice_right ((hH_cd.differentiable (by norm_num)) (x, p))]
    rfl
  rw [heq]
  exact ((toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (((compL ℝ F (E × F) ℝ).flip (inr ℝ E F)).contDiff.comp
      (hH_cd.fderiv_right (m := 1) (by norm_num)))

/-- **`C¹` regularity of the parametric inverse Legendre map.** If `H : E × F → ℝ` is `C²` and
every fiber `p ↦ H(x, p)` is locally uniformly convex and superlinear, then
`parametricLegendreInv H : E × F → F` is `C¹`. -/
theorem contDiff_parametricLegendreInv {H : E × F → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧
        Dynamics.IsSuperlinear (fun p ↦ H (x, p))) :
    ContDiff ℝ 1 (parametricLegendreInv H) := by
  let Φ : E × F → E × F := fun xp ↦ (xp.1, gradient (fun p' ↦ H (xp.1, p')) xp.2)
  let Ψ : E × F → E × F := fun xv ↦ (xv.1, parametricLegendreInv H xv)
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_fst.prodMk (contDiff_fiberGradient hH_cd)
  have hΨΦ : ∀ xp : E × F, Ψ (Φ xp) = xp := fun ⟨x, p⟩ ↦
    Prod.ext rfl (by
      simp only [Ψ, Φ, parametricLegendreInv_apply]
      exact Dynamics.legendreInv_gradient (hH_fib x).1 p)
  have hΦΨ : ∀ xv : E × F, Φ (Ψ xv) = xv := fun ⟨x, v⟩ ↦
    Prod.ext rfl (by
      simp only [Ψ, Φ, parametricLegendreInv_apply]
      exact Dynamics.gradient_legendreInv (hH_fib x).1 (hH_fib x).2 v)
  have hΨ_cd : ContDiff ℝ 1 Ψ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x, v⟩
    let p : F := parametricLegendreInv H (x, v)
    let u : E × F → F := fun z ↦ gradient (fun p' ↦ H (z.1, p')) z.2
    have hu_diff := (contDiff_fiberGradient hH_cd).differentiable one_ne_zero (x, p)
    let A : E →L[ℝ] F := fderiv ℝ (fun q ↦ u (q, p)) x
    let B : F ≃L[ℝ] F := Dynamics.fderivGradientEquiv (hH_fib x).1 p
    let e : (E × F) ≃L[ℝ] (E × F) := (ContinuousLinearEquiv.refl ℝ E).skewProd B A
    have hΦ_fd : HasFDerivAt Φ (e : (E × F) →L[ℝ] (E × F)) (x, p) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, p))).prodMk hu_diff.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ Prod.ext rfl <| by
          simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, e, A, B, u,
            ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.refl_apply,
            Dynamics.fderivGradientEquiv_apply, add_comm] using
            TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hu_diff δ)
    have hΦ_strict := hΦ_cd.contDiffAt.hasStrictFDerivAt hΦ_fd one_ne_zero
    have heq := hΦ_strict.localInverse_unique (Filter.Eventually.of_forall hΨΦ)
    rw [← hΦΨ (x, v)]
    exact (hΦ_cd.contDiffAt.to_localInverse hΦ_fd one_ne_zero).congr_of_eventuallyEq heq
  exact contDiff_snd.comp hΨ_cd

/-- **Parametric Envelope Theorem.** At every `xv = (x, v) : E × F`, the Fréchet derivative of
`parametricFenchel H` is
`(δx, δv) ↦ -D_x H(x, p*(x, v)) δx + ⟪p*(x, v), δv⟫`, where `p*(x, v) = parametricLegendreInv H xv`.
-/
theorem hasFDerivAt_parametricFenchel {H : E × F → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧
        Dynamics.IsSuperlinear (fun p ↦ H (x, p)))
    (xv : E × F) :
    HasFDerivAt (parametricFenchel H)
      ((-fderiv ℝ (fun q ↦ H (q, parametricLegendreInv H xv)) xv.1).coprod
        (toDual ℝ F (parametricLegendreInv H xv))) xv := by
  have heq : parametricFenchel H =
      fun z ↦ ⟪parametricLegendreInv H z, z.2⟫_ℝ - H (z.1, parametricLegendreInv H z) :=
    funext fun ⟨x, v⟩ ↦ parametricFenchel_eq_inner_sub (hH_fib x).1 (hH_fib x).2 v
  rw [heq]
  have hp_diff := (contDiff_parametricLegendreInv hH_cd hH_fib).differentiable one_ne_zero xv
  have hH_diff := (hH_cd.differentiable (by norm_num)) (xv.1, parametricLegendreInv H xv)
  refine ((hp_diff.hasFDerivAt.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := xv))).sub
    (hH_diff.hasFDerivAt.comp xv
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := xv)).prodMk hp_diff.hasFDerivAt))).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)
  have hsplit := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hH_diff
    (δ.1, fderiv ℝ (parametricLegendreInv H) xv δ)
  have hgrad_p : fderiv ℝ (fun p ↦ H (xv.1, p)) (parametricLegendreInv H xv)
      (fderiv ℝ (parametricLegendreInv H) xv δ) =
      ⟪xv.2, fderiv ℝ (parametricLegendreInv H) xv δ⟫_ℝ := by
    rw [← inner_gradient_left, parametricLegendreInv_apply,
      Dynamics.gradient_legendreInv (hH_fib xv.1).1 (hH_fib xv.1).2 xv.2]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coprod_apply,
    neg_apply, fderivInnerCLM_apply, toDual_apply_apply, hsplit, hgrad_p,
    real_inner_comm (fderiv ℝ (parametricLegendreInv H) xv δ) xv.2]
  ring

/-- Pointwise evaluation of `fderiv ℝ (parametricFenchel H) xv` on a tangent vector `δ : E × F`. -/
theorem fderiv_parametricFenchel_apply {H : E × F → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧
        Dynamics.IsSuperlinear (fun p ↦ H (x, p)))
    (xv δ : E × F) :
    fderiv ℝ (parametricFenchel H) xv δ =
      -fderiv ℝ (fun q ↦ H (q, parametricLegendreInv H xv)) xv.1 δ.1 +
        ⟪parametricLegendreInv H xv, δ.2⟫_ℝ := by
  rw [(hasFDerivAt_parametricFenchel hH_cd hH_fib xv).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, neg_apply, toDual_apply_apply]

/-- **`C²` regularity of the parametric Legendre–Fenchel transform.** -/
theorem contDiff_parametricFenchel {H : E × F → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧
        Dynamics.IsSuperlinear (fun p ↦ H (x, p))) :
    ContDiff ℝ 2 (parametricFenchel H) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun xv ↦ (hasFDerivAt_parametricFenchel hH_cd hH_fib xv).differentiableAt,
    fun h ↦ by simp at h, ?_⟩
  have hinv_cd := contDiff_parametricLegendreInv hH_cd hH_fib
  have hfd_eq : fderiv ℝ (parametricFenchel H) =
      fun xv ↦
        -((compL ℝ (E × F) E ℝ).flip (fst ℝ E F))
          (((compL ℝ E (E × F) ℝ).flip (inl ℝ E F))
            (fderiv ℝ H (xv.1, parametricLegendreInv H xv))) +
        ((compL ℝ (E × F) F ℝ).flip (snd ℝ E F))
          (toDual ℝ F (parametricLegendreInv H xv)) := by
    refine funext fun xv ↦ ContinuousLinearMap.ext fun δ ↦ ?_
    rw [(hasFDerivAt_parametricFenchel hH_cd hH_fib xv).fderiv]
    have hslice := TauCeti.fderiv_slice_left
      ((hH_cd.differentiable (by norm_num)) (xv.1, parametricLegendreInv H xv))
    simp only [ContinuousLinearMap.coprod_apply, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      hslice]
  rw [hfd_eq]
  have h1 := (hH_cd.fderiv_right (m := 1) (by norm_num)).comp (contDiff_fst.prodMk hinv_cd)
  exact ((((compL ℝ (E × F) E ℝ).flip (fst ℝ E F)).contDiff.comp
    (((compL ℝ E (E × F) ℝ).flip (inl ℝ E F)).contDiff.comp h1)).neg).add
    (((compL ℝ (E × F) F ℝ).flip (snd ℝ E F)).contDiff.comp
      (((toDual ℝ F).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp hinv_cd))

end ParametricRegularity

/-! ### Gradient envelope identities on distinct real inner product spaces -/

section ParametricGradient

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Envelope identity for the parameter gradient:**
`∇_x H^*(x, v) = -∇_x H(x, p*(x, v))`, where `p*(x, v) = parametricLegendreInv H (x, v)`. -/
theorem gradient_fst_parametricFenchel {H : E × F → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧
        Dynamics.IsSuperlinear (fun p ↦ H (x, p)))
    (x : E) (v : F) :
    gradient (fun q ↦ parametricFenchel H (q, v)) x =
      -gradient (fun q ↦ H (q, parametricLegendreInv H (x, v))) x := by
  apply (toDual ℝ E).injective
  rw [map_neg, toDual_gradient, toDual_gradient]
  have hfd := hasFDerivAt_parametricFenchel hH_cd hH_fib (x, v)
  rw [TauCeti.fderiv_slice_left hfd.differentiableAt, hfd.fderiv]
  ext δx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coprod_apply, neg_apply, map_zero, add_zero]

/-- **Coupled Legendre–envelope gradient identities:** if `∇_p H(x, p) = v`, then
`∇_x H(x, p) = -∇_x H^*(x, v)` and `∇_v H^*(x, v) = p`. -/
theorem gradient_fst_eq_neg_parametricFenchel_of_gradient_snd {H : E × F → ℝ}
    (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧
        Dynamics.IsSuperlinear (fun p ↦ H (x, p)))
    {x : E} {p v : F} (hpv : gradient (fun q ↦ H (x, q)) p = v) :
    gradient (fun q ↦ H (q, p)) x = -gradient (fun q ↦ parametricFenchel H (q, v)) x ∧
      gradient (fun w ↦ parametricFenchel H (x, w)) v = p := by
  have hinv : parametricLegendreInv H (x, v) = p := by
    rw [parametricLegendreInv_apply]
    exact (Dynamics.legendreInv_eq_iff (hH_fib x).1 (hH_fib x).2).mpr hpv
  refine ⟨?_, ?_⟩
  · have hfst := gradient_fst_parametricFenchel hH_cd hH_fib x v
    rw [hinv] at hfst
    rw [hfst, neg_neg]
  · rw [gradient_snd_parametricFenchel (hH_fib x).1 (hH_fib x).2 v, hinv]

end ParametricGradient

/-! ### Distinct-space positive witness and sharpness counterexample -/

section Witnesses

private lemma gradient_half_norm_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (c : ℝ) (p : G) :
    gradient (fun q : G ↦ c + (1 / 2 : ℝ) * ‖q‖ ^ 2) p = p := by
  have hfd : HasFDerivAt (fun q : G ↦ c + (1 / 2 : ℝ) * ‖q‖ ^ 2) (toDual ℝ G p) p := by
    refine ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (1 / 2 : ℝ)).const_add c
      |>.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply, smul_eq_mul]
    ring
  simpa using hfd.hasGradientAt.gradient

/-- **Distinct-space positive witness:** on `E = EuclideanSpace ℝ (Fin 2)` and
`F = EuclideanSpace ℝ (Fin 3)`, the quadratic saddle function
`H(x, p) = -(1 / 2) ‖x‖² + (1 / 2) ‖p‖²` satisfies all hypotheses of the parametric envelope
theorem, has Legendre inverse `parametricLegendreInv H (x, v) = v`, explicit Fenchel conjugate
`H^*(x, v) = (1 / 2) ‖x‖² + (1 / 2) ‖v‖²`, and obeys both gradient envelope identities. -/
theorem parametricFenchel_quad_fin2_fin3
    (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)) :
    let H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun xp ↦ -(1 / 2 : ℝ) * ‖xp.1‖ ^ 2 + (1 / 2 : ℝ) * ‖xp.2‖ ^ 2
    parametricFenchel H (x, v) = (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ∧
      parametricLegendreInv H (x, v) = v ∧
      gradient (fun q ↦ parametricFenchel H (q, v)) x =
        -gradient (fun q ↦ H (q, parametricLegendreInv H (x, v))) x ∧
      gradient (fun w ↦ parametricFenchel H (x, w)) v = parametricLegendreInv H (x, v) := by
  intro H
  have hH_cd : ContDiff ℝ 2 H :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))
  have hH_fib : ∀ q : EuclideanSpace ℝ (Fin 2),
      Dynamics.IsLocallyUniformlyConvex (fun p ↦ H (q, p)) ∧
        Dynamics.IsSuperlinear (fun p ↦ H (q, p)) := by
    intro q
    have hcd_q : ContDiff ℝ 2 (fun p ↦ H (q, p)) :=
      hH_cd.comp (contDiff_const.prodMk contDiff_id)
    have hmono : ∀ p₁ p₂ : EuclideanSpace ℝ (Fin 3),
        (1 : ℝ) * ‖p₁ - p₂‖ ^ 2 ≤
          ⟪gradient (fun p ↦ H (q, p)) p₁ - gradient (fun p ↦ H (q, p)) p₂, p₁ - p₂⟫_ℝ := by
      intro p₁ p₂
      dsimp only [H]
      rw [gradient_half_norm_sq, gradient_half_norm_sq, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨isLocallyUniformlyConvex_of_strongMono_gradient hcd_q one_pos hmono,
      isSuperlinear_of_strongMono_gradient (hcd_q.differentiable (by norm_num)) one_pos hmono⟩
  have hinv : parametricLegendreInv H (x, v) = v := by
    rw [parametricLegendreInv_apply]
    exact (Dynamics.legendreInv_eq_iff (hH_fib x).1 (hH_fib x).2).mpr
      (gradient_half_norm_sq (-(1 / 2 : ℝ) * ‖x‖ ^ 2) v)
  refine ⟨?_, hinv, gradient_fst_parametricFenchel hH_cd hH_fib x v,
    gradient_snd_parametricFenchel (hH_fib x).1 (hH_fib x).2 v⟩
  rw [parametricFenchel_eq_inner_sub (hH_fib x).1 (hH_fib x).2 v, hinv, real_inner_self_eq_norm_sq]
  dsimp only [H]
  ring

/-- **Sharpness counterexample (failure of superlinearity):** `Real.exp` on `ℝ` is not
superlinear because it decays along negative rays. -/
theorem not_isSuperlinear_exp : ¬ Dynamics.IsSuperlinear Real.exp := by
  intro hsup
  rw [Dynamics.isSuperlinear_iff] at hsup
  obtain ⟨R, hR, htail⟩ := hsup 1
  set p : ℝ := -max R 1
  have hmax : 1 ≤ max R 1 := le_max_right R 1
  have hnorm : ‖p‖ = max R 1 := by
    simp only [p, Real.norm_eq_abs, abs_neg, abs_of_nonneg (le_trans zero_le_one hmax)]
  have hle := htail p (by rw [hnorm]; exact le_max_left R 1)
  rw [hnorm, one_mul] at hle
  have hexp : Real.exp p < 1 := by
    have hp_neg : p < 0 := by linarith
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hp_neg
  linarith

/-- **Sharpness counterexample (unbounded Fenchel range):** for `Real.exp` on `ℝ` at `v = -1`,
the range of `p ↦ p * (-1) - Real.exp p` is not bounded above. -/
theorem not_bddAbove_fenchelRange_exp_neg_one :
    ¬ BddAbove (Set.range fun p : ℝ ↦ p * (-1 : ℝ) - Real.exp p) := by
  rintro ⟨B, hB⟩
  set p : ℝ := -(max B 0 + 2)
  have hp_neg : p < 0 := by linarith [le_max_right B 0]
  have hexp : Real.exp p < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hp_neg
  have hle : p * (-1 : ℝ) - Real.exp p ≤ B := hB ⟨p, rfl⟩
  linarith [le_max_left B 0]

/-- **Combined sharpness witness:** `Real.exp : ℝ → ℝ` is `C²`, globally strictly convex, and even
locally uniformly convex, yet it fails `Dynamics.IsSuperlinear` and its Fenchel objective at
`v = -1` is unbounded above. -/
theorem exp_strictConvexOn_not_superlinear_and_not_bddAbove :
    ContDiff ℝ 2 Real.exp ∧
      StrictConvexOn ℝ Set.univ Real.exp ∧
      Dynamics.IsLocallyUniformlyConvex Real.exp ∧
      ¬ Dynamics.IsSuperlinear Real.exp ∧
      ¬ BddAbove (Set.range fun p : ℝ ↦ p * (-1 : ℝ) - Real.exp p) := by
  have hgrad : gradient Real.exp = Real.exp := by
    ext p
    have hfd : HasFDerivAt Real.exp (toDual ℝ ℝ (Real.exp p)) p := by
      refine (Real.hasDerivAt_exp p).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [toSpanSingleton_apply, smul_eq_mul, toDual_apply_apply, Real.inner_apply, mul_comm]
    simpa using hfd.hasGradientAt.gradient
  have hluc : Dynamics.IsLocallyUniformlyConvex Real.exp := by
    rw [Dynamics.isLocallyUniformlyConvex_iff]
    refine ⟨Real.contDiff_exp, fun R _ ↦ ⟨Real.exp (-R), Real.exp_pos (-R), fun p h hp ↦ ?_⟩⟩
    rw [← Dynamics.inner_fderiv_gradient_eq_iteratedFDeriv Real.contDiff_exp p h h, hgrad]
    have hfderiv : fderiv ℝ Real.exp p h = h * Real.exp p := by
      rw [(Real.hasDerivAt_exp p).hasFDerivAt.fderiv]
      simp only [toSpanSingleton_apply, smul_eq_mul]
    rw [hfderiv, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    have hp_ge : -R ≤ p := by
      rw [Real.norm_eq_abs] at hp
      linarith [neg_abs_le p]
    have hexp_le : Real.exp (-R) ≤ Real.exp p := Real.exp_le_exp.mpr hp_ge
    nlinarith [sq_nonneg h]
  exact ⟨Real.contDiff_exp, strictConvexOn_exp, hluc, not_isSuperlinear_exp,
    not_bddAbove_fenchelRange_exp_neg_one⟩

end Witnesses

end Convex
