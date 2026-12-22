/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesHalfSpace
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Sobolev Calculus, Half-Space IBP, and Algebraic Flux Inversion for Flattened Stokes

This module provides the Sobolev calculus, tangential integration by parts, componentwise weak
Stokes test reductions, and algebraic flux-pressure inversion used in higher-order half-space
Stokes regularity.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real Topology ContDiff Distributions
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap LineDeriv

namespace TauCeti.PDE

/-! ### Section 1: Sobolev, Leibniz, and Tangential Integration-by-Parts Helpers -/

section SobolevHelpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F}

/-- Pointwise a.e. additivity of `Wkp.value`. -/
theorem wkp_value_add_ae (m : ℕ) (u v : Wkp (volume : Measure F) Ω 2 m) :
    (Wkp.value m (u + v) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => Wkp.value m u x + Wkp.value m v x := by
  rw [Wkp.value_add]
  exact Lp.coeFn_add (Wkp.value m u) (Wkp.value m v)

/-- Pointwise a.e. subtraction for `Wkp.value`. -/
theorem wkp_value_sub_ae (m : ℕ) (u v : Wkp (volume : Measure F) Ω 2 m) :
    (Wkp.value m (u - v) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => Wkp.value m u x - Wkp.value m v x := by
  rw [← Wkp.valueL_apply, ContinuousLinearMap.map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  exact Lp.coeFn_sub (Wkp.value m u) (Wkp.value m v)

/-- Pointwise a.e. scalar multiplication for `Wkp.value`. -/
theorem wkp_value_smul_ae (m : ℕ) (c : ℝ) (u : Wkp (volume : Measure F) Ω 2 m) :
    (Wkp.value m (c • u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => c * Wkp.value m u x := by
  rw [Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (Wkp.value m u)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

/-- Pointwise a.e. negation for `Wkp.value`. -/
theorem wkp_value_neg_ae (m : ℕ) (u : Wkp (volume : Measure F) Ω 2 m) :
    (Wkp.value m (-u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => -(Wkp.value m u x) := by
  rw [← Wkp.valueL_apply, ContinuousLinearMap.map_neg, Wkp.valueL_apply]
  exact Lp.coeFn_neg (Wkp.value m u)

/-- Pointwise a.e. vanishing of `W1p.gradient 0`. -/
theorem w1p_gradient_zero_ae :
    (W1p.gradient (0 : W1p (volume : Measure F) Ω 2) : F → F) =ᵐ[volume.restrict (Ω : Set F)]
      fun _ => 0 := by
  rw [map_zero]
  exact Lp.coeFn_zero F 2 (volume.restrict (Ω : Set F))

/-- The graph norm on `W^{m+1,2}(Ω)` dominates the `W^{1,2}(Ω)` norm of its first-order part. -/
theorem norm_firstOrder_le : ∀ (m : ℕ) (u : Wkp (volume : Measure F) Ω 2 (m + 1)),
    ‖Wkp.firstOrder m u‖ ≤ ‖u‖
  | 0, _ => by rw [Wkp.firstOrder_zero] ; exact le_rfl
  | m + 1, u => by
      rw [Wkp.firstOrder_succ]
      exact (norm_firstOrder_le m (Wkp.lowerOrder (m + 1) u)).trans (Wkp.norm_lowerOrder_le _ u)

/-- The `L²` value of `wkpLineDerivL m v u` agrees a.e. with `⟪∇(Wkp.firstOrder m u), v⟫`. -/
theorem value_wkpLineDerivL_eq_inner_gradient (m : ℕ) (v : F)
    (u : Wkp (volume : Measure F) Ω 2 (m + 1)) :
    (Wkp.value m (wkpLineDerivL (Ω := Ω) m v u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => ⟪W1p.gradient (Wkp.firstOrder m u) x, v⟫_ℝ := by
  have h1 : HasWeakLineDerivOn volume Ω (Wkp.value (m + 1) u : F → ℝ)
      (Wkp.value m (wkpLineDerivL (Ω := Ω) m v u) : F → ℝ) v :=
    hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) m v u
  have h2 : HasWeakLineDerivOn volume Ω (W1p.value (Wkp.firstOrder m u) : F → ℝ)
      (fun x => ⟪W1p.gradient (Wkp.firstOrder m u) x, v⟫_ℝ) v := by
    simpa only [innerSL_apply_apply] using
      (W1p.hasWeakFDerivOn (Wkp.firstOrder m u)).hasWeakLineDerivOn v
  rw [Wkp.value_firstOrder m u] at h2
  exact h1.ae_eq h2

/-- Product rule for `wkpLineDerivL` and `wkpBoundedSMulL`. -/
theorem wkpLineDerivL_wkpBoundedSMulL (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff (m + 1) ψ)
    (v : F) (u : Wkp (volume : Measure F) Ω 2 (m + 1)) :
    wkpLineDerivL (Ω := Ω) m v (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) =
      wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) (wkpLineDerivL (Ω := Ω) m v u) +
      wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u) := by
  symm
  refine eq_wkpLineDerivL_of_hasWeakLineDerivOn ?_
  have hleib := (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) m v u).contDiffOn_smul_of_ne_zero
    hψ.contDiff.contDiffOn (by simp)
  have hlhs : (fun x => ψ x • (Wkp.value (m + 1) u : F → ℝ) x) =ᵐ[volume.restrict (Ω : Set F)]
      (Wkp.value (m + 1) (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) : F → ℝ) :=
    (value_wkpBoundedSMulL_ae (Ω := Ω) (m + 1) hψ u).symm.mono fun x hx => by
      simpa only [smul_eq_mul] using hx
  have hrhs : (fun x => ψ x • (Wkp.value m (wkpLineDerivL (Ω := Ω) m v u) : F → ℝ) x +
        fderiv ℝ ψ x v • (Wkp.value (m + 1) u : F → ℝ) x) =ᵐ[volume.restrict (Ω : Set F)]
      (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m))
          (wkpLineDerivL (Ω := Ω) m v u) +
        wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u)) : F → ℝ) := by
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add
        (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m))
          (wkpLineDerivL (Ω := Ω) m v u)))
        (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u))),
      value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.of_le (Nat.le_succ m))
        (wkpLineDerivL (Ω := Ω) m v u),
      value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.deriv v) (Wkp.lowerOrder m u)] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Wkp.value_succ]
    simp only [smul_eq_mul]
  exact (hleib.congr_ae hlhs).congr_ae_deriv hrhs

/-- Weak directional Leibniz rule for `wkpBoundedSMulL` on `W^{m,2}(Ω)`. -/
theorem hasWeakLineDerivOn_wkpBoundedSMulL {m : ℕ} {ψ : F → ℝ} (hψ : IsBoundedContDiff (m + 1) ψ)
    {v : F} {u du : Wkp (volume : Measure F) Ω 2 m}
    (hu : HasWeakLineDerivOn volume Ω (Wkp.value m u : F → ℝ) (Wkp.value m du : F → ℝ) v) :
    HasWeakLineDerivOn volume Ω
      (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) u) : F → ℝ)
      (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) du +
        wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) u) : F → ℝ) v := by
  have hleib := hu.contDiffOn_smul_of_ne_zero hψ.contDiff.contDiffOn (by simp)
  have hlhs : (fun x => ψ x • (Wkp.value m u : F → ℝ) x) =ᵐ[volume.restrict (Ω : Set F)]
      (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) u) : F → ℝ) :=
    (value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) u).symm.mono fun x hx => by
      simpa only [smul_eq_mul] using hx
  have hrhs : (fun x => ψ x • (Wkp.value m du : F → ℝ) x +
        fderiv ℝ ψ x v • (Wkp.value m u : F → ℝ) x) =ᵐ[volume.restrict (Ω : Set F)]
      (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) du +
        wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) u) : F → ℝ) := by
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add
        (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) du))
        (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m (hψ.deriv v) u)),
      value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) du,
      value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.deriv v) u] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]
    simp only [smul_eq_mul]
  exact (hleib.congr_ae hlhs).congr_ae_deriv hrhs

/-- Symmetry of mixed weak directional derivatives on `W^{m+2,2}(Ω)`. -/
theorem wkpLineDerivL_comm (m : ℕ) (v w : F) (u : Wkp (volume : Measure F) Ω 2 (m + 2)) :
    wkpLineDerivL (Ω := Ω) m v (wkpLineDerivL (Ω := Ω) (m + 1) w u) =
      wkpLineDerivL (Ω := Ω) m w (wkpLineDerivL (Ω := Ω) (m + 1) v u) := by
  refine Wkp.ext m (Lp.ext ?_)
  have hw_ae := value_wkpLineDerivL_eq_inner_gradient (m + 1) w u
  have hv_ae := value_wkpLineDerivL_eq_inner_gradient (m + 1) v u
  have h1 : HasWeakLineDerivOn volume Ω
      (fun x => ⟪W1p.gradient (Wkp.firstOrder (m + 1) u) x, w⟫_ℝ)
      (Wkp.value m (wkpLineDerivL (Ω := Ω) m v (wkpLineDerivL (Ω := Ω) (m + 1) w u)) : F → ℝ) v :=
    (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) m v (wkpLineDerivL (Ω := Ω) (m + 1) w u)).congr_ae
      hw_ae
  have h2 := W1p.hasWeakLineDerivOn_inner_gradient_comm h1
  have h3 : HasWeakLineDerivOn volume Ω
      (fun x => ⟪W1p.gradient (Wkp.firstOrder (m + 1) u) x, v⟫_ℝ)
      (Wkp.value m (wkpLineDerivL (Ω := Ω) m w (wkpLineDerivL (Ω := Ω) (m + 1) v u)) : F → ℝ) w :=
    (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) m w (wkpLineDerivL (Ω := Ω) (m + 1) v u)).congr_ae
      hv_ae
  exact h2.ae_eq h3

/-- Commutator form of `W1p.hasWeakLineDerivOn_inner_gradient_comm` for `W^{m+1,2}(Ω)` functions
with a known weak directional derivative in `W^{m+1,2}(Ω)`. -/
theorem hasWeakLineDerivOn_wkpLineDerivL_of_hasWeakLineDerivOn {m : ℕ} {v w : F}
    {u du : Wkp (volume : Measure F) Ω 2 (m + 1)}
    (hdu : HasWeakLineDerivOn volume Ω (Wkp.value (m + 1) u : F → ℝ)
      (Wkp.value (m + 1) du : F → ℝ) w) :
    HasWeakLineDerivOn volume Ω
      (Wkp.value m (wkpLineDerivL (Ω := Ω) m v u) : F → ℝ)
      (Wkp.value m (wkpLineDerivL (Ω := Ω) m v du) : F → ℝ) w := by
  have hw_ae : (Wkp.value (m + 1) du : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => ⟪W1p.gradient (Wkp.firstOrder m u) x, w⟫_ℝ := by
    have hgrad : HasWeakLineDerivOn volume Ω (Wkp.value (m + 1) u : F → ℝ)
        (fun x => ⟪W1p.gradient (Wkp.firstOrder m u) x, w⟫_ℝ) w := by
      rw [← Wkp.value_firstOrder m u]
      simpa only [innerSL_apply_apply] using
        (W1p.hasWeakFDerivOn (Wkp.firstOrder m u)).hasWeakLineDerivOn w
    exact hdu.ae_eq hgrad
  have h1 : HasWeakLineDerivOn volume Ω
      (fun x => ⟪W1p.gradient (Wkp.firstOrder m u) x, w⟫_ℝ)
      (Wkp.value m (wkpLineDerivL (Ω := Ω) m v du) : F → ℝ) v :=
    (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) m v du).congr_ae hw_ae
  have h2 := W1p.hasWeakLineDerivOn_inner_gradient_comm h1
  exact h2.congr_ae (value_wkpLineDerivL_eq_inner_gradient m v u).symm

end SobolevHelpers

section HalfSpaceIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Coordinate expansion of `⟪shearGrad v g, shearGrad v h⟫_ℝ` in an orthonormal basis `b`. -/
theorem inner_shearGrad_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (g h : WithLp 2 (ℝ × E)) :
    ⟪shearGrad v g, shearGrad v h⟫_ℝ =
      ((1 + ‖v‖ ^ 2) * g.fst - ∑ β : ι, ⟪v, b β⟫_ℝ * ⟪g.snd, b β⟫_ℝ) * h.fst +
      ∑ β : ι, (⟪g.snd, b β⟫_ℝ - ⟪v, b β⟫_ℝ * g.fst) * ⟪h.snd, b β⟫_ℝ := by
  have hv_sq : ∑ β : ι, ⟪v, b β⟫_ℝ * ⟪v, b β⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← b.sum_sq_inner_right v]
    exact Finset.sum_congr rfl fun β _ => by rw [sq, real_inner_comm]
  have hgv : ∑ β : ι, ⟪v, b β⟫_ℝ * ⟪g.snd, b β⟫_ℝ = ⟪g.snd, v⟫_ℝ := by
    rw [← b.sum_inner_mul_inner g.snd v]
    exact Finset.sum_congr rfl fun β _ => by rw [real_inner_comm (b β) v]; ring
  have hgh : ∑ β : ι, ⟪g.snd, b β⟫_ℝ * ⟪h.snd, b β⟫_ℝ = ⟪g.snd, h.snd⟫_ℝ := by
    rw [← b.sum_inner_mul_inner g.snd h.snd]
    exact Finset.sum_congr rfl fun β _ => by rw [real_inner_comm (b β) h.snd]
  have hhv : ∑ β : ι, ⟪v, b β⟫_ℝ * ⟪h.snd, b β⟫_ℝ = ⟪v, h.snd⟫_ℝ := by
    rw [← b.sum_inner_mul_inner v h.snd]
    exact Finset.sum_congr rfl fun β _ => by rw [real_inner_comm (b β) h.snd]
  have hsum : ∑ β : ι, (⟪g.snd, b β⟫_ℝ - ⟪v, b β⟫_ℝ * g.fst) * ⟪h.snd, b β⟫_ℝ =
      ⟪g.snd, h.snd⟫_ℝ - g.fst * ⟪v, h.snd⟫_ℝ := by
    calc ∑ β : ι, (⟪g.snd, b β⟫_ℝ - ⟪v, b β⟫_ℝ * g.fst) * ⟪h.snd, b β⟫_ℝ
        = ∑ β : ι, (⟪g.snd, b β⟫_ℝ * ⟪h.snd, b β⟫_ℝ -
            g.fst * (⟪v, b β⟫_ℝ * ⟪h.snd, b β⟫_ℝ)) :=
          Finset.sum_congr rfl fun β _ => by ring
      _ = (∑ β : ι, ⟪g.snd, b β⟫_ℝ * ⟪h.snd, b β⟫_ℝ) -
          g.fst * ∑ β : ι, ⟪v, b β⟫_ℝ * ⟪h.snd, b β⟫_ℝ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = ⟪g.snd, h.snd⟫_ℝ - g.fst * ⟪v, h.snd⟫_ℝ := by rw [hgh, hhv]
  rw [WithLp.prod_inner_apply]
  change ⟪(shearGrad v g).fst, (shearGrad v h).fst⟫_ℝ +
    ⟪(shearGrad v g).snd, (shearGrad v h).snd⟫_ℝ = _
  rw [fst_shearGrad, snd_shearGrad, fst_shearGrad, snd_shearGrad,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hgv, hsum]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Tangential integration by parts on `H = normalHalfSpace 0` for any `L²` pair `(f, g)` with
`HasWeakLineDerivOn volume H f g (0, τ)` against a smooth compactly supported function on `ℝ × E`.
Because the normal component of `(0, τ)` vanishes, no boundary term arises. -/
theorem setIntegral_tangential_ibp_of_hasWeakLineDerivOn (τ : E)
    (f g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (hfg : HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (f : WithLp 2 (ℝ × E) → ℝ) (g : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), τ)))
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x in normalHalfSpace (E := E) 0,
      (fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), τ)) * f x + χ x * g x) = 0 := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let eτ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  have hχ_mem : MemLp χ 2 μH :=
    (hχ.continuous.memLp_of_hasCompactSupport hχc).restrict (H : Set (WithLp 2 (ℝ × E)))
  have hdχ_cont : Continuous (fun x => fderiv ℝ χ x eτ) :=
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdχ_supp : HasCompactSupport (fun x => fderiv ℝ χ x eτ) :=
    (hχc.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℝ eτ))
  have hdχ_mem : MemLp (fun x => fderiv ℝ χ x eτ) 2 μH :=
    (hdχ_cont.memLp_of_hasCompactSupport hdχ_supp).restrict (H : Set (WithLp 2 (ℝ × E)))
  let integrand : WithLp 2 (ℝ × E) → ℝ := fun x => fderiv ℝ χ x eτ * f x + χ x * g x
  have hint_H : Integrable integrand μH :=
    (hdχ_mem.integrable_mul (Lp.memLp f)).add (hχ_mem.integrable_mul (Lp.memLp g))
  let Ffun : WithLp 2 (ℝ × E) → ℝ := (H : Set (WithLp 2 (ℝ × E))).indicator integrand
  have hF_int : Integrable Ffun volume :=
    (integrable_indicator_iff H.isOpen.measurableSet).2 hint_H
  have hF0 : ∀ x ∉ H, Ffun x = 0 := fun x hx => indicator_of_notMem hx integrand
  have hterm_zero : ∀ n : ℕ, ∫ x, normalCutoff (E := E) 0 ((n : ℝ) + 1) x * Ffun x = 0 := by
    intro n
    let η : WithLp 2 (ℝ × E) → ℝ := normalCutoff (E := E) 0 ((n : ℝ) + 1)
    have hη : ContDiff ℝ ∞ η := contDiff_normalCutoff 0 ((n : ℝ) + 1)
    have hψ_cd : ContDiff ℝ ∞ (fun x => η x * χ x) := hη.mul hχ
    have hψ_supp : HasCompactSupport (fun x => η x * χ x) := hχc.mul_left
    have hψ_sub : tsupport (fun x => η x * χ x) ⊆ (H : Set (WithLp 2 (ℝ × E))) :=
      (tsupport_mul_subset_left (f := η) (g := χ)).trans
        (tsupport_normalCutoff_subset 0 (by positivity))
    let Φ : 𝓓(H, ℝ) := ⟨fun x => η x * χ x, hψ_cd, hψ_supp, hψ_sub⟩
    have hibp := hfg.integral_lineDeriv_smul_eq_neg_integral_smul Φ
    have hdΦ : ∀ x, lineDeriv ℝ (Φ : WithLp 2 (ℝ × E) → ℝ) x eτ = η x * fderiv ℝ χ x eτ := by
      intro x
      have h1 := (hasFDerivAt_normalCutoff (E := E) 0 ((n : ℝ) + 1) x).mul
        ((hχ.differentiable (by simp) x).hasFDerivAt)
      change lineDeriv ℝ (normalCutoff (E := E) 0 ((n : ℝ) + 1) * χ) x eτ = _
      rw [h1.differentiableAt.lineDeriv_eq_fderiv, h1.fderiv]
      simp [η, eτ]
    have h1_int : Integrable (fun x => η x * (H : Set (WithLp 2 (ℝ × E))).indicator
        (fun y => fderiv ℝ χ y eτ * f y) x) volume := by
      have hsub : Integrable ((H : Set (WithLp 2 (ℝ × E))).indicator
          (fun y => fderiv ℝ χ y eτ * f y)) volume :=
        (integrable_indicator_iff H.isOpen.measurableSet).2 (hdχ_mem.integrable_mul (Lp.memLp f))
      refine (hsub.norm.const_mul 1).mono' (hη.continuous.aestronglyMeasurable.mul hsub.1)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (normalCutoff_nonneg 0 _ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (normalCutoff_le_one 0 _ x)
    have h2_int : Integrable (fun x => η x * (H : Set (WithLp 2 (ℝ × E))).indicator
        (fun y => χ y * g y) x) volume := by
      have hsub : Integrable ((H : Set (WithLp 2 (ℝ × E))).indicator
          (fun y => χ y * g y)) volume :=
        (integrable_indicator_iff H.isOpen.measurableSet).2 (hχ_mem.integrable_mul (Lp.memLp g))
      refine (hsub.norm.const_mul 1).mono' (hη.continuous.aestronglyMeasurable.mul hsub.1)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (normalCutoff_nonneg 0 _ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (normalCutoff_le_one 0 _ x)
    have hsplit : ∫ x, η x * Ffun x =
        (∫ x, η x * (H : Set (WithLp 2 (ℝ × E))).indicator
          (fun y => fderiv ℝ χ y eτ * f y) x) +
        (∫ x, η x * (H : Set (WithLp 2 (ℝ × E))).indicator (fun y => χ y * g y) x) := by
      rw [← integral_add h1_int h2_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ (H : Set (WithLp 2 (ℝ × E)))
      · simp [Ffun, integrand, indicator_of_mem hx, mul_add]
      · simp [Ffun, indicator_of_notMem hx]
    have hA : ∫ x, η x * (H : Set (WithLp 2 (ℝ × E))).indicator
        (fun y => fderiv ℝ χ y eτ * f y) x =
        ∫ x, lineDeriv ℝ (Φ : WithLp 2 (ℝ × E) → ℝ) x eτ • f x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [hdΦ x, smul_eq_mul]
      by_cases hx : x ∈ (H : Set (WithLp 2 (ℝ × E)))
      · simp [indicator_of_mem hx, mul_assoc]
      · have hη0 : η x = 0 := by
          have : x ∉ tsupport η := fun hm => hx (tsupport_normalCutoff_subset 0 (by positivity) hm)
          exact image_eq_zero_of_notMem_tsupport this
        simp [indicator_of_notMem hx, hη0]
    have hB : ∫ x, η x * (H : Set (WithLp 2 (ℝ × E))).indicator (fun y => χ y * g y) x =
        ∫ x, (Φ : WithLp 2 (ℝ × E) → ℝ) x • g x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change η x * _ = (η x * χ x) * g x
      by_cases hx : x ∈ (H : Set (WithLp 2 (ℝ × E)))
      · simp [indicator_of_mem hx, mul_assoc]
      · have hη0 : η x = 0 := by
          have : x ∉ tsupport η := fun hm => hx (tsupport_normalCutoff_subset 0 (by positivity) hm)
          exact image_eq_zero_of_notMem_tsupport this
        simp [indicator_of_notMem hx, hη0]
    rw [hsplit, hA, hB, hibp, neg_add_cancel]
  have hlim := tendsto_integral_normalCutoff_mul hF_int hF0
  have hzero : Tendsto (fun n : ℕ => ∫ x, normalCutoff (E := E) 0 ((n : ℝ) + 1) x * Ffun x)
      atTop (𝓝 0) := by
    simpa only [hterm_zero] using tendsto_const_nhds
  have hEq := tendsto_nhds_unique hlim hzero
  simpa only [Ffun, integral_indicator H.isOpen.measurableSet] using hEq

/-- Tangential integration by parts on the boundary hyperplane `{0} × E` for the half-space trace
of a `W^{1,2}(H)` function with a tangential weak derivative in `W^{1,2}(H)`. -/
theorem setIntegral_halfSpaceTrace_tangential_ibp (τ : E)
    (G dG : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hG : HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (W1p.value G : WithLp 2 (ℝ × E) → ℝ)
      (W1p.value dG : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), τ)))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G y *
        (LineDeriv.lineDerivOp (WithLp.toLp 2 ((0 : ℝ), τ)) φ) (WithLp.toLp 2 ((0 : ℝ), y)) =
      -(∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 dG y *
        φ (WithLp.toLp 2 ((0 : ℝ), y))) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let eτ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  let φ_t : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := LineDeriv.lineDerivOp e₀ φ
  let φ_τ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := LineDeriv.lineDerivOp eτ φ
  have h1 := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) ENNReal.ofNat_ne_top 0 dG (φ.contDiff.of_le (by simp)) φ.hasCompactSupport e₀
  have h2 := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) ENNReal.ofNat_ne_top 0 G (φ_τ.contDiff.of_le (by simp)) φ_τ.hasCompactSupport e₀
  have h3 := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) ENNReal.ofNat_ne_top 0 G (φ_t.contDiff.of_le (by simp)) φ_t.hasCompactSupport eτ
  have he0_fst : e₀.fst = 1 := rfl
  have heτ_fst : eτ.fst = 0 := rfl
  rw [he0_fst, one_mul] at h1 h2
  rw [heτ_fst, zero_mul, neg_zero] at h3
  have hdG_ae : (fun x => ⟪eτ, W1p.gradient G x⟫_ℝ) =ᵐ[μH]
      (W1p.value dG : WithLp 2 (ℝ × E) → ℝ) := by
    have hgrad : HasWeakLineDerivOn volume H (W1p.value G : WithLp 2 (ℝ × E) → ℝ)
        (fun x => ⟪eτ, W1p.gradient G x⟫_ℝ) eτ := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (W1p.hasWeakFDerivOn G).hasWeakLineDerivOn eτ
    exact hgrad.ae_eq hG
  have hcomm : HasWeakLineDerivOn volume H
      (fun x => ⟪W1p.gradient G x, e₀⟫_ℝ)
      (fun x => ⟪W1p.gradient dG x, e₀⟫_ℝ) eτ := by
    have hgrad_dG : HasWeakLineDerivOn volume H (W1p.value dG : WithLp 2 (ℝ × E) → ℝ)
        (fun x => ⟪W1p.gradient dG x, e₀⟫_ℝ) e₀ := by
      simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn dG).hasWeakLineDerivOn e₀
    have hae_rev : (W1p.value dG : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH]
        fun x => ⟪W1p.gradient G x, eτ⟫_ℝ :=
      hdG_ae.symm.mono fun x hx => by simpa only [real_inner_comm] using hx
    exact W1p.hasWeakLineDerivOn_inner_gradient_comm (hgrad_dG.congr_ae hae_rev)
  have hf_mem : MemLp (fun x => ⟪W1p.gradient G x, e₀⟫_ℝ) 2 μH :=
    ((innerSL ℝ e₀).comp_memLp (W1p.gradient G)).ae_eq
      (Eventually.of_forall fun x => (real_inner_comm e₀ (W1p.gradient G x)).symm)
  have hg_mem : MemLp (fun x => ⟪W1p.gradient dG x, e₀⟫_ℝ) 2 μH :=
    ((innerSL ℝ e₀).comp_memLp (W1p.gradient dG)).ae_eq
      (Eventually.of_forall fun x => (real_inner_comm e₀ (W1p.gradient dG x)).symm)
  have h4 := setIntegral_tangential_ibp_of_hasWeakLineDerivOn τ (hf_mem.toLp _) (hg_mem.toLp _)
    ((hcomm.congr_ae (hf_mem.coeFn_toLp).symm).congr_ae_deriv (hg_mem.coeFn_toLp).symm)
    φ.contDiff φ.hasCompactSupport
  have h4' : ∫ x in H, (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x eτ * ⟪e₀, W1p.gradient G x⟫_ℝ +
      φ x * ⟪e₀, W1p.gradient dG x⟫_ℝ) = 0 := by
    refine (integral_congr_ae ?_).trans h4
    filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, real_inner_comm e₀, real_inner_comm e₀]
  have h3' : ∫ x in H, (fderiv ℝ (φ_t : WithLp 2 (ℝ × E) → ℝ) x eτ * W1p.value G x +
      φ_t x * W1p.value dG x) = 0 := by
    refine (integral_congr_ae ?_).trans h3
    filter_upwards [hdG_ae] with x hx
    rw [← hx]
  have h_int_mem : ∀ ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      MemLp (ψ : WithLp 2 (ℝ × E) → ℝ) 2 μH := fun ψ =>
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).restrict _
  have hsum_eq :
      (∫ x in H, (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀ * W1p.value dG x +
        φ x * ⟪e₀, W1p.gradient dG x⟫_ℝ)) +
      (∫ x in H, (fderiv ℝ (φ_τ : WithLp 2 (ℝ × E) → ℝ) x e₀ * W1p.value G x +
        φ_τ x * ⟪e₀, W1p.gradient G x⟫_ℝ)) =
      (∫ x in H, (fderiv ℝ (φ_t : WithLp 2 (ℝ × E) → ℝ) x eτ * W1p.value G x +
        φ_t x * W1p.value dG x)) +
      (∫ x in H, (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x eτ * ⟪e₀, W1p.gradient G x⟫_ℝ +
        φ x * ⟪e₀, W1p.gradient dG x⟫_ℝ)) := by
    have hi1 : Integrable (fun x => fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀ * W1p.value dG x +
        φ x * ⟪e₀, W1p.gradient dG x⟫_ℝ) μH := by
      have hm1 : MemLp (fun x => fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀) 2 μH :=
        (h_int_mem φ_t).ae_eq
          (Eventually.of_forall fun x => TestFunction.lineDerivOp_apply_eq_fderiv φ e₀ x)
      exact (hm1.integrable_mul (Lp.memLp _)).add
        ((h_int_mem φ).integrable_mul
          (hg_mem.ae_eq (Eventually.of_forall fun x => real_inner_comm _ _)))
    have hi2 : Integrable (fun x => fderiv ℝ (φ_τ : WithLp 2 (ℝ × E) → ℝ) x e₀ * W1p.value G x +
        φ_τ x * ⟪e₀, W1p.gradient G x⟫_ℝ) μH := by
      have hm2 : MemLp (fun x => fderiv ℝ (φ_τ : WithLp 2 (ℝ × E) → ℝ) x e₀) 2 μH :=
        (h_int_mem (LineDeriv.lineDerivOp e₀ φ_τ)).ae_eq
          (Eventually.of_forall fun x => TestFunction.lineDerivOp_apply_eq_fderiv φ_τ e₀ x)
      exact (hm2.integrable_mul (Lp.memLp _)).add
        ((h_int_mem φ_τ).integrable_mul
          (hf_mem.ae_eq (Eventually.of_forall fun x => real_inner_comm _ _)))
    have hi3 : Integrable (fun x => fderiv ℝ (φ_t : WithLp 2 (ℝ × E) → ℝ) x eτ * W1p.value G x +
        φ_t x * W1p.value dG x) μH := by
      have hm3 : MemLp (fun x => fderiv ℝ (φ_t : WithLp 2 (ℝ × E) → ℝ) x eτ) 2 μH :=
        (h_int_mem (LineDeriv.lineDerivOp eτ φ_t)).ae_eq
          (Eventually.of_forall fun x => TestFunction.lineDerivOp_apply_eq_fderiv φ_t eτ x)
      exact (hm3.integrable_mul (Lp.memLp _)).add ((h_int_mem φ_t).integrable_mul (Lp.memLp _))
    have hi4 : Integrable (fun x => fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x eτ *
        ⟪e₀, W1p.gradient G x⟫_ℝ + φ x * ⟪e₀, W1p.gradient dG x⟫_ℝ) μH := by
      have hm4 : MemLp (fun x => fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x eτ) 2 μH :=
        (h_int_mem φ_τ).ae_eq
          (Eventually.of_forall fun x => TestFunction.lineDerivOp_apply_eq_fderiv φ eτ x)
      exact (hm4.integrable_mul
          (hf_mem.ae_eq (Eventually.of_forall fun x => real_inner_comm _ _))).add
        ((h_int_mem φ).integrable_mul
          (hg_mem.ae_eq (Eventually.of_forall fun x => real_inner_comm _ _)))
    rw [← integral_add hi1 hi2, ← integral_add hi3 hi4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hpt : fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀ = φ_t x :=
      (TestFunction.lineDerivOp_apply_eq_fderiv φ e₀ x).symm
    have hpτ : fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x eτ = φ_τ x :=
      (TestFunction.lineDerivOp_apply_eq_fderiv φ eτ x).symm
    have hpcomm : fderiv ℝ (φ_τ : WithLp 2 (ℝ × E) → ℝ) x e₀ =
        fderiv ℝ (φ_t : WithLp 2 (ℝ × E) → ℝ) x eτ := by
      rw [← TestFunction.lineDerivOp_apply_eq_fderiv φ_τ e₀ x,
        ← TestFunction.lineDerivOp_apply_eq_fderiv φ_t eτ x]
      exact congrFun (congrArg DFunLike.coe (TestFunction.lineDerivOp_comm φ e₀ eτ)) x
    dsimp only; rw [hpt, hpτ, hpcomm]; ring
  rw [h1, h2, h3', h4', add_zero] at hsum_eq
  linarith only [hsum_eq]

/-- Tangential weak derivatives preserve the zero-trace subspace `W^{1,2}_0(H)`. -/
theorem mem_w1p0_tangential_deriv (τ : E)
    {u du : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    (hu0 : u ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (hdu : HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (W1p.value u : WithLp 2 (ℝ × E) → ℝ)
      (W1p.value du : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), τ))) :
    du ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 := by
  rw [W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top 0] at hu0 ⊢
  refine Lp.ext ?_
  have htr_loc : LocallyIntegrable
      (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 du : E → ℝ) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  refine Filter.EventuallyEq.trans
    (ae_eq_zero_of_integral_contDiff_smul_eq_zero htr_loc fun ψ hψ hψc => ?_)
    (Lp.coeFn_zero ℝ 2 (volume : Measure E)).symm
  let bρ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ρ : ℝ → ℝ := bρ
  have hρ_cd : ContDiff ℝ ∞ ρ := bρ.contDiff
  have hρ_supp : HasCompactSupport ρ := bρ.hasCompactSupport
  have hρ0 : ρ 0 = 1 := bρ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  let φfun : WithLp 2 (ℝ × E) → ℝ := fun x => ρ x.fst * ψ x.snd
  have hφ_cd : ContDiff ℝ ∞ φfun :=
    (hρ_cd.comp (WithLp.fstL 2 ℝ ℝ E).contDiff).mul (hψ.comp (WithLp.sndL 2 ℝ ℝ E).contDiff)
  have hφ_supp : HasCompactSupport φfun := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
    have hcomp : IsCompact (tsupport ρ ×ˢ tsupport ψ) := hρ_supp.isCompact.prod hψc.isCompact
    have hsub : tsupport φfun ⊆ e ⁻¹' (tsupport ρ ×ˢ tsupport ψ) := by
      refine closure_minimal (fun x hx => ?_) (hcomp.isClosed.preimage e.continuous)
      have hne : ρ x.fst ≠ 0 ∧ ψ x.snd ≠ 0 := mul_ne_zero_iff.1 hx
      exact ⟨subset_tsupport ρ hne.1, subset_tsupport ψ hne.2⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (e.toHomeomorph.isCompact_preimage.2 hcomp) ((subset_tsupport φfun).trans hsub)
  let φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := ⟨φfun, hφ_cd, hφ_supp, subset_univ _⟩
  have hibp := setIntegral_halfSpaceTrace_tangential_ibp τ u du hdu φ
  rw [hu0] at hibp
  have hlhs0 : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 du y * φ (WithLp.toLp 2 (0, y)) =
      0 := by
    have hzero_int : ∫ y : E, (0 : Lp ℝ 2 (volume : Measure E)) y *
        (LineDeriv.lineDerivOp (WithLp.toLp 2 ((0 : ℝ), τ)) φ) (WithLp.toLp 2 (0, y)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    linarith only [hibp, hzero_int]
  have hphi_eq : ∀ y : E, φ (WithLp.toLp 2 (0, y)) = ψ y := fun y => by
    change ρ 0 * ψ y = ψ y; rw [hρ0, one_mul]
  simpa only [smul_eq_mul, mul_comm, hphi_eq] using hlhs0

/-- Pointwise a.e. vanishing of the half-space boundary trace of `0`. -/
theorem w1p_halfSpaceTrace_zero_ae :
    (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
      (0 : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) : E → ℝ) =ᵐ[
        (volume : Measure E)] fun _ => 0 := by
  rw [(W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0).map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume : Measure E)

end HalfSpaceIBP

/-! ### Section 2: Componentwise Weak Formulation and Normal-Derivative Recovery -/

section NormalRecovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma real_eq_of_zero_terms {ν A B C D E F G C' : ℝ}
    (h : ν * (A + B) - C = (D + E) + (F + G))
    (hB : B = 0) (hC : C = C') (hE : E = 0) (hG : G = 0) :
    ν * A - C' = D + F := by
  rw [hB, hC, hE, hG, add_zero, add_zero, add_zero] at h
  exact h

private lemma real_eq_of_tang_terms {ν A B C D E F G B' C' E' G' : ℝ}
    (h : ν * (A + B) - C = (D + E) + (F + G))
    (hA : A = 0) (hB : B = B') (hC : C = C')
    (hD : D = 0) (hE : E = E') (hF : F = 0) (hG : G = G') :
    ν * B' - C' = E' + G' := by
  rw [hA, hB, hC, hD, hE, hF, hG, zero_add, zero_add, zero_add] at h
  exact h

private lemma integral_halfSpaceTrace_mul_zero
    (G : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G y *
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
        (0 : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) y = 0 :=
  integral_eq_zero_of_ae (w1p_halfSpaceTrace_zero_ae.mono fun y hy => by
    dsimp only [Pi.zero_apply]
    rw [hy, mul_zero])

/-- Testing `IsWeakFlattenedStokes` with `(v, 0)` isolates the normal momentum equation. -/
theorem isWeakFlattenedStokes_comp_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {ν : ℝ} {isDirichlet : Bool}
    {f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    (hsol : IsWeakFlattenedStokes b a ν isDirichlet f₀ f' g G₀ G' u₀ u' p)
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv : isDirichlet = true → v ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    ν * (∫ x in normalHalfSpace (E := E) 0,
          ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
           shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ) -
      ∫ x in normalHalfSpace (E := E) 0, p x * (W1p.gradient v x).fst =
    (∫ x in normalHalfSpace (E := E) 0, f₀ x * W1p.value v x) +
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G₀ y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y := by
  have hweq := ((isWeakFlattenedStokes_iff ..).mp hsol).2.1 v (fun _ => 0)
    fun hD => ⟨hv hD, fun _ => (w1p0Submodule volume (normalHalfSpace (E := E) 0) 2).zero_mem⟩
  refine real_eq_of_zero_terms hweq ?_ ?_ ?_ ?_
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae
      (w1p_gradient_zero_ae.mono fun x hx => by
        dsimp only [Pi.zero_apply]; rw [hx, shearGrad_zero_right, inner_zero_right])
  · exact integral_congr_ae (w1p_gradient_zero_ae.mono fun x hx => by
      dsimp only [Pi.zero_apply] at hx ⊢; simp_rw [hx]; simp [shearDiv_def])
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae
      (W1p.value_zero_ae.mono fun x hx => by
        dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, mul_zero])
  · exact Finset.sum_eq_zero fun i _ => integral_halfSpaceTrace_mul_zero (G' i)

/-- Testing `IsWeakFlattenedStokes` with `(0, Pi.single i v)` isolates the `i`-th tangential
momentum equation. -/
theorem isWeakFlattenedStokes_comp_tang {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {ν : ℝ} {isDirichlet : Bool}
    {f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    (hsol : IsWeakFlattenedStokes b a ν isDirichlet f₀ f' g G₀ G' u₀ u' p)
    (i : ι) (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv : isDirichlet = true → v ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    ν * (∫ x in normalHalfSpace (E := E) 0,
          ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
           shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ) -
      ∫ x in normalHalfSpace (E := E) 0,
        p x * (⟪(W1p.gradient v x).snd, b i⟫_ℝ - (W1p.gradient v x).fst * ⟪a x.snd, b i⟫_ℝ) =
    (∫ x in normalHalfSpace (E := E) 0, f' i x * W1p.value v x) +
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (G' i) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y := by
  classical
  let v' : ι → W1p volume (normalHalfSpace (E := E) 0) 2 := Pi.single i v
  have hweq := ((isWeakFlattenedStokes_iff ..).mp hsol).2.1 0 v'
    fun hD => ⟨(w1p0Submodule volume (normalHalfSpace (E := E) 0) 2).zero_mem, fun j => by
    by_cases hji : j = i
    · subst hji; simpa [v'] using hv hD
    · dsimp only [v']; rw [Pi.single_eq_of_ne hji]
      exact (w1p0Submodule volume (normalHalfSpace (E := E) 0) 2).zero_mem⟩
  refine real_eq_of_tang_terms hweq ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact integral_eq_zero_of_ae (w1p_gradient_zero_ae.mono fun x hx => by
      dsimp only [Pi.zero_apply]; rw [hx, shearGrad_zero_right, inner_zero_right])
  · rw [Finset.sum_eq_single i]
    · simp [v']
    · intro j _ hji
      simp only [v', Pi.single_eq_of_ne hji]
      exact integral_eq_zero_of_ae (w1p_gradient_zero_ae.mono fun x hx => by
        dsimp only [Pi.zero_apply]; rw [hx, shearGrad_zero_right, inner_zero_right])
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · refine integral_congr_ae (w1p_gradient_zero_ae.mono fun x hx => ?_)
    dsimp only
    rw [shearDiv_def, hx]
    have h0fst : ((0 : WithLp 2 (ℝ × E))).fst = 0 := rfl
    rw [h0fst, zero_add]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [v']
    · intro j _ hji
      dsimp only [Pi.zero_apply] at hx
      simp only [v', Pi.single_eq_of_ne hji]
      rw [hx]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · exact integral_eq_zero_of_ae (W1p.value_zero_ae.mono fun x hx => by
      dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, mul_zero])
  · rw [Finset.sum_eq_single i]
    · simp [v']
    · intro j _ hji
      simp only [v', Pi.single_eq_of_ne hji]
      exact integral_eq_zero_of_ae (W1p.value_zero_ae.mono fun x hx => by
        dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, mul_zero])
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · exact integral_halfSpaceTrace_mul_zero G₀
  · rw [Finset.sum_eq_single i]
    · simp [v']
    · intro j _ hji
      simp only [v', Pi.single_eq_of_ne hji]
      exact integral_halfSpaceTrace_mul_zero (G' j)
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma setIntegral_testFunction_lineDeriv_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (φ : 𝓓(Ω, ℝ)) (v : F) (f : F → ℝ) :
    ∫ x, lineDeriv ℝ (φ : F → ℝ) x v • f x = ∫ x in Ω, f x * fderiv ℝ (φ : F → ℝ) x v := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F)) (fun x hx => by
    have h0 : lineDeriv ℝ (φ : F → ℝ) x v = 0 := by
      rw [← TestFunction.lineDerivOp_apply]
      exact image_eq_zero_of_notMem_tsupport
        (fun hm => hx ((TestFunction.tsupport_lineDerivOp_subset φ v).trans φ.tsupport_subset hm))
    rw [h0, zero_smul])]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, mul_comm]

private lemma setIntegral_testFunction_smul_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (φ : 𝓓(Ω, ℝ)) (f : F → ℝ) :
    ∫ x, (φ : F → ℝ) x • f x = ∫ x in Ω, f x * φ x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
    (fun x hx => by simp [φ.zero_on_compl hx])]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Pointwise inner-product expansion for `W1p.ofTestFunctionₗ φ` inside `H`: the weak
`e₀`-derivative of the flux `W` satisfies `HasWeakLineDerivOn volume H W dW_t e₀` whenever the
flux-plus-tangential-flux pairing equals `∫ rhs * φ` for every `φ : 𝓓(H, ℝ)`. -/
theorem hasWeakLineDerivOn_normal_of_pairing {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    (W rhs : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (B dB : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (hB : ∀ β, HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (B β : WithLp 2 (ℝ × E) → ℝ) (dB β : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b β)))
    (hpair : ∀ φ : 𝓓(normalHalfSpace (E := E) 0, ℝ),
      (∫ x in normalHalfSpace (E := E) 0,
        (W x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x (WithLp.toLp 2 ((1 : ℝ), (0 : E))) +
          ∑ β : ι, B β x *
            fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)))) =
      ∫ x in normalHalfSpace (E := E) 0, rhs x * φ x) :
    HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (W : WithLp 2 (ℝ × E) → ℝ)
      (fun x => -(rhs x + ∑ β : ι, dB β x)) (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have hdB_mem : MemLp (fun x => -(rhs x + ∑ β : ι, dB β x)) 2 μH :=
    (((Lp.memLp rhs).add (memLp_finsetSum' Finset.univ fun β _ => Lp.memLp (dB β))).neg).ae_eq
      (Eventually.of_forall fun x => by simp [Finset.sum_apply])
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance,
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp W).locallyIntegrable (by norm_num)),
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (hdB_mem.locallyIntegrable (by norm_num)),
      fun φ => ?_⟩
  have hφ_mem : MemLp (φ : WithLp 2 (ℝ × E) → ℝ) 2 μH :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hfd_mem : ∀ v : WithLp 2 (ℝ × E),
      MemLp (fun x => fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x v) 2 μH := fun v =>
    (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).comp_left
        (ContinuousLinearMap.apply ℝ ℝ v).map_zero)).restrict _
  have hB_ibp : ∀ β : ι, ∫ x in H, B β x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x
        (WithLp.toLp 2 ((0 : ℝ), b β)) =
      -(∫ x in H, dB β x * φ x) := fun β => by
    have h1 := (hB β).integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [setIntegral_testFunction_lineDeriv_eq φ _ (B β),
      setIntegral_testFunction_smul_eq φ (dB β)] at h1
    exact h1
  have hp := hpair φ
  have hsplit : ∫ x in H, (W x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀ +
        ∑ β : ι, B β x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β))) =
      (∫ x in H, W x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀) -
      ∑ β : ι, ∫ x in H, dB β x * φ x := by
    have hW_int : Integrable (fun x => W x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀) μH :=
      (Lp.memLp W).integrable_mul (hfd_mem e₀)
    have hB_int : ∀ β : ι, Integrable (fun x =>
        B β x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β))) μH :=
      fun β => (Lp.memLp (B β)).integrable_mul (hfd_mem _)
    rw [integral_add hW_int (integrable_finsetSum Finset.univ fun β _ => hB_int β),
      integral_finsetSum Finset.univ fun β _ => hB_int β]
    have hsum : ∑ β : ι, ∫ x in H, B β x *
          fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)) =
        -(∑ β : ι, ∫ x in H, dB β x * φ x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun β _ => hB_ibp β
    rw [hsum, sub_eq_add_neg]
  have hW_eq : ∫ x in H, W x * fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x e₀ =
      (∫ x in H, rhs x * φ x) + ∑ β : ι, ∫ x in H, dB β x * φ x := by
    linarith only [hp, hsplit]
  have hRHS_eq : -∫ x, (φ : WithLp 2 (ℝ × E) → ℝ) x • (-(rhs x + ∑ β : ι, dB β x)) =
      (∫ x in H, rhs x * φ x) + ∑ β : ι, ∫ x in H, dB β x * φ x := by
    rw [setIntegral_testFunction_smul_eq φ (fun x => -(rhs x + ∑ β : ι, dB β x))]
    have hneg : ∫ x in H, (-(rhs x + ∑ β : ι, dB β x)) * φ x =
        -(∫ x in H, (rhs x * φ x + ∑ β : ι, dB β x * φ x)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [neg_mul, add_mul, Finset.sum_mul]
    have hrhs_int : Integrable (fun x => rhs x * φ x) μH :=
      (Lp.memLp rhs).integrable_mul hφ_mem
    have hdB_int : ∀ β : ι, Integrable (fun x => dB β x * φ x) μH :=
      fun β => (Lp.memLp (dB β)).integrable_mul hφ_mem
    rw [hneg, neg_neg,
      integral_add hrhs_int (integrable_finsetSum Finset.univ fun β _ => hdB_int β),
      integral_finsetSum Finset.univ fun β _ => hdB_int β]
  rw [setIntegral_testFunction_lineDeriv_eq φ e₀ W, hRHS_eq, hW_eq]

private theorem normal_recovery_norm_bound {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ma : ι → X →L[ℝ] X) (Msinv : X →L[ℝ] X) {ν Cr : ℝ} (hν : 0 < ν) (hCr0 : 0 < Cr)
    (g u₀ W₀ : X) (u' W' du₀ : ι → X) (du' : ι → ι → X)
    (nU₀ : ℝ) (nU' : ι → ℝ) :
    let T₀ : X := W₀ + ν • ∑ β : ι, Ma β (du₀ β)
    let T' : ι → X := fun i => W' i + ν • ∑ β : ι, Ma β (du' β i)
    let Bdiv : X := g - ∑ β : ι, du' β β
    let P : X := ν • Bdiv - Msinv (T₀ - ∑ β : ι, Ma β (T' β))
    let ut₀ : X := ν⁻¹ • Msinv (T₀ + P)
    let ut' : ι → X := fun i => ν⁻¹ • Msinv (T' i - Ma i P)
    let KMa : ℝ := ∑ β : ι, ‖Ma β‖ + 1
    let Ksinv : ℝ := ‖Msinv‖ + 1
    let KT : ℝ := 1 + ν * KMa
    let KP : ℝ := ν + Ksinv * KT * (1 + KMa)
    let Kut : ℝ := ν⁻¹ * Ksinv * (KT + KMa * KP + KP)
    let n : ℝ := (Fintype.card ι : ℝ)
    let C : ℝ := Cr * (1 + (1 + n) * Kut + 1) + KP + 1
    nU₀ ≤ Cr * (‖u₀‖ + (‖ut₀‖ + ∑ γ : ι, ‖du₀ γ‖)) →
    (∀ i, nU' i ≤ Cr * (‖u' i‖ + ‖ut' i‖ + ∑ γ : ι, ‖du' γ i‖)) →
    (nU₀ + ∑ i, nU' i) + ‖P‖ ≤
      C * (‖g‖ + (‖u₀‖ + ∑ i, ‖u' i‖) + (∑ γ, ‖du₀ γ‖) +
        (∑ γ, ∑ i, ‖du' γ i‖) + (‖W₀‖ + ∑ i, ‖W' i‖)) := by
  intro T₀ T' Bdiv P ut₀ ut' KMa Ksinv KT KP Kut n C hU₀_norm hU'_norm
  have hKMa_pos : 0 < KMa := by
    have := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β); positivity
  have hKsinv_pos : 0 < Ksinv := by positivity
  have hKT_pos : 0 < KT := by positivity
  have hKP_pos : 0 < KP := by positivity
  let R := ‖g‖ + (‖u₀‖ + ∑ i : ι, ‖u' i‖) + (∑ γ : ι, ‖du₀ γ‖) +
    (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) + (‖W₀‖ + ∑ i : ι, ‖W' i‖)
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h2 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
    have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W' i)
    linarith only [norm_nonneg g, norm_nonneg u₀, norm_nonneg W₀, h1, h2, h3, h4]
  have hMa_le : ∀ (β : ι) (z : X), ‖Ma β z‖ ≤ KMa * ‖z‖ := fun β z => by
    have h1 : ‖Ma β‖ ≤ KMa := by
      have hle : ‖Ma β‖ ≤ ∑ γ : ι, ‖Ma γ‖ :=
        Finset.single_le_sum (fun γ _ => norm_nonneg (Ma γ)) (Finset.mem_univ β)
      linarith only [hle]
    exact (Ma β).le_opNorm z |>.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg z))
  have hT₀_le : ‖T₀‖ ≤ KT * R := by
    have hsum : ‖∑ β : ι, Ma β (du₀ β)‖ ≤ KMa * ∑ β : ι, ‖du₀ β‖ := by
      calc ‖∑ β : ι, Ma β (du₀ β)‖ ≤ ∑ β : ι, ‖Ma β (du₀ β)‖ := norm_sum_le _ _
        _ ≤ ∑ β : ι, KMa * ‖du₀ β‖ := Finset.sum_le_sum fun β _ => hMa_le β (du₀ β)
        _ = KMa * ∑ β : ι, ‖du₀ β‖ := (Finset.mul_sum ..).symm
    have htri : ‖T₀‖ ≤ ‖W₀‖ + ν * ‖∑ β : ι, Ma β (du₀ β)‖ := by
      dsimp only [T₀]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]))
    have hW0R : ‖W₀‖ ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
      have h2 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
      have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
      have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W' i)
      linarith only [norm_nonneg g, norm_nonneg u₀, h1, h2, h3, h4]
    have hdu0R : ∑ β : ι, ‖du₀ β‖ ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
      have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
      have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W' i)
      linarith only [norm_nonneg g, norm_nonneg u₀, norm_nonneg W₀, h1, h3, h4]
    calc ‖T₀‖ ≤ ‖W₀‖ + ν * (KMa * ∑ β : ι, ‖du₀ β‖) :=
          htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hν.le))
      _ ≤ R + ν * (KMa * R) :=
          add_le_add hW0R
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu0R hKMa_pos.le) hν.le)
      _ = KT * R := by dsimp only [KT]; ring
  have hT'_sum_le : ∑ i : ι, ‖T' i‖ ≤ KT * R := by
    have hcomp : ∀ i : ι, ‖T' i‖ ≤ ‖W' i‖ + ν * KMa * ∑ β : ι, ‖du' β i‖ := fun i => by
      have hsum : ‖∑ β : ι, Ma β (du' β i)‖ ≤ KMa * ∑ β : ι, ‖du' β i‖ :=
        (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun β _ => hMa_le β (du' β i)).trans_eq (Finset.mul_sum ..).symm)
      have htri : ‖T' i‖ ≤ ‖W' i‖ + ν * ‖∑ β : ι, Ma β (du' β i)‖ :=
        (norm_add_le _ _).trans
          (add_le_add le_rfl (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]))
      exact htri.trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left hsum hν.le).trans_eq (by ring)))
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum1
    have hW'R : ∑ i : ι, ‖W' i‖ ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
      have h2 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
      have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
      linarith only [norm_nonneg g, norm_nonneg u₀, norm_nonneg W₀, h1, h2, h3]
    have hdu'R : ∑ β : ι, ∑ i : ι, ‖du' β i‖ ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
      have h2 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
      have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W' i)
      linarith only [norm_nonneg g, norm_nonneg u₀, norm_nonneg W₀, h1, h2, h4]
    calc ∑ i : ι, ‖T' i‖ ≤ (∑ i : ι, ‖W' i‖) + ν * KMa * ∑ β : ι, ∑ i : ι, ‖du' β i‖ := hsum1
      _ ≤ R + ν * KMa * R := add_le_add hW'R (mul_le_mul_of_nonneg_left hdu'R (by positivity))
      _ = KT * R := by dsimp only [KT]; ring
  have hBdiv_le : ‖Bdiv‖ ≤ R := by
    have htri : ‖Bdiv‖ ≤ ‖g‖ + ∑ β : ι, ‖du' β β‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hdiag : ∑ β : ι, ‖du' β β‖ ≤ ∑ β : ι, ∑ i : ι, ‖du' β i‖ :=
      Finset.sum_le_sum fun β _ =>
        Finset.single_le_sum (fun i _ => norm_nonneg (du' β i)) (Finset.mem_univ β)
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h2 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W' i)
    linarith only [htri, hdiag, norm_nonneg u₀, norm_nonneg W₀, h1, h2, h4]
  have hP_le : ‖P‖ ≤ KP * R := by
    have harg : ‖T₀ - ∑ β : ι, Ma β (T' β)‖ ≤ KT * (1 + KMa) * R := by
      have h1 : ‖T₀ - ∑ β : ι, Ma β (T' β)‖ ≤ ‖T₀‖ + KMa * ∑ β : ι, ‖T' β‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun β _ => hMa_le β (T' β)).trans_eq (Finset.mul_sum ..).symm)))
      calc ‖T₀ - ∑ β : ι, Ma β (T' β)‖ ≤ KT * R + KMa * (KT * R) :=
            h1.trans (add_le_add hT₀_le (mul_le_mul_of_nonneg_left hT'_sum_le hKMa_pos.le))
        _ = KT * (1 + KMa) * R := by ring
    have hms : ‖Msinv (T₀ - ∑ β : ι, Ma β (T' β))‖ ≤ Ksinv * (KT * (1 + KMa) * R) :=
      (Msinv.le_opNorm _).trans
        (mul_le_mul (by dsimp only [Ksinv]; linarith) harg (norm_nonneg _) hKsinv_pos.le)
    have htri : ‖P‖ ≤ ν * ‖Bdiv‖ + ‖Msinv (T₀ - ∑ β : ι, Ma β (T' β))‖ :=
      (norm_sub_le _ _).trans
        (add_le_add (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]) le_rfl)
    calc ‖P‖ ≤ ν * R + Ksinv * (KT * (1 + KMa) * R) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left hBdiv_le hν.le) hms)
      _ = KP * R := by dsimp only [KP]; ring
  have hut₀_le : ‖ut₀‖ ≤ Kut * R := by
    have h1 : ‖ut₀‖ ≤ ν⁻¹ * (Ksinv * (‖T₀‖ + ‖P‖)) := by
      dsimp only [ut₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hν.le)
      exact (Msinv.le_opNorm _).trans (mul_le_mul (by dsimp only [Ksinv]; linarith)
        (norm_add_le _ _) (norm_nonneg _) hKsinv_pos.le)
    have h2 : ‖T₀‖ + ‖P‖ ≤ (KT + KP) * R := by linarith only [hT₀_le, hP_le]
    have h3 : KT + KP ≤ KT + KMa * KP + KP := by nlinarith only [hKMa_pos, hKP_pos]
    calc ‖ut₀‖ ≤ ν⁻¹ * (Ksinv * ((KT + KP) * R)) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hKsinv_pos.le)
            (inv_nonneg.2 hν.le))
      _ ≤ ν⁻¹ * (Ksinv * ((KT + KMa * KP + KP) * R)) := by gcongr
      _ = Kut * R := by dsimp only [Kut]; ring
  have hut'_sum_le : ∑ i : ι, ‖ut' i‖ ≤ n * Kut * R := by
    have hcomp : ∀ i : ι, ‖ut' i‖ ≤ ν⁻¹ * Ksinv * (‖T' i‖ + KMa * ‖P‖) := fun i => by
      dsimp only [ut']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν)]
      have h1 : ‖Msinv (T' i - Ma i P)‖ ≤ Ksinv * (‖T' i‖ + KMa * ‖P‖) :=
        (Msinv.le_opNorm _).trans (mul_le_mul (by dsimp only [Ksinv]; linarith)
          ((norm_sub_le _ _).trans (add_le_add le_rfl (hMa_le i P))) (norm_nonneg _) hKsinv_pos.le)
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hν.le)).trans_eq (by ring)
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      at hsum1
    have hTi_le : ∑ i : ι, ‖T' i‖ ≤ n * (KT * R) := by
      by_cases hne : Nonempty ι
      · have hn_ge : (1 : ℝ) ≤ n := by
          dsimp only [n]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.2 hne)
        exact hT'_sum_le.trans (le_mul_of_one_le_left (mul_nonneg hKT_pos.le hR_nn) hn_ge)
      · have hemp : (Finset.univ : Finset ι) = ∅ :=
          Finset.univ_eq_empty_iff.2 (not_nonempty_iff.1 hne)
        have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)
        rw [hemp, Finset.sum_empty]
        dsimp only [n]
        rw [hcard, Nat.cast_zero, zero_mul]
    calc ∑ i : ι, ‖ut' i‖
        ≤ ν⁻¹ * Ksinv * (n * (KT * R) + n * (KMa * (KP * R))) :=
          hsum1.trans (mul_le_mul_of_nonneg_left
            (add_le_add hTi_le
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le hKMa_pos.le)
              (Nat.cast_nonneg _))) (by positivity))
      _ ≤ n * (ν⁻¹ * Ksinv * (KT + KMa * KP + KP)) * R := by
          have : 0 ≤ n * (ν⁻¹ * Ksinv * KP) * R := by positivity
          linarith only [this]
      _ = n * Kut * R := rfl
  have hU_total : nU₀ + ∑ i : ι, nU' i ≤ Cr * (1 + (1 + n) * Kut + 1) * R := by
    have hsumU' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hU'_norm i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hsumU'
    have hcomb : nU₀ + ∑ i : ι, nU' i ≤
        Cr * ((‖u₀‖ + ∑ i : ι, ‖u' i‖) + (‖ut₀‖ + ∑ i : ι, ‖ut' i‖) +
          ((∑ γ : ι, ‖du₀ γ‖) + ∑ γ : ι, ∑ i : ι, ‖du' γ i‖)) := by
      have hadd := add_le_add hU₀_norm hsumU'
      rw [← mul_add] at hadd
      exact hadd.trans_eq (by ring)
    have huR : ‖u₀‖ + ∑ i : ι, ‖u' i‖ ≤ R := by
      dsimp only [R]
      have h2 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
      have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
      have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W' i)
      linarith only [norm_nonneg g, norm_nonneg W₀, h2, h3, h4]
    have hduR : (∑ γ : ι, ‖du₀ γ‖) + ∑ γ : ι, ∑ i : ι, ‖du' γ i‖ ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
      have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W' i)
      linarith only [norm_nonneg g, norm_nonneg u₀, norm_nonneg W₀, h1, h4]
    have hutR : ‖ut₀‖ + ∑ i : ι, ‖ut' i‖ ≤ (1 + n) * Kut * R := by
      linarith only [hut₀_le, hut'_sum_le]
    calc nU₀ + ∑ i : ι, nU' i
        ≤ Cr * (R + (1 + n) * Kut * R + R) :=
          hcomb.trans (mul_le_mul_of_nonneg_left (by linarith only [huR, hutR, hduR]) hCr0.le)
      _ = Cr * (1 + (1 + n) * Kut + 1) * R := by ring
  have htot : (nU₀ + ∑ i : ι, nU' i) + ‖P‖ ≤ (Cr * (1 + (1 + n) * Kut + 1) + KP) * R := by
    linarith only [hU_total, hP_le]
  calc (nU₀ + ∑ i : ι, nU' i) + ‖P‖ ≤ (Cr * (1 + (1 + n) * Kut + 1) + KP) * R := htot
    _ ≤ C * R := by
        refine mul_le_mul_of_nonneg_right ?_ hR_nn
        dsimp only [C]; linarith

/-- Algebraic core of normal-derivative recovery: lifting the Stokes fluxes `W₀, W' i` to
`W^{m+1,2}(H)` immediately yields `P ∈ W^{m+1,2}(H)` and normal derivatives `∂_t u₀, ∂_t u'_i`
in `W^{m+1,2}(H)`, hence `(U₀, U') ∈ W^{m+2,2}(H)`. -/
theorem normal_recovery_algebraic_lift {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 1) a)
    {ν : ℝ} (hν : 0 < ν) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (u₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (u' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (p : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
        (du₀ : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (du' : ι → ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (W₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (W' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1)),
        (∀ γ, HasWeakLineDerivOn volume H (Wkp.value (m + 1) u₀ : WithLp 2 (ℝ × E) → ℝ)
          (Wkp.value (m + 1) (du₀ γ) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) →
        (∀ γ i, HasWeakLineDerivOn volume H (Wkp.value (m + 1) (u' i) : WithLp 2 (ℝ × E) → ℝ)
          (Wkp.value (m + 1) (du' γ i) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) →
        (∀ᵐ x ∂volume.restrict (H : Set (WithLp 2 (ℝ × E))),
          shearDiv b (a x.snd) (W1p.gradient (Wkp.firstOrder m u₀) x)
            (fun i => W1p.gradient (Wkp.firstOrder m (u' i)) x) = Wkp.value (m + 1) g x) →
        (∀ᵐ x ∂volume.restrict (H : Set (WithLp 2 (ℝ × E))),
          Wkp.value (m + 1) W₀ x =
            ν * ((1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m u₀) x).fst -
              ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du₀ β) x) -
              Wkp.value m p x) →
        (∀ i, ∀ᵐ x ∂volume.restrict (H : Set (WithLp 2 (ℝ × E))),
          Wkp.value (m + 1) (W' i) x =
            ν * ((1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst -
              ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du' β i) x) +
              ⟪a x.snd, b i⟫_ℝ * Wkp.value m p x) →
        ∃ (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
          (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
          (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1)),
          Wkp.lowerOrder (m + 1) U₀ = u₀ ∧
          (∀ i, Wkp.lowerOrder (m + 1) (U' i) = u' i) ∧
          Wkp.lowerOrder m P = p ∧
          (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖ ≤
            C * (‖g‖ + (‖u₀‖ + ∑ i, ‖u' i‖) + (∑ γ, ‖du₀ γ‖) +
              (∑ γ, ∑ i, ‖du' γ i‖) + (‖W₀‖ + ∑ i, ‖W' i‖)) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have ha_coord : ∀ β : ι, IsBoundedContDiff (m + 1)
      (fun x : WithLp 2 (ℝ × E) => ⟪a x.snd, b β⟫_ℝ) := fun β => ha.coord_comp_snd β
  have hs_bcd : IsBoundedContDiff (m + 1) (fun x : WithLp 2 (ℝ × E) => 1 + ‖a x.snd‖ ^ 2) :=
    ha.one_add_norm_sq_comp_snd
  have hsinv_bcd : IsBoundedContDiff (m + 1)
      (fun x : WithLp 2 (ℝ × E) => (1 + ‖a x.snd‖ ^ 2)⁻¹) :=
    hs_bcd.inv_of_pos one_pos fun x => by linarith [sq_nonneg ‖a x.snd‖]
  let Ma : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 (m + 1) :=
    fun β => wkpBoundedSMulL (Ω := H) (m + 1) (ha_coord β)
  let Msinv : Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 (m + 1) :=
    wkpBoundedSMulL (Ω := H) (m + 1) hsinv_bcd
  obtain ⟨Cr, hCr0, hCr⟩ := exists_wkp_reassemble_bound (Ω := H) (halfSpaceBasis b) (m + 1)
  let KMa : ℝ := ∑ β : ι, ‖Ma β‖ + 1
  let Ksinv : ℝ := ‖Msinv‖ + 1
  let KT : ℝ := 1 + ν * KMa
  let KP : ℝ := ν + Ksinv * KT * (1 + KMa)
  let Kut : ℝ := ν⁻¹ * Ksinv * (KT + KMa * KP + KP)
  let n : ℝ := (Fintype.card ι : ℝ)
  let C : ℝ := Cr * (1 + (1 + n) * Kut + 1) + KP + 1
  have hKMa_pos : 0 < KMa := by
    have := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β); positivity
  have hKsinv_pos : 0 < Ksinv := by positivity
  have hKT_pos : 0 < KT := by positivity
  have hKP_pos : 0 < KP := by positivity
  have hKut_pos : 0 < Kut := by positivity
  refine ⟨C, by positivity, fun g u₀ u' p du₀ du' W₀ W' hdu₀ hdu' hdiv hW₀ hW' => ?_⟩
  let T₀ : Wkp volume H 2 (m + 1) := W₀ + ν • ∑ β : ι, Ma β (du₀ β)
  let T' : ι → Wkp volume H 2 (m + 1) := fun i => W' i + ν • ∑ β : ι, Ma β (du' β i)
  let Bdiv : Wkp volume H 2 (m + 1) := g - ∑ β : ι, du' β β
  let P : Wkp volume H 2 (m + 1) := ν • Bdiv - Msinv (T₀ - ∑ β : ι, Ma β (T' β))
  let ut₀ : Wkp volume H 2 (m + 1) := ν⁻¹ • Msinv (T₀ + P)
  let ut' : ι → Wkp volume H 2 (m + 1) := fun i => ν⁻¹ • Msinv (T' i - Ma i P)
  have hMa_val : ∀ (β : ι) (z : Wkp volume H 2 (m + 1)),
      (Wkp.value (m + 1) (Ma β z) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH]
        fun x => ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) z x := fun β z =>
    value_wkpBoundedSMulL_ae (Ω := H) (m + 1) (ha_coord β) z
  have hMsinv_val : ∀ (z : Wkp volume H 2 (m + 1)),
      (Wkp.value (m + 1) (Msinv z) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH]
        fun x => (1 + ‖a x.snd‖ ^ 2)⁻¹ * Wkp.value (m + 1) z x := fun z =>
    value_wkpBoundedSMulL_ae (Ω := H) (m + 1) hsinv_bcd z
  have hT₀_ae : ∀ᵐ x ∂μH, Wkp.value (m + 1) T₀ x =
      ν * (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m u₀) x).fst - Wkp.value m p x := by
    have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        Wkp.value (m + 1) (Ma β (du₀ β)) x = ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du₀ β) x :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => hMa_val β (du₀ β)
    filter_upwards [wkp_value_add_ae (m + 1) W₀ (ν • ∑ β : ι, Ma β (du₀ β)),
      wkp_value_smul_ae (m + 1) ν (∑ β : ι, Ma β (du₀ β)),
      Wkp.value_finsetSum_ae (m + 1) Finset.univ (fun β => Ma β (du₀ β)),
      hW₀, hall] with x h1 h2 h3 hw ha_x
    rw [h1, h2, h3, hw]
    have hsum_eq : ∑ β : ι, Wkp.value (m + 1) (Ma β (du₀ β)) x =
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du₀ β) x :=
      Finset.sum_congr rfl fun β hβ => ha_x β hβ
    rw [hsum_eq]; ring
  have hT'_ae : ∀ i : ι, ∀ᵐ x ∂μH, Wkp.value (m + 1) (T' i) x =
      ν * (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst +
        ⟪a x.snd, b i⟫_ℝ * Wkp.value m p x := fun i => by
    have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        Wkp.value (m + 1) (Ma β (du' β i)) x = ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du' β i) x :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => hMa_val β (du' β i)
    filter_upwards [wkp_value_add_ae (m + 1) (W' i) (ν • ∑ β : ι, Ma β (du' β i)),
      wkp_value_smul_ae (m + 1) ν (∑ β : ι, Ma β (du' β i)),
      Wkp.value_finsetSum_ae (m + 1) Finset.univ (fun β => Ma β (du' β i)),
      hW' i, hall] with x h1 h2 h3 hw ha_x
    rw [h1, h2, h3, hw]
    have hsum_eq : ∑ β : ι, Wkp.value (m + 1) (Ma β (du' β i)) x =
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du' β i) x :=
      Finset.sum_congr rfl fun β hβ => ha_x β hβ
    rw [hsum_eq]; ring
  have hdu'_grad_ae : ∀ i : ι, ∀ᵐ x ∂μH,
      Wkp.value (m + 1) (du' i i) x = ⟪(W1p.gradient (Wkp.firstOrder m (u' i)) x).snd, b i⟫_ℝ :=
    fun i => by
      have hgrad : HasWeakLineDerivOn volume H (Wkp.value (m + 1) (u' i) : WithLp 2 (ℝ × E) → ℝ)
          (fun x => ⟪W1p.gradient (Wkp.firstOrder m (u' i)) x, WithLp.toLp 2 ((0 : ℝ), b i)⟫_ℝ)
          (WithLp.toLp 2 ((0 : ℝ), b i)) := by
        rw [← Wkp.value_firstOrder m (u' i)]
        simpa only [innerSL_apply_apply] using
          (W1p.hasWeakFDerivOn (Wkp.firstOrder m (u' i))).hasWeakLineDerivOn _
      exact ((hdu' i i).ae_eq hgrad).mono fun x hx => by
        simpa [WithLp.prod_inner_apply] using hx
  have hBdiv_ae : ∀ᵐ x ∂μH, Wkp.value (m + 1) Bdiv x =
      (W1p.gradient (Wkp.firstOrder m u₀) x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' β)) x).fst := by
    have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        Wkp.value (m + 1) (du' β β) x = ⟪(W1p.gradient (Wkp.firstOrder m (u' β)) x).snd, b β⟫_ℝ :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => hdu'_grad_ae β
    filter_upwards [wkp_value_sub_ae (m + 1) g (∑ β : ι, du' β β),
      Wkp.value_finsetSum_ae (m + 1) Finset.univ (fun β => du' β β), hdiv, hall]
      with x h1 h2 h3 h4
    rw [h1, h2, ← h3, shearDiv_def]
    have hsum : ∑ β : ι, Wkp.value (m + 1) (du' β β) x =
        ∑ β : ι, ⟪(W1p.gradient (Wkp.firstOrder m (u' β)) x).snd, b β⟫_ℝ :=
      Finset.sum_congr rfl fun β hβ => h4 β hβ
    rw [hsum, Finset.sum_sub_distrib]
    have hcomm : ∑ β : ι, (W1p.gradient (Wkp.firstOrder m (u' β)) x).fst * ⟪a x.snd, b β⟫_ℝ =
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' β)) x).fst :=
      Finset.sum_congr rfl fun β _ => mul_comm _ _
    linarith only [hcomm]
  have hP_ae : (Wkp.value (m + 1) P : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH] (Wkp.value m p : _ → ℝ) := by
    have hallT : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        Wkp.value (m + 1) (T' β) x =
          ν * (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m (u' β)) x).fst +
            ⟪a x.snd, b β⟫_ℝ * Wkp.value m p x :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => hT'_ae β
    have hallMa : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        Wkp.value (m + 1) (Ma β (T' β)) x = ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (T' β) x :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => hMa_val β (T' β)
    filter_upwards [wkp_value_sub_ae (m + 1) (ν • Bdiv) (Msinv (T₀ - ∑ β : ι, Ma β (T' β))),
      wkp_value_smul_ae (m + 1) ν Bdiv,
      hMsinv_val (T₀ - ∑ β : ι, Ma β (T' β)),
      wkp_value_sub_ae (m + 1) T₀ (∑ β : ι, Ma β (T' β)),
      Wkp.value_finsetSum_ae (m + 1) Finset.univ (fun β => Ma β (T' β)),
      hBdiv_ae, hT₀_ae, hallT, hallMa]
      with x hP1 hP2 hM1 hsub1 hsum1 hBx hT0x hT'x hMax
    rw [hP1, hP2, hM1, hsub1, hsum1, hBx, hT0x]
    have hs_pos : 0 < 1 + ‖a x.snd‖ ^ 2 := by linarith [sq_nonneg ‖a x.snd‖]
    have ha_sq : ∑ β : ι, ⟪a x.snd, b β⟫_ℝ ^ 2 = ‖a x.snd‖ ^ 2 := by
      rw [← b.sum_sq_inner_right (a x.snd)]
      exact Finset.sum_congr rfl fun β _ => by rw [real_inner_comm]
    have hsumMa : ∑ β : ι, Wkp.value (m + 1) (Ma β (T' β)) x =
        ν * (1 + ‖a x.snd‖ ^ 2) *
          (∑ β : ι, ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' β)) x).fst) +
        ‖a x.snd‖ ^ 2 * Wkp.value m p x := by
      calc ∑ β : ι, Wkp.value (m + 1) (Ma β (T' β)) x
          = ∑ β : ι, (ν * (1 + ‖a x.snd‖ ^ 2) *
              (⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' β)) x).fst) +
              ⟪a x.snd, b β⟫_ℝ ^ 2 * Wkp.value m p x) :=
            Finset.sum_congr rfl fun β hβ => by rw [hMax β hβ, hT'x β hβ]; ring
        _ = ν * (1 + ‖a x.snd‖ ^ 2) *
              (∑ β : ι, ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' β)) x).fst) +
            (∑ β : ι, ⟪a x.snd, b β⟫_ℝ ^ 2) * Wkp.value m p x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = _ := by rw [ha_sq]
    rw [hsumMa]
    have hs_ne : 1 + ‖a x.snd‖ ^ 2 ≠ 0 := hs_pos.ne'
    field_simp [hs_ne]; ring
  have hP_low : Wkp.lowerOrder m P = p :=
    Wkp.ext m (Lp.ext (by simpa only [← Wkp.value_succ] using hP_ae))
  have hut₀_ae : (Wkp.value (m + 1) ut₀ : _ → ℝ) =ᵐ[μH]
      fun x => (W1p.gradient (Wkp.firstOrder m u₀) x).fst := by
    filter_upwards [wkp_value_smul_ae (m + 1) ν⁻¹ (Msinv (T₀ + P)),
      hMsinv_val (T₀ + P), wkp_value_add_ae (m + 1) T₀ P, hT₀_ae, hP_ae]
      with x h1 h2 h3 hT0 hP
    rw [h1, h2, h3, hT0, hP]
    have hs_ne : 1 + ‖a x.snd‖ ^ 2 ≠ 0 := by linarith [sq_nonneg ‖a x.snd‖]
    have hν_ne : ν ≠ 0 := hν.ne'
    field_simp [hs_ne, hν_ne]; ring
  have hut'_ae : ∀ i : ι, (Wkp.value (m + 1) (ut' i) : _ → ℝ) =ᵐ[μH]
      fun x => (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst := fun i => by
    filter_upwards [wkp_value_smul_ae (m + 1) ν⁻¹ (Msinv (T' i - Ma i P)),
      hMsinv_val (T' i - Ma i P), wkp_value_sub_ae (m + 1) (T' i) (Ma i P),
      hMa_val i P, hT'_ae i, hP_ae] with x h1 h2 h3 h4 hTi hP
    rw [h1, h2, h3, h4, hTi, hP]
    have hs_ne : 1 + ‖a x.snd‖ ^ 2 ≠ 0 := by linarith [sq_nonneg ‖a x.snd‖]
    have hν_ne : ν ≠ 0 := hν.ne'
    field_simp [hs_ne, hν_ne]; ring
  have hd0_u₀ : HasWeakLineDerivOn volume H (Wkp.value (m + 1) u₀ : _ → ℝ)
      (Wkp.value (m + 1) ut₀ : _ → ℝ) e₀ := by
    have hg0 : HasWeakLineDerivOn volume H (Wkp.value (m + 1) u₀ : _ → ℝ)
        (fun x => (W1p.gradient (Wkp.firstOrder m u₀) x).fst) e₀ := by
      rw [← Wkp.value_firstOrder m u₀]
      simpa [innerSL_apply_apply, WithLp.prod_inner_apply, e₀] using
        (W1p.hasWeakFDerivOn (Wkp.firstOrder m u₀)).hasWeakLineDerivOn e₀
    exact hg0.congr_ae_deriv hut₀_ae.symm
  have hd0_u' : ∀ i : ι, HasWeakLineDerivOn volume H (Wkp.value (m + 1) (u' i) : _ → ℝ)
      (Wkp.value (m + 1) (ut' i) : _ → ℝ) e₀ := fun i => by
    have hgi : HasWeakLineDerivOn volume H (Wkp.value (m + 1) (u' i) : _ → ℝ)
        (fun x => (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst) e₀ := by
      rw [← Wkp.value_firstOrder m (u' i)]
      simpa [innerSL_apply_apply, WithLp.prod_inner_apply, e₀] using
        (W1p.hasWeakFDerivOn (Wkp.firstOrder m (u' i))).hasWeakLineDerivOn e₀
    exact hgi.congr_ae_deriv (hut'_ae i).symm
  obtain ⟨U₀, hU₀_val, hU₀_norm⟩ := hCr (Wkp.value (m + 1) u₀) (Option.elim' ut₀ du₀) fun k => by
    cases k with
    | none => simpa [halfSpaceBasis_none, e₀] using hd0_u₀
    | some γ => simpa [halfSpaceBasis_some] using hdu₀ γ
  have hU'_ex : ∀ i : ι, ∃ U : Wkp volume H 2 (m + 2),
      Wkp.value (m + 2) U = Wkp.value (m + 1) (u' i) ∧
      ‖U‖ ≤ Cr * (‖u' i‖ + ‖ut' i‖ + ∑ γ : ι, ‖du' γ i‖) := fun i => by
    obtain ⟨U, hUv, hUn⟩ := hCr (Wkp.value (m + 1) (u' i))
      (Option.elim' (ut' i) (fun γ => du' γ i)) fun k => by
        cases k with
        | none => simpa [halfSpaceBasis_none, e₀] using hd0_u' i
        | some γ => simpa [halfSpaceBasis_some] using hdu' γ i
    rw [Fintype.sum_option] at hUn
    simp only [Option.elim'_none, Option.elim'_some] at hUn
    refine ⟨U, hUv, hUn.trans (mul_le_mul_of_nonneg_left ?_ hCr0.le)⟩
    have hv := Wkp.norm_value_le (m + 1) (u' i)
    linarith only [hv]
  choose U' hU'_val hU'_norm using hU'_ex
  rw [Fintype.sum_option] at hU₀_norm
  simp only [Option.elim'_none, Option.elim'_some] at hU₀_norm
  have hU₀_norm' : ‖U₀‖ ≤ Cr * (‖u₀‖ + (‖ut₀‖ + ∑ γ : ι, ‖du₀ γ‖)) := by
    refine hU₀_norm.trans (mul_le_mul_of_nonneg_left ?_ hCr0.le)
    have hv := Wkp.norm_value_le (m + 1) u₀
    linarith only [hv]
  exact ⟨U₀, U', P,
    Wkp.ext (m + 1) (by simpa only [Wkp.value_succ] using hU₀_val),
    fun i => Wkp.ext (m + 1) (by simpa only [Wkp.value_succ] using hU'_val i), hP_low,
    normal_recovery_norm_bound Ma Msinv hν hCr0 g u₀ W₀ u' W' du₀ du' ‖U₀‖ (fun i => ‖U' i‖)
      hU₀_norm' hU'_norm⟩

end NormalRecovery

end TauCeti.PDE
