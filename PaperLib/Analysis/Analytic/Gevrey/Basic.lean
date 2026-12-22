/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Analytic.Gevrey.MultiIndex
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Spatial Gevrey Regularity, Closure Properties, and Second-Order Recursion

This module develops spatial Gevrey regularity on real intervals, closure properties under
addition, scalar multiplication, products, and strictly positive reciprocals, the second-order
Gevrey recursion for singularly perturbed asymptotic expansions, and nontrivial positive and
negative witnesses under standard Lean axioms.

## Main definitions

- `PaperLib.Gevrey.IsSpatialGevreyOn`: spatial Gevrey-`s` regularity on a subset `S ⊆ ℝ`.
- `PaperLib.Gevrey.gevreyInvRho`: explicit reciprocal Gevrey rate constant.
- `PaperLib.Gevrey.gevreyRecK1`, `PaperLib.Gevrey.gevreyRecK2`: explicit step-growth and
  derivative-growth constants for the second-order Gevrey recursion.

## Main results

- `PaperLib.Gevrey.IsSpatialGevreyOn.eLpNorm_iteratedDerivWithin_le`: `L^∞` and `L^2`
  derivative norm bounds on `Set.Icc a b` (`a < b`).
- `PaperLib.Gevrey.IsSpatialGevreyOn.add`, `PaperLib.Gevrey.IsSpatialGevreyOn.const_smul`,
  `PaperLib.Gevrey.IsSpatialGevreyOn.mul`, `PaperLib.Gevrey.IsSpatialGevreyOn.inv_explicit`,
  `PaperLib.Gevrey.IsSpatialGevreyOn.inv`: Gevrey algebra and reciprocal closure on
  `Set.Icc a b` (`a < b`, `1 ≤ s`) with explicit uniform constants `gevreyInvRho`.
- `PaperLib.Gevrey.gevrey_recursion`: second-order Gevrey recursion `u_{j+1} = B * u_j''` with
  explicit constants `gevreyRecK1`, `gevreyRecK2`.
- `PaperLib.Gevrey.isSpatialGevreyOn_exp_Icc` and
  `PaperLib.Gevrey.not_isSpatialGevreyOn_abs_Icc`: positive and negative non-vacuity witnesses
  for `IsSpatialGevreyOn` on nontrivial intervals.

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, 2003, doi:10.1007/978-3-642-61497-2, ISBN 9783540006626.
- L. Rodino, *Linear Partial Differential Operators in Gevrey Spaces*, World Scientific, 1993,
  doi:10.1142/1550, ISBN 9789810208455.
- L. Boutet de Monvel and P. Krée, "Pseudo-differential operators and Gevrey classes",
  *Annales de l'Institut Fourier* 17 (1967), no. 1, 295–323, doi:10.5802/aif.258.
- A. B. Ferrari and E. S. Titi, "Gevrey regularity for nonlinear analytic parabolic equations",
  *Communications in Partial Differential Equations* 23 (1998), no. 1–2, 424–448,
  doi:10.1080/03605309808821336.
- R. W. Braun, R. Meise, and B. A. Taylor, "Ultradifferentiable functions and Fourier analysis",
  *Results in Mathematics* 17 (1990), no. 3–4, 206–237, doi:10.1007/bf03322459.
* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Topology Set
open scoped BigOperators Nat ENNReal Interval ContDiff

namespace PaperLib.Gevrey

/-! ### Spatial Gevrey class on intervals -/

section SpatialGevrey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial Gevrey-`s` regularity on `S ⊆ ℝ` with constants `C, ρ`: `f` is `C^∞` on `S` and
`‖iteratedDerivWithin n f S x‖ ≤ C * ρ ^ n * (n!) ^ s` for all `n : ℕ` and `x ∈ S`. -/
@[expose] def IsSpatialGevreyOn (s C ρ : ℝ) (f : ℝ → E) (S : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ f S ∧
    ∀ n : ℕ, ∀ x ∈ S, ‖iteratedDerivWithin n f S x‖ ≤ C * ρ ^ n * (n.factorial : ℝ) ^ s

lemma isSpatialGevreyOn_def (s C ρ : ℝ) (f : ℝ → E) (S : Set ℝ) :
    IsSpatialGevreyOn s C ρ f S =
      (ContDiffOn ℝ ∞ f S ∧
        ∀ n : ℕ, ∀ x ∈ S, ‖iteratedDerivWithin n f S x‖ ≤ C * ρ ^ n * (n.factorial : ℝ) ^ s) :=
  rfl

lemma isSpatialGevreyOn_iff {s C ρ : ℝ} {f : ℝ → E} {S : Set ℝ} :
    IsSpatialGevreyOn s C ρ f S ↔
      ContDiffOn ℝ ∞ f S ∧
        ∀ n : ℕ, ∀ x ∈ S, ‖iteratedDerivWithin n f S x‖ ≤ C * ρ ^ n * (n.factorial : ℝ) ^ s :=
  Iff.rfl

@[fun_prop]
lemma IsSpatialGevreyOn.contDiffOn {s C ρ : ℝ} {f : ℝ → E} {S : Set ℝ}
    (hf : IsSpatialGevreyOn s C ρ f S) : ContDiffOn ℝ ∞ f S :=
  hf.1

lemma IsSpatialGevreyOn.norm_iteratedDerivWithin_le {s C ρ : ℝ} {f : ℝ → E} {S : Set ℝ}
    (hf : IsSpatialGevreyOn s C ρ f S) (n : ℕ) {x : ℝ} (hx : x ∈ S) :
    ‖iteratedDerivWithin n f S x‖ ≤ C * ρ ^ n * (n.factorial : ℝ) ^ s :=
  hf.2 n x hx

lemma IsSpatialGevreyOn.mono_params {s₁ s₂ C₁ C₂ ρ₁ ρ₂ : ℝ} {f : ℝ → E} {S : Set ℝ}
    (hf : IsSpatialGevreyOn s₁ C₁ ρ₁ f S) (hs : s₁ ≤ s₂) (hC0 : 0 ≤ C₁) (hC : C₁ ≤ C₂)
    (hρ0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    IsSpatialGevreyOn s₂ C₂ ρ₂ f S := by
  refine ⟨hf.1, fun n x hx ↦ (hf.2 n x hx).trans ?_⟩
  have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac : (n.factorial : ℝ) ^ s₁ ≤ (n.factorial : ℝ) ^ s₂ :=
    Real.rpow_le_rpow_of_exponent_le h1 hs
  have hpow : ρ₁ ^ n ≤ ρ₂ ^ n := pow_le_pow_left₀ hρ0 hρ n
  have hC₂0 : 0 ≤ C₂ := hC0.trans hC
  have hρ₂0 : 0 ≤ ρ₂ := hρ0.trans hρ
  calc C₁ * ρ₁ ^ n * (n.factorial : ℝ) ^ s₁
      ≤ C₂ * ρ₂ ^ n * (n.factorial : ℝ) ^ s₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hC hpow (pow_nonneg hρ0 n) hC₂0) (by positivity)
    _ ≤ C₂ * ρ₂ ^ n * (n.factorial : ℝ) ^ s₂ :=
        mul_le_mul_of_nonneg_left hfac (mul_nonneg hC₂0 (pow_nonneg hρ₂0 n))

/-- `L^2` and `L^∞` comparison on `Icc a b` (`a < b`) for `IsSpatialGevreyOn` derivatives. -/
theorem IsSpatialGevreyOn.eLpNorm_iteratedDerivWithin_le {s C ρ a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hf : IsSpatialGevreyOn s C ρ f (Icc a b)) (n : ℕ) :
    eLpNorm (iteratedDerivWithin n f (Icc a b)) ⊤ (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (C * ρ ^ n * (n.factorial : ℝ) ^ s) ∧
    eLpNorm (iteratedDerivWithin n f (Icc a b)) 2 (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (Real.sqrt (b - a) * (C * ρ ^ n * (n.factorial : ℝ) ^ s)) := by
  set B := C * ρ ^ n * (n.factorial : ℝ) ^ s
  have hcont : ContinuousOn (iteratedDerivWithin n f (Icc a b)) (Icc a b) :=
    hf.1.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc hab)
  have hmeas : AEStronglyMeasurable (iteratedDerivWithin n f (Icc a b))
      (volume.restrict (Icc a b)) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  have hae : ∀ᵐ x ∂volume.restrict (Icc a b), ‖iteratedDerivWithin n f (Icc a b) x‖ ≤ B := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦ hf.2 n x hx
  refine ⟨?_, ?_⟩
  · simpa using eLpNorm_le_of_ae_bound (p := ⊤) hmeas hae
  · calc eLpNorm (iteratedDerivWithin n f (Icc a b)) 2 (volume.restrict (Icc a b))
        ≤ (volume.restrict (Icc a b) univ) ^ (1 / (2 : ℝ)) * ENNReal.ofReal B := by
          simpa using eLpNorm_le_of_ae_bound (p := 2) hmeas hae
      _ = ENNReal.ofReal (Real.sqrt (b - a) * B) := by
          rw [Measure.restrict_apply_univ, Real.volume_Icc,
            ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab.le) (by positivity),
            ← Real.sqrt_eq_rpow,
            ENNReal.ofReal_mul' (mul_nonneg (mul_nonneg hC (pow_nonneg hρ n)) (by positivity))]

/-- Zero map is spatially Gevrey on any `S` with `0 ≤ C` and `0 ≤ ρ`. -/
theorem IsSpatialGevreyOn.zero {s C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (S : Set ℝ) :
    IsSpatialGevreyOn s C ρ (0 : ℝ → E) S := by
  refine ⟨contDiffOn_const, fun n x _ ↦ ?_⟩
  have h0 : iteratedDerivWithin n (0 : ℝ → E) S x = 0 := by
    change iteratedDerivWithin n (fun _ : ℝ ↦ (0 : E)) S x = 0
    cases n <;> simp
  rw [h0, norm_zero]
  positivity

/-- Constant map `x ↦ v` is spatially Gevrey on `S` with `C = ‖v‖` and any `ρ ≥ 0`. -/
theorem IsSpatialGevreyOn.const (s : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : E) (S : Set ℝ) :
    IsSpatialGevreyOn s ‖v‖ ρ (fun _ ↦ v) S := by
  refine ⟨contDiffOn_const, fun n x _ ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    simp only [iteratedDerivWithin_const, Nat.succ_ne_zero, ↓reduceIte, norm_zero]
    positivity

/-- Sum of two spatial Gevrey functions on `Icc a b` (`a < b`). -/
theorem IsSpatialGevreyOn.add {s C₁ ρ₁ C₂ ρ₂ a b : ℝ} {f g : ℝ → E}
    (hab : a < b) (hC₁ : 0 ≤ C₁) (hρ₁ : 0 ≤ ρ₁) (hC₂ : 0 ≤ C₂) (hρ₂ : 0 ≤ ρ₂)
    (hf : IsSpatialGevreyOn s C₁ ρ₁ f (Icc a b))
    (hg : IsSpatialGevreyOn s C₂ ρ₂ g (Icc a b)) :
    IsSpatialGevreyOn s (C₁ + C₂) (max ρ₁ ρ₂) (f + g) (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hf.1.add hg.1, fun n x hx ↦ ?_⟩
  have hadd := iteratedDerivWithin_add (n := n) hx hu ((hf.1 x hx).of_le (by simp))
    ((hg.1 x hx).of_le (by simp))
  rw [hadd]
  have h1 : ρ₁ ^ n ≤ (max ρ₁ ρ₂) ^ n := pow_le_pow_left₀ hρ₁ (le_max_left _ _) n
  have h2 : ρ₂ ^ n ≤ (max ρ₁ ρ₂) ^ n := pow_le_pow_left₀ hρ₂ (le_max_right _ _) n
  calc ‖iteratedDerivWithin n f (Icc a b) x + iteratedDerivWithin n g (Icc a b) x‖
      ≤ ‖iteratedDerivWithin n f (Icc a b) x‖ + ‖iteratedDerivWithin n g (Icc a b) x‖ :=
        norm_add_le _ _
    _ ≤ C₁ * ρ₁ ^ n * (n.factorial : ℝ) ^ s + C₂ * ρ₂ ^ n * (n.factorial : ℝ) ^ s :=
        add_le_add (hf.2 n x hx) (hg.2 n x hx)
    _ ≤ C₁ * (max ρ₁ ρ₂) ^ n * (n.factorial : ℝ) ^ s +
          C₂ * (max ρ₁ ρ₂) ^ n * (n.factorial : ℝ) ^ s := by gcongr
    _ = (C₁ + C₂) * (max ρ₁ ρ₂) ^ n * (n.factorial : ℝ) ^ s := by ring

/-- Scalar multiple `c • f` of a spatial Gevrey function on `Icc a b` (`a < b`). -/
theorem IsSpatialGevreyOn.const_smul {s C ρ a b : ℝ} {f : ℝ → E}
    (hab : a < b) (c : ℝ) (hf : IsSpatialGevreyOn s C ρ f (Icc a b)) :
    IsSpatialGevreyOn s (|c| * C) ρ (fun x ↦ c • f x) (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hf.1.const_smul c, fun n x hx ↦ ?_⟩
  have hsmul : iteratedDerivWithin n (fun x ↦ c • f x) (Icc a b) x =
      c • iteratedDerivWithin n f (Icc a b) x :=
    iteratedDerivWithin_const_smul hx hu c ((hf.1 x hx).of_le (by simp))
  rw [hsmul, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖iteratedDerivWithin n f (Icc a b) x‖
      ≤ |c| * (C * ρ ^ n * (n.factorial : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left (hf.2 n x hx) (abs_nonneg c)
    _ = |c| * C * ρ ^ n * (n.factorial : ℝ) ^ s := by ring

end SpatialGevrey

/-! ### Algebra, reciprocal, and second-order recursion for scalar Gevrey functions -/

/-- Product of two spatial Gevrey-`s` functions (`1 ≤ s`) on `Icc a b` (`a < b`). -/
theorem IsSpatialGevreyOn.mul {s C₁ ρ₁ C₂ ρ₂ a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hs : 1 ≤ s) (hC₁ : 0 ≤ C₁) (hρ₁ : 0 ≤ ρ₁) (hC₂ : 0 ≤ C₂) (hρ₂ : 0 ≤ ρ₂)
    (hf : IsSpatialGevreyOn s C₁ ρ₁ f (Icc a b))
    (hg : IsSpatialGevreyOn s C₂ ρ₂ g (Icc a b)) :
    IsSpatialGevreyOn s (C₁ * C₂) (2 * max ρ₁ ρ₂) (fun x ↦ f x * g x) (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set ρ := max ρ₁ ρ₂
  refine ⟨hf.1.mul hg.1, fun n x hx ↦ ?_⟩
  have hmul : iteratedDerivWithin n (fun x ↦ f x * g x) (Icc a b) x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        iteratedDerivWithin k f (Icc a b) x * iteratedDerivWithin (n - k) g (Icc a b) x := by
    change iteratedDerivWithin n (f * g) (Icc a b) x = _
    exact iteratedDerivWithin_mul (n := n) hx hu ((hf.1 x hx).of_le (by simp))
      ((hg.1 x hx).of_le (by simp))
  rw [hmul]
  calc ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          iteratedDerivWithin k f (Icc a b) x * iteratedDerivWithin (n - k) g (Icc a b) x‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖(n.choose k : ℝ) *
          iteratedDerivWithin k f (Icc a b) x * iteratedDerivWithin (n - k) g (Icc a b) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), C₁ * C₂ * ρ ^ n * (n.factorial : ℝ) ^ s := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hb1 : ‖iteratedDerivWithin k f (Icc a b) x‖ ≤ C₁ * ρ ^ k * (k.factorial : ℝ) ^ s :=
          (hf.2 k x hx).trans <| mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁ (le_max_left _ _) k) hC₁)
            (by positivity)
        have hb2 : ‖iteratedDerivWithin (n - k) g (Icc a b) x‖ ≤
            C₂ * ρ ^ (n - k) * ((n - k).factorial : ℝ) ^ s :=
          (hg.2 (n - k) x hx).trans <| mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₂ (le_max_right _ _) _) hC₂)
            (by positivity)
        have hprod : ‖iteratedDerivWithin k f (Icc a b) x‖ *
            ‖iteratedDerivWithin (n - k) g (Icc a b) x‖ ≤
            (C₁ * ρ ^ k * (k.factorial : ℝ) ^ s) *
              (C₁ * 0 + C₂ * ρ ^ (n - k) * ((n - k).factorial : ℝ) ^ s) := by
          simpa using mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        simp only [mul_zero, zero_add] at hprod
        calc (n.choose k : ℝ) * ‖iteratedDerivWithin k f (Icc a b) x‖ *
              ‖iteratedDerivWithin (n - k) g (Icc a b) x‖
            = (n.choose k : ℝ) * (‖iteratedDerivWithin k f (Icc a b) x‖ *
                ‖iteratedDerivWithin (n - k) g (Icc a b) x‖) := by ring
          _ ≤ (n.choose k : ℝ) * ((C₁ * ρ ^ k * (k.factorial : ℝ) ^ s) *
                (C₂ * ρ ^ (n - k) * ((n - k).factorial : ℝ) ^ s)) :=
              mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
          _ = C₁ * C₂ * (ρ ^ k * ρ ^ (n - k)) *
                ((n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s) := by ring
          _ = C₁ * C₂ * ρ ^ n *
                ((n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s) := by
              rw [← pow_add, Nat.add_sub_of_le hkn]
          _ ≤ C₁ * C₂ * ρ ^ n * (n.factorial : ℝ) ^ s :=
              mul_le_mul_of_nonneg_left (choose_mul_factorial_rpow_le hs hkn) (by positivity)
    _ = (n + 1 : ℝ) * (C₁ * C₂ * ρ ^ n * (n.factorial : ℝ) ^ s) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * (C₁ * C₂ * ρ ^ n * (n.factorial : ℝ) ^ s) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast succ_le_two_pow n
    _ = C₁ * C₂ * (2 * ρ) ^ n * (n.factorial : ℝ) ^ s := by rw [mul_pow]; ring

/-- Explicit reciprocal Gevrey rate constant `max(|ρ|, 1) * (2 + |C| / c)` depending only on
`C, ρ, c`. -/
@[expose] noncomputable def gevreyInvRho (C ρ c : ℝ) : ℝ :=
  max |ρ| 1 * (2 + |C| / c)

lemma gevreyInvRho_def (C ρ c : ℝ) : gevreyInvRho C ρ c = max |ρ| 1 * (2 + |C| / c) := rfl

lemma gevreyInvRho_pos (C ρ : ℝ) {c : ℝ} (hc : 0 < c) : 0 < gevreyInvRho C ρ c := by
  have h1 : 0 < max |ρ| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2 : 0 ≤ |C| / c := div_nonneg (abs_nonneg C) hc.le
  exact mul_pos h1 (by linarith)

/-- Reciprocal closure of spatial Gevrey-`s` functions (`1 ≤ s`) bounded below by `c > 0` on
`Icc a b` (`a < b`), with explicit constants `c⁻¹` and `gevreyInvRho C ρ c` depending only on
`C, ρ, c`. -/
theorem IsSpatialGevreyOn.inv_explicit {s C ρ c a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hs : 1 ≤ s) (hc : 0 < c)
    (hf : IsSpatialGevreyOn s C ρ f (Icc a b)) (hfc : ∀ x ∈ Icc a b, c ≤ f x) :
    IsSpatialGevreyOn s c⁻¹ (gevreyInvRho C ρ c) (fun x ↦ (f x)⁻¹) (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hf_ne : ∀ x ∈ Icc a b, f x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hc (hfc x hx)).ne'
  have hcinv : ContDiffOn ℝ ∞ (fun x ↦ (f x)⁻¹) (Icc a b) := hf.1.inv hf_ne
  refine ⟨hcinv, ?_⟩
  set ρ₀ := max |ρ| 1
  set η := 2 + |C| / c
  have hη1 : 1 < η := by
    have : 0 ≤ |C| / c := div_nonneg (abs_nonneg C) hc.le
    linarith
  have hη_sub : |C| / c ≤ η - 1 := by linarith
  have hf_bound : ∀ k : ℕ, ∀ x ∈ Icc a b,
      ‖iteratedDerivWithin k f (Icc a b) x‖ ≤ |C| * ρ₀ ^ k * (k.factorial : ℝ) ^ s := by
    intro k x hx
    have hfac_nn : 0 ≤ (k.factorial : ℝ) ^ s := by positivity
    calc ‖iteratedDerivWithin k f (Icc a b) x‖
        ≤ C * ρ ^ k * (k.factorial : ℝ) ^ s := hf.2 k x hx
      _ ≤ |C * ρ ^ k * (k.factorial : ℝ) ^ s| := le_abs_self _
      _ = |C| * |ρ| ^ k * (k.factorial : ℝ) ^ s := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hfac_nn]
      _ ≤ |C| * ρ₀ ^ k * (k.factorial : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg ρ) (le_max_left _ _) k)
              (abs_nonneg C))
            hfac_nn
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    have hfx_pos : 0 < f x := lt_of_lt_of_le hc (hfc x hx)
    have hinv_le : ‖(f x)⁻¹‖ ≤ c⁻¹ := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hfx_pos.le)]
      exact inv_anti₀ hc (hfc x hx)
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hinv_le
    · have hprod_eq : ∀ y ∈ Icc a b, f y * (f y)⁻¹ = 1 := fun y hy ↦ mul_inv_cancel₀ (hf_ne y hy)
      have hderiv_one : iteratedDerivWithin n (f * fun y ↦ (f y)⁻¹) (Icc a b) x = 0 := by
        have heq : EqOn (f * fun y ↦ (f y)⁻¹) (fun _ ↦ (1 : ℝ)) (Icc a b) := hprod_eq
        rw [iteratedDerivWithin_congr heq hx]
        simp [iteratedDerivWithin_const, hn]
      have hleib := iteratedDerivWithin_mul (s := Icc a b) (n := n) hx hu
        ((hf.1 x hx).of_le (by simp)) ((hcinv x hx).of_le (by simp))
      rw [hderiv_one, Finset.sum_range_succ'] at hleib
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDerivWithin_zero,
        Nat.sub_zero] at hleib
      have hrec : iteratedDerivWithin n (fun y ↦ (f y)⁻¹) (Icc a b) x =
          -(f x)⁻¹ * ∑ j ∈ Finset.range n,
            (n.choose (j + 1) : ℝ) * iteratedDerivWithin (j + 1) f (Icc a b) x *
              iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x := by
        apply mul_left_cancel₀ hfx_pos.ne'
        calc f x * iteratedDerivWithin n (fun y ↦ (f y)⁻¹) (Icc a b) x
            = -∑ j ∈ Finset.range n,
                (n.choose (j + 1) : ℝ) * iteratedDerivWithin (j + 1) f (Icc a b) x *
                  iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x := by linarith
          _ = f x * (-(f x)⁻¹ * ∑ j ∈ Finset.range n,
                (n.choose (j + 1) : ℝ) * iteratedDerivWithin (j + 1) f (Icc a b) x *
                  iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x) := by
              rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hfx_pos.ne', neg_one_mul]
      rw [hrec, norm_mul, norm_neg]
      have hsum_bound :
          ‖∑ j ∈ Finset.range n,
            (n.choose (j + 1) : ℝ) * iteratedDerivWithin (j + 1) f (Icc a b) x *
              iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x‖ ≤
          |C| * c⁻¹ * ρ₀ ^ n * (n.factorial : ℝ) ^ s * (η ^ n / (η - 1)) := by
        calc ‖∑ j ∈ Finset.range n,
                (n.choose (j + 1) : ℝ) * iteratedDerivWithin (j + 1) f (Icc a b) x *
                  iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x‖
            ≤ ∑ j ∈ Finset.range n,
                ‖(n.choose (j + 1) : ℝ) * iteratedDerivWithin (j + 1) f (Icc a b) x *
                  iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range n,
                |C| * c⁻¹ * ρ₀ ^ n *
                  ((n.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) ^ s *
                    ((n - (j + 1)).factorial : ℝ) ^ s * η ^ (n - (j + 1))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjlt : j + 1 ≤ n := Finset.mem_range.mp hj
              have hsub_lt : n - (j + 1) < n := by omega
              rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
              have hb_f := hf_bound (j + 1) x hx
              have hb_inv := ih (n - (j + 1)) hsub_lt x hx
              have hprod : ‖iteratedDerivWithin (j + 1) f (Icc a b) x‖ *
                  ‖iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x‖ ≤
                  (|C| * ρ₀ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ s) *
                    (c⁻¹ * (ρ₀ * η) ^ (n - (j + 1)) * ((n - (j + 1)).factorial : ℝ) ^ s) :=
                mul_le_mul hb_f hb_inv (norm_nonneg _) (by positivity)
              calc (n.choose (j + 1) : ℝ) * ‖iteratedDerivWithin (j + 1) f (Icc a b) x‖ *
                    ‖iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x‖
                  = (n.choose (j + 1) : ℝ) * (‖iteratedDerivWithin (j + 1) f (Icc a b) x‖ *
                      ‖iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x‖) := by ring
                _ ≤ (n.choose (j + 1) : ℝ) *
                      ((|C| * ρ₀ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ s) *
                        (c⁻¹ * (ρ₀ * η) ^ (n - (j + 1)) *
                          ((n - (j + 1)).factorial : ℝ) ^ s)) :=
                    mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
                _ = |C| * c⁻¹ * (ρ₀ ^ (j + 1) * ρ₀ ^ (n - (j + 1))) *
                      ((n.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) ^ s *
                        ((n - (j + 1)).factorial : ℝ) ^ s * η ^ (n - (j + 1))) := by
                    rw [mul_pow]; ring
                _ = |C| * c⁻¹ * ρ₀ ^ n *
                      ((n.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) ^ s *
                        ((n - (j + 1)).factorial : ℝ) ^ s * η ^ (n - (j + 1))) := by
                    rw [← pow_add, Nat.add_sub_of_le hjlt]
          _ = |C| * c⁻¹ * ρ₀ ^ n *
                ∑ j ∈ Finset.range n,
                  (n.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) ^ s *
                    ((n - (j + 1)).factorial : ℝ) ^ s * η ^ (n - (j + 1)) := by
              rw [← Finset.mul_sum]
          _ ≤ |C| * c⁻¹ * ρ₀ ^ n * ((n.factorial : ℝ) ^ s * (η ^ n / (η - 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hstep :
                  ∑ j ∈ Finset.range n,
                    (n.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) ^ s *
                      ((n - (j + 1)).factorial : ℝ) ^ s * η ^ (n - (j + 1)) ≤
                  ∑ j ∈ Finset.range n, (n.factorial : ℝ) ^ s * η ^ (n - (j + 1)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjlt : j + 1 ≤ n := Finset.mem_range.mp hj
                exact mul_le_mul_of_nonneg_right (choose_mul_factorial_rpow_le hs hjlt)
                  (pow_nonneg (by linarith) _)
              have hgeom : ∑ j ∈ Finset.range n, η ^ (n - (j + 1)) ≤ η ^ n / (η - 1) := by
                have hbij : ∑ j ∈ Finset.range n, η ^ (n - (j + 1)) =
                    ∑ m ∈ Finset.range n, η ^ m := by
                  refine Finset.sum_nbij' (fun j ↦ n - (j + 1)) (fun m ↦ n - (m + 1))
                    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
                    (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
                    (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
                    (fun m hm ↦ by have := Finset.mem_range.mp hm; omega)
                    (fun _ _ ↦ rfl)
                rw [hbij, geom_sum_eq (ne_of_gt hη1), div_le_div_iff_of_pos_right (sub_pos.mpr hη1)]
                linarith
              calc _ ≤ ∑ j ∈ Finset.range n, (n.factorial : ℝ) ^ s * η ^ (n - (j + 1)) := hstep
                _ = (n.factorial : ℝ) ^ s * ∑ j ∈ Finset.range n, η ^ (n - (j + 1)) := by
                    rw [Finset.mul_sum]
                _ ≤ (n.factorial : ℝ) ^ s * (η ^ n / (η - 1)) :=
                    mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = |C| * c⁻¹ * ρ₀ ^ n * (n.factorial : ℝ) ^ s * (η ^ n / (η - 1)) := by ring
      have hrat : (|C| / c) / (η - 1) ≤ 1 := by
        rw [div_le_one (sub_pos.mpr hη1)]
        exact hη_sub
      calc ‖(f x)⁻¹‖ * ‖∑ j ∈ Finset.range n,
              (n.choose (j + 1) : ℝ) * iteratedDerivWithin (j + 1) f (Icc a b) x *
                iteratedDerivWithin (n - (j + 1)) (fun y ↦ (f y)⁻¹) (Icc a b) x‖
          ≤ c⁻¹ * (|C| * c⁻¹ * ρ₀ ^ n * (n.factorial : ℝ) ^ s * (η ^ n / (η - 1))) :=
            mul_le_mul hinv_le hsum_bound (norm_nonneg _) (inv_nonneg.mpr hc.le)
        _ = ((|C| / c) / (η - 1)) * (c⁻¹ * (ρ₀ * η) ^ n * (n.factorial : ℝ) ^ s) := by
            rw [mul_pow, div_eq_mul_inv |C| c]; ring
        _ ≤ 1 * (c⁻¹ * (ρ₀ * η) ^ n * (n.factorial : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = c⁻¹ * (gevreyInvRho C ρ c) ^ n * (n.factorial : ℝ) ^ s := by rw [one_mul]; rfl

/-- Existential form of reciprocal Gevrey closure on `Icc a b` (`a < b`, `1 ≤ s`, `f ≥ c > 0`). -/
theorem IsSpatialGevreyOn.inv {s C ρ c a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hs : 1 ≤ s) (hc : 0 < c)
    (hf : IsSpatialGevreyOn s C ρ f (Icc a b)) (hfc : ∀ x ∈ Icc a b, c ≤ f x) :
    ∃ C' ρ', 0 < C' ∧ 0 < ρ' ∧ IsSpatialGevreyOn s C' ρ' (fun x ↦ (f x)⁻¹) (Icc a b) :=
  ⟨c⁻¹, gevreyInvRho C ρ c, inv_pos.mpr hc, gevreyInvRho_pos C ρ hc,
    hf.inv_explicit hab hs hc hfc⟩

/-! ### Second-order Gevrey recursion (`lem:gevrey-recursion`) -/

/-- Explicit step-growth constant `K₁` for the second-order Gevrey recursion
`u (j + 1) x = B x * iteratedDerivWithin 2 (u j) (Icc a b) x`. -/
@[expose] noncomputable def gevreyRecK1 (s C_B γ_B γ₀ : ℝ) : ℝ :=
  (4 : ℝ) ^ s * (2 * max C_B 0 + 1) * (max γ₀ (max (2 * γ_B) 1)) ^ 2

/-- Explicit derivative-growth constant `K₂` for the second-order Gevrey recursion. -/
@[expose] noncomputable def gevreyRecK2 (s γ_B γ₀ : ℝ) : ℝ :=
  (2 : ℝ) ^ s * max γ₀ (max (2 * γ_B) 1)

lemma gevreyRecK1_pos (s C_B γ_B γ₀ : ℝ) : 0 < gevreyRecK1 s C_B γ_B γ₀ := by
  have h1 : 0 < (4 : ℝ) ^ s := by positivity
  have h2 : 0 < 2 * max C_B 0 + 1 := by have := le_max_right C_B 0; linarith
  have h3 : 0 < max γ₀ (max (2 * γ_B) 1) :=
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  exact mul_pos (mul_pos h1 h2) (pow_pos h3 2)

lemma gevreyRecK2_pos (s γ_B γ₀ : ℝ) : 0 < gevreyRecK2 s γ_B γ₀ := by
  have h1 : 0 < (2 : ℝ) ^ s := by positivity
  have h2 : 0 < max γ₀ (max (2 * γ_B) 1) :=
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  exact mul_pos h1 h2

private lemma iteratedDerivWithin_add_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} {f : ℝ → E} (m n : ℕ) :
    iteratedDerivWithin (n + m) f S = iteratedDerivWithin n (iteratedDerivWithin m f S) S := by
  induction n with
  | zero => ext x; simp
  | succ n ih => rw [Nat.succ_add, iteratedDerivWithin_succ, iteratedDerivWithin_succ, ih]

/-- **Second-order Gevrey recursion**: if `1 ≤ s`, `a < b`, `B` is Gevrey-`s` on `Icc a b` with
constants `C_B, γ_B`, `u 0` is Gevrey-`s` on `Icc a b` with constants `C₀ ≥ 0, γ₀`, and
`u (j + 1) x = B x * iteratedDerivWithin 2 (u j) (Icc a b) x`, then every `u j` is `C^∞` on
`Icc a b` and satisfies
`‖iteratedDerivWithin n (u j) (Icc a b) x‖ ≤ C₀ * K₁^j * K₂^n * ((2 * j)!)^s * (n!)^s`
with explicit `K₁ = gevreyRecK1 s C_B γ_B γ₀ > 0` and `K₂ = gevreyRecK2 s γ_B γ₀ > 0`. -/
theorem gevrey_recursion {s C_B γ_B C₀ γ₀ a b : ℝ} {B : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hab : a < b) (hs : 1 ≤ s) (hC₀ : 0 ≤ C₀)
    (hB : IsSpatialGevreyOn s C_B γ_B B (Icc a b))
    (hu0 : IsSpatialGevreyOn s C₀ γ₀ (u 0) (Icc a b))
    (hrec : ∀ j : ℕ, u (j + 1) = fun x ↦ B x * iteratedDerivWithin 2 (u j) (Icc a b) x) :
    ∀ j : ℕ, ContDiffOn ℝ ∞ (u j) (Icc a b) ∧
      ∀ n : ℕ, ∀ x ∈ Icc a b,
        ‖iteratedDerivWithin n (u j) (Icc a b) x‖ ≤
          C₀ * (gevreyRecK1 s C_B γ_B γ₀) ^ j * (gevreyRecK2 s γ_B γ₀) ^ n *
            ((2 * j).factorial : ℝ) ^ s * (n.factorial : ℝ) ^ s := by
  have hu_diff : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsmooth : ∀ j : ℕ, ContDiffOn ℝ ∞ (u j) (Icc a b) := by
    intro j
    induction j with
    | zero => exact hu0.1
    | succ j ih =>
      rw [hrec j]
      have h2 : ContDiffOn ℝ ∞ (iteratedDerivWithin 2 (u j) (Icc a b)) (Icc a b) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
        refine ContDiffOn.derivWithin (n := ∞) ?_ hu_diff (m := ∞) (by simp)
        rw [iteratedDerivWithin_one]
        exact ih.derivWithin hu_diff (m := ∞) (by simp)
      exact hB.1.mul h2
  set γ := max γ₀ (max (2 * γ_B) 1)
  have hγ1 : 1 ≤ γ := (le_max_right _ _).trans (le_max_right _ _)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  set M := (2 * max C_B 0 + 1) * γ ^ 2
  have hM_pos : 0 < M := by
    have : 0 < 2 * max C_B 0 + 1 := by have := le_max_right C_B 0; linarith
    positivity
  have hinter : ∀ j n : ℕ, ∀ x ∈ Icc a b,
      ‖iteratedDerivWithin n (u j) (Icc a b) x‖ ≤
        C₀ * M ^ j * γ ^ n * ((n + 2 * j).factorial : ℝ) ^ s := by
    intro j
    induction j with
    | zero =>
      intro n x hx
      simp only [pow_zero, mul_one, mul_zero, add_zero]
      by_cases hγ₀ : 0 ≤ γ₀
      · exact (hu0.2 n x hx).trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ₀ (le_max_left _ _) n) hC₀)
          (by positivity)
      · calc ‖iteratedDerivWithin n (u 0) (Icc a b) x‖
            ≤ C₀ * γ₀ ^ n * (n.factorial : ℝ) ^ s := hu0.2 n x hx
          _ ≤ C₀ * 1 ^ n * (n.factorial : ℝ) ^ s := by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · have h0 := hu0.2 1 x hx
                simp only [pow_one, Nat.factorial_one, Nat.cast_one, Real.one_rpow, mul_one] at h0
                have hC0_eq : C₀ = 0 := by
                  by_contra hne
                  have hcpos : 0 < C₀ := lt_of_le_of_ne hC₀ (Ne.symm hne)
                  have : C₀ * γ₀ < 0 := mul_neg_of_pos_of_neg hcpos (by linarith)
                  linarith [norm_nonneg (iteratedDerivWithin 1 (u 0) (Icc a b) x)]
                simp [hC0_eq]
          _ ≤ C₀ * γ ^ n * (n.factorial : ℝ) ^ s :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hγ1 n) hC₀)
                (by positivity)
    | succ j ih =>
      intro n x hx
      rw [hrec j]
      have hleib : iteratedDerivWithin n
          (fun x ↦ B x * iteratedDerivWithin 2 (u j) (Icc a b) x) (Icc a b) x =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
            iteratedDerivWithin k B (Icc a b) x *
            iteratedDerivWithin (n - k) (iteratedDerivWithin 2 (u j) (Icc a b)) (Icc a b) x := by
        have h2smooth : ContDiffOn ℝ ∞ (iteratedDerivWithin 2 (u j) (Icc a b)) (Icc a b) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
          refine ContDiffOn.derivWithin (n := ∞) ?_ hu_diff (m := ∞) (by simp)
          rw [iteratedDerivWithin_one]
          exact (hsmooth j).derivWithin hu_diff (m := ∞) (by simp)
        change iteratedDerivWithin n (B * iteratedDerivWithin 2 (u j) (Icc a b)) (Icc a b) x = _
        exact iteratedDerivWithin_mul (n := n) hx hu_diff ((hB.1 x hx).of_le (by simp))
          ((h2smooth x hx).of_le (by simp))
      rw [hleib]
      set N := n + 2 * (j + 1)
      calc ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
              iteratedDerivWithin k B (Icc a b) x *
              iteratedDerivWithin (n - k) (iteratedDerivWithin 2 (u j) (Icc a b)) (Icc a b) x‖
          ≤ ∑ k ∈ Finset.range (n + 1),
              ‖(n.choose k : ℝ) * iteratedDerivWithin k B (Icc a b) x *
                iteratedDerivWithin (n - k) (iteratedDerivWithin 2 (u j) (Icc a b)) (Icc a b) x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              max C_B 0 * C₀ * M ^ j * γ ^ (n + 2) * (N.factorial : ℝ) ^ s * (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [← iteratedDerivWithin_add_eq 2 (n - k), norm_mul, norm_mul,
              Real.norm_of_nonneg (Nat.cast_nonneg _)]
            have hBk : ‖iteratedDerivWithin k B (Icc a b) x‖ ≤
                max C_B 0 * (γ / 2) ^ k * (k.factorial : ℝ) ^ s := by
              by_cases hCB : 0 ≤ C_B
              · have hγB_le : γ_B ≤ γ / 2 := by
                  have : 2 * γ_B ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
                  linarith
                by_cases hγB0 : 0 ≤ γ_B
                · calc ‖iteratedDerivWithin k B (Icc a b) x‖
                      ≤ C_B * γ_B ^ k * (k.factorial : ℝ) ^ s := hB.2 k x hx
                    _ = max C_B 0 * γ_B ^ k * (k.factorial : ℝ) ^ s := by rw [max_eq_left hCB]
                    _ ≤ max C_B 0 * (γ / 2) ^ k * (k.factorial : ℝ) ^ s :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγB0 hγB_le k)
                            (le_max_right _ _)) (by positivity)
                · by_cases hk0 : k = 0
                  · subst hk0
                    simpa [max_eq_left hCB] using hB.2 0 x hx
                  · have hB1 := hB.2 1 x hx
                    simp only [pow_one, Nat.factorial_one, Nat.cast_one, Real.one_rpow,
                      mul_one] at hB1
                    have hCB0 : C_B = 0 := by
                      by_contra hne
                      have : C_B * γ_B < 0 := mul_neg_of_pos_of_neg
                        (lt_of_le_of_ne hCB (Ne.symm hne)) (by linarith)
                      linarith [norm_nonneg (iteratedDerivWithin 1 B (Icc a b) x)]
                    subst hCB0
                    have := hB.2 k x hx
                    simp only [zero_mul, norm_le_zero_iff] at this
                    simp [this]
              · have hB0 := hB.2 0 x hx
                simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
                  mul_one] at hB0
                linarith [norm_nonneg (iteratedDerivWithin 0 B (Icc a b) x)]
            have huj : ‖iteratedDerivWithin (n - k + 2) (u j) (Icc a b) x‖ ≤
                C₀ * M ^ j * γ ^ (n - k + 2) * ((N - k).factorial : ℝ) ^ s := by
              have heq : n - k + 2 + 2 * j = N - k := by omega
              simpa [heq] using ih (n - k + 2) x hx
            have hprod := mul_le_mul hBk huj (norm_nonneg _) (by positivity)
            have hchoose_le : (n.choose k : ℝ) * (k.factorial : ℝ) ^ s *
                ((N - k).factorial : ℝ) ^ s ≤ (N.factorial : ℝ) ^ s := by
              have hN : n ≤ N := by omega
              have h1 : (n.choose k : ℝ) ≤ (N.choose k : ℝ) := by
                exact_mod_cast Nat.choose_le_choose k hN
              calc (n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((N - k).factorial : ℝ) ^ s
                  ≤ (N.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((N - k).factorial : ℝ) ^ s := by
                    gcongr
                _ ≤ (N.factorial : ℝ) ^ s := choose_mul_factorial_rpow_le hs (hkn.trans hN)
            have hγpow : (γ / 2) ^ k * γ ^ (n - k + 2) = γ ^ (n + 2) * (1 / 2 : ℝ) ^ k := by
              rw [div_eq_mul_inv, mul_pow, inv_eq_one_div]
              calc γ ^ k * (1 / 2 : ℝ) ^ k * γ ^ (n - k + 2)
                  = (γ ^ k * γ ^ (n - k + 2)) * (1 / 2 : ℝ) ^ k := by ring
                _ = γ ^ (n + 2) * (1 / 2 : ℝ) ^ k := by
                    rw [← pow_add]; congr 2; omega
            calc (n.choose k : ℝ) * ‖iteratedDerivWithin k B (Icc a b) x‖ *
                  ‖iteratedDerivWithin (n - k + 2) (u j) (Icc a b) x‖
                = (n.choose k : ℝ) * (‖iteratedDerivWithin k B (Icc a b) x‖ *
                    ‖iteratedDerivWithin (n - k + 2) (u j) (Icc a b) x‖) := by ring
              _ ≤ (n.choose k : ℝ) *
                    ((max C_B 0 * (γ / 2) ^ k * (k.factorial : ℝ) ^ s) *
                      (C₀ * M ^ j * γ ^ (n - k + 2) * ((N - k).factorial : ℝ) ^ s)) :=
                  mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
              _ = max C_B 0 * C₀ * M ^ j * ((γ / 2) ^ k * γ ^ (n - k + 2)) *
                    ((n.choose k : ℝ) * (k.factorial : ℝ) ^ s *
                      ((N - k).factorial : ℝ) ^ s) := by ring
              _ = max C_B 0 * C₀ * M ^ j * γ ^ (n + 2) * (1 / 2 : ℝ) ^ k *
                    ((n.choose k : ℝ) * (k.factorial : ℝ) ^ s *
                      ((N - k).factorial : ℝ) ^ s) := by rw [hγpow]; ring
              _ ≤ max C_B 0 * C₀ * M ^ j * γ ^ (n + 2) * (1 / 2 : ℝ) ^ k *
                    (N.factorial : ℝ) ^ s :=
                  mul_le_mul_of_nonneg_left hchoose_le (by positivity)
              _ = max C_B 0 * C₀ * M ^ j * γ ^ (n + 2) * (N.factorial : ℝ) ^ s *
                    (1 / 2 : ℝ) ^ k := by ring
        _ = max C_B 0 * C₀ * M ^ j * γ ^ (n + 2) * (N.factorial : ℝ) ^ s *
              ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
        _ ≤ max C_B 0 * C₀ * M ^ j * γ ^ (n + 2) * (N.factorial : ℝ) ^ s * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num)]
            have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
            linarith [show ((1 / 2 : ℝ) ^ (n + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (n + 1) by ring]
        _ ≤ C₀ * M ^ (j + 1) * γ ^ n * (N.factorial : ℝ) ^ s := by
            have h2CB : 2 * max C_B 0 * γ ^ 2 ≤ M := by
              dsimp [M]; nlinarith [pow_nonneg hγ_pos.le 2]
            calc max C_B 0 * C₀ * M ^ j * γ ^ (n + 2) * (N.factorial : ℝ) ^ s * 2
                = (2 * max C_B 0 * γ ^ 2) * (C₀ * M ^ j * γ ^ n * (N.factorial : ℝ) ^ s) := by
                  rw [pow_add]; ring
              _ ≤ M * (C₀ * M ^ j * γ ^ n * (N.factorial : ℝ) ^ s) :=
                  mul_le_mul_of_nonneg_right h2CB (by positivity)
              _ = C₀ * M ^ (j + 1) * γ ^ n * (N.factorial : ℝ) ^ s := by rw [pow_succ]; ring
  intro j
  refine ⟨hsmooth j, fun n x hx ↦ ?_⟩
  have h1 := hinter j n x hx
  have hfac : ((n + 2 * j).factorial : ℝ) ^ s ≤
      ((2 : ℝ) ^ s) ^ n * ((4 : ℝ) ^ s) ^ j * ((2 * j).factorial : ℝ) ^ s *
        (n.factorial : ℝ) ^ s := by
    have hnat : ((n + 2 * j).factorial : ℝ) ≤
        (2 : ℝ) ^ (n + 2 * j) * (n.factorial : ℝ) * ((2 * j).factorial : ℝ) := by
      exact_mod_cast add_factorial_le n (2 * j)
    calc ((n + 2 * j).factorial : ℝ) ^ s
        ≤ ((2 : ℝ) ^ (n + 2 * j) * (n.factorial : ℝ) * ((2 * j).factorial : ℝ)) ^ s :=
          Real.rpow_le_rpow (by positivity) hnat (by positivity)
      _ = ((2 : ℝ) ^ (n + 2 * j)) ^ s * (n.factorial : ℝ) ^ s * ((2 * j).factorial : ℝ) ^ s := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ = ((2 : ℝ) ^ s) ^ n * ((4 : ℝ) ^ s) ^ j * ((2 * j).factorial : ℝ) ^ s *
            (n.factorial : ℝ) ^ s := by
          have h2pow : ((2 : ℝ) ^ (n + 2 * j)) ^ s = ((2 : ℝ) ^ s) ^ n * ((4 : ℝ) ^ s) ^ j := by
            rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) s,
              Real.rpow_mul (by positivity), Real.rpow_natCast, pow_mul (2 : ℝ) 2 j,
              show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast (4 : ℝ) j,
              ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) s, Real.rpow_mul (by positivity),
              Real.rpow_natCast]
          rw [h2pow]; ring
  calc ‖iteratedDerivWithin n (u j) (Icc a b) x‖
      ≤ C₀ * M ^ j * γ ^ n * ((n + 2 * j).factorial : ℝ) ^ s := h1
    _ ≤ C₀ * M ^ j * γ ^ n *
          (((2 : ℝ) ^ s) ^ n * ((4 : ℝ) ^ s) ^ j * ((2 * j).factorial : ℝ) ^ s *
            (n.factorial : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = C₀ * (gevreyRecK1 s C_B γ_B γ₀) ^ j * (gevreyRecK2 s γ_B γ₀) ^ n *
          ((2 * j).factorial : ℝ) ^ s * (n.factorial : ℝ) ^ s := by
        simp only [gevreyRecK1, gevreyRecK2, M, γ, mul_pow]
        ring

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness: `Real.exp` is spatially Gevrey-`s` on `Icc a b` (`a < b`,
`0 ≤ s`) with constants `C = Real.exp b` and `ρ = 1`. -/
theorem isSpatialGevreyOn_exp_Icc {s a b : ℝ} (hab : a < b) (hs : 0 ≤ s) :
    IsSpatialGevreyOn s (Real.exp b) 1 Real.exp (Icc a b) := by
  refine ⟨Real.contDiff_exp.contDiffOn, fun n x hx ↦ ?_⟩
  have hderiv : iteratedDerivWithin n Real.exp (Icc a b) x = Real.exp x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (Real.contDiff_exp (n := (n : ℕ))).contDiffAt hx]
    simpa using congrArg (fun f : ℝ → ℝ ↦ f x) (iteratedDeriv_exp_const_mul n 1)
  rw [hderiv, Real.norm_of_nonneg (Real.exp_pos x).le, one_pow, mul_one]
  have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) ^ s :=
    Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos n) hs
  calc Real.exp x ≤ Real.exp b := Real.exp_le_exp.mpr hx.2
    _ = Real.exp b * 1 := (mul_one _).symm
    _ ≤ Real.exp b * (n.factorial : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le

/-- Negative non-vacuity witness: `abs` is not spatially Gevrey on `Icc (-1) 1` for any
parameters `s, C, ρ`, since it fails to be differentiable at `0`. -/
theorem not_isSpatialGevreyOn_abs_Icc (s C ρ : ℝ) :
    ¬ IsSpatialGevreyOn s C ρ (fun x : ℝ ↦ |x|) (Icc (-1 : ℝ) 1) := by
  intro h
  have hdiffOn : DifferentiableOn ℝ (fun x : ℝ ↦ |x|) (Icc (-1 : ℝ) 1) :=
    h.1.differentiableOn (by simp)
  have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  exact not_differentiableAt_abs_zero (hdiffOn.differentiableAt hmem)

end PaperLib.Gevrey
