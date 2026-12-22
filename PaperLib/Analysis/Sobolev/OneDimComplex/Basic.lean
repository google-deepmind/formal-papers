module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Higher-Order One-Dimensional Sobolev Spaces on Open Sets

Under standard Lean axioms, this module constructs the real spatial weak derivative calculus
on arbitrary open subsets `Ω : Opens ℝ` and the complex Hilbert Sobolev scale
`Sobolev.HkOpen1D Ω k = W^{k,2}(Ω) ⊕ i W^{k,2}(Ω)` for every `k : ℕ`:

1. **Real 1D spatial weak derivatives on arbitrary `Ω : Opens ℝ`**:
   - `Sobolev.wkpOpenDeriv1D`: contractive spatial weak derivative
     `W^{k+1,2}(Ω) →L[ℝ] W^{k,2}(Ω)`.
   - `Sobolev.wkpOpenIterDeriv1D`: `j`-th spatial weak derivative
     `W^{k,2}(Ω) →L[ℝ] L²(Ω; ℝ)` for `j ≤ k`, compatible with `Wkp.lowerOrder` and
     `HasWeakLineDerivOn`, satisfying `‖u‖² = ∑ j : Fin (k + 1), ‖wkpOpenIterDeriv1D Ω j.1 k _ u‖²`.

2. **Complex Hilbert Sobolev scale `Sobolev.HkOpen1D Ω k`**:
   - Complete complex Hilbert space `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`.
   - Structural `ℂ`-linear operators `Sobolev.hkValueL` (injective, with order-0 isometric
     equivalence `Sobolev.hkZeroEquivLp`), `Sobolev.hkLowerOrderL`, `Sobolev.hkLowerOrderLeL`,
     `Sobolev.hkDerivL`, and `Sobolev.hkIterDerivL`, with exact inner-product and norm-squared
     sums over `j : Fin (k + 1)`.

## Main declarations

* `Sobolev.wkpOpenDeriv1D`, `Sobolev.wkpOpenIterDeriv1D`,
  `Sobolev.norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D`
* `Sobolev.HkOpen1D`, `Sobolev.hkValueL`, `Sobolev.hkValueL_injective`, `Sobolev.hkZeroEquivLp`,
  `Sobolev.hkLowerOrderL`, `Sobolev.hkLowerOrderLeL`, `Sobolev.hkDerivL`, `Sobolev.hkIterDerivL`,
  `Sobolev.inner_hkOpen1D_eq_sum`, `Sobolev.norm_sq_hkOpen1D_eq_sum`

## References

* Matteo Caggio, Filippo Dell'Oro, *Gevrey regularity for the Euler-Bernoulli beam equation with
  localized structural damping*, arXiv:2212.07110 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sobolev

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Real 1D Spatial Weak Derivatives on Arbitrary `Ω : Opens ℝ` -/

section RealOpen1D

private lemma norm_compLp_lie_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (e : E ≃ₗᵢ[ℝ] F) (f : Lp E 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ = ‖f‖ := by
  have hsq : ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      ((e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp f).mono fun x hx ↦ by
        dsimp only; rw [hx]; simp)
  have hL : 0 ≤ ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ := norm_nonneg _
  have hR : 0 ≤ ‖f‖ := norm_nonneg _
  nlinarith

private def iterGradStepOpenLIE (j : ℕ) :
    IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] IteratedGradient ℝ j where
  toFun A := A 1
  invFun v := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext; simp
  right_inv v := by change ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 1 = v; simp
  norm_map' A := by
    change ‖A 1‖ = ‖A‖
    refine le_antisymm (by simpa using A.le_opNorm 1)
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_)
    rw [show A x = x • A 1 by simpa using A.map_smul x (1 : ℝ), norm_smul, mul_comm]

private def iterGradInnerOpenLIE :
    (j : ℕ) → IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] IteratedGradient ℝ j
  | 0 => iterGradStepOpenLIE 0
  | j + 1 =>
    { toFun := fun A ↦ (iterGradInnerOpenLIE j).toLinearIsometry.toContinuousLinearMap.comp A
      invFun := fun B ↦
        (iterGradInnerOpenLIE j).symm.toLinearIsometry.toContinuousLinearMap.comp B
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp
      norm_map' := fun A ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
          simpa using A.le_opNorm x)
        (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ by
          simpa using ((iterGradInnerOpenLIE j).toLinearIsometry.toContinuousLinearMap.comp
            A).le_opNorm x) }

private def wkpOpenDeriv1DSpec (Ω : Opens ℝ) :
    (k : ℕ) → (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) →
      { d : Wkp (volume : Measure ℝ) Ω 2 k //
        Wkp.value k d = W1p.gradient (Wkp.firstOrder k u) ∧
        (match k, d, u with
        | 0, _, _ => True
        | m + 1, d, u =>
            Wkp.iteratedGradient m d =
              (iterGradInnerOpenLIE m).toLinearIsometry.toContinuousLinearMap.compLp
                (Wkp.iteratedGradient (m + 1) u)) }
  | 0, u => ⟨Wkp.iteratedGradient 0 u, ⟨by rw [Wkp.value_zero, Wkp.firstOrder_zero,
      Wkp.iteratedGradient_zero], trivial⟩⟩
  | 1, u =>
    let L := (iterGradInnerOpenLIE 0).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (Wkp.iteratedGradient 1 u)
    have hD : HasWeakFDerivOn (volume : Measure ℝ) Ω
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) (fun x ↦ innerSL ℝ (D x)) :=
      (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae_deriv
        ((L.coeFn_compLp (Wkp.iteratedGradient 1 u)).mono fun x hx ↦ by
          ext; have hLx : D x = (Wkp.iteratedGradient 1 u x) 1 := hx; simp [hLx])
    let d : Wkp (volume : Measure ℝ) Ω 2 1 :=
      W1p.mk (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) D hD
    ⟨d, ⟨by rw [Wkp.value_one, W1p.value_mk, Wkp.firstOrder_one, Wkp.iteratedGradient_zero],
      by change Wkp.iteratedGradient 0 d = D; rw [Wkp.iteratedGradient_zero, W1p.gradient_mk]⟩⟩
  | k + 2, u =>
    let prev := wkpOpenDeriv1DSpec Ω (k + 1) (Wkp.lowerOrder (k + 2) u)
    let Lk := (iterGradInnerOpenLIE k).toLinearIsometry.toContinuousLinearMap
    let L := (iterGradInnerOpenLIE (k + 1)).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (Wkp.iteratedGradient (k + 2) u)
    have hD : HasWeakFDerivOn (volume : Measure ℝ) Ω (Wkp.iteratedGradient k prev.val) D := by
      have hprev : Wkp.iteratedGradient k prev.val =
          Lk.compLp (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u)) := prev.property.2
      rw [hprev]
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp Lk).congr_ae
        (EventuallyEq.symm
          (Lk.coeFn_compLp (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u))))
        ).congr_ae_deriv ((L.coeFn_compLp _).mono fun x hx ↦ by rw [hx]; rfl)
    ⟨Wkp.mk k prev.val D hD, ⟨by rw [Wkp.value_mk, prev.property.1, ← Wkp.firstOrder_succ],
      Wkp.iteratedGradient_mk k prev.val D hD⟩⟩

private def wkpOpenDeriv1DAux (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) : Wkp (volume : Measure ℝ) Ω 2 k :=
  (wkpOpenDeriv1DSpec Ω k u).val

private lemma value_wkpOpenDeriv1DAux (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) :
    Wkp.value k (wkpOpenDeriv1DAux Ω k u) = W1p.gradient (Wkp.firstOrder k u) :=
  (wkpOpenDeriv1DSpec Ω k u).property.1

private lemma iteratedGradient_wkpOpenDeriv1DAux (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 2)) :
    Wkp.iteratedGradient k (wkpOpenDeriv1DAux Ω (k + 1) u) =
      (iterGradInnerOpenLIE k).toLinearIsometry.toContinuousLinearMap.compLp
        (Wkp.iteratedGradient (k + 1) u) :=
  (wkpOpenDeriv1DSpec Ω (k + 1) u).property.2

private lemma hasWeakLineDerivOn_wkpOpenDeriv1DAux (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) :
    HasWeakLineDerivOn (volume : Measure ℝ) Ω (Wkp.value (k + 1) u)
      (Wkp.value k (wkpOpenDeriv1DAux Ω k u)) (1 : ℝ) := by
  rw [value_wkpOpenDeriv1DAux, ← Wkp.value_firstOrder k u]
  simpa using (W1p.hasWeakFDerivOn (Wkp.firstOrder k u)).hasWeakLineDerivOn (1 : ℝ)

private lemma lowerOrder_wkpOpenDeriv1DAux (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 2)) :
    Wkp.lowerOrder k (wkpOpenDeriv1DAux Ω (k + 1) u) =
      wkpOpenDeriv1DAux Ω k (Wkp.lowerOrder (k + 1) u) :=
  Wkp.ext k (by
    rw [← Wkp.value_succ, value_wkpOpenDeriv1DAux, value_wkpOpenDeriv1DAux, Wkp.firstOrder_succ])

private lemma norm_wkpOpenDeriv1DAux_le (Ω : Opens ℝ) :
    ∀ (k : ℕ) (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)), ‖wkpOpenDeriv1DAux Ω k u‖ ≤ ‖u‖
  | 0, u => by simpa [wkpOpenDeriv1DAux, wkpOpenDeriv1DSpec] using Wkp.norm_iteratedGradient_le 0 u
  | k + 1, u => by
      have hsq : ‖wkpOpenDeriv1DAux Ω (k + 1) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k
            (wkpOpenDeriv1DAux Ω (k + 1) u),
          lowerOrder_wkpOpenDeriv1DAux, iteratedGradient_wkpOpenDeriv1DAux,
          norm_compLp_lie_open (iterGradInnerOpenLIE k),
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) u]
        nlinarith [norm_wkpOpenDeriv1DAux_le Ω k (Wkp.lowerOrder (k + 1) u),
          norm_nonneg (wkpOpenDeriv1DAux Ω k (Wkp.lowerOrder (k + 1) u)),
          norm_nonneg (Wkp.lowerOrder (k + 1) u)]
      have hL : 0 ≤ ‖wkpOpenDeriv1DAux Ω (k + 1) u‖ := norm_nonneg _
      have hR : 0 ≤ ‖u‖ := norm_nonneg _
      nlinarith

private def wkpOpenDeriv1DLinear (Ω : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Ω 2 (k + 1) →ₗ[ℝ] Wkp (volume : Measure ℝ) Ω 2 k where
  toFun := wkpOpenDeriv1DAux Ω k
  map_add' u v := by
    apply Wkp.ext k
    have h1 := hasWeakLineDerivOn_wkpOpenDeriv1DAux Ω k (u + v)
    have h2 :=
      (hasWeakLineDerivOn_wkpOpenDeriv1DAux Ω k u).add (hasWeakLineDerivOn_wkpOpenDeriv1DAux Ω k v)
    rw [Wkp.value_add] at h1 ⊢
    apply Lp.ext
    exact ((h1.congr_ae (Lp.coeFn_add (Wkp.value (k + 1) u) (Wkp.value (k + 1) v))).ae_eq h2).trans
      (Lp.coeFn_add (Wkp.value k (wkpOpenDeriv1DAux Ω k u))
        (Wkp.value k (wkpOpenDeriv1DAux Ω k v))).symm
  map_smul' c u := by
    apply Wkp.ext k
    have h1 := hasWeakLineDerivOn_wkpOpenDeriv1DAux Ω k (c • u)
    have h2 := (hasWeakLineDerivOn_wkpOpenDeriv1DAux Ω k u).const_smul c
    rw [Wkp.value_smul] at h1
    rw [RingHom.id_apply, Wkp.value_smul]
    apply Lp.ext
    exact ((h1.congr_ae (Lp.coeFn_smul c (Wkp.value (k + 1) u))).ae_eq h2).trans
      (Lp.coeFn_smul c (Wkp.value k (wkpOpenDeriv1DAux Ω k u))).symm

/-- The one-dimensional spatial weak derivative `∂_x : W^{k+1,2}(Ω) →L[ℝ] W^{k,2}(Ω)` on an
arbitrary open subset `Ω : Opens ℝ`. -/
def wkpOpenDeriv1D (Ω : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Ω 2 (k + 1) →L[ℝ] Wkp (volume : Measure ℝ) Ω 2 k :=
  (wkpOpenDeriv1DLinear Ω k).mkContinuous 1 fun u ↦ by
    simpa [wkpOpenDeriv1DLinear] using norm_wkpOpenDeriv1DAux_le Ω k u

/-- The `L²(Ω)` value of `wkpOpenDeriv1D Ω k u` is the weak line derivative of `Wkp.value (k + 1) u`
in direction `1`. -/
theorem hasWeakLineDerivOn_wkpOpenDeriv1D (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) :
    HasWeakLineDerivOn (volume : Measure ℝ) Ω (Wkp.value (k + 1) u)
      (Wkp.value k (wkpOpenDeriv1D Ω k u)) (1 : ℝ) :=
  hasWeakLineDerivOn_wkpOpenDeriv1DAux Ω k u

/-- `wkpOpenDeriv1D Ω k` is contractive (`‖wkpOpenDeriv1D Ω k‖ ≤ 1`). -/
theorem opNorm_wkpOpenDeriv1D_le (Ω : Opens ℝ) (k : ℕ) : ‖wkpOpenDeriv1D Ω k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise norm contractivity of `wkpOpenDeriv1D Ω k`. -/
theorem norm_wkpOpenDeriv1D_le (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) :
    ‖wkpOpenDeriv1D Ω k u‖ ≤ ‖u‖ :=
  norm_wkpOpenDeriv1DAux_le Ω k u

/-- `wkpOpenDeriv1D` commutes with `Wkp.lowerOrder`. -/
@[grind =]
theorem lowerOrder_wkpOpenDeriv1D (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 2)) :
    Wkp.lowerOrder k (wkpOpenDeriv1D Ω (k + 1) u) =
      wkpOpenDeriv1D Ω k (Wkp.lowerOrder (k + 1) u) :=
  lowerOrder_wkpOpenDeriv1DAux Ω k u

/-- The `L²(Ω)` value of `wkpOpenDeriv1D Ω k u` equals `W1p.gradient (Wkp.firstOrder k u)`. -/
theorem value_wkpOpenDeriv1D (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) :
    Wkp.value k (wkpOpenDeriv1D Ω k u) = W1p.gradient (Wkp.firstOrder k u) :=
  value_wkpOpenDeriv1DAux Ω k u

/-- Uniqueness characterization of `wkpOpenDeriv1D Ω k u` via `HasWeakLineDerivOn`. -/
theorem wkpOpenDeriv1D_eq_of_hasWeakLineDerivOn (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) (d : Wkp (volume : Measure ℝ) Ω 2 k)
    (hd : HasWeakLineDerivOn (volume : Measure ℝ) Ω (Wkp.value (k + 1) u) (Wkp.value k d) 1) :
    wkpOpenDeriv1D Ω k u = d :=
  Wkp.ext k (Lp.ext ((hasWeakLineDerivOn_wkpOpenDeriv1D Ω k u).ae_eq hd))

/-- The `j`-th spatial weak derivative `∂_x^j : W^{k,2}(Ω) →L[ℝ] L²(Ω; ℝ)` (`j ≤ k`) on an
arbitrary open subset `Ω : Opens ℝ`. -/
@[expose] def wkpOpenIterDeriv1D (Ω : Opens ℝ) : (j k : ℕ) → j ≤ k →
    Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)
  | 0, k, _ => Wkp.valueL k
  | j + 1, k + 1, hjk =>
    (wkpOpenIterDeriv1D Ω j k (Nat.le_of_succ_le_succ hjk)).comp (wkpOpenDeriv1D Ω k)

@[simp, grind =]
theorem wkpOpenIterDeriv1D_zero (Ω : Opens ℝ) (k : ℕ) (h0 : 0 ≤ k) :
    wkpOpenIterDeriv1D Ω 0 k h0 = Wkp.valueL k := rfl

theorem wkpOpenIterDeriv1D_zero_apply (Ω : Opens ℝ) (k : ℕ) (h0 : 0 ≤ k)
    (u : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenIterDeriv1D Ω 0 k h0 u = Wkp.value k u :=
  Wkp.valueL_apply k u

theorem wkpOpenIterDeriv1D_succ (Ω : Opens ℝ) (j k : ℕ) (hjk : j + 1 ≤ k + 1) :
    wkpOpenIterDeriv1D Ω (j + 1) (k + 1) hjk =
      (wkpOpenIterDeriv1D Ω j k (Nat.le_of_succ_le_succ hjk)).comp (wkpOpenDeriv1D Ω k) := rfl

@[grind =]
theorem wkpOpenIterDeriv1D_succ_apply (Ω : Opens ℝ) (j k : ℕ) (hjk : j + 1 ≤ k + 1)
    (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)) :
    wkpOpenIterDeriv1D Ω (j + 1) (k + 1) hjk u =
      wkpOpenIterDeriv1D Ω j k (Nat.le_of_succ_le_succ hjk) (wkpOpenDeriv1D Ω k u) := rfl

/-- `wkpOpenIterDeriv1D` is compatible with forgetting the highest weak derivative via
`Wkp.lowerOrder`. -/
@[simp, grind =]
theorem wkpOpenIterDeriv1D_lowerOrder (Ω : Opens ℝ) :
    ∀ (j k : ℕ) (hjk : j ≤ k) (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)),
      wkpOpenIterDeriv1D Ω j k hjk (Wkp.lowerOrder k u) =
        wkpOpenIterDeriv1D Ω j (k + 1) (Nat.le_succ_of_le hjk) u
  | 0, k, _, u => by
    rw [wkpOpenIterDeriv1D_zero_apply, wkpOpenIterDeriv1D_zero_apply]
    exact (Wkp.value_succ k u).symm
  | j + 1, k + 1, hjk, u => by
    rw [wkpOpenIterDeriv1D_succ_apply, wkpOpenIterDeriv1D_succ_apply, ← lowerOrder_wkpOpenDeriv1D]
    exact wkpOpenIterDeriv1D_lowerOrder Ω j k (Nat.le_of_succ_le_succ hjk)
      (wkpOpenDeriv1D Ω (k + 1) u)

/-- Adjacent iterated weak derivatives satisfy `HasWeakLineDerivOn` in direction `1`. -/
theorem hasWeakLineDerivOn_wkpOpenIterDeriv1D (Ω : Opens ℝ) :
    ∀ (j k : ℕ) (hjk : j + 1 ≤ k) (u : Wkp (volume : Measure ℝ) Ω 2 k),
      HasWeakLineDerivOn (volume : Measure ℝ) Ω
        (wkpOpenIterDeriv1D Ω j k (Nat.le_of_succ_le hjk) u)
        (wkpOpenIterDeriv1D Ω (j + 1) k hjk u) (1 : ℝ)
  | 0, k + 1, _, u => by
    rw [wkpOpenIterDeriv1D_zero_apply, wkpOpenIterDeriv1D_succ_apply, wkpOpenIterDeriv1D_zero_apply]
    exact hasWeakLineDerivOn_wkpOpenDeriv1D Ω k u
  | j + 1, k + 1, hjk, u => by
    rw [wkpOpenIterDeriv1D_succ_apply, wkpOpenIterDeriv1D_succ_apply]
    exact hasWeakLineDerivOn_wkpOpenIterDeriv1D Ω j k (Nat.le_of_succ_le_succ hjk)
      (wkpOpenDeriv1D Ω k u)

theorem norm_wkpOpenIterDeriv1D_self_eq_norm_iteratedGradient (Ω : Opens ℝ) :
    ∀ (k : ℕ) (u : Wkp (volume : Measure ℝ) Ω 2 (k + 1)),
      ‖wkpOpenIterDeriv1D Ω (k + 1) (k + 1) le_rfl u‖ = ‖Wkp.iteratedGradient k u‖
  | 0, u => by
    rw [wkpOpenIterDeriv1D_succ_apply, wkpOpenIterDeriv1D_zero, Wkp.valueL_apply,
      value_wkpOpenDeriv1D, Wkp.firstOrder_zero, Wkp.iteratedGradient_zero]
  | k + 1, u => by
    rw [wkpOpenIterDeriv1D_succ_apply,
      norm_wkpOpenIterDeriv1D_self_eq_norm_iteratedGradient Ω k (wkpOpenDeriv1D Ω (k + 1) u),
      show Wkp.iteratedGradient k (wkpOpenDeriv1D Ω (k + 1) u) =
        (iterGradInnerOpenLIE k).toLinearIsometry.toContinuousLinearMap.compLp
          (Wkp.iteratedGradient (k + 1) u) from iteratedGradient_wkpOpenDeriv1DAux Ω k u,
      norm_compLp_lie_open (iterGradInnerOpenLIE k)]

/-- **Exact Euclidean norm-squared decomposition on `W^{k,2}(Ω)`**:
`‖u‖² = ∑ j : Fin (k + 1), ‖wkpOpenIterDeriv1D Ω j.1 k _ u‖²`. -/
theorem norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D (Ω : Opens ℝ) :
    ∀ (k : ℕ) (u : Wkp (volume : Measure ℝ) Ω 2 k),
      ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ‖wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) u‖ ^ 2
  | 0, u => by
    rw [Fin.sum_univ_one]
    change ‖u‖ ^ 2 = ‖wkpOpenIterDeriv1D Ω 0 0 le_rfl u‖ ^ 2
    rw [wkpOpenIterDeriv1D_zero, Wkp.valueL_apply, Wkp.value_zero]
  | k + 1, u => by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u,
      norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D Ω k (Wkp.lowerOrder k u),
      ← norm_wkpOpenIterDeriv1D_self_eq_norm_iteratedGradient Ω k u]
    symm
    rw [Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖wkpOpenIterDeriv1D Ω j.val (k +
      1) (Nat.le_succ_of_le (Nat.lt_succ_iff.mp j.isLt)) u‖ ^ 2 = _
    rw [wkpOpenIterDeriv1D_lowerOrder]

theorem opNorm_wkpOpenIterDeriv1D_le (Ω : Opens ℝ) :
    ∀ (j k : ℕ) (hjk : j ≤ k), ‖wkpOpenIterDeriv1D Ω j k hjk‖ ≤ 1
  | 0, k, _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simpa [wkpOpenIterDeriv1D_zero] using Wkp.norm_value_le k u
  | j + 1, k + 1, hjk =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [opNorm_wkpOpenIterDeriv1D_le Ω j k (Nat.le_of_succ_le_succ hjk),
          opNorm_wkpOpenDeriv1D_le Ω k, norm_nonneg (wkpOpenDeriv1D Ω k)])

theorem norm_wkpOpenIterDeriv1D_le (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) Ω 2 k) :
    ‖wkpOpenIterDeriv1D Ω j k hjk u‖ ≤ ‖u‖ := by
  refine ((wkpOpenIterDeriv1D Ω j k hjk).le_opNorm u).trans ?_
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (opNorm_wkpOpenIterDeriv1D_le Ω j k hjk) (norm_nonneg u)

end RealOpen1D

/-! ### 2. Complex Hilbert Sobolev Space `HkOpen1D Ω k` -/

/-- The complex higher-order one-dimensional Sobolev space `H^k(Ω; ℂ)` on an open set
`Ω : Opens ℝ`, represented by its real and imaginary parts in `W^{k,2}(Ω)`. -/
@[ext]
structure HkOpen1D (Ω : Opens ℝ) (k : ℕ) where
  /-- Real part in `W^{k,2}(Ω)`. -/
  re : Wkp (volume : Measure ℝ) Ω 2 k
  /-- Imaginary part in `W^{k,2}(Ω)`. -/
  im : Wkp (volume : Measure ℝ) Ω 2 k

section ComplexOpen1D

/-- Real Euclidean Sobolev inner product on `W^{k,2}(Ω)` summing `L²(Ω)` inner products of spatial
weak derivatives of orders `0 ≤ j ≤ k`. -/
@[expose] def wkpOpenInner1D (Ω : Opens ℝ) (k : ℕ)
    (u v : Wkp (volume : Measure ℝ) Ω 2 k) : ℝ :=
  ∑ j : Fin (k + 1),
    ⟪wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) u,
      wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) v⟫_ℝ

private lemma wkpOpenInner1D_self (Ω : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k u u = ‖u‖ ^ 2 := by
  rw [wkpOpenInner1D, norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D Ω k u]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

private lemma wkpOpenInner1D_comm (Ω : Opens ℝ) (k : ℕ)
    (u v : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k u v = wkpOpenInner1D Ω k v u :=
  Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

private lemma wkpOpenInner1D_add_left (Ω : Opens ℝ) (k : ℕ)
    (u₁ u₂ v : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k (u₁ + u₂) v = wkpOpenInner1D Ω k u₁ v + wkpOpenInner1D Ω k u₂ v := by
  simp only [wkpOpenInner1D, map_add, inner_add_left, Finset.sum_add_distrib]

private lemma wkpOpenInner1D_add_right (Ω : Opens ℝ) (k : ℕ)
    (u v₁ v₂ : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k u (v₁ + v₂) = wkpOpenInner1D Ω k u v₁ + wkpOpenInner1D Ω k u v₂ := by
  rw [wkpOpenInner1D_comm, wkpOpenInner1D_add_left, wkpOpenInner1D_comm Ω k u,
    wkpOpenInner1D_comm Ω k u]

private lemma wkpOpenInner1D_smul_left (Ω : Opens ℝ) (k : ℕ)
    (c : ℝ) (u v : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k (c • u) v = c * wkpOpenInner1D Ω k u v := by
  simp only [wkpOpenInner1D, map_smul, real_inner_smul_left, Finset.mul_sum]

private lemma wkpOpenInner1D_smul_right (Ω : Opens ℝ) (k : ℕ)
    (c : ℝ) (u v : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k u (c • v) = c * wkpOpenInner1D Ω k u v := by
  rw [wkpOpenInner1D_comm, wkpOpenInner1D_smul_left, wkpOpenInner1D_comm]

private lemma wkpOpenInner1D_sub_left (Ω : Opens ℝ) (k : ℕ)
    (u₁ u₂ v : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k (u₁ - u₂) v = wkpOpenInner1D Ω k u₁ v - wkpOpenInner1D Ω k u₂ v := by
  rw [sub_eq_add_neg, wkpOpenInner1D_add_left, show -u₂ = (-1 : ℝ) • u₂ by simp,
    wkpOpenInner1D_smul_left]
  ring

private lemma wkpOpenInner1D_sub_right (Ω : Opens ℝ) (k : ℕ)
    (u v₁ v₂ : Wkp (volume : Measure ℝ) Ω 2 k) :
    wkpOpenInner1D Ω k u (v₁ - v₂) = wkpOpenInner1D Ω k u v₁ - wkpOpenInner1D Ω k u v₂ := by
  rw [wkpOpenInner1D_comm, wkpOpenInner1D_sub_left, wkpOpenInner1D_comm Ω k u,
    wkpOpenInner1D_comm Ω k u]

namespace HkOpen1D

variable {Ω : Opens ℝ} {k : ℕ}

instance : Zero (HkOpen1D Ω k) := ⟨⟨0, 0⟩⟩

instance : Add (HkOpen1D Ω k) := ⟨fun f g ↦ ⟨f.re + g.re, f.im + g.im⟩⟩

instance : Neg (HkOpen1D Ω k) := ⟨fun f ↦ ⟨-f.re, -f.im⟩⟩

instance : Sub (HkOpen1D Ω k) := ⟨fun f g ↦ ⟨f.re - g.re, f.im - g.im⟩⟩

instance : SMul ℕ (HkOpen1D Ω k) := ⟨fun n f ↦ ⟨n • f.re, n • f.im⟩⟩

instance : SMul ℤ (HkOpen1D Ω k) := ⟨fun n f ↦ ⟨n • f.re, n • f.im⟩⟩

instance : SMul ℂ (HkOpen1D Ω k) :=
  ⟨fun c f ↦ ⟨c.re • f.re - c.im • f.im, c.im • f.re + c.re • f.im⟩⟩

@[simp, grind =] theorem zero_re : (0 : HkOpen1D Ω k).re = 0 := rfl

@[simp, grind =] theorem zero_im : (0 : HkOpen1D Ω k).im = 0 := rfl

@[simp, grind =] theorem add_re (f g : HkOpen1D Ω k) : (f + g).re = f.re + g.re := rfl

@[simp, grind =] theorem add_im (f g : HkOpen1D Ω k) : (f + g).im = f.im + g.im := rfl

@[simp, grind =] theorem neg_re (f : HkOpen1D Ω k) : (-f).re = -f.re := rfl

@[simp, grind =] theorem neg_im (f : HkOpen1D Ω k) : (-f).im = -f.im := rfl

@[simp, grind =] theorem sub_re (f g : HkOpen1D Ω k) : (f - g).re = f.re - g.re := rfl

@[simp, grind =] theorem sub_im (f g : HkOpen1D Ω k) : (f - g).im = f.im - g.im := rfl

@[simp, grind =] theorem smul_re (c : ℂ) (f : HkOpen1D Ω k) :
    (c • f).re = c.re • f.re - c.im • f.im := rfl

@[simp, grind =] theorem smul_im (c : ℂ) (f : HkOpen1D Ω k) :
    (c • f).im = c.im • f.re + c.re • f.im := rfl

@[simp, grind =] theorem mk_re_im (f : HkOpen1D Ω k) : (⟨f.re, f.im⟩ : HkOpen1D Ω k) = f := rfl

instance : AddCommGroup (HkOpen1D Ω k) :=
  Function.Injective.addCommGroup (fun f : HkOpen1D Ω k ↦ (f.re, f.im))
    (fun _ _ h ↦ HkOpen1D.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (HkOpen1D Ω k) where
  one_smul f := by ext <;> simp
  mul_smul c d f := by
    apply HkOpen1D.ext
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, smul_smul]
      abel
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, smul_smul]
      abel
  smul_zero c := by ext <;> simp
  smul_add c f g := by
    apply HkOpen1D.ext
    · simp only [smul_re, add_re, add_im, smul_add]; abel
    · simp only [smul_im, add_re, add_im, smul_add]; abel
  add_smul c d f := by
    apply HkOpen1D.ext
    · simp only [smul_re, add_re, Complex.add_re, Complex.add_im, add_smul]; abel
    · simp only [smul_im, add_im, Complex.add_re, Complex.add_im, add_smul]; abel
  zero_smul f := by ext <;> simp

instance instNormedAddCommGroup : NormedAddCommGroup (HkOpen1D Ω k) :=
  NormedAddCommGroup.induced _ _
    ({ toFun f := WithLp.toLp 2 (f.re, f.im)
       map_zero' := rfl
       map_add' _ _ := rfl } :
      HkOpen1D Ω k →+ WithLp 2 (Wkp (volume : Measure ℝ) Ω 2 k × Wkp (volume : Measure ℝ) Ω 2 k))
    fun _ _ h ↦ HkOpen1D.ext (congrArg (fun p ↦ p.ofLp.1) h) (congrArg (fun p ↦ p.ofLp.2) h)

theorem norm_eq_prodL2 (f : HkOpen1D Ω k) : ‖f‖ = ‖WithLp.toLp 2 (f.re, f.im)‖ := rfl

/-- Squared Hilbert norm identity `‖f‖² = ‖f.re‖² + ‖f.im‖²` on `HkOpen1D Ω k`. -/
theorem norm_sq_eq (f : HkOpen1D Ω k) : ‖f‖ ^ 2 = ‖f.re‖ ^ 2 + ‖f.im‖ ^ 2 := by
  simp [norm_eq_prodL2, WithLp.prod_norm_sq_eq_of_L2]

theorem norm_re_le (f : HkOpen1D Ω k) : ‖f.re‖ ≤ ‖f‖ := by
  have h1 : 0 ≤ ‖f.re‖ := norm_nonneg _
  have h2 : 0 ≤ ‖f‖ := norm_nonneg _
  nlinarith [norm_sq_eq f, sq_nonneg ‖f.im‖]

theorem norm_im_le (f : HkOpen1D Ω k) : ‖f.im‖ ≤ ‖f‖ := by
  have h1 : 0 ≤ ‖f.im‖ := norm_nonneg _
  have h2 : 0 ≤ ‖f‖ := norm_nonneg _
  nlinarith [norm_sq_eq f, sq_nonneg ‖f.re‖]

private def equivProdL2 (Ω : Opens ℝ) (k : ℕ) :
    HkOpen1D Ω k ≃ᵢ WithLp 2 (Wkp (volume : Measure ℝ) Ω 2 k × Wkp (volume : Measure ℝ) Ω 2 k) where
  toFun f := WithLp.toLp 2 (f.re, f.im)
  invFun p := ⟨p.ofLp.1, p.ofLp.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

instance instCompleteSpace : CompleteSpace (HkOpen1D Ω k) :=
  (equivProdL2 Ω k).completeSpace

instance instInner : Inner ℂ (HkOpen1D Ω k) where
  inner f g := ⟨wkpOpenInner1D Ω k f.re g.re + wkpOpenInner1D Ω k f.im g.im,
    wkpOpenInner1D Ω k f.re g.im - wkpOpenInner1D Ω k f.im g.re⟩

theorem inner_re (f g : HkOpen1D Ω k) :
    (⟪f, g⟫_ℂ).re = wkpOpenInner1D Ω k f.re g.re + wkpOpenInner1D Ω k f.im g.im := rfl

theorem inner_im (f g : HkOpen1D Ω k) :
    (⟪f, g⟫_ℂ).im = wkpOpenInner1D Ω k f.re g.im - wkpOpenInner1D Ω k f.im g.re := rfl

theorem norm_smul_eq (c : ℂ) (f : HkOpen1D Ω k) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hsq : ‖c • f‖ ^ 2 = (‖c‖ * ‖f‖) ^ 2 := by
    rw [norm_sq_eq, smul_re, smul_im, ← wkpOpenInner1D_self, ← wkpOpenInner1D_self]
    simp only [wkpOpenInner1D_sub_left, wkpOpenInner1D_sub_right, wkpOpenInner1D_add_left,
      wkpOpenInner1D_add_right, wkpOpenInner1D_smul_left, wkpOpenInner1D_smul_right,
      wkpOpenInner1D_comm Ω k f.im f.re]
    rw [wkpOpenInner1D_self, wkpOpenInner1D_self, mul_pow, Complex.sq_norm, Complex.normSq_apply,
      norm_sq_eq]
    ring
  have h1 : 0 ≤ ‖c • f‖ := norm_nonneg _
  have h2 : 0 ≤ ‖c‖ * ‖f‖ := by positivity
  nlinarith

instance instInnerProductSpace : InnerProductSpace ℂ (HkOpen1D Ω k) where
  norm_smul_le c f := (norm_smul_eq c f).le
  norm_sq_eq_re_inner f := by
    rw [RCLike.re_to_complex, inner_re, wkpOpenInner1D_self, wkpOpenInner1D_self, norm_sq_eq]
  conj_inner_symm f g := by
    apply Complex.ext
    · rw [starRingEnd_apply, Complex.star_def, Complex.conj_re, inner_re, inner_re,
        wkpOpenInner1D_comm Ω k g.re, wkpOpenInner1D_comm Ω k g.im]
    · rw [starRingEnd_apply, Complex.star_def, Complex.conj_im, inner_im, inner_im,
        wkpOpenInner1D_comm Ω k g.re, wkpOpenInner1D_comm Ω k g.im]
      ring
  add_left f g h := by
    apply Complex.ext
    · rw [Complex.add_re, inner_re, inner_re, inner_re, add_re, add_im, wkpOpenInner1D_add_left,
        wkpOpenInner1D_add_left]
      ring
    · rw [Complex.add_im, inner_im, inner_im, inner_im, add_re, add_im, wkpOpenInner1D_add_left,
        wkpOpenInner1D_add_left]
      ring
  smul_left f g c := by
    apply Complex.ext
    · rw [starRingEnd_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        inner_re, inner_re, inner_im, smul_re, smul_im, wkpOpenInner1D_sub_left,
        wkpOpenInner1D_add_left, wkpOpenInner1D_smul_left, wkpOpenInner1D_smul_left,
        wkpOpenInner1D_smul_left, wkpOpenInner1D_smul_left]
      ring
    · rw [starRingEnd_apply, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        inner_im, inner_re, inner_im, smul_re, smul_im, wkpOpenInner1D_sub_left,
        wkpOpenInner1D_add_left, wkpOpenInner1D_smul_left, wkpOpenInner1D_smul_left,
        wkpOpenInner1D_smul_left, wkpOpenInner1D_smul_left]
      ring

@[simp]
theorem real_smul_re (r : ℝ) (f : HkOpen1D Ω k) : (r • f).re = r • f.re := by
  rw [← algebraMap_smul ℂ r f, Complex.coe_algebraMap, smul_re]
  simp

@[simp]
theorem real_smul_im (r : ℝ) (f : HkOpen1D Ω k) : (r • f).im = r • f.im := by
  rw [← algebraMap_smul ℂ r f, Complex.coe_algebraMap, smul_im]
  simp

end HkOpen1D

/-! #### Helper complexification lifts -/

private def reHkCLM (Ω : Opens ℝ) (k : ℕ) :
    HkOpen1D Ω k →L[ℝ] Wkp (volume : Measure ℝ) Ω 2 k :=
  LinearMap.mkContinuous
    { toFun := HkOpen1D.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ by simp }
    1 fun f ↦ by simpa using HkOpen1D.norm_re_le f

private def imHkCLM (Ω : Opens ℝ) (k : ℕ) :
    HkOpen1D Ω k →L[ℝ] Wkp (volume : Measure ℝ) Ω 2 k :=
  LinearMap.mkContinuous
    { toFun := HkOpen1D.im
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ by simp }
    1 fun f ↦ by simpa using HkOpen1D.norm_im_le f

private def ofReHkCLM (Ω : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] HkOpen1D Ω k :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun r u ↦ by ext <;> simp }
    1 fun u ↦ by
      have hsq : ‖(⟨u, 0⟩ : HkOpen1D Ω k)‖ ^ 2 = ‖u‖ ^ 2 := by simp [HkOpen1D.norm_sq_eq]
      have hL : 0 ≤ ‖(⟨u, 0⟩ : HkOpen1D Ω k)‖ := norm_nonneg _
      have hR : 0 ≤ ‖u‖ := norm_nonneg _
      change ‖(⟨u, 0⟩ : HkOpen1D Ω k)‖ ≤ 1 * ‖u‖
      nlinarith

private def ofImHkCLM (Ω : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] HkOpen1D Ω k :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨0, v⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun r v ↦ by ext <;> simp }
    1 fun v ↦ by
      have hsq : ‖(⟨0, v⟩ : HkOpen1D Ω k)‖ ^ 2 = ‖v‖ ^ 2 := by simp [HkOpen1D.norm_sq_eq]
      have hL : 0 ≤ ‖(⟨0, v⟩ : HkOpen1D Ω k)‖ := norm_nonneg _
      have hR : 0 ≤ ‖v‖ := norm_nonneg _
      change ‖(⟨0, v⟩ : HkOpen1D Ω k)‖ ≤ 1 * ‖v‖
      nlinarith

private def liftWkpCLM {Ω₁ Ω₂ : Opens ℝ} {k₁ k₂ : ℕ}
    (T : Wkp (volume : Measure ℝ) Ω₁ 2 k₁ →L[ℝ] Wkp (volume : Measure ℝ) Ω₂ 2 k₂) :
    HkOpen1D Ω₁ k₁ →L[ℂ] HkOpen1D Ω₂ k₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨T f.re, T f.im⟩
      map_add' := fun f g ↦ by ext <;> simp
      map_smul' := fun c f ↦ by
        ext <;> simp [map_sub, map_add, map_smul] }
    ‖T‖ fun f ↦ by
      have hre : ‖T f.re‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f.re‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f.re) 2
      have him : ‖T f.im‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f.im‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f.im) 2
      have hsq : ‖(⟨T f.re, T f.im⟩ : HkOpen1D Ω₂ k₂)‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
        rw [HkOpen1D.norm_sq_eq, mul_pow, HkOpen1D.norm_sq_eq, mul_add]
        linarith
      have hL : 0 ≤ ‖(⟨T f.re, T f.im⟩ : HkOpen1D Ω₂ k₂)‖ := norm_nonneg _
      have hR : 0 ≤ ‖T‖ * ‖f‖ := by positivity
      exact le_of_pow_le_pow_left₀ two_ne_zero hR hsq

private lemma opNorm_liftWkpCLM_le {Ω₁ Ω₂ : Opens ℝ} {k₁ k₂ : ℕ}
    (T : Wkp (volume : Measure ℝ) Ω₁ 2 k₁ →L[ℝ] Wkp (volume : Measure ℝ) Ω₂ 2 k₂) :
    ‖liftWkpCLM T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

private def ofRealLp1D (Ω : Opens ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) →L[ℝ] Lp ℂ 2 ((volume : Measure ℝ).restrict Ω) :=
  Complex.ofRealCLM.compLpL 2 ((volume : Measure ℝ).restrict Ω)

private def iMulOfRealLp1D (Ω : Opens ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) →L[ℝ] Lp ℂ 2 ((volume : Measure ℝ).restrict Ω) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 ((volume : Measure ℝ).restrict Ω)

private lemma coeFn_ofRealLp1D (Ω : Opens ℝ) (u : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) :
    ⇑(ofRealLp1D Ω u) =ᵐ[(volume : Measure ℝ).restrict Ω] fun x ↦ (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

private lemma coeFn_iMulOfRealLp1D (Ω : Opens ℝ) (v : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) :
    ⇑(iMulOfRealLp1D Ω v) =ᵐ[(volume : Measure ℝ).restrict Ω]
      fun x ↦ Complex.I * (v x : ℂ) := by
  filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2)
    (μ := (volume : Measure ℝ).restrict Ω) v] with x hx
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
    ((volume : Measure ℝ).restrict Ω) v x = _
  rw [hx]; simp [Complex.real_smul, mul_comm]

private def combineLp2 (Ω : Opens ℝ)
    (u v : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) :
    Lp ℂ 2 ((volume : Measure ℝ).restrict Ω) :=
  ofRealLp1D Ω u + iMulOfRealLp1D Ω v

private lemma combineLp2_ae (Ω : Opens ℝ)
    (u v : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict Ω,
      combineLp2 Ω u v x = (u x : ℂ) + Complex.I * (v x : ℂ) := by
  filter_upwards [Lp.coeFn_add (ofRealLp1D Ω u) (iMulOfRealLp1D Ω v),
    coeFn_ofRealLp1D Ω u, coeFn_iMulOfRealLp1D Ω v] with x hadd hu hv
  rw [combineLp2, hadd, Pi.add_apply, hu, hv]

private lemma norm_sq_combineLp2 (Ω : Opens ℝ)
    (u v : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) :
    ‖combineLp2 Ω u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (combineLp2 Ω u v),
    ← Lp.integral_norm_sq_eq_norm_sq u, ← Lp.integral_norm_sq_eq_norm_sq v,
    ← integral_add (Lp.memLp u).norm.integrable_sq (Lp.memLp v).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [combineLp2_ae Ω u v] with x hx
  rw [hx, Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma inner_combineLp2 (Ω : Opens ℝ)
    (u₁ v₁ u₂ v₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) :
    ⟪combineLp2 Ω u₁ v₁, combineLp2 Ω u₂ v₂⟫_ℂ =
      ⟨⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ, ⟪u₁, v₂⟫_ℝ - ⟪v₁, u₂⟫_ℝ⟩ := by
  have hint1 : Integrable (fun x ↦ ⟪u₁ x, u₂ x⟫_ℝ) ((volume : Measure ℝ).restrict Ω) :=
    L2.integrable_inner u₁ u₂
  have hint2 : Integrable (fun x ↦ ⟪v₁ x, v₂ x⟫_ℝ) ((volume : Measure ℝ).restrict Ω) :=
    L2.integrable_inner v₁ v₂
  have hint3 : Integrable (fun x ↦ ⟪u₁ x, v₂ x⟫_ℝ) ((volume : Measure ℝ).restrict Ω) :=
    L2.integrable_inner u₁ v₂
  have hint4 : Integrable (fun x ↦ ⟪v₁ x, u₂ x⟫_ℝ) ((volume : Measure ℝ).restrict Ω) :=
    L2.integrable_inner v₁ u₂
  have hInt := L2.integrable_inner (𝕜 := ℂ) (combineLp2 Ω u₁ v₁) (combineLp2 Ω u₂ v₂)
  apply Complex.ext
  · have hre_comm := (Complex.reCLM.integral_comp_comm hInt).symm
    simp only [Complex.reCLM_apply] at hre_comm
    rw [L2.inner_def, hre_comm, L2.inner_def, L2.inner_def, ← integral_add hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [combineLp2_ae Ω u₁ v₁, combineLp2_ae Ω u₂ v₂] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply]
    simp
  · have him_comm := (Complex.imCLM.integral_comp_comm hInt).symm
    simp only [Complex.imCLM_apply] at him_comm
    rw [L2.inner_def, him_comm]
    change ∫ x, (⟪combineLp2 Ω u₁ v₁ x, combineLp2 Ω u₂ v₂ x⟫_ℂ).im ∂volume.restrict ↑Ω =
      ⟪u₁, v₂⟫_ℝ - ⟪v₁, u₂⟫_ℝ
    rw [L2.inner_def, L2.inner_def, ← integral_sub hint3 hint4]
    refine integral_congr_ae ?_
    filter_upwards [combineLp2_ae Ω u₁ v₁, combineLp2_ae Ω u₂ v₂] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply]
    simp; ring

private def liftToLp2CLM {Ω : Opens ℝ} {k : ℕ}
    (S : Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).restrict Ω)) :
    HkOpen1D Ω k →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ combineLp2 Ω (S f.re) (S f.im)
      map_add' := fun f g ↦ by
        simp only [combineLp2, HkOpen1D.add_re, HkOpen1D.add_im, map_add]
        abel
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [combineLp2_ae Ω (S (c • f).re) (S (c • f).im),
          Lp.coeFn_smul c (combineLp2 Ω (S f.re) (S f.im)),
          combineLp2_ae Ω (S f.re) (S f.im),
          Lp.coeFn_sub (S (c.re • f.re)) (S (c.im • f.im)),
          Lp.coeFn_add (S (c.im • f.re)) (S (c.re • f.im)),
          Lp.coeFn_smul c.re (S f.re), Lp.coeFn_smul c.im (S f.im),
          Lp.coeFn_smul c.im (S f.re), Lp.coeFn_smul c.re (S f.im)]
          with x hcf hsm hf hsub hadd hs1 hs2 hs3 hs4
        rw [RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hf]
        rw [hcf]
        have h1 : (S (c.re • f.re - c.im • f.im) : ℝ → ℝ) x =
            (c.re * (S f.re : ℝ → ℝ) x - c.im * (S f.im : ℝ → ℝ) x) := by
          simp only [map_sub, map_smul] at hsub ⊢
          rw [hsub, Pi.sub_apply, hs1, hs2]
          simp [smul_eq_mul]
        have h2 : (S (c.im • f.re + c.re • f.im) : ℝ → ℝ) x =
            (c.im * (S f.re : ℝ → ℝ) x + c.re * (S f.im : ℝ → ℝ) x) := by
          simp only [map_add, map_smul] at hadd ⊢
          rw [hadd, Pi.add_apply, hs3, hs4]
          simp [smul_eq_mul]
        simp only [HkOpen1D.smul_re, HkOpen1D.smul_im]
        rw [h1, h2]
        apply Complex.ext
        · simp
        · simp; ring }
    ‖S‖ fun f ↦ by
      have hre : ‖S f.re‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖f.re‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm f.re) 2
      have him : ‖S f.im‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖f.im‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm f.im) 2
      have hsq : ‖combineLp2 Ω (S f.re) (S f.im)‖ ^ 2 ≤ (‖S‖ * ‖f‖) ^ 2 := by
        rw [norm_sq_combineLp2, mul_pow, HkOpen1D.norm_sq_eq, mul_add]
        linarith
      have hR : 0 ≤ ‖S‖ * ‖f‖ := by positivity
      exact le_of_pow_le_pow_left₀ two_ne_zero hR hsq

/-! #### Value operator and order-0 isometric equivalence -/

/-- The canonical bounded `ℂ`-linear value embedding `H^k(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`. -/
def hkValueL (Ω : Opens ℝ) (k : ℕ) :
    HkOpen1D Ω k →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict Ω) :=
  liftToLp2CLM (Wkp.valueL k)

theorem hkValueL_def (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω k) :
    hkValueL Ω k f =
      Complex.ofRealCLM.compLpL 2 ((volume : Measure ℝ).restrict Ω) (Wkp.value k f.re) +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
          ((volume : Measure ℝ).restrict Ω) (Wkp.value k f.im) := by
  simp only [hkValueL, liftToLp2CLM, combineLp2, ofRealLp1D, iMulOfRealLp1D,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Wkp.valueL_apply]

theorem hkValueL_apply_ae (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω k) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict Ω,
      hkValueL Ω k f x = (Wkp.value k f.re x : ℂ) + Complex.I * (Wkp.value k f.im x : ℂ) := by
  simpa only [hkValueL, liftToLp2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Wkp.valueL_apply] using combineLp2_ae Ω (Wkp.value k f.re) (Wkp.value k f.im)

theorem re_hkValueL_ae (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω k) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict Ω, (hkValueL Ω k f x).re = Wkp.value k f.re x := by
  filter_upwards [hkValueL_apply_ae Ω k f] with x hx; rw [hx]; simp

theorem im_hkValueL_ae (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω k) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict Ω, (hkValueL Ω k f x).im = Wkp.value k f.im x := by
  filter_upwards [hkValueL_apply_ae Ω k f] with x hx; rw [hx]; simp

/-- The value map `hkValueL Ω k` is injective for every `Ω : Opens ℝ` and `k : ℕ`. -/
theorem hkValueL_injective (Ω : Opens ℝ) (k : ℕ) : Function.Injective (hkValueL Ω k) := by
  intro f g hfg
  have hae : ⇑(hkValueL Ω k f) =ᵐ[(volume : Measure ℝ).restrict Ω] ⇑(hkValueL Ω k g) :=
    Lp.ext_iff.mp hfg
  refine HkOpen1D.ext (Wkp.ext k (Lp.ext ?_)) (Wkp.ext k (Lp.ext ?_))
  · filter_upwards [re_hkValueL_ae Ω k f, re_hkValueL_ae Ω k g, hae] with x hf hg heq
    rw [← hf, ← hg, heq]
  · filter_upwards [im_hkValueL_ae Ω k f, im_hkValueL_ae Ω k g, hae] with x hf hg heq
    rw [← hf, ← hg, heq]

theorem norm_sq_hkValueL (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω k) :
    ‖hkValueL Ω k f‖ ^ 2 = ‖Wkp.value k f.re‖ ^ 2 + ‖Wkp.value k f.im‖ ^ 2 := by
  simpa only [hkValueL, liftToLp2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Wkp.valueL_apply] using
      norm_sq_combineLp2 Ω (Wkp.value k f.re) (Wkp.value k f.im)

theorem norm_hkValueL_le (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω k) :
    ‖hkValueL Ω k f‖ ≤ ‖f‖ := by
  have hsq : ‖hkValueL Ω k f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_hkValueL, HkOpen1D.norm_sq_eq]
    nlinarith [Wkp.norm_value_le k f.re, Wkp.norm_value_le k f.im,
      norm_nonneg (Wkp.value k f.re), norm_nonneg (Wkp.value k f.im)]
  have hL : 0 ≤ ‖hkValueL Ω k f‖ := norm_nonneg _
  have hR : 0 ≤ ‖f‖ := norm_nonneg _
  nlinarith

/-- At order `0`, `HkOpen1D Ω 0` is `ℂ`-linearly isometrically isomorphic to `L²(Ω; ℂ)`. -/
def hkZeroEquivLp (Ω : Opens ℝ) :
    HkOpen1D Ω 0 ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict Ω) where
  toFun := hkValueL Ω 0
  invFun g := ⟨Complex.reCLM.compLpL 2 ((volume : Measure ℝ).restrict Ω) g,
    Complex.imCLM.compLpL 2 ((volume : Measure ℝ).restrict Ω) g⟩
  map_add' := (hkValueL Ω 0).map_add
  map_smul' := (hkValueL Ω 0).map_smul
  left_inv f := by
    refine HkOpen1D.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2)
        (μ := (volume : Measure ℝ).restrict Ω) (hkValueL Ω 0 f),
        re_hkValueL_ae Ω 0 f] with x hx hre
      rw [hx, Complex.reCLM_apply, hre, Wkp.value_zero]
    · filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2)
        (μ := (volume : Measure ℝ).restrict Ω) (hkValueL Ω 0 f),
        im_hkValueL_ae Ω 0 f] with x hx him
      rw [hx, Complex.imCLM_apply, him, Wkp.value_zero]
  right_inv g := by
    apply Lp.ext
    set gRe := Complex.reCLM.compLpL 2 ((volume : Measure ℝ).restrict Ω) g
    set gIm := Complex.imCLM.compLpL 2 ((volume : Measure ℝ).restrict Ω) g
    filter_upwards [hkValueL_apply_ae Ω 0 ⟨gRe, gIm⟩,
      Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ).restrict Ω) g,
      Complex.imCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ).restrict Ω) g]
      with x hval hre him
    rw [hval, Wkp.value_zero, Wkp.value_zero, hre, him, Complex.reCLM_apply, Complex.imCLM_apply]
    simp [mul_comm Complex.I]
  norm_map' f := by
    have hsq : ‖hkValueL Ω 0 f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_hkValueL, Wkp.value_zero, Wkp.value_zero, HkOpen1D.norm_sq_eq]
    have hL : 0 ≤ ‖hkValueL Ω 0 f‖ := norm_nonneg _
    have hR : 0 ≤ ‖f‖ := norm_nonneg _
    change ‖hkValueL Ω 0 f‖ = ‖f‖
    nlinarith

theorem hkZeroEquivLp_def (Ω : Opens ℝ) (f : HkOpen1D Ω 0) :
    hkZeroEquivLp Ω f = hkValueL Ω 0 f := by
  rfl

@[simp, grind =]
theorem hkZeroEquivLp_apply (Ω : Opens ℝ) (f : HkOpen1D Ω 0) :
    hkZeroEquivLp Ω f = hkValueL Ω 0 f := by
  rfl

@[simp, grind =]
theorem hkValueL_zero_symm_hkZeroEquivLp (Ω : Opens ℝ)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict Ω)) :
    hkValueL Ω 0 ((hkZeroEquivLp Ω).symm g) = g :=
  (hkZeroEquivLp Ω).apply_symm_apply g

/-! #### Lower-order embeddings and functoriality -/

/-- The one-step lower-order forgetting map `H^{k+1}(Ω; ℂ) →L[ℂ] H^k(Ω; ℂ)`. -/
def hkLowerOrderL (Ω : Opens ℝ) (k : ℕ) : HkOpen1D Ω (k + 1) →L[ℂ] HkOpen1D Ω k :=
  liftWkpCLM (Wkp.lowerOrderL k)

theorem hkLowerOrderL_def (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 1)) :
    hkLowerOrderL Ω k f = ⟨Wkp.lowerOrder k f.re, Wkp.lowerOrder k f.im⟩ := by
  simp only [hkLowerOrderL, liftWkpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]

@[simp, grind =]
theorem re_hkLowerOrderL (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 1)) :
    (hkLowerOrderL Ω k f).re = Wkp.lowerOrder k f.re := by
  rw [hkLowerOrderL_def]

@[simp, grind =]
theorem im_hkLowerOrderL (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 1)) :
    (hkLowerOrderL Ω k f).im = Wkp.lowerOrder k f.im := by
  rw [hkLowerOrderL_def]

@[simp, grind =]
theorem hkValueL_hkLowerOrderL (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 1)) :
    hkValueL Ω k (hkLowerOrderL Ω k f) = hkValueL Ω (k + 1) f := by
  simp only [hkValueL_def, re_hkLowerOrderL, im_hkLowerOrderL, ← Wkp.value_succ]

theorem hkLowerOrderL_injective (Ω : Opens ℝ) (k : ℕ) :
    Function.Injective (hkLowerOrderL Ω k) := fun f g h ↦ by
  apply hkValueL_injective Ω (k + 1)
  rw [← hkValueL_hkLowerOrderL, ← hkValueL_hkLowerOrderL, h]

/-- Functorial lower-order forgetting map `H^k(Ω; ℂ) →L[ℂ] H^j(Ω; ℂ)` for `j ≤ k`. -/
@[expose] def hkLowerOrderLeL (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k) :
    HkOpen1D Ω k →L[ℂ] HkOpen1D Ω j :=
  match k, hjk with
  | 0, hjk =>
    match j, hjk with
    | 0, _ => ContinuousLinearMap.id ℂ (HkOpen1D Ω 0)
  | k + 1, hjk =>
    if h : j = k + 1 then
      h ▸ ContinuousLinearMap.id ℂ (HkOpen1D Ω (k + 1))
    else
      (hkLowerOrderLeL Ω j k (Nat.le_of_lt_succ (lt_of_le_of_ne hjk h))).comp
        (hkLowerOrderL Ω k)

theorem hkLowerOrderLeL_def (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k) :
    hkLowerOrderLeL Ω j k hjk =
      match k, hjk with
      | 0, hjk =>
        match j, hjk with
        | 0, _ => ContinuousLinearMap.id ℂ (HkOpen1D Ω 0)
      | k + 1, hjk =>
        if h : j = k + 1 then
          h ▸ ContinuousLinearMap.id ℂ (HkOpen1D Ω (k + 1))
        else
          (hkLowerOrderLeL Ω j k (Nat.le_of_lt_succ (lt_of_le_of_ne hjk h))).comp
            (hkLowerOrderL Ω k) := by
  cases k <;> rfl

/-- At `j = k`, `hkLowerOrderLeL Ω k k h` is the identity operator. -/
@[simp, grind =]
theorem hkLowerOrderLeL_self (Ω : Opens ℝ) (k : ℕ) (h : k ≤ k := le_rfl) :
    hkLowerOrderLeL Ω k k h = ContinuousLinearMap.id ℂ (HkOpen1D Ω k) := by
  cases k <;> simp [hkLowerOrderLeL]

theorem hkLowerOrderLeL_self_apply (Ω : Opens ℝ) (k : ℕ) (h : k ≤ k) (f : HkOpen1D Ω k) :
    hkLowerOrderLeL Ω k k h f = f := by
  simp

theorem hkLowerOrderLeL_succ_of_le (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k) :
    hkLowerOrderLeL Ω j (k + 1) (Nat.le_succ_of_le hjk) =
      (hkLowerOrderLeL Ω j k hjk).comp (hkLowerOrderL Ω k) := by
  have hne : j ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hjk)
  simp [hkLowerOrderLeL, hne]

@[simp, grind =]
theorem hkLowerOrderLeL_succ_self (Ω : Opens ℝ) (k : ℕ) :
    hkLowerOrderLeL Ω k (k + 1) (Nat.le_succ k) = hkLowerOrderL Ω k := by
  rw [hkLowerOrderLeL_succ_of_le Ω k k le_rfl, hkLowerOrderLeL_self,
    ContinuousLinearMap.id_comp]

@[simp, grind =]
theorem hkValueL_hkLowerOrderLeL (Ω : Opens ℝ) (j : ℕ) :
    ∀ (k : ℕ) (hjk : j ≤ k) (f : HkOpen1D Ω k),
      hkValueL Ω j (hkLowerOrderLeL Ω j k hjk f) = hkValueL Ω k f
  | 0, hjk, f => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    simp
  | k + 1, hjk, f => by
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · rw [hkLowerOrderLeL_succ_of_le Ω j k (Nat.le_of_lt_succ hlt),
        ContinuousLinearMap.comp_apply, hkValueL_hkLowerOrderLeL, hkValueL_hkLowerOrderL]

/-- `hkLowerOrderLeL` is injective for all `j ≤ k`. -/
theorem hkLowerOrderLeL_injective (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k) :
    Function.Injective (hkLowerOrderLeL Ω j k hjk) := fun f g h ↦ by
  apply hkValueL_injective Ω k
  rw [← hkValueL_hkLowerOrderLeL Ω j k hjk f, ← hkValueL_hkLowerOrderLeL Ω j k hjk g, h]

/-- Transitivity (functoriality) of `hkLowerOrderLeL` for `i ≤ j ≤ k`. -/
theorem hkLowerOrderLeL_comp (Ω : Opens ℝ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (hkLowerOrderLeL Ω i j hij).comp (hkLowerOrderLeL Ω j k hjk) =
      hkLowerOrderLeL Ω i k (hij.trans hjk) := by
  ext1 f
  apply hkValueL_injective Ω i
  simp

@[simp, grind =]
theorem hkLowerOrderLeL_apply_hkLowerOrderLeL (Ω : Opens ℝ) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (f : HkOpen1D Ω k) :
    hkLowerOrderLeL Ω i j hij (hkLowerOrderLeL Ω j k hjk f) =
      hkLowerOrderLeL Ω i k (hij.trans hjk) f := by
  rw [← ContinuousLinearMap.comp_apply, hkLowerOrderLeL_comp]

/-! #### Spatial weak derivatives and inner-product / norm decomposition -/

/-- The bounded `ℂ`-linear spatial weak derivative `D_k : H^{k+1}(Ω; ℂ) →L[ℂ] H^k(Ω; ℂ)`. -/
def hkDerivL (Ω : Opens ℝ) (k : ℕ) : HkOpen1D Ω (k + 1) →L[ℂ] HkOpen1D Ω k :=
  liftWkpCLM (wkpOpenDeriv1D Ω k)

theorem hkDerivL_def (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 1)) :
    hkDerivL Ω k f = ⟨wkpOpenDeriv1D Ω k f.re, wkpOpenDeriv1D Ω k f.im⟩ := by
  simp only [hkDerivL, liftWkpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

@[simp, grind =]
theorem re_hkDerivL (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 1)) :
    (hkDerivL Ω k f).re = wkpOpenDeriv1D Ω k f.re := by
  rw [hkDerivL_def]

@[simp, grind =]
theorem im_hkDerivL (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 1)) :
    (hkDerivL Ω k f).im = wkpOpenDeriv1D Ω k f.im := by
  rw [hkDerivL_def]

theorem opNorm_hkDerivL_le (Ω : Opens ℝ) (k : ℕ) : ‖hkDerivL Ω k‖ ≤ 1 := by
  exact (opNorm_liftWkpCLM_le (wkpOpenDeriv1D Ω k)).trans (opNorm_wkpOpenDeriv1D_le Ω k)

theorem hkLowerOrderL_hkDerivL (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω (k + 2)) :
    hkLowerOrderL Ω k (hkDerivL Ω (k + 1) f) = hkDerivL Ω k (hkLowerOrderL Ω (k + 1) f) := by
  apply HkOpen1D.ext
  · rw [re_hkLowerOrderL, re_hkDerivL, re_hkDerivL, re_hkLowerOrderL, lowerOrder_wkpOpenDeriv1D]
  · rw [im_hkLowerOrderL, im_hkDerivL, im_hkDerivL, im_hkLowerOrderL, lowerOrder_wkpOpenDeriv1D]

/-- The `j`-th spatial weak derivative `D^{j,k} : H^k(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)` for `j ≤ k`. -/
@[expose] def hkIterDerivL (Ω : Opens ℝ) : (j k : ℕ) → j ≤ k →
    HkOpen1D Ω k →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict Ω)
  | 0, k, _ => hkValueL Ω k
  | j + 1, k + 1, hjk => (hkIterDerivL Ω j k (Nat.le_of_succ_le_succ hjk)).comp (hkDerivL Ω k)

theorem hkIterDerivL_def (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k) :
    hkIterDerivL Ω j k hjk =
      match j, k, hjk with
      | 0, k, _ => hkValueL Ω k
      | j + 1, k + 1, hjk =>
        (hkIterDerivL Ω j k (Nat.le_of_succ_le_succ hjk)).comp (hkDerivL Ω k) := by
  cases j <;> cases k
  · rfl
  · rfl
  · omega
  · rfl

@[simp, grind =]
theorem hkIterDerivL_zero (Ω : Opens ℝ) (k : ℕ) (h0 : 0 ≤ k) :
    hkIterDerivL Ω 0 k h0 = hkValueL Ω k := rfl

theorem hkIterDerivL_succ (Ω : Opens ℝ) (j k : ℕ) (hjk : j + 1 ≤ k + 1) :
    hkIterDerivL Ω (j + 1) (k + 1) hjk =
      (hkIterDerivL Ω j k (Nat.le_of_succ_le_succ hjk)).comp (hkDerivL Ω k) := rfl

@[simp, grind =]
theorem hkIterDerivL_succ_apply (Ω : Opens ℝ) (j k : ℕ) (hjk : j + 1 ≤ k + 1)
    (f : HkOpen1D Ω (k + 1)) :
    hkIterDerivL Ω (j + 1) (k + 1) hjk f =
      hkIterDerivL Ω j k (Nat.le_of_succ_le_succ hjk) (hkDerivL Ω k f) := rfl

private lemma hkIterDerivL_eq_combineLp2 (Ω : Opens ℝ) :
    ∀ (j k : ℕ) (hjk : j ≤ k) (f : HkOpen1D Ω k),
      hkIterDerivL Ω j k hjk f =
        combineLp2 Ω (wkpOpenIterDeriv1D Ω j k hjk f.re) (wkpOpenIterDeriv1D Ω j k hjk f.im)
  | 0, k, _, f => rfl
  | j + 1, k + 1, hjk, f => by
    rw [hkIterDerivL_succ_apply, hkIterDerivL_eq_combineLp2 Ω j k (Nat.le_of_succ_le_succ hjk),
      re_hkDerivL, im_hkDerivL]
    rfl

theorem hkIterDerivL_apply_ae (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k) (f : HkOpen1D Ω k) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict Ω,
      hkIterDerivL Ω j k hjk f x =
        (wkpOpenIterDeriv1D Ω j k hjk f.re x : ℂ) +
          Complex.I * (wkpOpenIterDeriv1D Ω j k hjk f.im x : ℂ) := by
  rw [hkIterDerivL_eq_combineLp2]
  exact combineLp2_ae Ω _ _

@[simp, grind =]
theorem hkIterDerivL_hkLowerOrderL (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k)
    (f : HkOpen1D Ω (k + 1)) :
    hkIterDerivL Ω j k hjk (hkLowerOrderL Ω k f) =
      hkIterDerivL Ω j (k + 1) (Nat.le_succ_of_le hjk) f := by
  rw [hkIterDerivL_eq_combineLp2, hkIterDerivL_eq_combineLp2]
  simp

/-- Compatibility of `hkIterDerivL` with `hkLowerOrderLeL` for `j ≤ m ≤ k`. -/
@[simp, grind =]
theorem hkIterDerivL_hkLowerOrderLeL (Ω : Opens ℝ) {j m : ℕ} (hjm : j ≤ m) :
    ∀ {k : ℕ} (hmk : m ≤ k) (f : HkOpen1D Ω k),
      hkIterDerivL Ω j m hjm (hkLowerOrderLeL Ω m k hmk f) =
        hkIterDerivL Ω j k (hjm.trans hmk) f
  | 0, hmk, f => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm
    simp
  | k + 1, hmk, f => by
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · simp
    · rw [hkLowerOrderLeL_succ_of_le Ω m k (Nat.le_of_lt_succ hlt),
        ContinuousLinearMap.comp_apply, hkIterDerivL_hkLowerOrderLeL Ω hjm (Nat.le_of_lt_succ hlt),
        hkIterDerivL_hkLowerOrderL]

/-- Adjacent complex iterated derivatives satisfy `HasWeakLineDerivOn` in direction `1`. -/
theorem hasWeakLineDerivOn_hkIterDerivL (Ω : Opens ℝ) (j k : ℕ) (hjk : j + 1 ≤ k)
    (f : HkOpen1D Ω k) :
    HasWeakLineDerivOn (volume : Measure ℝ) Ω
      (hkIterDerivL Ω j k (Nat.le_of_succ_le hjk) f)
      (hkIterDerivL Ω (j + 1) k hjk f) (1 : ℝ) := by
  have hre := (hasWeakLineDerivOn_wkpOpenIterDeriv1D Ω j k hjk f.re).clm_comp Complex.ofRealCLM
  have him := (hasWeakLineDerivOn_wkpOpenIterDeriv1D Ω j k hjk f.im).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I)
  refine ((hre.add him).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hkIterDerivL_apply_ae Ω j k (Nat.le_of_succ_le hjk) f] with x hx
    rw [hx]; simp [Pi.add_apply, Complex.real_smul, mul_comm]
  · filter_upwards [hkIterDerivL_apply_ae Ω (j + 1) k hjk f] with x hx
    rw [hx]; simp [Pi.add_apply, Complex.real_smul, mul_comm]

/-- **Exact complex inner-product decomposition on `HkOpen1D Ω k`**. -/
theorem inner_hkOpen1D_eq_sum (Ω : Opens ℝ) (k : ℕ) (f g : HkOpen1D Ω k) :
    ⟪f, g⟫_ℂ = ∑ j : Fin (k + 1),
      ⟪hkIterDerivL Ω j.val k (Nat.lt_succ_iff.mp j.isLt) f,
        hkIterDerivL Ω j.val k (Nat.lt_succ_iff.mp j.isLt) g⟫_ℂ := by
  have hsum : ∀ j : Fin (k + 1),
      ⟪hkIterDerivL Ω j.val k (Nat.lt_succ_iff.mp j.isLt) f,
        hkIterDerivL Ω j.val k (Nat.lt_succ_iff.mp j.isLt) g⟫_ℂ =
      ⟨⟪wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) f.re,
          wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) g.re⟫_ℝ +
        ⟪wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) f.im,
          wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) g.im⟫_ℝ,
       ⟪wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) f.re,
          wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) g.im⟫_ℝ -
        ⟪wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) f.im,
          wkpOpenIterDeriv1D Ω j.val k (Nat.lt_succ_iff.mp j.isLt) g.re⟫_ℝ⟩ := fun j ↦ by
    rw [hkIterDerivL_eq_combineLp2, hkIterDerivL_eq_combineLp2, inner_combineLp2]
  apply Complex.ext
  · rw [HkOpen1D.inner_re, Complex.re_sum]
    dsimp only [wkpOpenInner1D]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsum j]
  · rw [HkOpen1D.inner_im, Complex.im_sum]
    dsimp only [wkpOpenInner1D]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsum j]

/-- **Exact squared-norm decomposition on `HkOpen1D Ω k`**. -/
theorem norm_sq_hkOpen1D_eq_sum (Ω : Opens ℝ) (k : ℕ) (f : HkOpen1D Ω k) :
    ‖f‖ ^ 2 = ∑ j : Fin (k + 1), ‖hkIterDerivL Ω j.val k (Nat.lt_succ_iff.mp j.isLt) f‖ ^ 2 := by
  rw [HkOpen1D.norm_sq_eq, norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D Ω k f.re,
    norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D Ω k f.im, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hkIterDerivL_eq_combineLp2, norm_sq_combineLp2]

theorem norm_hkIterDerivL_le (Ω : Opens ℝ) (j k : ℕ) (hjk : j ≤ k) (f : HkOpen1D Ω k) :
    ‖hkIterDerivL Ω j k hjk f‖ ≤ ‖f‖ := by
  have hsq : ‖hkIterDerivL Ω j k hjk f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_hkOpen1D_eq_sum Ω k f]
    have hmem : (⟨j, Nat.lt_succ_of_le hjk⟩ : Fin (k + 1)) ∈
        (Finset.univ : Finset (Fin (k + 1))) :=
      Finset.mem_univ _
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg
      ‖hkIterDerivL Ω i.val k (Nat.lt_succ_iff.mp i.isLt) f‖) hmem
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) hsq

end ComplexOpen1D

end Sobolev

end
