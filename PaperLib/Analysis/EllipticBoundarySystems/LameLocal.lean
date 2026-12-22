/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.LameNormal
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Local `H²` Elliptic Regularity at the Origin for Sheared Navier--Lamé Systems

Proves local `H²` elliptic regularity at the origin (`local_h2_at_zero`) for weak solutions
`IsModelLameWeakSol` of the sheared Navier--Lamé system on `modelDomain d isHalf ⊓ ball 0 R`:

1. Localized forcing and flux assembly (`model_local_forcing`) and global weak PDE transfer
   (`model_local_pde_test`, `model_local_pde_global`) using the convex-blended globally coercive
   tensor (`exists_lameBlendedCoeff`).
2. Interior PDE restriction (`model_pde_restrict_interior`).
3. Local `H²` regularity near the origin (`local_h2_at_zero`) combining global tangential
   difference-quotient regularity (`exists_tangential_second_deriv_global`) with normal-derivative
   recovery (`normal_deriv_wkp`).

## Main declarations

* `TauCeti.PDE.ballOpens`
* `TauCeti.PDE.testFunctionMono`
* `TauCeti.PDE.model_pde_restrict_interior`
* `TauCeti.PDE.local_h2_at_zero`
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib.Analysis.PDE (lameShearCoeff exists_lameBlendedCoeff)

/-! ### Section 1: Local `H²` Regularity at the Origin -/

section LocalH2

variable {d : ℕ}

/-- The open ball `Metric.ball z r` bundled as a `TopologicalSpace.Opens`. -/
@[expose] def ballOpens (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨ball z r, isOpen_ball⟩

@[simp] theorem coe_ballOpens (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (ballOpens z r : Set (EuclideanSpace ℝ (Fin d))) = ball z r :=
  rfl

theorem wkp_value_sum_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} [Fintype ι] (w : ι → Wkp volume Ω 2 n) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Wkp.value n (∑ i : ι, w i) x = ∑ i : ι, Wkp.value n (w i) x :=
  Wkp.value_finsetSum_ae n Finset.univ w

/-- Inclusion of test functions `𝓓(U, ℝ)` into `𝓓(V, ℝ)` along `U ≤ V`. -/
@[expose] def testFunctionMono {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (φ : 𝓓(U, ℝ)) : 𝓓(V, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUV⟩

@[simp] theorem coe_testFunctionMono {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (φ : 𝓓(U, ℝ)) : (testFunctionMono hUV φ : EuclideanSpace ℝ (Fin d) → ℝ) = φ :=
  rfl

private theorem memLp_two_mul_of_top {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.mul hg

private theorem integrable_top_two_two {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hh : MemLp h 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ f x * g x * h x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_two_mul_of_top hf hg).integrable_mul hh

private theorem model_local_pde_pointwise {A L : Fin d → Fin d → Fin d → ℝ}
    {η ϕ f : ℝ} {dη dϕ F u : Fin d → ℝ} {du : Fin d → Fin d → ℝ}
    (hA : ∀ α b β, A α b β * (η * dϕ α + dη α * ϕ) = L α b β * (η * dϕ α + dη α * ϕ)) :
    (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A α b β * dϕ α * (η * du b β + dη β * u b)) -
      ((η * f + (∑ α : Fin d, F α * dη α) -
          ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A α b β * dη α * du b β) * ϕ +
        ∑ α : Fin d, (η * F α + ∑ b : Fin d, ∑ β : Fin d, A α b β * (dη β * u b)) * dϕ α) =
      (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        L α b β * (η * dϕ α + dη α * ϕ) * du b β) -
      (f * (η * ϕ) + ∑ α : Fin d, F α * (η * dϕ α + dη α * ϕ)) := by
  have hL1 : (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A α b β * dϕ α * (η * du b β + dη β * u b)) =
      (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A α b β * (η * dϕ α) * du b β) +
      ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A α b β * (dη β * u b) * dϕ α := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hG1 : (∑ α : Fin d,
        (η * F α + ∑ b : Fin d, ∑ β : Fin d, A α b β * (dη β * u b)) * dϕ α) =
      (∑ α : Fin d, η * F α * dϕ α) +
      ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A α b β * (dη β * u b) * dϕ α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul ..
  have hAt_sum : (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A α b β * (η * dϕ α) * du b β) +
      (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A α b β * dη α * du b β) * ϕ =
      ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, L α b β * (η * dϕ α + dη α * ϕ) * du b β := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← hA α b β]; ring
  have hF_sum : (∑ α : Fin d, F α * dη α) * ϕ + ∑ α : Fin d, η * F α * dϕ α =
      ∑ α : Fin d, F α * (η * dϕ α + dη α * ϕ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hL1, hG1]
  linarith

private theorem model_local_pde_lhs_cont {H : Opens (EuclideanSpace ℝ (Fin d))} {M_A : ℝ}
    {Atilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hAt_bd : ∀ z a α b β, |Atilde z a α b β| ≤ M_A)
    (hAt_c1 : ∀ a α b β, ContDiff ℝ 1 (fun z ↦ Atilde z a α b β))
    (w : SobolevH1Vec H) (a : Fin d) :
    Continuous (fun z : W1p volume H 2 ↦
      ∫ x in (H : Set (EuclideanSpace ℝ (Fin d))),
        ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          Atilde x a α b β * w1pPartialDerivL α z x * w1pPartialDerivL β (w b) x) := by
  have hAt_top : ∀ α b β,
      MemLp (fun x ↦ Atilde x a α b β) ⊤ (volume.restrict (H : Set _)) := fun α b β ↦
    memLp_top_of_bound (hAt_c1 a α b β).continuous.aestronglyMeasurable M_A
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hAt_bd x a α b β)
  have hAw : ∀ α b β, MemLp (fun x ↦ Atilde x a α b β * w1pPartialDerivL β (w b) x) 2
      (volume.restrict (H : Set _)) := fun α b β ↦
    memLp_two_mul_of_top (hAt_top α b β) (Lp.memLp (w1pPartialDerivL β (w b)))
  let T : W1p volume H 2 →L[ℝ] ℝ := ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
    (innerSL ℝ ((hAw α b β).toLp _)).comp (w1pPartialDerivL α)
  refine T.continuous.congr fun z ↦ ?_
  have hint : ∀ α b β, Integrable (fun x ↦
      Atilde x a α b β * w1pPartialDerivL α z x * w1pPartialDerivL β (w b) x)
      (volume.restrict (H : Set _)) := fun α b β ↦
    integrable_top_two_two (hAt_top α b β) (Lp.memLp (w1pPartialDerivL α z))
      (Lp.memLp (w1pPartialDerivL β (w b)))
  rw [integral_finsetSum Finset.univ fun α _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun β _ ↦ hint α b β]
  simp only [T, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦
    integrable_finsetSum Finset.univ fun β _ ↦ hint α b β]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun β _ ↦ hint α b β]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hAw α b β).coeFn_toLp] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]; ring

private theorem model_local_pde_rhs_cont {H : Opens (EuclideanSpace ℝ (Fin d))}
    (g : Fin d → Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Fin d → W1p volume H 2) (a : Fin d) :
    Continuous (fun z : W1p volume H 2 ↦
      ∫ x in (H : Set (EuclideanSpace ℝ (Fin d))),
        (g a x * W1p.value z x +
          ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α z x)) := by
  let T : W1p volume H 2 →L[ℝ] ℝ := (innerSL ℝ (g a)).comp W1p.value +
    ∑ α : Fin d, (innerSL ℝ (W1p.value (G a α))).comp (w1pPartialDerivL α)
  refine T.continuous.congr fun z ↦ ?_
  have hg_i : Integrable (fun x ↦ g a x * W1p.value z x) (volume.restrict (H : Set _)) :=
    (Lp.memLp (g a)).integrable_mul (Lp.memLp (W1p.value z))
  have hG_i : ∀ α, Integrable (fun x ↦ W1p.value (G a α) x * w1pPartialDerivL α z x)
      (volume.restrict (H : Set _)) := fun α ↦
    (Lp.memLp (W1p.value (G a α))).integrable_mul (Lp.memLp (w1pPartialDerivL α z))
  rw [integral_add hg_i (integrable_finsetSum Finset.univ fun α _ ↦ hG_i α),
    integral_finsetSum Finset.univ fun α _ ↦ hG_i α]
  simp only [T, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem model_local_forcing (isHalf : Bool) {R r_s M_A L_A Mη : ℝ}
    (hr_s0 : 0 < r_s) (hr_s : r_s ≤ R) (hMA : 0 ≤ M_A) (hLA : 0 ≤ L_A) (hMη : 0 ≤ Mη)
    {Atilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hAt_bd : ∀ z a α b β, |Atilde z a α b β| ≤ M_A)
    (hAt_lip : ∀ x y a α b β, |Atilde x a α b β - Atilde y a α b β| ≤ L_A * ‖x - y‖)
    (hAt_c1 : ∀ a α b β, ContDiff ℝ 1 (fun z ↦ Atilde z a α b β))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ Mη) (hηgM : ∀ x, ‖∇ η x‖ ≤ Mη)
    (hη_supp : tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (r_s / 2))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 0)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 1)
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ ballOpens 0 R)) :
    ∃ (g : Fin d → Lp ℝ 2
        (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))))
      (G : Fin d → Fin d → W1p volume (modelDomain d isHalf) 2),
      (∀ a : Fin d, (g a : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
        ((modelDomain d isHalf ⊓ ballOpens 0 R : Opens _) : Set _).indicator fun y ↦
          η y * Wkp.value 0 (f a) y +
          (∑ α : Fin d, Wkp.value 1 (F a α) y * fderiv ℝ η y (EuclideanSpace.single α 1)) -
          ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            Atilde y a α b β * fderiv ℝ η y (EuclideanSpace.single α 1) *
              w1pPartialDerivL β (u b) y) ∧
      (∀ a α : Fin d, (W1p.value (G a α) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
        ((modelDomain d isHalf ⊓ ballOpens 0 R : Opens _) : Set _).indicator fun y ↦
          η y * Wkp.value 1 (F a α) y +
          ∑ b : Fin d, ∑ β : Fin d,
            Atilde y a α b β * (fderiv ℝ η y (EuclideanSpace.single β 1) *
              W1p.value (u b) y)) := by
  let H := modelDomain d isHalf
  let B := ballOpens (0 : EuclideanSpace ℝ (Fin d)) R
  let U := H ⊓ B
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  have hη_B : tsupport η ⊆ (B : Set (EuclideanSpace ℝ (Fin d))) :=
    hη_supp.trans (Metric.ball_subset_ball (by linarith))
  have hηs : (H : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η ⊆ (U : Set _) :=
    fun x hx ↦ ⟨hx.1, hη_B hx.2⟩
  have hfd_η_bd : ∀ β : Fin d, ∀ x, |fderiv ℝ η x (e β)| ≤ Mη := fun β x ↦ by
    have hgrad : ⟪∇ η x, e β⟫_ℝ = fderiv ℝ η x (e β) := by
      rw [_root_.gradient, InnerProductSpace.toDual_symm_apply]
    rw [← hgrad]
    calc |⟪∇ η x, e β⟫_ℝ| ≤ ‖∇ η x‖ * ‖e β‖ := abs_real_inner_le_norm _ _
      _ = ‖∇ η x‖ := by
          simp [e]
      _ ≤ Mη := hηgM x
  have hη_top : MemLp η ⊤ (volume.restrict (U : Set _)) :=
    memLp_top_of_bound hη.continuous.aestronglyMeasurable Mη
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hηM x)
  have hdη_top : ∀ β : Fin d,
      MemLp (fun x ↦ fderiv ℝ η x (e β)) ⊤ (volume.restrict (U : Set _)) := fun β ↦
    memLp_top_of_bound
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable Mη
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hfd_η_bd β x)
  have hg_mem : ∀ a : Fin d, MemLp (fun y ↦
      η y * Wkp.value 0 (f a) y +
      (∑ α : Fin d, Wkp.value 1 (F a α) y * fderiv ℝ η y (e α)) -
      ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        Atilde y a α b β * fderiv ℝ η y (e α) * w1pPartialDerivL β (u b) y)
      2 (volume.restrict (U : Set _)) := fun a ↦ by
    refine ((memLp_two_mul_of_top hη_top (Lp.memLp (Wkp.value 0 (f a)))).add ?_).sub ?_
    · refine memLp_finsetSum Finset.univ fun α _ ↦ ?_
      exact (memLp_two_mul_of_top (hdη_top α) (Lp.memLp (Wkp.value 1 (F a α)))).ae_eq
        (Eventually.of_forall fun y ↦ mul_comm _ _)
    · refine memLp_finsetSum Finset.univ fun α _ ↦
        memLp_finsetSum Finset.univ fun b _ ↦
          memLp_finsetSum Finset.univ fun β _ ↦ ?_
      have h1 : MemLp (fun y ↦ Atilde y a α b β * fderiv ℝ η y (e α)) ⊤
          (volume.restrict (U : Set _)) :=
        memLp_top_of_bound
          ((hAt_c1 a α b β).continuous.mul
            ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
          (M_A * Mη)
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hAt_bd y a α b β) (hfd_η_bd α y) (abs_nonneg _) hMA)
      exact memLp_two_mul_of_top h1 (Lp.memLp (w1pPartialDerivL β (u b)))
  let g : Fin d → Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) := fun a ↦
    extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (inf_le_left : U ≤ H)) ((hg_mem a).toLp _)
  have hAt_fderiv : ∀ a α b β x, ‖fderiv ℝ (fun z ↦ Atilde z a α b β) x‖ ≤ L_A := by
    intro a α b β x
    have hlip : LipschitzWith L_A.toNNReal (fun z ↦ Atilde z a α b β) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_A hLA]
        exact hAt_lip y₁ y₂ a α b β
    simpa only [Real.coe_toNNReal L_A hLA] using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  have hG_part : ∀ (a α b β : Fin d), ∃ W : W1p volume H 2,
      (W1p.value W : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (H : Set _)]
        (U : Set _).indicator (fun y ↦ Atilde y a α b β *
          (fderiv ℝ η y (e β) * W1p.value (u b) y)) := by
    intro a α b β
    let dη : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ η x (e β)
    have hdη : ContDiff ℝ ∞ dη := (hη.fderiv_right (by simp)).clm_apply contDiff_const
    have hdηc : HasCompactSupport dη := hηc.fderiv_apply (𝕜 := ℝ) (e β)
    have hdηs : (H : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport dη ⊆ (U : Set _) :=
      (inter_subset_inter_right _ (tsupport_fderiv_apply_subset (𝕜 := ℝ) (e β))).trans hηs
    obtain ⟨M', hM', hdηM, hdηgM⟩ :=
      (hdη.of_le (by simp)).exists_abs_le_and_norm_gradient_le hdηc
    let loc := W1p.localizeL (inf_le_left : U ≤ H) dη hdη hM'
      (fun x _ ↦ hdηM x) (fun x _ ↦ hdηgM x) hdηs (u b)
    obtain ⟨W, hW⟩ := w1p_mul_c1_bounded (hAt_c1 a α b β)
      (fun x ↦ hAt_bd x a α b β) (hAt_fderiv a α b β) loc
    refine ⟨W, ?_⟩
    filter_upwards [hW, W1p.value_localizeL_ae (inf_le_left : U ≤ H) hdη hM'
      (fun x _ ↦ hdηM x) (fun x _ ↦ hdηgM x) hdηs (u b)] with x hx hloc
    rw [hx, hloc]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, smul_eq_mul]
    · have hxHB : x ∉ ((H ⊓ B : Opens _) : Set _) := hxU
      rw [indicator_of_notMem hxHB, indicator_of_notMem hxU, mul_zero]
  choose Gpart hGpart using hG_part
  let G : Fin d → Fin d → W1p volume H 2 := fun a α ↦
    W1p.localizeL (inf_le_left : U ≤ H) η hη hMη
      (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hηs (Wkp.firstOrder 0 (F a α)) +
    ∑ b : Fin d, ∑ β : Fin d, Gpart a α b β
  refine ⟨g, G, fun a ↦ ?_, fun a α ↦ ?_⟩
  · have h1 := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (inf_le_left : U ≤ H)) ((hg_mem a).toLp _)
    have h2 : ∀ᵐ x ∂volume.restrict (H : Set _),
        x ∈ (U : Set _) → ((hg_mem a).toLp _ : EuclideanSpace ℝ (Fin d) → ℝ) x =
          η x * Wkp.value 0 (f a) x +
          (∑ α : Fin d, Wkp.value 1 (F a α) x * fderiv ℝ η x (e α)) -
          ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            Atilde x a α b β * fderiv ℝ η x (e α) * w1pPartialDerivL β (u b) x :=
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 (hg_mem a).coeFn_toLp)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, hx2 hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]
  · filter_upwards [W1p.value_add_ae
        (W1p.localizeL (inf_le_left : U ≤ H) η hη hMη
          (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hηs (Wkp.firstOrder 0 (F a α)))
        (∑ b : Fin d, ∑ β : Fin d, Gpart a α b β),
      W1p.value_localizeL_ae (inf_le_left : U ≤ H) hη hMη
        (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hηs (Wkp.firstOrder 0 (F a α)),
      W1p.value_finsetSum_ae Finset.univ (fun b : Fin d ↦ ∑ β : Fin d, Gpart a α b β),
      ae_all_iff.2 fun b ↦
        W1p.value_finsetSum_ae Finset.univ (fun β : Fin d ↦ Gpart a α b β),
      ae_all_iff.2 fun b ↦ ae_all_iff.2 fun β ↦ hGpart a α b β]
      with x hadd hloc hsum1 hsum2 hp
    rw [hadd, Pi.add_apply, hloc, hsum1, Wkp.value_firstOrder]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hsum2 b]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hp b β, indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, zero_add]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hsum2 b]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [hp b β, indicator_of_notMem hxU]

private theorem model_local_pde_diff_ae {H U : Set (EuclideanSpace ℝ (Fin d))}
    {A L : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    {η ϕ g_a v_val : EuclideanSpace ℝ (Fin d) → ℝ}
    {dη dϕ G_a v_deriv u_val f_val : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {w_deriv du F_val : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {dΦ : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (a : Fin d)
    (hΦ_eq : ∀ a' x, Φ a' x = if a' = a then η x * ϕ x else 0)
    (hΦ_fd : ∀ a' α x, dΦ a' α x = if a' = a then η x * dϕ α x + dη α x * ϕ x else 0)
    (hA_match : ∀ x α b β,
      A x a α b β * (η x * dϕ α x + dη α x * ϕ x) =
      L x a α b β * (η x * dϕ α x + dη α x * ϕ x))
    (hv_val : v_val =ᵐ[volume.restrict H] ϕ)
    (hv_deriv : ∀ α, v_deriv α =ᵐ[volume.restrict H] dϕ α)
    (hg_ae : g_a =ᵐ[volume.restrict H] U.indicator fun y ↦
      η y * f_val a y + (∑ α : Fin d, F_val a α y * dη α y) -
      ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A y a α b β * dη α y * du b β y)
    (hG_ae : ∀ α, G_a α =ᵐ[volume.restrict H] U.indicator fun y ↦
      η y * F_val a α y + ∑ b : Fin d, ∑ β : Fin d, A y a α b β * (dη β y * u_val b y))
    (hw_deriv : ∀ b β, w_deriv b β =ᵐ[volume.restrict H] U.indicator fun x ↦
      η x * du b β x + dη β x * u_val b x) :
    (fun x ↦
      (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A x a α b β * v_deriv α x * w_deriv b β x) -
      (g_a x * v_val x + ∑ α : Fin d, G_a α x * v_deriv α x)) =ᵐ[volume.restrict H]
    U.indicator fun x ↦
      (∑ a' : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        L x a' α b β * dΦ a' α x * du b β x) -
      (∑ a' : Fin d, f_val a' x * Φ a' x +
        ∑ a' : Fin d, ∑ α : Fin d, F_val a' α x * dΦ a' α x) := by
  filter_upwards [hv_val, ae_all_iff.2 hv_deriv, hg_ae, ae_all_iff.2 hG_ae,
    ae_all_iff.2 fun b ↦ ae_all_iff.2 fun β ↦ hw_deriv b β]
    with x hvv hvd hgx hGx hwd
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU, hvv, hgx, indicator_of_mem hxU]
    have hPhiL : (∑ a' : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        L x a' α b β * dΦ a' α x * du b β x) =
        ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          L x a α b β * (η x * dϕ α x + dη α x * ϕ x) * du b β x := by
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun β _ ↦ by simp [hΦ_fd]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun β _ ↦ by simp [hΦ_fd, ha']
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hPhiR : (∑ a' : Fin d, f_val a' x * Φ a' x +
        ∑ a' : Fin d, ∑ α : Fin d, F_val a' α x * dΦ a' α x) =
        f_val a x * (η x * ϕ x) +
        ∑ α : Fin d, F_val a α x * (η x * dϕ α x + dη α x * ϕ x) := by
      congr 1
      · rw [Finset.sum_eq_single a]
        · simp [hΦ_eq]
        · intro a' _ ha'; simp [hΦ_eq, ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun α _ ↦ by simp [hΦ_fd]
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun α _ ↦ by simp [hΦ_fd, ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
    have hsumL : (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A x a α b β * v_deriv α x * w_deriv b β x) =
        ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          A x a α b β * dϕ α x * (η x * du b β x + dη β x * u_val b x) :=
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun β _ ↦ by rw [hvd α, hwd b β, indicator_of_mem hxU]
    have hsumG : (∑ α : Fin d, G_a α x * v_deriv α x) =
        ∑ α : Fin d, (η x * F_val a α x +
          ∑ b : Fin d, ∑ β : Fin d, A x a α b β * (dη β x * u_val b x)) * dϕ α x :=
      Finset.sum_congr rfl fun α _ ↦ by rw [hGx α, indicator_of_mem hxU, hvd α]
    rw [hPhiL, hPhiR, hsumL, hsumG]
    exact model_local_pde_pointwise (hA_match x)
  · rw [indicator_of_notMem hxU, hgx, indicator_of_notMem hxU, zero_mul, zero_add]
    have hL0 : (∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A x a α b β * v_deriv α x * w_deriv b β x) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun β _ ↦ by rw [hwd b β, indicator_of_notMem hxU, mul_zero]
    have hG0 : (∑ α : Fin d, G_a α x * v_deriv α x) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [hGx α, indicator_of_notMem hxU, zero_mul]
    rw [hL0, hG0, sub_zero]

private theorem model_local_pde_test (hd : 0 < d) (isHalf isDir : Bool) {μ lam R r_s M_A Mη : ℝ}
    (hr_s0 : 0 < r_s) (hr_s : r_s ≤ R) (hMη : 0 ≤ Mη)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {Atilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hAt_match : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (r_s / 2), ∀ a α b β,
      Atilde z a α b β = lameShearCoeff hd μ lam ψ z a α b β)
    (hAt_bd : ∀ z a α b β, |Atilde z a α b β| ≤ M_A)
    (hAt_c1 : ∀ a α b β, ContDiff ℝ 1 (fun z ↦ Atilde z a α b β))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ Mη) (hηgM : ∀ x, ‖∇ η x‖ ≤ Mη)
    (hη_supp : tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (r_s / 2))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 0)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 1)
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ ballOpens 0 R))
    (hsol : IsModelLameWeakSol hd isHalf isDir μ lam ψ (ballOpens 0 R) f F u)
    (g : Fin d → Lp ℝ 2
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Fin d → W1p volume (modelDomain d isHalf) 2)
    (hg_ae : ∀ a : Fin d, (g a : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
      ((modelDomain d isHalf ⊓ ballOpens 0 R : Opens _) : Set _).indicator fun y ↦
        η y * Wkp.value 0 (f a) y +
        (∑ α : Fin d, Wkp.value 1 (F a α) y * fderiv ℝ η y (EuclideanSpace.single α 1)) -
        ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          Atilde y a α b β * fderiv ℝ η y (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (u b) y)
    (hG_ae : ∀ a α : Fin d, (W1p.value (G a α) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
      ((modelDomain d isHalf ⊓ ballOpens 0 R : Opens _) : Set _).indicator fun y ↦
        η y * Wkp.value 1 (F a α) y +
        ∑ b : Fin d, ∑ β : Fin d,
          Atilde y a α b β * (fderiv ℝ η y (EuclideanSpace.single β 1) *
            W1p.value (u b) y))
    (w : SobolevH1Vec (modelDomain d isHalf))
    (hw_eq : ∀ b : Fin d, w b = W1p.localizeL
      (inf_le_left : modelDomain d isHalf ⊓ ballOpens 0 R ≤ modelDomain d isHalf)
      η hη hMη (fun _ _ ↦ hηM _) (fun _ _ ↦ hηgM _)
      (fun x hx ↦ ⟨hx.1, (hη_supp.trans (Metric.ball_subset_ball (by linarith))) hx.2⟩) (u b))
    (a : Fin d) (ϕ : 𝓓(modelTestDomain d isHalf isDir ⊤, ℝ))
    (v : W1p volume (modelDomain d isHalf) 2)
    (hv_val : (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
      (ϕ : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_deriv : ∀ α : Fin d, (w1pPartialDerivL α v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ fderiv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1)) :
    (∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          Atilde x a α b β * w1pPartialDerivL α v x * w1pPartialDerivL β (w b) x) =
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        (g a x * W1p.value v x +
          ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α v x) := by
  let H := modelDomain d isHalf
  let B := ballOpens (0 : EuclideanSpace ℝ (Fin d)) R
  let U := H ⊓ B
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  have hη_B : tsupport η ⊆ (B : Set (EuclideanSpace ℝ (Fin d))) :=
    hη_supp.trans (Metric.ball_subset_ball (by linarith))
  have hηs : (H : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η ⊆ (U : Set _) :=
    fun x hx ↦ ⟨hx.1, hη_B hx.2⟩
  have hsupp_prod : tsupport (fun x ↦ η x * (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x) ⊆
      (modelTestDomain d isHalf isDir B : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    have h1 : x ∈ tsupport η := tsupport_mul_subset_left hx
    have h2 : x ∈ tsupport (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) := tsupport_mul_subset_right hx
    cases isDir with
    | false => exact hη_B h1
    | true =>
      have hH : x ∈ (H : Set _) := by
        simpa only [modelTestDomain_true, inf_top_eq] using ϕ.tsupport_subset h2
      exact ⟨hH, hη_B h1⟩
  let Φ₀ : 𝓓(modelTestDomain d isHalf isDir B, ℝ) :=
    ⟨fun x ↦ η x * (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x,
      hη.mul ϕ.contDiff, hηc.mul_right, hsupp_prod⟩
  let Φ : Fin d → 𝓓(modelTestDomain d isHalf isDir B, ℝ) := fun a' ↦ if a' = a then Φ₀ else 0
  have hΦ_eq : ∀ a' x, (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x =
      if a' = a then η x * (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x else 0 := fun a' x ↦ by
    dsimp only [Φ]; split_ifs <;> rfl
  have hΦ_fd : ∀ a' x j, fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e j) =
      if a' = a then
        η x * fderiv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e j) +
        fderiv ℝ η x (e j) * (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x
      else 0 := fun a' x j ↦ by
    dsimp only [Φ]
    split_ifs with ha'
    · have h1 := ((hη.differentiable (by simp) x).hasFDerivAt.mul
        (ϕ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) x (e j) =
          (η x • fderiv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x +
            (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x • fderiv ℝ η x) (e j) := by
        change fderiv ℝ (η * (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)) x (e j) = _
        rw [h1]
      rw [h2, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_comm ((ϕ : _ → ℝ) x)]
    · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x (e j) = 0
      simp
  have hpde := ((isModelLameWeakSol_iff ..).1 hsol).2 Φ
  have hAt_top_H : ∀ a' α b β,
      MemLp (fun x ↦ Atilde x a' α b β) ⊤ (volume.restrict (H : Set _)) := fun a' α b β ↦
    memLp_top_of_bound (hAt_c1 a' α b β).continuous.aestronglyMeasurable M_A
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hAt_bd x a' α b β)
  have hL_int : Integrable (fun x ↦ ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
      Atilde x a α b β * w1pPartialDerivL α v x * w1pPartialDerivL β (w b) x)
      (volume.restrict (H : Set _)) :=
    integrable_finsetSum Finset.univ fun α _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun β _ ↦
          integrable_top_two_two (hAt_top_H a α b β) (Lp.memLp (w1pPartialDerivL α v))
            (Lp.memLp (w1pPartialDerivL β (w b)))
  have hR_int : Integrable (fun x ↦ g a x * W1p.value v x +
      ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α v x)
      (volume.restrict (H : Set _)) :=
    ((Lp.memLp (g a)).integrable_mul (Lp.memLp (W1p.value v))).add
      (integrable_finsetSum Finset.univ fun α _ ↦
        (Lp.memLp (W1p.value (G a α))).integrable_mul (Lp.memLp (w1pPartialDerivL α v)))
  have hw_deriv : ∀ b β, (w1pPartialDerivL β (w b) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (H : Set _)]
      (U : Set _).indicator fun x ↦
        η x * w1pPartialDerivL β (u b) x + fderiv ℝ η x (e β) * W1p.value (u b) x := by
    intro b β
    have hub_p : ∀ᵐ x ∂volume.restrict (H : Set _),
        x ∈ (U : Set _) → w1pPartialDerivL β (u b) x = ⟪W1p.gradient (u b) x, e β⟫_ℝ :=
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
        (w1pPartialDerivL_apply_ae β (u b)))
    filter_upwards [w1pPartialDerivL_apply_ae β (w b),
      hw_eq b ▸ W1p.gradient_localizeL_ae (inf_le_left : U ≤ H) hη hMη
        (fun _ _ ↦ hηM _) (fun _ _ ↦ hηgM _) hηs (u b), hub_p] with x h1 h2 h3
    rw [h1, h2]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, inner_add_left, inner_smul_left,
        inner_smul_left, conj_trivial, conj_trivial, h3 hxU]
      have hgrad_e : ⟪∇ η x, e β⟫_ℝ = fderiv ℝ η x (e β) := by
        rw [_root_.gradient, InnerProductSpace.toDual_symm_apply]
      rw [hgrad_e, mul_comm (W1p.value (u b) x)]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_left]
  have hA_match : ∀ x α b β,
      Atilde x a α b β *
        (η x * fderiv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) +
          fderiv ℝ η x (e α) * (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      lameShearCoeff hd μ lam ψ x a α b β *
        (η x * fderiv ℝ (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) +
          fderiv ℝ η x (e α) * (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) x) := fun x α b β ↦ by
    by_cases hxη : x ∈ tsupport η
    · rw [hAt_match x (hη_supp hxη)]
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxη
      have hdη0 : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hxη (tsupport_fderiv_subset ℝ h))
      simp [hη0, hdη0]
  have hdiff_ae := model_local_pde_diff_ae (H := (H : Set _)) (U := (U : Set _))
    (A := Atilde) (L := lameShearCoeff hd μ lam ψ) (η := η) (ϕ := (ϕ : _ → ℝ))
    (g_a := (g a : _ → ℝ)) (v_val := (W1p.value v : _ → ℝ))
    (dη := fun α x ↦ fderiv ℝ η x (e α))
    (dϕ := fun α x ↦ fderiv ℝ (ϕ : _ → ℝ) x (e α))
    (G_a := fun α ↦ (W1p.value (G a α) : _ → ℝ))
    (v_deriv := fun α ↦ (w1pPartialDerivL α v : _ → ℝ))
    (u_val := fun b ↦ (W1p.value (u b) : _ → ℝ))
    (f_val := fun a' ↦ (Wkp.value 0 (f a') : _ → ℝ))
    (w_deriv := fun b β ↦ (w1pPartialDerivL β (w b) : _ → ℝ))
    (du := fun b β ↦ (w1pPartialDerivL β (u b) : _ → ℝ))
    (F_val := fun a' α ↦ (Wkp.value 1 (F a' α) : _ → ℝ))
    (Φ := fun a' ↦ (Φ a' : _ → ℝ))
    (dΦ := fun a' α x ↦ fderiv ℝ (Φ a' : _ → ℝ) x (e α))
    a hΦ_eq (fun a' α x ↦ hΦ_fd a' x α) hA_match hv_val hv_deriv (hg_ae a) (hG_ae a) hw_deriv
  have hPhiL_int : Integrable (fun x ↦ ∑ a' : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
      lameShearCoeff hd μ lam ψ x a' α b β *
        fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
        w1pPartialDerivL β (u b) x) (volume.restrict (U : Set _)) := by
    refine integrable_finsetSum Finset.univ fun a' _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          integrable_finsetSum Finset.univ fun β _ ↦ ?_
    have hcoeff_eq : ∀ x,
        lameShearCoeff hd μ lam ψ x a' α b β *
          fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) =
        Atilde x a' α b β *
          fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) := fun x ↦ by
      by_cases hxη : x ∈ tsupport η
      · rw [hAt_match x (hη_supp hxη)]
      · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxη
        have hdη0 : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h ↦ hxη (tsupport_fderiv_subset ℝ h))
        rw [hΦ_fd]; simp [hη0, hdη0]
    simp_rw [hcoeff_eq]
    have hAt_top_U : MemLp (fun x ↦ Atilde x a' α b β) ⊤ (volume.restrict (U : Set _)) :=
      (hAt_top_H a' α b β).mono_measure (Measure.restrict_mono (inf_le_left : U ≤ H) le_rfl)
    have hfd_mem : MemLp (fun x ↦ fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) 2
        (volume.restrict (U : Set _)) := by
      have hc : Continuous (fun x ↦ fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) :=
        ((Φ a').contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume)
        ((Φ a').hasCompactSupport.fderiv_apply (𝕜 := ℝ) (e α))).restrict
          (U : Set (EuclideanSpace ℝ (Fin d)))
    exact integrable_top_two_two hAt_top_U hfd_mem (Lp.memLp (w1pPartialDerivL β (u b)))
  have hPhiR_int : Integrable (fun x ↦
      ∑ a' : Fin d, Wkp.value 0 (f a') x * (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x +
      ∑ a' : Fin d, ∑ α : Fin d, Wkp.value 1 (F a' α) x *
        fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α))
      (volume.restrict (U : Set _)) := by
    refine (integrable_finsetSum Finset.univ fun a' _ ↦ ?_).add
      (integrable_finsetSum Finset.univ fun a' _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦ ?_)
    · exact (Lp.memLp (Wkp.value 0 (f a'))).integrable_mul
        (((Φ a').continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (Φ a').hasCompactSupport).restrict (U : Set (EuclideanSpace ℝ (Fin d))))
    · have hc : Continuous (fun x ↦ fderiv ℝ (Φ a' : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) :=
        ((Φ a').contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (Lp.memLp (Wkp.value 1 (F a' α))).integrable_mul
        ((hc.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          ((Φ a').hasCompactSupport.fderiv_apply (𝕜 := ℝ) (e α))).restrict
            (U : Set (EuclideanSpace ℝ (Fin d))))
  have hsub0 : (∫ x in (H : Set _),
      ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        Atilde x a α b β * w1pPartialDerivL α v x * w1pPartialDerivL β (w b) x) -
      (∫ x in (H : Set _), (g a x * W1p.value v x +
        ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α v x)) = 0 := by
    rw [← integral_sub hL_int hR_int, integral_congr_ae hdiff_ae,
      setIntegral_indicator U.isOpen.measurableSet,
      inter_eq_right.mpr (SetLike.coe_subset_coe.mpr (inf_le_left : U ≤ H)),
      integral_sub hPhiL_int hPhiR_int, hpde, sub_self]
  linarith

private theorem model_local_pde_global (hd : 0 < d) (isHalf isDir : Bool) {μ lam R r_s M_A Mη : ℝ}
    (hr_s0 : 0 < r_s) (hr_s : r_s ≤ R) (hMη : 0 ≤ Mη)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {Atilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hAt_match : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (r_s / 2), ∀ a α b β,
      Atilde z a α b β = lameShearCoeff hd μ lam ψ z a α b β)
    (hAt_bd : ∀ z a α b β, |Atilde z a α b β| ≤ M_A)
    (hAt_c1 : ∀ a α b β, ContDiff ℝ 1 (fun z ↦ Atilde z a α b β))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ Mη) (hηgM : ∀ x, ‖∇ η x‖ ≤ Mη)
    (hη_supp : tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (r_s / 2))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 0)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 1)
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ ballOpens 0 R))
    (hsol : IsModelLameWeakSol hd isHalf isDir μ lam ψ (ballOpens 0 R) f F u)
    (g : Fin d → Lp ℝ 2
      (volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))))
    (G : Fin d → Fin d → W1p volume (modelDomain d isHalf) 2)
    (hg_ae : ∀ a : Fin d, (g a : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
      ((modelDomain d isHalf ⊓ ballOpens 0 R : Opens _) : Set _).indicator fun y ↦
        η y * Wkp.value 0 (f a) y +
        (∑ α : Fin d, Wkp.value 1 (F a α) y * fderiv ℝ η y (EuclideanSpace.single α 1)) -
        ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          Atilde y a α b β * fderiv ℝ η y (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (u b) y)
    (hG_ae : ∀ a α : Fin d, (W1p.value (G a α) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))]
      ((modelDomain d isHalf ⊓ ballOpens 0 R : Opens _) : Set _).indicator fun y ↦
        η y * Wkp.value 1 (F a α) y +
        ∑ b : Fin d, ∑ β : Fin d,
          Atilde y a α b β * (fderiv ℝ η y (EuclideanSpace.single β 1) *
            W1p.value (u b) y))
    (w : SobolevH1Vec (modelDomain d isHalf))
    (hw_eq : ∀ b : Fin d, w b = W1p.localizeL
      (inf_le_left : modelDomain d isHalf ⊓ ballOpens 0 R ≤ modelDomain d isHalf)
      η hη hMη (fun _ _ ↦ hηM _) (fun _ _ ↦ hηgM _)
      (fun x hx ↦ ⟨hx.1, (hη_supp.trans (Metric.ball_subset_ball (by linarith))) hx.2⟩) (u b))
    (v : SobolevH1Vec (modelDomain d isHalf))
    (hv0 : isDir = true → ∀ a : Fin d,
      v a ∈ w1p0Submodule volume (modelDomain d isHalf) 2) :
    ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          Atilde x a α b β * w1pPartialDerivL α (v a) x * w1pPartialDerivL β (w b) x =
      ∫ x in (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d))),
        (∑ a : Fin d, g a x * W1p.value (v a) x +
          ∑ a : Fin d, ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α (v a) x) := by
  let H := modelDomain d isHalf
  have hAt_top : ∀ a α b β,
      MemLp (fun x ↦ Atilde x a α b β) ⊤ (volume.restrict (H : Set _)) := fun a α b β ↦
    memLp_top_of_bound (hAt_c1 a α b β).continuous.aestronglyMeasurable M_A
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hAt_bd x a α b β)
  have hcomp : ∀ a : Fin d, ∀ z : W1p volume H 2,
      (isDir = true → z ∈ w1p0Submodule volume H 2) →
      (∫ x in (H : Set _), ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          Atilde x a α b β * w1pPartialDerivL α z x * w1pPartialDerivL β (w b) x) =
        ∫ x in (H : Set _), (g a x * W1p.value z x +
          ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α z x) := by
    intro a
    have hL_cont := model_local_pde_lhs_cont hAt_bd hAt_c1 w a
    have hR_cont := model_local_pde_rhs_cont g G a
    cases isDir with
    | true =>
      intro z hz0
      have hcl : IsClosed {z : W1p volume H 2 |
          (∫ x in (H : Set _), ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
              Atilde x a α b β * w1pPartialDerivL α z x * w1pPartialDerivL β (w b) x) =
            ∫ x in (H : Set _), (g a x * W1p.value z x +
              ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α z x)} :=
        isClosed_eq hL_cont hR_cont
      refine w1p0Submodule_subset_of_isClosed hcl (fun ϕ ↦ ?_) (hz0 rfl)
      let ϕ' : 𝓓(modelTestDomain d isHalf true ⊤, ℝ) :=
        ⟨ϕ, ϕ.contDiff, ϕ.hasCompactSupport,
          by simpa [modelTestDomain_true] using ϕ.tsupport_subset⟩
      refine model_local_pde_test hd isHalf true hr_s0 hr_s hMη hAt_match hAt_bd hAt_c1
        hη hηc hηM hηgM hη_supp f F u hsol g G hg_ae hG_ae w hw_eq a ϕ'
        (W1p.ofTestFunctionₗ volume H 2 ϕ) (W1p.value_ofTestFunctionₗ_ae ϕ) (fun α ↦ ?_)
      filter_upwards [w1pPartialDerivL_apply_ae α (W1p.ofTestFunctionₗ volume H 2 ϕ),
        W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := H) (p := 2) ϕ ▸
          gradientTestFunctionLp_apply_ae (mu := volume) (Omega := H) 2 ϕ] with x h1 h2
      rw [h1, h2, _root_.gradient, InnerProductSpace.toDual_symm_apply]
      rfl
    | false =>
      intro z _
      have heq := DenseRange.equalizer
        (denseRange_restrictL_ofTestFunctionₗ_modelDomain hd isHalf) hL_cont hR_cont
        (funext fun ϕ ↦ ?_)
      · exact congrFun heq z
      · refine model_local_pde_test hd isHalf false hr_s0 hr_s hMη hAt_match hAt_bd hAt_c1
          hη hηc hηM hηgM hη_supp f F u hsol g G hg_ae hG_ae w hw_eq a ϕ
          (W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ϕ)) ?_ (fun α ↦ ?_)
        · filter_upwards [W1p.value_restrictL_ae (le_top : H ≤ ⊤)
              (W1p.ofTestFunctionₗ volume ⊤ 2 ϕ),
            ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ϕ)]
            with x h1 h2
          exact h1.trans h2
        · filter_upwards [w1pPartialDerivL_apply_ae α
              (W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ϕ)),
            W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ϕ),
            ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ϕ)]
            with x h1 h2 h3
          rw [h1, h2, h3, _root_.gradient, InnerProductSpace.toDual_symm_apply]
          rfl
  have hL_all : ∀ a, Integrable (fun x ↦ ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
      Atilde x a α b β * w1pPartialDerivL α (v a) x * w1pPartialDerivL β (w b) x)
      (volume.restrict (H : Set _)) := fun a ↦
    integrable_finsetSum Finset.univ fun α _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun β _ ↦
          integrable_top_two_two (hAt_top a α b β) (Lp.memLp (w1pPartialDerivL α (v a)))
            (Lp.memLp (w1pPartialDerivL β (w b)))
  have hRg_all : ∀ a, Integrable (fun x ↦ g a x * W1p.value (v a) x)
      (volume.restrict (H : Set _)) := fun a ↦
    (Lp.memLp (g a)).integrable_mul (Lp.memLp (W1p.value (v a)))
  have hRG_all : ∀ a, Integrable (fun x ↦
      ∑ α : Fin d, W1p.value (G a α) x * w1pPartialDerivL α (v a) x)
      (volume.restrict (H : Set _)) := fun a ↦
    integrable_finsetSum Finset.univ fun α _ ↦
      (Lp.memLp (W1p.value (G a α))).integrable_mul (Lp.memLp (w1pPartialDerivL α (v a)))
  rw [integral_finsetSum Finset.univ fun a _ ↦ hL_all a,
    integral_add (integrable_finsetSum Finset.univ fun a _ ↦ hRg_all a)
      (integrable_finsetSum Finset.univ fun a _ ↦ hRG_all a),
    integral_finsetSum Finset.univ fun a _ ↦ hRg_all a,
    integral_finsetSum Finset.univ fun a _ ↦ hRG_all a,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← integral_add (hRg_all a) (hRG_all a)]
  exact hcomp a (v a) (fun h ↦ hv0 h a)

theorem model_pde_restrict_interior {m : ℕ} (hd : 0 < d) (isHalf isDir : Bool)
    {μ lam : ℝ} {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {W Ω₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ₀_le : Ω₀ ≤ modelDomain d isHalf ⊓ W)
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 m)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 (m + 1))
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W))
    (hsol : IsModelLameWeakSol hd isHalf isDir μ lam ψ W f F u)
    (φ : Fin d → 𝓓(Ω₀, ℝ)) :
    let u₀ : SobolevH1Vec Ω₀ := WithLp.toLp 2 fun a ↦ W1p.restrictL hΩ₀_le (u a)
    ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ x a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (u₀ b) x =
      ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        (∑ a : Fin d, Wkp.value m (Wkp.restrictL hΩ₀_le m (f a)) x *
            (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d,
            Wkp.value (m + 1) (Wkp.restrictL hΩ₀_le (m + 1) (F a α)) x *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1)) := by
  intro u₀
  let U := modelDomain d isHalf ⊓ W
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  have hΩ₀_test : Ω₀ ≤ modelTestDomain d isHalf isDir W := by
    cases isDir with
    | true => exact hΩ₀_le
    | false => exact hΩ₀_le.trans inf_le_right
  let Φ : Fin d → 𝓓(modelTestDomain d isHalf isDir W, ℝ) :=
    fun a ↦ testFunctionMono hΩ₀_test (φ a)
  have hpde := ((isModelLameWeakSol_iff ..).1 hsol).2 Φ
  have hL : (∫ x in (U : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        lameShearCoeff hd μ lam ψ x a α b β *
          fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
          w1pPartialDerivL β (u b) x) =
      ∫ x in (Ω₀ : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        lameShearCoeff hd μ lam ψ x a α b β *
          fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
          w1pPartialDerivL β (u₀ b) x := by
    trans (∫ x in (U : Set _), (Ω₀ : Set _).indicator (fun x ↦
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ x a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
            w1pPartialDerivL β (u₀ b) x) x)
    · refine integral_congr_ae ?_
      have hdu_res : ∀ b β, ∀ᵐ x ∂volume.restrict (U : Set _),
          x ∈ (Ω₀ : Set _) → w1pPartialDerivL β (u b) x = w1pPartialDerivL β (u₀ b) x := by
        intro b β
        refine ae_restrict_of_ae ((ae_restrict_iff' Ω₀.isOpen.measurableSet).1 ?_)
        filter_upwards [w1pPartialDerivL_apply_ae β (u₀ b),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ₀_le)
            (w1pPartialDerivL_apply_ae β (u b)),
          W1p.gradient_restrictL_ae hΩ₀_le (u b)] with x h1 h2 h3
        rw [h1, h2, h3]
      filter_upwards [ae_all_iff.2 fun b ↦ ae_all_iff.2 fun β ↦ hdu_res b β] with x hdu
      by_cases hxΩ : x ∈ (Ω₀ : Set _)
      · rw [indicator_of_mem hxΩ]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [hdu b β hxΩ]; rfl
      · rw [indicator_of_notMem hxΩ]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
        have h0 : fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (fun h ↦ hxΩ ((φ a).tsupport_subset (tsupport_fderiv_subset ℝ h)))
        simp [h0]
    · have hUΩ : (U : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) =
          (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) :=
        inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hΩ₀_le)
      rw [setIntegral_indicator Ω₀.isOpen.measurableSet, hUΩ]
  have hR : (∫ x in (U : Set _),
        (∑ a : Fin d, Wkp.value m (f a) x * (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (m + 1) (F a α) x *
            fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α))) =
      ∫ x in (Ω₀ : Set _),
        (∑ a : Fin d, Wkp.value m (Wkp.restrictL hΩ₀_le m (f a)) x *
            (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d,
            Wkp.value (m + 1) (Wkp.restrictL hΩ₀_le (m + 1) (F a α)) x *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) := by
    trans (∫ x in (U : Set _), (Ω₀ : Set _).indicator (fun x ↦
        ∑ a : Fin d, Wkp.value m (Wkp.restrictL hΩ₀_le m (f a)) x *
          (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
        ∑ a : Fin d, ∑ α : Fin d,
          Wkp.value (m + 1) (Wkp.restrictL hΩ₀_le (m + 1) (F a α)) x *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) x)
    · refine integral_congr_ae ?_
      have hf_res : ∀ a, ∀ᵐ x ∂volume.restrict (U : Set _),
          x ∈ (Ω₀ : Set _) → Wkp.value m (f a) x =
            Wkp.value m (Wkp.restrictL hΩ₀_le m (f a)) x := fun a ↦
        ae_restrict_of_ae ((ae_restrict_iff' Ω₀.isOpen.measurableSet).1
          (Wkp.value_restrictL_ae hΩ₀_le m (f a)).symm)
      have hF_res : ∀ a α, ∀ᵐ x ∂volume.restrict (U : Set _),
          x ∈ (Ω₀ : Set _) → Wkp.value (m + 1) (F a α) x =
            Wkp.value (m + 1) (Wkp.restrictL hΩ₀_le (m + 1) (F a α)) x := fun a α ↦
        ae_restrict_of_ae ((ae_restrict_iff' Ω₀.isOpen.measurableSet).1
          (Wkp.value_restrictL_ae hΩ₀_le (m + 1) (F a α)).symm)
      filter_upwards [ae_all_iff.2 hf_res,
        ae_all_iff.2 fun a ↦ ae_all_iff.2 fun α ↦ hF_res a α] with x hfr hFr
      by_cases hxΩ : x ∈ (Ω₀ : Set _)
      · rw [indicator_of_mem hxΩ]
        congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hfr a hxΩ]; rfl
        · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hFr a α hxΩ]; rfl
      · rw [indicator_of_notMem hxΩ]
        have h1 : (∑ a : Fin d, Wkp.value m (f a) x *
            (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            have h0 : (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport (fun h ↦ hxΩ ((φ a).tsupport_subset h))
            simp [h0]
        have h2 : (∑ a : Fin d, ∑ α : Fin d, Wkp.value (m + 1) (F a α) x *
            fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦ by
            have h0 : fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport
                (fun h ↦ hxΩ ((φ a).tsupport_subset (tsupport_fderiv_subset ℝ h)))
            simp [h0]
        rw [h1, h2, add_zero]
    · have hUΩ : (U : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) =
          (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) :=
        inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hΩ₀_le)
      rw [setIntegral_indicator Ω₀.isOpen.measurableSet, hUΩ]
  rw [← hL, ← hR]; exact hpde

/-- **Local `H²` regularity near the origin** on `modelDomain d isHalf ⊓ ball 0 R`:
given a weak solution `u ∈ H¹(H ⊓ ball 0 R; ℝ^d)` of the sheared Lamé system with `C^2` profile
`ψ`, `f ∈ (L²)^d`, `F ∈ (W^{1,2})^{d×d}`, and Dirichlet or Neumann boundary conditions, there
exists `r₀ ∈ (0, R]` such that every component of `u` restricted to `H ⊓ ball 0 r₀` lifts to
`W^{2,2}(H ⊓ ball 0 r₀)`. -/
theorem local_h2_at_zero (hd : 2 ≤ d) (isHalf isDir : Bool) {μ lam R : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) (hR : 0 < R)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (2 : ℕ) ψ)
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 0)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 R) 2 1)
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ ballOpens 0 R))
    (hsol : IsModelLameWeakSol (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) isHalf isDir μ lam ψ
      (ballOpens 0 R) f F u) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ hr₀R : r₀ ≤ R,
      ∀ a : Fin d, ∃ Ua : Wkp volume (modelDomain d isHalf ⊓ ballOpens 0 r₀) 2 2,
        Wkp.value 2 Ua = W1p.value (W1p.restrictL
          (inf_le_inf_left _ (Metric.ball_subset_ball hr₀R)) (u a)) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let H := modelDomain d isHalf
  let B := ballOpens (0 : EuclideanSpace ℝ (Fin d)) R
  let U := H ⊓ B
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  have hH_or : H = euclideanUpperHalfSpaceOpens d ∨ H = ⊤ := by
    cases isHalf <;> simp [H]
  obtain ⟨r_s, c₁, M_A, L_A, Atilde, hr_s0, hr_sR, hc₁, hMA, hLA, -, hAt_match, hAt_bd,
      hAt_lip, hAt_c1, hAt_coerc⟩ :=
    exists_lameBlendedCoeff hd0 hμ hbulk hR hψ hH_or
  obtain ⟨η, Mη, hη, -, hη1_int, hηc, hη_supp, hMη, hηM, hηgM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (r_s / 4)).exists_contDiff_cutoff_with_bounds
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := r_s / 2))
      (Metric.closedBall_subset_ball (by linarith))
  have hη1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_s / 4), η x = 1 :=
    fun x hx ↦ interior_subset (hη1_int hx)
  have hηs : (H : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η ⊆ (U : Set _) :=
    fun x hx ↦ ⟨hx.1, (hη_supp.trans (Metric.ball_subset_ball (by linarith))) hx.2⟩
  let w : SobolevH1Vec H := WithLp.toLp 2 fun b ↦
    W1p.localizeL (inf_le_left : U ≤ H) η hη hMη (fun _ _ ↦ hηM _) (fun _ _ ↦ hηgM _) hηs (u b)
  have hw0 : isDir = true → ∀ a : Fin d, w a ∈ w1p0Submodule volume H 2 := by
    intro hdir a
    obtain ⟨wa, hwa0, hwa_ae⟩ := ((isModelLameWeakSol_iff ..).1 hsol).1 hdir η hη hηc
      (hη_supp.trans (Metric.ball_subset_ball (by linarith))) a
    have heq : w a = wa := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_localizeL_ae (inf_le_left : U ≤ H) hη hMη
        (fun _ _ ↦ hηM _) (fun _ _ ↦ hηgM _) hηs (u a), hwa_ae] with x h1 h2
      rw [h1, h2]
      by_cases hxU : x ∈ (U : Set _)
      · rw [indicator_of_mem hxU, indicator_of_mem hxU, smul_eq_mul]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]
    exact heq ▸ hwa0
  obtain ⟨g, G, hg_ae, hG_ae⟩ :=
    model_local_forcing isHalf hr_s0 hr_sR hMA hLA hMη hAt_bd hAt_lip hAt_c1
      hη hηc hηM hηgM hη_supp f F u
  have htan_w : ∀ {p : Fin d}, IsTangentialDir hd0 isHalf p → ∀ a α : Fin d,
      ∃ h : Lp ℝ 2 (volume.restrict (H : Set _)),
        HasWeakLineDerivOn volume H
          (fun x ↦ ⟪W1p.gradient (w a) x, e α⟫_ℝ) h (e p) := by
    intro p hp a α
    exact exists_tangential_second_deriv_global hd0 isHalf isDir hc₁ hLA
      (fun a' α' b' β' ↦ (hAt_c1 a' α' b' β').continuous) hAt_bd hAt_lip hAt_coerc
      hw0 g G
      (fun v hv0 ↦ model_local_pde_global hd0 isHalf isDir hr_s0 hr_sR hMη hAt_match hAt_bd
        hAt_c1 hη hηc hηM hηgM hη_supp f F u hsol g G hg_ae hG_ae w (fun _ ↦ rfl) v hv0)
      hp a α
  let r₀ : ℝ := r_s / 4
  have hr₀ : 0 < r₀ := by positivity
  have hr₀R : r₀ ≤ R := by dsimp only [r₀]; linarith
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin d)) := H ⊓ ballOpens 0 r₀
  have hΩ₀_le : Ω₀ ≤ U := inf_le_inf_left _ (Metric.ball_subset_ball hr₀R)
  let u₀ : SobolevH1Vec Ω₀ := WithLp.toLp 2 fun a ↦ W1p.restrictL hΩ₀_le (u a)
  have hgrad_η0 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀, ∇ η x = 0 := fun x hx ↦ by
    have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
        hη1 y (Metric.ball_subset_closedBall hy)
    have hfd : fderiv ℝ η x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    rw [_root_.gradient, hfd, map_zero]
  have hw_grad_eq : ∀ a : Fin d,
      (W1p.gradient (w a) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω₀ : Set _)] W1p.gradient (u₀ a) := by
    intro a
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_left : Ω₀ ≤ H))
      (W1p.gradient_localizeL_ae (inf_le_left : U ≤ H) hη hMη
        (fun _ _ ↦ hηM _) (fun _ _ ↦ hηgM _) hηs (u a))
    filter_upwards [h1, W1p.gradient_restrictL_ae hΩ₀_le (u a),
      ae_restrict_mem Ω₀.isOpen.measurableSet] with x hgw hgu hxΩ
    rw [hgw, indicator_of_mem (hΩ₀_le hxΩ), hη1 x (Metric.ball_subset_closedBall hxΩ.2),
      one_smul, hgrad_η0 x hxΩ.2, smul_zero, add_zero, hgu]
  have htan_u₀ : ∀ (a p : Fin d), IsTangentialDir hd0 isHalf p →
      ∃ D : Wkp volume Ω₀ 2 1,
        HasWeakLineDerivOn volume Ω₀ (W1p.value (u₀ a)) (Wkp.value 1 D) (e p) := by
    intro a p hp
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hsec : ∀ α : Fin d, ∃ h : Wkp volume Ω₀ 2 0,
        HasWeakLineDerivOn volume Ω₀ (w1pPartialDerivL p (u₀ a)) (Wkp.value 0 h) (b α) := by
      intro α
      obtain ⟨h, hh⟩ := htan_w hp a α
      have hres := hh.mono (inf_le_left : Ω₀ ≤ H)
      have hcongr : (fun x ↦ ⟪W1p.gradient (w a) x, e α⟫_ℝ) =ᵐ[volume.restrict (Ω₀ : Set _)]
          fun x ↦ ⟪W1p.gradient (u₀ a) x, e α⟫_ℝ := by
        filter_upwards [hw_grad_eq a] with x hx; rw [hx]
      have hcomm := W1p.hasWeakLineDerivOn_inner_gradient_comm (hres.congr_ae hcongr)
      refine ⟨Wkp.restrictL (inf_le_left : Ω₀ ≤ H) 0 h, ?_⟩
      rw [EuclideanSpace.basisFun_apply]
      have h1 : (fun x ↦ ⟪W1p.gradient (u₀ a) x, e p⟫_ℝ) =ᵐ[volume.restrict (Ω₀ : Set _)]
          w1pPartialDerivL p (u₀ a) := by
        filter_upwards [w1pPartialDerivL_apply_ae p (u₀ a)] with x hx; exact hx.symm
      have h2 : (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω₀ : Set _)]
          Wkp.value 0 (Wkp.restrictL (inf_le_left : Ω₀ ≤ H) 0 h) := by
        have h2' := (Wkp.value_restrictL_ae (inf_le_left : Ω₀ ≤ H) 0 h).symm
        rwa [Wkp.value_zero h] at h2'
      exact (hcomm.congr_ae h1).congr_ae_deriv h2
    obtain ⟨D, hD⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b
      (w1pPartialDerivL p (u₀ a)) 0 hsec
    refine ⟨D, ?_⟩
    rw [hD]
    have hbase := (W1p.hasWeakFDerivOn (u₀ a)).hasWeakLineDerivOn (e p)
    refine hbase.congr_ae_deriv ?_
    filter_upwards [w1pPartialDerivL_apply_ae p (u₀ a)] with x hx
    rw [hx, innerSL_apply_apply]
  refine ⟨r₀, hr₀, hr₀R, ?_⟩
  cases isHalf with
  | false =>
    intro c
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    refine Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (W1p.value (u₀ c)) 1 fun j ↦ ?_
    rw [EuclideanSpace.basisFun_apply]
    exact htan_u₀ c j ((isTangentialDir_false hd0 j).2 trivial)
  | true =>
    have hΩ₀_comp : IsCompact (closure (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀).of_isClosed_subset isClosed_closure
        (closure_minimal ((inter_subset_right).trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall)
    exact normal_deriv_wkp hd 0 hμ hbulk hΩ₀_comp hψ
      (fun a ↦ Wkp.restrictL hΩ₀_le 0 (f a))
      (fun a α ↦ Wkp.restrictL hΩ₀_le 1 (F a α))
      u₀ (fun a ↦ ⟨u₀ a, Wkp.value_one (u₀ a)⟩)
      (fun a j hj ↦ htan_u₀ a j ((isTangentialDir_true hd0 j).2 hj))
      (fun φ ↦ model_pde_restrict_interior hd0 true isDir hΩ₀_le f F u hsol φ)

end LocalH2


end TauCeti.PDE
