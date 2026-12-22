module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothBoundedCoeff
public import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication

/-!
# All-Order Elliptic Regularity on the Upper Half-Space

This module proves higher-order Sobolev regularity (`W^{k+2,2}`) on the open upper half-space
`halfSpaceN hn = {x ∈ ℝⁿ | 0 < x₀}` for smooth uniformly elliptic divergence-form equations with
divergence-form right-hand sides and either homogeneous Dirichlet (`isDir = true`) or homogeneous
Neumann (`isDir = false`) boundary conditions:

- `IsHalfSpaceDivSol`: unified weak formulation with `f ∈ L²(H)` and `F : Fin n → H¹(H)`.
- `exists_wkp_of_isHalfSpaceDivSol`: for every `k : ℕ`, any weak solution `u ∈ H¹(H)` with data
  `f ∈ W^{k,2}(H)` and `F j ∈ W^{k+1,2}(H)` lifts to `W^{k+2,2}(H)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace BigOperators

namespace TauCeti.PDE

/-- A weak solution on the upper half-space `halfSpaceN hn` with divergence-form right-hand side
`(f, F)` and either homogeneous Dirichlet (`isDir = true`) or homogeneous Neumann (`isDir = false`)
boundary condition. -/
def IsHalfSpaceDivSol {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))))
    (F : Fin n → W1p volume (halfSpaceN hn) 2)
    (u : W1p volume (halfSpaceN hn) 2) : Prop :=
  (isDir = true → u ∈ w1p0Submodule volume (halfSpaceN hn) 2) ∧
  ∀ v : W1p volume (halfSpaceN hn) 2,
    (isDir = true → v ∈ w1p0Submodule volume (halfSpaceN hn) 2) →
    energyFormH1 a 0 0 u v =
      (∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))), f x * W1p.value v x) +
      ∑ j : Fin n, ∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (F j) x * ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ

theorem isHalfSpaceDivSol_iff {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))))
    (F : Fin n → W1p volume (halfSpaceN hn) 2)
    (u : W1p volume (halfSpaceN hn) 2) :
    IsHalfSpaceDivSol hn isDir a f F u ↔
      (isDir = true → u ∈ w1p0Submodule volume (halfSpaceN hn) 2) ∧
      ∀ v : W1p volume (halfSpaceN hn) 2,
        (isDir = true → v ∈ w1p0Submodule volume (halfSpaceN hn) 2) →
        energyFormH1 a 0 0 u v =
          (∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))), f x * W1p.value v x) +
          ∑ j : Fin n, ∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value (F j) x * ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ :=
  Iff.rfl

@[simp]
theorem isHalfSpaceDivSol_zero {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    IsHalfSpaceDivSol hn isDir a 0 0 0 := by
  let H := halfSpaceN hn
  refine ⟨fun _ ↦ zero_mem _, fun v _ ↦ ?_⟩
  have hL : energyFormH1 a 0 0 (0 : W1p volume H 2) v = 0 := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have hgrad0 : W1p.gradient (0 : W1p volume H 2) = 0 := map_zero _
    rw [hgrad0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change matrixBilinearForm (a x) (W1p.gradient v x)
      ((0 : Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))) x) = 0
    rw [hx]
    simp
  have hf0 : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))) x *
        W1p.value v x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))) x *
      W1p.value v x = 0
    rw [hx, Pi.zero_apply, zero_mul]
  have hF0 : ∀ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (0 : W1p volume H 2) x *
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0 := fun j ↦ by
    have hv0 : W1p.value (0 : W1p volume H 2) = 0 := map_zero _
    rw [hv0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))) x *
      ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0
    rw [hx, Pi.zero_apply, zero_mul]
  change energyFormH1 a 0 0 (0 : W1p volume H 2) v =
    (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))) x * W1p.value v x) +
    ∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (0 : W1p volume H 2) x * ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ
  rw [hL, hf0, zero_add]
  exact (Finset.sum_eq_zero fun j _ ↦ hF0 j).symm

/-- Divergence-RHS difference-quotient bound on `halfSpaceN hn` via discrete tangential IBP. -/
private theorem abs_setIntegral_mul_inner_diffQuot_halfSpaceN_le {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (s : ℝ) (j : Fin n)
    (Fj g : W1p volume (halfSpaceN hn) 2) :
    |∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value Fj x * ⟪W1p.gradient (W1p.differenceQuotient le_rfl τ (-s)
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s)) g) x,
          EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ| ≤
      ‖τ‖ * ‖W1p.gradient Fj‖ * ‖W1p.gradient g‖ := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v := W1p.differenceQuotient le_rfl τ (-s) (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s)) g
  let gj : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (innerSL ℝ (b j)).compLp (W1p.gradient g)
  have hmp := measurePreserving_add_smul_halfSpaceN hn hτ (-s)
  have hrew : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value Fj x * ⟪W1p.gradient v x, b j⟫_ℝ =
      -∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (W1p.differenceQuotient le_rfl τ s
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ s) Fj) x * gj x := by
    have hL : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value Fj x * ⟪W1p.gradient v x, b j⟫_ℝ =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value Fj x * ((-s)⁻¹ * (gj (x + (-s) • τ) - gj x)) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl τ (-s)
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s)) g,
        (innerSL ℝ (b j)).coeFn_compLp (W1p.gradient g),
        hmp.quasiMeasurePreserving.ae_eq_comp
          ((innerSL ℝ (b j)).coeFn_compLp (W1p.gradient g))] with x hvx h1 h2
      simp only [Function.comp_apply] at h2
      rw [hvx, h1, h2, innerSL_apply_apply, innerSL_apply_apply, inner_smul_left,
        inner_sub_left, real_inner_comm (b j), real_inner_comm (b j)]
      simp
    have hR : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          (s⁻¹ * (W1p.value Fj (x + s • τ) - W1p.value Fj x)) * gj x =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (W1p.differenceQuotient le_rfl τ s
            (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ s) Fj) x * gj x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_differenceQuotient_ae le_rfl τ s
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ s) Fj] with x hF
      rw [hF]
    rw [hL, setIntegral_mul_diffQuot_neg_halfSpaceN hn hτ s (W1p.value Fj) gj, hR]
  rw [hrew, abs_neg]
  let DFj := W1p.value (W1p.differenceQuotient le_rfl τ s
    (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ s) Fj)
  have hinner : ⟪gj, DFj⟫_ℝ = ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), DFj x * gj x := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply])
  have hgj_le : ‖gj‖ ≤ ‖W1p.gradient g‖ := norm_innerSL_basisFun_compLp_le j (W1p.gradient g)
  calc |∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), DFj x * gj x|
      = |⟪gj, DFj⟫_ℝ| := by rw [hinner]
    _ ≤ ‖gj‖ * ‖DFj‖ := abs_real_inner_le_norm gj DFj
    _ ≤ ‖W1p.gradient g‖ * (‖τ‖ * ‖W1p.gradient Fj‖) :=
        mul_le_mul hgj_le (norm_value_differenceQuotient_halfSpaceN_le hn hτ s Fj)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖τ‖ * ‖W1p.gradient Fj‖ * ‖W1p.gradient g‖ := by ring

/-- Uniform tangential difference-quotient bound on `halfSpaceN hn` for `IsHalfSpaceDivSol`. -/
private theorem norm_gradient_diffQuot_halfSpaceN_le {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam)
    {f : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))}
    {F : Fin n → W1p volume (halfSpaceN hn) 2}
    {u : W1p volume (halfSpaceN hn) 2}
    (hu : IsHalfSpaceDivSol hn isDir a f F u)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℝ, ‖W1p.gradient (W1p.differenceQuotient le_rfl τ s
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ s) u)‖ ≤ C := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨K, hK⟩ := ha.exists_lipschitzWith
  have hlam := ha.elliptic.pos
  have hcoeff := ha.memLp_energyIntegrand H
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
  have hcont_a : ContinuousOn a (H : Set (EuclideanSpace ℝ (Fin n))) :=
    continuousOn_of_continuousOn_matrixBilinearForm hK.continuous.continuousOn
  have hmeas : AEStronglyMeasurable a (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    hcont_a.aestronglyMeasurable H.isOpen.measurableSet
  have hrev : ∀ s : ℝ, ∀ x, x + s • τ ∈ H → x ∈ H := fun s x hx ↦ by
    have h := (mem_halfSpaceN_iff hn).mp (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s) hx)
    refine (mem_halfSpaceN_iff hn).mpr ?_
    simpa [neg_smul, add_assoc] using h
  refine ⟨‖τ‖ * (‖f‖ + (∑ j : Fin n, ‖W1p.gradient (F j)‖) + (K : ℝ) * ‖W1p.gradient u‖) / lam,
    div_nonneg (mul_nonneg (norm_nonneg _)
      (add_nonneg (add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity))) hlam.le, fun s ↦ ?_⟩
  let g : W1p volume H 2 :=
    W1p.differenceQuotient le_rfl τ s (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ s) u
  let v : W1p volume H 2 :=
    W1p.differenceQuotient le_rfl τ (-s) (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s)) g
  have hv_adm : isDir = true → v ∈ w1p0Submodule volume H 2 := fun hdir ↦
    W1p.differenceQuotient_mem_w1p0Submodule
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s)) (hrev (-s))
      (W1p.differenceQuotient_mem_w1p0Submodule
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ s) (hrev s) (hu.1 hdir))
  have hDQ := abs_energyFormH1_differenceQuotient_add_le
    (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ) hcoeff hK.lipschitzOnWith s u g
  have hlow : lam * ‖W1p.gradient g‖ ^ 2 ≤ energyFormH1 a 0 0 g g :=
    (ha.elliptic_on H).mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0)
      hmeas aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) g
  have hsol := hu.2 v hv_adm
  have hf_term : |∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f x * W1p.value v x| ≤
      ‖f‖ * (‖τ‖ * ‖W1p.gradient g‖) := by
    have hcs : |∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f x * W1p.value v x| ≤
        ‖f‖ * ‖W1p.value v‖ := by
      have h1 : ⟪W1p.value v, f⟫_ℝ =
          ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f x * W1p.value v x := by
        rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply])
      rw [← h1]
      exact (abs_real_inner_le_norm (W1p.value v) f).trans_eq (mul_comm _ _)
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (norm_value_differenceQuotient_halfSpaceN_le hn hτ (-s) g) (norm_nonneg _))
  have hsum_F : |∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (F j) x * ⟪W1p.gradient v x, b j⟫_ℝ| ≤
      (∑ j : Fin n, ‖τ‖ * ‖W1p.gradient (F j)‖) * ‖W1p.gradient g‖ := by
    calc |∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value (F j) x * ⟪W1p.gradient v x, b j⟫_ℝ|
        ≤ ∑ j : Fin n, |∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value (F j) x * ⟪W1p.gradient v x, b j⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ‖τ‖ * ‖W1p.gradient (F j)‖ * ‖W1p.gradient g‖ :=
          Finset.sum_le_sum fun j _ ↦
            abs_setIntegral_mul_inner_diffQuot_halfSpaceN_le hn hτ s j (F j) g
      _ = (∑ j : Fin n, ‖τ‖ * ‖W1p.gradient (F j)‖) * ‖W1p.gradient g‖ :=
          (Finset.sum_mul Finset.univ (fun j ↦ ‖τ‖ * ‖W1p.gradient (F j)‖) ‖W1p.gradient g‖).symm
  have hsum_fac : ∑ j : Fin n, ‖τ‖ * ‖W1p.gradient (F j)‖ =
      ‖τ‖ * ∑ j : Fin n, ‖W1p.gradient (F j)‖ := (Finset.mul_sum _ _ _).symm
  have hkey : lam * ‖W1p.gradient g‖ ^ 2 ≤
      ‖τ‖ * (‖f‖ + (∑ j : Fin n, ‖W1p.gradient (F j)‖) + (K : ℝ) * ‖W1p.gradient u‖) *
        ‖W1p.gradient g‖ := by
    have h1 := (abs_le.mp hDQ).2
    have h2 := (abs_le.mp hf_term).1
    have h3 := (abs_le.mp hsum_F).1
    rw [hsol] at h1
    rw [hsum_fac] at h3
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient g)) with hzero | hpos
  · rw [← hzero]
    exact div_nonneg (mul_nonneg (norm_nonneg _)
      (add_nonneg (add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity))) hlam.le
  · rw [le_div_iff₀ hlam]
    exact le_of_mul_le_mul_right (by linarith) hpos

/-- Base `H²` regularity on `halfSpaceN hn` for `IsHalfSpaceDivSol` (both Dirichlet and Neumann). -/
private theorem exists_wkp2_of_isHalfSpaceDivSol {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam)
    {f : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))}
    {F : Fin n → W1p volume (halfSpaceN hn) 2}
    {u : W1p volume (halfSpaceN hn) 2}
    (hu : IsHalfSpaceDivSol hn isDir a f F u) :
    ∃ U : Wkp volume (halfSpaceN hn) 2 2, Wkp.lowerOrder 1 U = u := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let e0 : Fin n := ⟨0, by omega⟩
  let ν : EuclideanSpace ℝ (Fin n) := b e0
  have hν : ν ≠ 0 := by
    have h1 : ‖ν‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 e0
    exact norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  have hcoord_eq : ∀ z : EuclideanSpace ℝ (Fin n), coord0 hn z = ⟪z, ν⟫_ℝ := fun z ↦ by
    rw [coord0_apply hn z, EuclideanSpace.inner_basisFun_real]
  -- Tangential second derivatives from uniform difference-quotient bounds
  have htan : ∀ y τ, ⟪τ, ν⟫_ℝ = 0 →
      ∃ G : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume H (fun x ↦ ⟪W1p.gradient u x, y⟫_ℝ) G τ := fun y τ hτ ↦ by
    have hτ0 : coord0 hn τ = 0 := (hcoord_eq τ).trans hτ
    obtain ⟨C, hC0, hC⟩ := norm_gradient_diffQuot_halfSpaceN_le hn isDir ha hu hτ0
    have hm_y : MemLp (fun x ↦ ⟪W1p.gradient u x, y⟫_ℝ) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp (W1p.gradient u)).inner_const y
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient u x, y⟫_ℝ) H volume :=
      (Lp.locallyIntegrableOn (hm_y.toLp _) (by norm_num)).congr hm_y.coeFn_toLp
    obtain ⟨G, -, hG⟩ := exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      hloc τ (mul_nonneg (norm_nonneg y) hC0) fun K hKH _ ↦
        Filter.Eventually.frequently (Filter.Eventually.of_forall fun t ↦ by
          let g := W1p.differenceQuotient le_rfl τ t
            (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ0 t) u
          have hae : (fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • τ), y⟫_ℝ -
              ⟪W1p.gradient u x, y⟫_ℝ)) =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
              fun x ↦ ⟪W1p.gradient g x, y⟫_ℝ := by
            filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl τ t
              (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ0 t) u] with x hx
            rw [hx, inner_smul_left, inner_sub_left]
            simp
          have h1 : eLpNorm (fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • τ), y⟫_ℝ -
              ⟪W1p.gradient u x, y⟫_ℝ)) 2 (volume.restrict K) ≤
              eLpNorm (fun x ↦ ⟪W1p.gradient g x, y⟫_ℝ) 2
                (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
            rw [← eLpNorm_congr_ae hae]
            exact eLpNorm_mono_measure _ (Measure.restrict_mono hKH le_rfl)
          have h2 : eLpNorm (fun x ↦ ⟪W1p.gradient g x, y⟫_ℝ) 2
                (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) ≤
              ‖y‖ₑ * eLpNorm (W1p.gradient g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
                2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
            have hm : AEStronglyMeasurable (fun x ↦ ⟪W1p.gradient g x, y⟫_ℝ)
                (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
              (Lp.aestronglyMeasurable (W1p.gradient g)).inner aestronglyMeasurable_const
            calc eLpNorm (fun x ↦ ⟪W1p.gradient g x, y⟫_ℝ) 2
                  (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))
                ≤ eLpNorm (‖y‖ • (W1p.gradient g :
                    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) 2
                    (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
                  eLpNorm_mono_ae hm (Eventually.of_forall fun x ↦ by
                    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
                      mul_comm]
                    exact abs_real_inner_le_norm _ y)
              _ = ‖y‖ₑ * eLpNorm (W1p.gradient g :
                    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
                    (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
                  rw [eLpNorm_const_smul, eNorm_norm]
          have h3 : ‖y‖ₑ * eLpNorm (W1p.gradient g :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
              (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) ≤
              ENNReal.ofReal (‖y‖ * C) := by
            rw [← Lp.eNorm_def, ENNReal.ofReal_mul (norm_nonneg y), ← ofReal_norm, ← ofReal_norm]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hC t)) zero_le
          exact h1.trans (h2.trans h3))
    exact ⟨G, hG⟩
  -- Rewrite interior weak equation against test functions `φ ∈ 𝓓(H, ℝ)` by absorbing `F` into `f`
  let f_eff : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    f - ∑ j : Fin n, (innerSL ℝ (b j)).compLp (W1p.gradient (F j))
  have hU_test : ∀ φ : 𝓓(H, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume H 2 φ) =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f_eff x * φ x ∂volume := fun φ ↦ by
    have hsol := hu.2 (W1p.ofTestFunctionₗ volume H 2 φ)
      (fun _ ↦ W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
    have h1 : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          f x * W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := H) 2 φ] with x hx
      rw [W1p.value_ofTestFunctionₗ, hx]
    have h2 : ∀ j : Fin n,
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), W1p.value (F j) x *
            ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ =
          -∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            ((innerSL ℝ (b j)).compLp (W1p.gradient (F j))) x * φ x := fun j ↦ by
      have hφ_diff : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        φ.contDiff.differentiable (by simp)
      have hL : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), W1p.value (F j) x *
            ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ =
          ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) • W1p.value (F j) x := by
        calc ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), W1p.value (F j) x *
              ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ
            = ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) • W1p.value (F j) x := by
              refine integral_congr_ae ?_
              filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := H) 2 φ]
                with x hx
              rw [W1p.gradient_ofTestFunctionₗ, hx, inner_gradient_left,
                (hφ_diff x).lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
          _ = ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) • W1p.value (F j) x :=
              setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b j)
      have hibp := ((W1p.hasWeakFDerivOn (F j)).hasWeakLineDerivOn
        (b j)).integral_lineDeriv_smul_eq_neg_integral_smul φ
      rw [hL, hibp, neg_inj]
      have hR : ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
            innerSL ℝ (W1p.gradient (F j) x) (b j) =
          ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
            innerSL ℝ (W1p.gradient (F j) x) (b j) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have h0 : φ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
        rw [h0, zero_smul]
      rw [hR]
      refine integral_congr_ae ?_
      filter_upwards [(innerSL ℝ (b j)).coeFn_compLp (W1p.gradient (F j))] with x hx
      rw [hx, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm, mul_comm]
    have hsum2 : (∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (F j) x * ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ) =
        -∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          ((innerSL ℝ (b j)).compLp (W1p.gradient (F j))) x * φ x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ h2 j
    change energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume H 2 φ) =
      (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        f x * W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x) +
      ∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (F j) x * ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ at hsol
    rw [hsol, h1, hsum2]
    have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict
        (H : Set (EuclideanSpace ℝ (Fin n)))
    have hint_f : Integrable (fun x ↦ f x * φ x)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp f).integrable_mul hφ_mem
    have hint_F : ∀ j : Fin n,
        Integrable (fun x ↦ ((innerSL ℝ (b j)).compLp (W1p.gradient (F j))) x * φ x)
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      fun j ↦ (Lp.memLp _).integrable_mul hφ_mem
    have hsub_int : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f_eff x * φ x =
        (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f x * φ x) -
          ∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            ((innerSL ℝ (b j)).compLp (W1p.gradient (F j))) x * φ x := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_F j, ← integral_sub hint_f]
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f
            (∑ j : Fin n, (innerSL ℝ (b j)).compLp (W1p.gradient (F j))),
          Lp.coeFn_fun_finsetSum Finset.univ
            fun j : Fin n ↦ (innerSL ℝ (b j)).compLp (W1p.gradient (F j))] with x hsub hsum
        simp only [f_eff, hsub, Pi.sub_apply, hsum, sub_mul, Finset.sum_mul]
      · exact integrable_finsetSum Finset.univ fun j _ ↦ hint_F j
    rw [hsub_int, sub_eq_add_neg]
  -- Normal-normal second derivative + assemble all `(b i, b j)` into `W^{2,2}(H)`
  obtain ⟨K, hK⟩ := ha.exists_lipschitzWith
  have hνν := exists_hasWeakLineDerivOn_inner_gradient_normal' hν (ha.elliptic_on H)
    hK.lipschitzOnWith hU_test htan
  refine W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u b fun i j ↦ ?_
  by_cases hi : i = e0
  · subst hi
    by_cases hj : j = e0
    · subst hj; exact hνν
    · have hτ : ⟪b j, ν⟫_ℝ = 0 := by
        have horth := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal j e0
        simpa [ν, b, hj] using horth
      obtain ⟨G, hG⟩ := htan ν (b j) hτ
      exact ⟨G, W1p.hasWeakLineDerivOn_inner_gradient_comm hG⟩
  · have hτ : ⟪b i, ν⟫_ℝ = 0 := by
      have horth := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i e0
      simpa [ν, b, hi] using horth
    exact htan (b j) (b i) hτ

private theorem integrable_diffQuot_coeff_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ)
    (u v : W1p volume (halfSpaceN hn) 2) (i j : Fin n) :
    Integrable (fun x ↦
      (t⁻¹ * (a (x + t • τ) i j - a x i j)) *
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
        ⟪W1p.gradient u (x + t • τ), EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ)
      (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))) := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨hcd, hbdd⟩ := (mem_smoothBoundedDerivatives _ _ _).mp (ha.entry_bounded i j)
  obtain ⟨M0, hM0⟩ := hbdd 0
  have htop : MemLp (fun x ↦ t⁻¹ * (a (x + t • τ) i j - a x i j)) ⊤
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine memLp_top_of_bound
      ((continuous_const.mul ((hcd.continuous.comp (continuous_id.add continuous_const)).sub
        hcd.continuous)).aestronglyMeasurable)
      (|t|⁻¹ * (2 * M0)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    gcongr
    calc |a (x + t • τ) i j - a x i j| ≤ |a (x + t • τ) i j| + |a x i j| := abs_sub _ _
      _ ≤ M0 + M0 := add_le_add (by simpa [norm_iteratedFDeriv_zero] using hM0 _)
          (by simpa [norm_iteratedFDeriv_zero] using hM0 _)
      _ = 2 * M0 := by ring
  have hmv : MemLp (fun x ↦ ⟪W1p.gradient v x, b i⟫_ℝ) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient v)).inner_const (b i)
  have hmu : MemLp (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient u)).inner_const (b j)
  have hprod : MemLp _ 2 _ := htop.mul hmv
  exact hprod.integrable_mul
    (hmu.comp_measurePreserving (measurePreserving_add_smul_halfSpaceN hn hτ t))

private theorem tendsto_setIntegral_diffQuot_coeff_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    (U : Wkp volume (halfSpaceN hn) 2 2)
    (v : W1p volume (halfSpaceN hn) 2) (i j : Fin n) :
    Tendsto (fun t : ℝ ↦
        ∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
          (t⁻¹ * (a (x + t • τ) i j - a x i j)) *
            ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
            ⟪W1p.gradient (Wkp.lowerOrder 1 U) (x + t • τ), EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ)
      (𝓝[≠] 0)
      (𝓝 (∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
        fderiv ℝ (fun y ↦ a y i j) x τ *
          ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
          ⟪W1p.gradient (Wkp.lowerOrder 1 U) x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ)) := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u : W1p volume H 2 := Wkp.lowerOrder 1 U
  have hda := fderiv_apply_mem_smoothBoundedDerivatives (ha.entry_bounded i j) τ
  obtain ⟨Ca, hCa0, hCa⟩ :=
    exists_diffQuot_sub_fderiv_le_of_mem_smoothBoundedDerivatives (ha.entry_bounded i j) τ
  obtain ⟨Ma', hMa'⟩ := ((mem_smoothBoundedDerivatives _ _ _).mp hda).2 0
  let Ma : ℝ := max Ma' 0
  have hMa0 : 0 ≤ Ma := le_max_right _ _
  have hMa : ∀ x, |fderiv ℝ (fun y ↦ a y i j) x τ| ≤ Ma := fun x ↦
    le_trans (by simpa [norm_iteratedFDeriv_zero] using hMa' x) (le_max_left _ _)
  obtain ⟨Dj, hDj, -⟩ :=
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (b j)
  have hDj_ae : W1p.value Dj =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ := by
    have h1 := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)
    have h2 : HasWeakLineDerivOn volume H (W1p.value u) (W1p.value Dj) (b j) := by
      simpa only [u, Wkp.value_lowerOrder_one] using hDj
    exact (h2.ae_eq h1).mono fun x hx ↦ by simpa only [innerSL_apply_apply] using hx
  have hdiff_le : ∀ t : ℝ, t ≠ 0 →
      |(∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          (t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ) -
        (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u x, b j⟫_ℝ)| ≤
      (Ca * ‖W1p.gradient v‖ * ‖W1p.gradient u‖ +
        Ma * ‖W1p.gradient v‖ * (‖τ‖ * ‖W1p.gradient Dj‖)) * |t| := fun t ht ↦ by
    have hmp := measurePreserving_add_smul_halfSpaceN hn hτ t
    let vi : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (innerSL ℝ (b i)).compLp (W1p.gradient v)
    let uj : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (innerSL ℝ (b j)).compLp (W1p.gradient u)
    have hvi_le : ‖vi‖ ≤ ‖W1p.gradient v‖ :=
      norm_innerSL_basisFun_compLp_le i (W1p.gradient v)
    have huj_le : ‖uj‖ ≤ ‖W1p.gradient u‖ :=
      norm_innerSL_basisFun_compLp_le j (W1p.gradient u)
    have hda_top : MemLp (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x τ) ⊤
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      memLp_top_of_mem_smoothBoundedDerivatives hda _
    have hmem_v : MemLp (fun x ↦ ⟪W1p.gradient v x, b i⟫_ℝ) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp (W1p.gradient v)).inner_const (b i)
    have hmem_u : MemLp (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp (W1p.gradient u)).inner_const (b j)
    have hmem_ut : MemLp (fun x ↦ ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      hmem_u.comp_measurePreserving hmp
    have hint1 : Integrable (fun x ↦
        (t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
          ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      integrable_diffQuot_coeff_halfSpaceN hn ha hτ t u v i j
    have hmem2 : MemLp _ 2 _ := hda_top.mul hmem_v
    have hint2 : Integrable (fun x ↦
        fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ *
          ⟪W1p.gradient u x, b j⟫_ℝ)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      hmem2.integrable_mul hmem_u
    -- Bound by two `L²` Cauchy-Schwarz pieces
    let w1 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := hmem_ut.toLp _
    have hw1_norm : ‖w1‖ = ‖uj‖ := by
      have heq : w1 = Lp.compMeasurePreserving (· + t • τ) hmp uj := by
        refine Lp.ext ?_
        filter_upwards [hmem_ut.coeFn_toLp, Lp.coeFn_compMeasurePreserving uj hmp,
          hmp.quasiMeasurePreserving.ae_eq_comp
            ((innerSL ℝ (b j)).coeFn_compLp (W1p.gradient u))] with x h1 h2 h3
        simp only [Function.comp_apply] at h2 h3
        rw [h1, h2, h3, innerSL_apply_apply, real_inner_comm]
      rw [heq, Lp.norm_compMeasurePreserving]
    let qDj : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) Dj)
    have hdiff_ae : ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))),
        |(t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ -
          fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u x, b j⟫_ℝ| ≤
        Ca * |t| * (|vi x| * |w1 x|) + Ma * |t| * (|vi x| * |qDj x|) := by
      filter_upwards [(innerSL ℝ (b i)).coeFn_compLp (W1p.gradient v),
        hmem_ut.coeFn_toLp, hDj_ae, hmp.quasiMeasurePreserving.ae_eq_comp hDj_ae,
        W1p.value_differenceQuotient_ae le_rfl τ t
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) Dj] with x hvi hw1 hD1 hD2 hqD
      simp only [Function.comp_apply] at hD2
      have hvi' : vi x = ⟪W1p.gradient v x, b i⟫_ℝ := by
        rw [hvi, innerSL_apply_apply, real_inner_comm]
      have hqD' : ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ =
          t * qDj x := by
        rw [hqD, hD1, hD2]
        field_simp [ht]
      have hsplit : (t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ -
          fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u x, b j⟫_ℝ =
          (t⁻¹ * (a (x + t • τ) i j - a x i j) - fderiv ℝ (fun y ↦ a y i j) x τ) *
            vi x * w1 x +
          fderiv ℝ (fun y ↦ a y i j) x τ * vi x * (t * qDj x) := by
        rw [hvi', hw1, ← hqD']
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul]
        calc |t⁻¹ * (a (x + t • τ) i j - a x i j) - fderiv ℝ (fun y ↦ a y i j) x τ| *
              |vi x| * |w1 x|
            ≤ (Ca * |t|) * |vi x| * |w1 x| := by gcongr; exact hCa t ht x
          _ = Ca * |t| * (|vi x| * |w1 x|) := by ring
      · rw [abs_mul, abs_mul, abs_mul]
        calc |fderiv ℝ (fun y ↦ a y i j) x τ| * |vi x| * (|t| * |qDj x|)
            ≤ Ma * |vi x| * (|t| * |qDj x|) := by gcongr; exact hMa x
          _ = Ma * |t| * (|vi x| * |qDj x|) := by ring
    have hint_b1 : Integrable (fun x ↦ |vi x| * |w1 x|)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp vi).norm.integrable_mul (Lp.memLp w1).norm
    have hint_b2 : Integrable (fun x ↦ |vi x| * |qDj x|)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp vi).norm.integrable_mul (Lp.memLp qDj).norm
    have hcs_abs : ∀ p q : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))),
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), |p x| * |q x| ≤ ‖p‖ * ‖q‖ := fun p q ↦ by
      let ap := (Lp.memLp p).norm.toLp _
      let aq := (Lp.memLp q).norm.toLp _
      have hnorm : ∀ z : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))),
          ‖(Lp.memLp z).norm.toLp _‖ = ‖z‖ := fun z ↦ by
        simp only [Lp.norm_def]
        congr 1
        rw [eLpNorm_congr_ae (Lp.memLp z).norm.coeFn_toLp, eLpNorm_norm]
        exact Lp.aestronglyMeasurable z
      have hinner : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), |p x| * |q x| =
          ⟪aq, ap⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp p).norm.coeFn_toLp,
          (Lp.memLp q).norm.coeFn_toLp] with x hp hq
        rw [hp, hq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [hinner]
      calc ⟪aq, ap⟫_ℝ ≤ ‖aq‖ * ‖ap‖ := real_inner_le_norm aq ap
        _ = ‖p‖ * ‖q‖ := by rw [hnorm p, hnorm q, mul_comm]
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    calc ‖∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            ((t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
              ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ -
            fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ *
              ⟪W1p.gradient u x, b j⟫_ℝ)‖
        ≤ ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            (Ca * |t| * (|vi x| * |w1 x|) + Ma * |t| * (|vi x| * |qDj x|)) :=
          norm_integral_le_of_norm_le ((hint_b1.const_mul _).add (hint_b2.const_mul _))
            (hdiff_ae.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
      _ = Ca * |t| * (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), |vi x| * |w1 x|) +
          Ma * |t| * (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), |vi x| * |qDj x|) := by
          rw [integral_add (hint_b1.const_mul _) (hint_b2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ Ca * |t| * (‖vi‖ * ‖w1‖) + Ma * |t| * (‖vi‖ * ‖qDj‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hcs_abs vi w1) (by positivity))
            (mul_le_mul_of_nonneg_left (hcs_abs vi qDj) (by positivity))
      _ ≤ Ca * |t| * (‖W1p.gradient v‖ * ‖W1p.gradient u‖) +
          Ma * |t| * (‖W1p.gradient v‖ * (‖τ‖ * ‖W1p.gradient Dj‖)) := by
          rw [hw1_norm]
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul hvi_le huj_le (norm_nonneg _) (norm_nonneg _)) (by positivity)
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul hvi_le (norm_value_differenceQuotient_halfSpaceN_le hn hτ t Dj)
                (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (Ca * ‖W1p.gradient v‖ * ‖W1p.gradient u‖ +
          Ma * ‖W1p.gradient v‖ * (‖τ‖ * ‖W1p.gradient Dj‖)) * |t| := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K_c : ℝ := Ca * ‖W1p.gradient v‖ * ‖W1p.gradient u‖ +
    Ma * ‖W1p.gradient v‖ * (‖τ‖ * ‖W1p.gradient Dj‖) + 1
  have hKc : 0 < K_c := by positivity
  have hnhds : Metric.ball (0 : ℝ) (ε / K_c) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (div_pos hε hKc)
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht ht0
  rw [Real.dist_eq]
  have h1 := hdiff_le t ht0
  have h2 : |t| < ε / K_c := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have h3 : (Ca * ‖W1p.gradient v‖ * ‖W1p.gradient u‖ +
      Ma * ‖W1p.gradient v‖ * (‖τ‖ * ‖W1p.gradient Dj‖)) * |t| ≤ K_c * |t| := by
    have hle : Ca * ‖W1p.gradient v‖ * ‖W1p.gradient u‖ +
        Ma * ‖W1p.gradient v‖ * (‖τ‖ * ‖W1p.gradient Dj‖) ≤ K_c :=
      le_add_of_nonneg_right zero_le_one
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg t)
  have h4 : K_c * |t| < ε := by
    calc K_c * |t| < K_c * (ε / K_c) := mul_lt_mul_of_pos_left h2 hKc
      _ = ε := mul_div_cancel₀ ε hKc.ne'
  linarith

/-- Discrete tangential difference-quotient identity for `IsHalfSpaceDivSol`. -/
private theorem energyFormH1_diffQuot_halfSpaceN_eq {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    {f : W1p volume (halfSpaceN hn) 2}
    {F : Fin n → W1p volume (halfSpaceN hn) 2}
    {u : W1p volume (halfSpaceN hn) 2}
    (hu : IsHalfSpaceDivSol hn isDir a (W1p.value f) F u)
    {v : W1p volume (halfSpaceN hn) 2}
    (hv : isDir = true → v ∈ w1p0Submodule volume (halfSpaceN hn) 2) (t : ℝ) :
    energyFormH1 a 0 0
        (W1p.differenceQuotient le_rfl τ t (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u) v =
      (∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (W1p.differenceQuotient le_rfl τ t
            (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) f) x * W1p.value v x) +
      (∑ i : Fin n, ∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (W1p.differenceQuotient le_rfl τ t
            (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (F i)) x *
          ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) -
      ∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))), ∑ i : Fin n, ∑ j : Fin n,
          (t⁻¹ * (a (x + t • τ) i j - a x i j)) *
            ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ *
            ⟪W1p.gradient u (x + t • τ), EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hcoeff := ha.memLp_energyIntegrand H
  have hrev : ∀ s : ℝ, ∀ x, x + s • τ ∈ H → x ∈ H := fun s x hx ↦ by
    have h := (mem_halfSpaceN_iff hn).mp (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-s) hx)
    refine (mem_halfSpaceN_iff hn).mpr ?_
    simpa [neg_smul, add_assoc] using h
  let Dt_u := W1p.differenceQuotient le_rfl τ t (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u
  let Dnt_v := W1p.differenceQuotient le_rfl τ (-t)
    (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-t)) v
  have hDnt_adm : isDir = true → Dnt_v ∈ w1p0Submodule volume H 2 := fun hdir ↦
    W1p.differenceQuotient_mem_w1p0Submodule
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-t)) (hrev (-t)) (hv hdir)
  have hsol := hu.2 Dnt_v hDnt_adm
  have hmp_p := measurePreserving_add_smul_halfSpaceN hn hτ t
  have hmp_m := measurePreserving_add_smul_halfSpaceN hn hτ (-t)
  -- Commutator identity: `a(D^t u, v) + a(u, D^{-t} v) = -∫ (D^t a) ⟨∇v, ∇u(· + t τ)⟩`
  have hcomm : energyFormH1 a 0 0 Dt_u v + energyFormH1 a 0 0 u Dnt_v =
      -∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), ∑ i : Fin n, ∑ j : Fin n,
        (t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
          ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ := by
    have hk : t • τ + (-t) • τ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
    dsimp only [Dt_u, Dnt_v]
    rw [energyFormH1_differenceQuotient_left (b := 0) (c := 0) hcoeff,
      energyFormH1_differenceQuotient_right (b := 0) (c := 0) hcoeff,
      energyFormH1_translate a hk (preimage_halfSpaceN_of_coord0_eq_zero hn hτ t)
        (hh := mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t)
        (hkOmega := mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-t))]
    rw [show ∀ X Y Z : ℝ, t⁻¹ * (X - Y) + (-t)⁻¹ * (Z - Y) = t⁻¹ * (X - Z) by
      intro X Y Z; rw [inv_neg]; ring]
    let tv := W1p.translate (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-t)) v
    have hcoeff_m : MemLp (fun x ↦ energyIntegrand (a (x + (-t) • τ)) 0 0) ⊤
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      memLp_energyIntegrand_comp_add_right hcoeff ((-t) • τ)
        (preimage_halfSpaceN_of_coord0_eq_zero hn hτ (-t))
    rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
    have hsub_int : (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            matrixBilinearForm (a (x + (-t) • τ)) (W1p.gradient tv x) (W1p.gradient u x)) -
          (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
            matrixBilinearForm (a x) (W1p.gradient tv x) (W1p.gradient u x)) =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          (matrixBilinearForm (a (x + (-t) • τ)) (W1p.gradient v (x + (-t) • τ))
              (W1p.gradient u x) -
            matrixBilinearForm (a x) (W1p.gradient v (x + (-t) • τ)) (W1p.gradient u x)) := by
      rw [← integral_sub
        (by simpa [energyFormH1_def] using integrable_energyIntegrand_jetField hcoeff_m u tv)
        (by simpa [energyFormH1_def] using integrable_energyIntegrand_jetField hcoeff u tv)]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_translate_ae
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-t)) v] with x htv
      rw [htv]
    rw [hsub_int]
    -- Substitute `y = x + (-t) • τ`, i.e. `x = y + t • τ`
    have hsub_var := hmp_p.integral_comp (Homeomorph.addRight (t • τ)).measurableEmbedding
      (fun x ↦ matrixBilinearForm (a (x + (-t) • τ)) (W1p.gradient v (x + (-t) • τ))
          (W1p.gradient u x) -
        matrixBilinearForm (a x) (W1p.gradient v (x + (-t) • τ)) (W1p.gradient u x))
    have hc : ∀ y : EuclideanSpace ℝ (Fin n), y + t • τ + (-t) • τ = y := fun y ↦ by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    simp only [hc] at hsub_var
    rw [← hsub_var, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hB : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (η ξ : EuclideanSpace ℝ (Fin n)),
        matrixBilinearForm A η ξ =
          ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪η, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ := fun A η ξ ↦ by
      simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, b,
        EuclideanSpace.inner_basisFun_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only
    rw [hB, hB, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  -- Discrete IBP for `f` and `F i`
  have hf_ibp : -∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value f x * W1p.value Dnt_v x =
      ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) f) x * W1p.value v x := by
    have h1 : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), W1p.value f x * W1p.value Dnt_v x =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value f x * ((-t)⁻¹ * (W1p.value v (x + (-t) • τ) - W1p.value v x)) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_differenceQuotient_ae le_rfl τ (-t)
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-t)) v] with x hx
      rw [hx]
    rw [h1, setIntegral_mul_diffQuot_neg_halfSpaceN hn hτ t (W1p.value f) (W1p.value v), neg_neg]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_differenceQuotient_ae le_rfl τ t
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) f] with x hx
    rw [hx]
  have hF_ibp : ∀ i : Fin n,
      -∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (F i) x * ⟪W1p.gradient Dnt_v x, b i⟫_ℝ =
      ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (F i)) x *
          ⟪W1p.gradient v x, b i⟫_ℝ := fun i ↦ by
    let vi : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (innerSL ℝ (b i)).compLp (W1p.gradient v)
    have h1 : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (F i) x * ⟪W1p.gradient Dnt_v x, b i⟫_ℝ =
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), W1p.value (F i) x *
          ((-t)⁻¹ * (vi (x + (-t) • τ) - vi x)) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl τ (-t)
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ (-t)) v,
        (innerSL ℝ (b i)).coeFn_compLp (W1p.gradient v),
        hmp_m.quasiMeasurePreserving.ae_eq_comp
          ((innerSL ℝ (b i)).coeFn_compLp (W1p.gradient v))] with x hvx hvi1 hvi2
      simp only [Function.comp_apply] at hvi2
      rw [hvx, hvi1, hvi2, innerSL_apply_apply, innerSL_apply_apply, inner_smul_left,
        inner_sub_left, real_inner_comm (b i), real_inner_comm (b i)]
      simp
    rw [h1, setIntegral_mul_diffQuot_neg_halfSpaceN hn hτ t (W1p.value (F i)) vi, neg_neg]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_differenceQuotient_ae le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (F i),
      (innerSL ℝ (b i)).coeFn_compLp (W1p.gradient v)] with x hFi hvi
    rw [hFi, hvi, innerSL_apply_apply, real_inner_comm]
  have hsum_ibp : -(∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (F i) x * ⟪W1p.gradient Dnt_v x, b i⟫_ℝ) =
      ∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (W1p.differenceQuotient le_rfl τ t
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (F i)) x *
          ⟪W1p.gradient v x, b i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hF_ibp i
  linarith [hcomm, hsol, hf_ibp, hsum_ibp]

/-- Differentiating `IsHalfSpaceDivSol` in a tangential direction `τ` preserves the divergence-form
weak equation (and zero boundary values when `isDir = true`). -/
private theorem isHalfSpaceDivSol_tangential_deriv {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    {f : W1p volume (halfSpaceN hn) 2}
    {f_τ : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))}
    (hf_τ : HasWeakLineDerivOn volume (halfSpaceN hn) (W1p.value f) f_τ τ)
    {F : Fin n → Wkp volume (halfSpaceN hn) 2 2}
    {F_τ : Fin n → W1p volume (halfSpaceN hn) 2}
    (hF_τ : ∀ i, HasWeakLineDerivOn volume (halfSpaceN hn) (Wkp.value 2 (F i))
      (W1p.value (F_τ i)) τ)
    {U : Wkp volume (halfSpaceN hn) 2 2}
    (hU : IsHalfSpaceDivSol hn isDir a (W1p.value f)
      (fun j ↦ Wkp.lowerOrder 1 (F j)) (Wkp.lowerOrder 1 U))
    {d : W1p volume (halfSpaceN hn) 2}
    (hd : HasWeakLineDerivOn volume (halfSpaceN hn) (Wkp.value 2 U) (W1p.value d) τ)
    {G_comm : Fin n → W1p volume (halfSpaceN hn) 2}
    (hG_comm : ∀ i,
      W1p.value (G_comm i) =ᵐ[volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ a y i j) x τ *
          ⟪W1p.gradient (Wkp.lowerOrder 1 U) x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) :
    IsHalfSpaceDivSol hn isDir a f_τ (fun i ↦ F_τ i - G_comm i) d := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u : W1p volume H 2 := Wkp.lowerOrder 1 U
  refine ⟨fun hdir ↦ mem_w1p0Submodule_of_hasWeakLineDerivOn_tangential hn hτ U (hU.1 hdir) hd,
    fun v hv ↦ ?_⟩
  -- Pass to the limit `t → 0` (`t ≠ 0`) in every term of `energyFormH1_diffQuot_halfSpaceN_eq`
  -- Limit of LHS: `a(D^t u, v) → a(d, v)`
  have hlim_L : Tendsto (fun t : ℝ ↦ energyFormH1 a 0 0
      (W1p.differenceQuotient le_rfl τ t (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u) v)
      (𝓝[≠] 0) (𝓝 (energyFormH1 a 0 0 d v)) := by
    have haT_mem : MemLp (fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
        ((a x).transpose.mulVec (W1p.gradient v x))) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
      have heq : (fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
          ((a x).transpose.mulVec (W1p.gradient v x))) =
          fun x ↦ ∑ j : Fin n, (∑ i : Fin n, a x i j * ⟪W1p.gradient v x, b i⟫_ℝ) • b j := by
        funext x
        ext j
        have hinner_i : ∀ i : Fin n, ⟪W1p.gradient v x, b i⟫_ℝ = (W1p.gradient v x).ofLp i :=
          fun i ↦ by rw [EuclideanSpace.inner_basisFun_real]
        simp_rw [hinner_i]
        simp [b, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [heq]
      refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
      have hsc : MemLp (fun x ↦ ∑ i : Fin n, a x i j * ⟪W1p.gradient v x, b i⟫_ℝ) 2
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
        memLp_finsetSum Finset.univ fun i _ ↦
          (memLp_top_of_mem_smoothBoundedDerivatives (ha.entry_bounded i j) _).mul
            ((Lp.memLp (W1p.gradient v)).inner_const (b i))
      exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b j)).comp_memLp' hsc
    let aTv : Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := haT_mem.toLp _
    have hpair : ∀ w : W1p volume H 2,
        energyFormH1 a 0 0 w v = ⟪W1p.gradient w, aTv⟫_ℝ := fun w ↦ by
      rw [energyFormH1_zero_zero_eq_setIntegral, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [haT_mem.coeFn_toLp] with x hx
      rw [hx, matrixBilinearForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
        PiLp.continuousLinearEquiv_symm_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpair]
    exact tendsto_inner_gradient_differenceQuotient_halfSpaceN hn hτ U hd aTv
  -- Limit of RHS term 1: `∫ (D^t f) v → ∫ f_τ v`
  have hlim_f : Tendsto (fun t : ℝ ↦ ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) f) x * W1p.value v x)
      (𝓝[≠] 0) (𝓝 (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f_τ x * W1p.value v x)) := by
    have hrew : ∀ p : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))),
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * W1p.value v x =
          ⟪p, W1p.value v⟫_ℝ := fun p ↦ by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [RCLike.inner_apply, mul_comm])
    simp_rw [hrew]
    exact tendsto_inner_value_differenceQuotient_halfSpaceN hn hτ f hf_τ (W1p.value v)
  -- Limit of RHS term 2: `∑_i ∫ (D^t F_i) ∂_i v → ∑_i ∫ F_{τ,i} ∂_i v`
  have hlim_F : Tendsto (fun t : ℝ ↦ ∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 (F i))) x *
        ⟪W1p.gradient v x, b i⟫_ℝ)
      (𝓝[≠] 0) (𝓝 (∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (F_τ i) x * ⟪W1p.gradient v x, b i⟫_ℝ)) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    let vi : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      (innerSL ℝ (b i)).compLp (W1p.gradient v)
    have hrew : ∀ p : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))),
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * ⟪W1p.gradient v x, b i⟫_ℝ =
          ⟪p, vi⟫_ℝ := fun p ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(innerSL ℝ (b i)).coeFn_compLp (W1p.gradient v)] with x hx
      rw [hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, real_inner_comm, mul_comm]
    simp_rw [hrew]
    exact tendsto_inner_value_differenceQuotient_halfSpaceN hn hτ (Wkp.lowerOrder 1 (F i))
      (by simpa [Wkp.value_lowerOrder_one] using hF_τ i) vi
  -- Limit of commutator term: `∫ ∑ (D^t a_{ij}) ∂_i v ∂_j u(·+tτ) → ∫ ∑ (∂_τ a_{ij}) ∂_i v ∂_j u`
  have hlim_comm : Tendsto (fun t : ℝ ↦ ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
      ∑ i : Fin n, ∑ j : Fin n,
        (t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
          ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ)
      (𝓝[≠] 0)
      (𝓝 (∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (G_comm i) x * ⟪W1p.gradient v x, b i⟫_ℝ)) := by
    -- Express target as double sum of integrals
    have htarget : ∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (G_comm i) x * ⟪W1p.gradient v x, b i⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u x, b j⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hint : ∀ j : Fin n, Integrable (fun x ↦
          fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ *
            ⟪W1p.gradient u x, b j⟫_ℝ)
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := fun j ↦ by
        have hm1 : MemLp (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x τ * ⟪W1p.gradient v x, b i⟫_ℝ) 2
            (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
          (memLp_top_of_mem_smoothBoundedDerivatives
            (fderiv_apply_mem_smoothBoundedDerivatives (ha.entry_bounded i j) τ) _).mul
            ((Lp.memLp (W1p.gradient v)).inner_const (b i))
        have hm2 : MemLp (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) 2
            (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
          (Lp.memLp (W1p.gradient u)).inner_const (b j)
        exact hm1.integrable_mul hm2
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hint j]
      refine integral_congr_ae ?_
      filter_upwards [hG_comm i] with x hx
      rw [hx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htarget]
    have hsum_lim := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_setIntegral_diffQuot_coeff_halfSpaceN hn ha hτ U v i j
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hint_ij : ∀ i j : Fin n, Integrable (fun x ↦
        (t⁻¹ * (a (x + t • τ) i j - a x i j)) * ⟪W1p.gradient v x, b i⟫_ℝ *
          ⟪W1p.gradient u (x + t • τ), b j⟫_ℝ)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      fun i j ↦ integrable_diffQuot_coeff_halfSpaceN hn ha hτ t u v i j
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
  have hlim_R := (hlim_f.add hlim_F).sub hlim_comm
  have heq_lim : energyFormH1 a 0 0 d v =
      ((∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), f_τ x * W1p.value v x) +
        ∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (F_τ i) x * ⟪W1p.gradient v x, b i⟫_ℝ) -
      ∑ i : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (G_comm i) x * ⟪W1p.gradient v x, b i⟫_ℝ :=
    tendsto_nhds_unique (hlim_L.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _
      exact energyFormH1_diffQuot_halfSpaceN_eq hn isDir ha hτ hU hv t)) hlim_R
  rw [heq_lim, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint1 : Integrable (fun x ↦ W1p.value (F_τ i) x * ⟪W1p.gradient v x, b i⟫_ℝ)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.value (F_τ i))).integrable_mul ((Lp.memLp (W1p.gradient v)).inner_const (b i))
  have hint2 : Integrable (fun x ↦ W1p.value (G_comm i) x * ⟪W1p.gradient v x, b i⟫_ℝ)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.value (G_comm i))).integrable_mul ((Lp.memLp (W1p.gradient v)).inner_const (b i))
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae ?_
  have hsub : W1p.value (F_τ i - G_comm i) = W1p.value (F_τ i) - W1p.value (G_comm i) :=
    map_sub _ _ _
  rw [hsub]
  filter_upwards [Lp.coeFn_sub (W1p.value (F_τ i)) (W1p.value (G_comm i))] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

/-- **All-order elliptic regularity on the upper half-space**: for every `k : ℕ`, any weak
solution `u ∈ H¹(H)` of `IsHalfSpaceDivSol hn isDir a (Wkp.value k f) (firstOrder k F) u`
(Dirichlet `isDir = true` OR Neumann `isDir = false`) with smooth uniformly elliptic coefficients
`a` and data `f ∈ W^{k,2}(H)`, `F j ∈ W^{k+1,2}(H)` belongs to `W^{k+2,2}(H)`. -/
theorem exists_wkp_of_isHalfSpaceDivSol {n : ℕ} (hn : 2 ≤ n) (isDir : Bool)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) :
    ∀ (k : ℕ) (f : Wkp volume (halfSpaceN hn) 2 k)
      (F : Fin n → Wkp volume (halfSpaceN hn) 2 (k + 1))
      (u : W1p volume (halfSpaceN hn) 2),
      IsHalfSpaceDivSol hn isDir a (Wkp.value k f) (fun j ↦ Wkp.firstOrder k (F j)) u →
      ∃ U : Wkp volume (halfSpaceN hn) 2 (k + 2), Wkp.firstOrder (k + 1) U = u
  | 0, f, F, u, hu => by
    obtain ⟨U, hU⟩ := exists_wkp2_of_isHalfSpaceDivSol hn isDir ha hu
    exact ⟨U, W1p.ext_value (by rw [Wkp.value_firstOrder, ← hU, Wkp.value_lowerOrder_one])⟩
  | k + 1, f, F, u, hu => by
    let H := halfSpaceN hn
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let e0 : Fin n := ⟨0, by omega⟩
    -- Step 1: IH on lowered data yields `U : W^{k+2,2}(H)` with `firstOrder (k + 1) U = u`
    have hu_low : IsHalfSpaceDivSol hn isDir a (Wkp.value k (Wkp.lowerOrder k f))
        (fun j ↦ Wkp.firstOrder k (Wkp.lowerOrder (k + 1) (F j))) u := by
      simpa only [← Wkp.value_succ, ← Wkp.firstOrder_succ] using hu
    obtain ⟨U, hU⟩ := exists_wkp_of_isHalfSpaceDivSol hn isDir ha k
      (Wkp.lowerOrder k f) (fun j ↦ Wkp.lowerOrder (k + 1) (F j)) u hu_low
    -- Extract the `W^{k+1,2}(H)` first derivatives `D j = ∂_j U`
    choose D hD using fun j : Fin n ↦ Wkp.exists_hasWeakLineDerivOn_value (k + 1) U (b j)
    -- Extract the `W^{2,2}(H)` lower part `U₂` of `U` and `F₂ j` of `F j`
    have hlower2 : ∀ m (w : Wkp volume H 2 (m + 2)),
        ∃ w2 : Wkp volume H 2 2, Wkp.firstOrder 1 w2 = Wkp.firstOrder (m + 1) w := by
      intro m
      induction m with
      | zero => intro w; exact ⟨w, rfl⟩
      | succ m ih =>
        intro w
        obtain ⟨w2, hw2⟩ := ih (Wkp.lowerOrder (m + 2) w)
        exact ⟨w2, hw2.trans (Wkp.firstOrder_succ (m + 1) w).symm⟩
    obtain ⟨U2, hU2⟩ := hlower2 k U
    choose F2 hF2 using fun j : Fin n ↦ hlower2 k (F j)
    have hU2_lo : Wkp.lowerOrder 1 U2 = u := by
      rw [← Wkp.firstOrder_one, hU2, hU]
    have hU2_val : Wkp.value 2 U2 = Wkp.value (k + 2) U := by
      rw [← Wkp.value_lowerOrder_one, hU2_lo, ← hU, Wkp.value_firstOrder]
    have hF2_lo : ∀ j, Wkp.lowerOrder 1 (F2 j) = Wkp.firstOrder (k + 1) (F j) := fun j ↦ by
      rw [← Wkp.firstOrder_one, hF2 j]
    have hF2_val : ∀ j, Wkp.value 2 (F2 j) = Wkp.value (k + 2) (F j) := fun j ↦ by
      rw [← Wkp.value_lowerOrder_one, hF2_lo j, Wkp.value_firstOrder]
    let hmul {g} (hg : g ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        (w : Wkp volume H 2 (k + 1)) :=
      Wkp.exists_value_ae_eq_mul_of_bddDerivOn
        (bddDerivOn_of_mem_smoothBoundedDerivatives hg (k + 1) H) w
    -- Step 2: Tangential upgrade: for every `i ≠ e0`, upgrade `D i` to `W^{k+2,2}(H)`
    have htan_up : ∀ i : Fin n, i ≠ e0 →
        ∃ Di_hi : Wkp volume H 2 (k + 2), Wkp.value (k + 2) Di_hi = Wkp.value (k + 1) (D i) := by
      intro i hi
      have hbi0 : coord0 hn (b i) = 0 := by
        rw [coord0_apply hn (b i)]
        have hne : e0 ≠ i := hi.symm
        simp [b, e0, hne]
      obtain ⟨fi, hfi⟩ := Wkp.exists_hasWeakLineDerivOn_value k f (b i)
      choose Fi hFi using fun r : Fin n ↦ Wkp.exists_hasWeakLineDerivOn_value (k + 1) (F r) (b i)
      choose Mij hMij using fun r j : Fin n ↦
        hmul (fderiv_apply_mem_smoothBoundedDerivatives (ha.entry_bounded r j) (b i)) (D j)
      let Gi : Fin n → Wkp volume H 2 (k + 1) := fun r ↦ ∑ j : Fin n, Mij r j
      have hGi_ae : ∀ r : Fin n,
          W1p.value (Wkp.firstOrder k (Gi r)) =ᵐ[
            volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ a y r j) x (b i) *
            ⟪W1p.gradient (Wkp.lowerOrder 1 U2) x, b j⟫_ℝ := fun r ↦ by
        rw [Wkp.value_firstOrder]
        have hval_sum : Wkp.value (k + 1) (Gi r) = ∑ j : Fin n, Wkp.value (k + 1) (Mij r j) := by
          rw [← Wkp.valueL_apply, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Wkp.valueL_apply _ _
        rw [hval_sum]
        have hDj_ae : ∀ j : Fin n,
            Wkp.value (k + 1) (D j) =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
              fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ := fun j ↦ by
          have h1 : HasWeakLineDerivOn volume H (W1p.value u) (Wkp.value (k + 1) (D j)) (b j) := by
            simpa only [← hU, Wkp.value_firstOrder] using hD j
          have h2 := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)
          exact (h1.ae_eq h2).mono fun x hx ↦ by simpa [innerSL_apply_apply] using hx
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ Wkp.value (k + 1) (Mij r j),
          ae_all_iff.mpr fun j ↦ hMij r j, ae_all_iff.mpr hDj_ae] with x hsum hm hda
        rw [hsum, hU2_lo]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hm j, hda j]
      have hU2_sol : IsHalfSpaceDivSol hn isDir a (W1p.value (Wkp.firstOrder k f))
          (fun j ↦ Wkp.lowerOrder 1 (F2 j)) (Wkp.lowerOrder 1 U2) := by
        simpa only [Wkp.value_firstOrder, hF2_lo, hU2_lo] using hu
      have hdi_sol : IsHalfSpaceDivSol hn isDir a (Wkp.value k fi)
          (fun r ↦ Wkp.firstOrder k (Fi r - Gi r)) (Wkp.firstOrder k (D i)) := by
        have hsub_fo : ∀ r : Fin n,
            Wkp.firstOrder k (Fi r - Gi r) = Wkp.firstOrder k (Fi r) - Wkp.firstOrder k (Gi r) :=
          fun r ↦ by rw [← Wkp.firstOrderL_apply, map_sub, Wkp.firstOrderL_apply,
            Wkp.firstOrderL_apply]
        simp_rw [hsub_fo]
        exact isHalfSpaceDivSol_tangential_deriv hn isDir ha hbi0
          (f := Wkp.firstOrder k f) (f_τ := Wkp.value k fi)
          (by simpa only [Wkp.value_firstOrder] using hfi)
          (F := F2) (F_τ := fun r ↦ Wkp.firstOrder k (Fi r))
          (fun r ↦ by simpa only [hF2_val r, Wkp.value_firstOrder] using hFi r)
          hU2_sol (d := Wkp.firstOrder k (D i))
          (by simpa only [hU2_val, Wkp.value_firstOrder] using hD i)
          (G_comm := fun r ↦ Wkp.firstOrder k (Gi r)) hGi_ae
      obtain ⟨Di_hi, hDi_hi⟩ := exists_wkp_of_isHalfSpaceDivSol hn isDir ha k
        fi (fun r ↦ Fi r - Gi r) (Wkp.firstOrder k (D i)) hdi_sol
      refine ⟨Di_hi, ?_⟩
      rw [← Wkp.value_firstOrder (k + 1) Di_hi, hDi_hi, Wkp.value_firstOrder]
    -- Step 3: Normal upgrade: upgrade `D e0` to `W^{k+2,2}(H)` by checking all basis derivatives
    have hD0_up : ∃ D0_hi : Wkp volume H 2 (k + 2),
        Wkp.value (k + 2) D0_hi = Wkp.value (k + 1) (D e0) := by
      -- For every `(p, q) ≠ (e0, e0)`, obtain `W_{p,q} ∈ W^{k+1,2}(H)` for `∂_p D_q`
      have hmix : ∀ p q : Fin n, (p ≠ e0 ∨ q ≠ e0) →
          ∃ Wpq : Wkp volume H 2 (k + 1),
            HasWeakLineDerivOn volume H (Wkp.value (k + 1) (D q))
              (Wkp.value (k + 1) Wpq) (b p) := fun p q hpq ↦ by
        rcases hpq with hp | hq
        · by_cases hq' : q = e0
          · subst hq'
            obtain ⟨Dp_hi, hDp_hi⟩ := htan_up p hp
            obtain ⟨W, hW⟩ := Wkp.exists_hasWeakLineDerivOn_value (k + 1) Dp_hi (b e0)
            rw [hDp_hi] at hW
            exact ⟨W, (hD p).comm hW (hD e0)⟩
          · obtain ⟨Dq_hi, hDq_hi⟩ := htan_up q hq'
            obtain ⟨W, hW⟩ := Wkp.exists_hasWeakLineDerivOn_value (k + 1) Dq_hi (b p)
            rw [hDq_hi] at hW
            exact ⟨W, hW⟩
        · obtain ⟨Dq_hi, hDq_hi⟩ := htan_up q hq
          obtain ⟨W, hW⟩ := Wkp.exists_hasWeakLineDerivOn_value (k + 1) Dq_hi (b p)
          rw [hDq_hi] at hW
          exact ⟨W, hW⟩
      -- Normal-normal derivative `∂_0 D_0` solved algebraically from the interior PDE
      have h00 : ∃ W00 : Wkp volume H 2 (k + 1),
          HasWeakLineDerivOn volume H (Wkp.value (k + 1) (D e0))
            (Wkp.value (k + 1) W00) (b e0) := by
        obtain ⟨W00_low, hW00_low⟩ := Wkp.exists_hasWeakLineDerivOn_value k (D e0) (b e0)
        have hW_off_ex : ∀ p q : Fin n, ∃ Wpq : Wkp volume H 2 (k + 1),
            (p ≠ e0 ∨ q ≠ e0) →
              HasWeakLineDerivOn volume H (Wkp.value (k + 1) (D q))
                (Wkp.value (k + 1) Wpq) (b p) := fun p q ↦ by
          by_cases h : p ≠ e0 ∨ q ≠ e0
          · obtain ⟨W, hW⟩ := hmix p q h; exact ⟨W, fun _ ↦ hW⟩
          · exact ⟨0, fun h' ↦ absurd h' h⟩
        choose W_off hW_off using hW_off_ex
        choose dF hdF using fun j : Fin n ↦ Wkp.exists_hasWeakLineDerivOn_value (k + 1) (F j) (b j)
        choose T1 hT1 using fun p q : Fin n ↦
          hmul (fderiv_apply_mem_smoothBoundedDerivatives (ha.entry_bounded p q) (b p)) (D q)
        choose T2 hT2 using fun p q : Fin n ↦ hmul (ha.entry_bounded p q) (W_off p q)
        let RHS : Wkp volume H 2 (k + 1) :=
          -(f - ∑ j : Fin n, dF j) -
          (∑ p : Fin n, ∑ q : Fin n, T1 p q) -
          (∑ p : Fin n, ∑ q : Fin n, if p = e0 ∧ q = e0 then 0 else T2 p q)
        obtain ⟨W00, hW00⟩ := hmul (ha.inv_diag_mem_smoothBoundedDerivatives e0) RHS
        -- Verify `val W00 =ᵐ val W00_low` via the interior PDE against all `φ ∈ 𝓓(H, ℝ)`
        have hpde_ae :
            (fun x ↦ a x e0 e0 * Wkp.value k W00_low x) =ᵐ[
              volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
            Wkp.value (k + 1) RHS := by
          have htest_zero : ∀ φ : 𝓓(H, ℝ),
              ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
                (a x e0 e0 * Wkp.value k W00_low x - Wkp.value (k + 1) RHS x) ∂volume = 0 := by
            intro φ
            have hsol := hu.2 (W1p.ofTestFunctionₗ volume H 2 φ)
              (fun _ ↦ W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
            have hD1 : ∀ j : Fin n, HasWeakLineDerivOn volume H (W1p.value u)
                (W1p.value (Wkp.firstOrder k (D j))) (b j) := fun j ↦ by
              simpa only [← hU, Wkp.value_firstOrder] using hD j
            have hLHS := energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn
              (fun i j ↦
                ((mem_smoothBoundedDerivatives _ _ _).mp (ha.entry_bounded i j)).1.contDiffOn.of_le
                  (by simp))
              hD1 φ
            -- Express each `⟪∇(firstOrder k (D q)), b p⟫` a.e. via `W_off` or `W00_low`
            have hgrad_D : ∀ p q : Fin n,
                (fun x ↦ ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ) =ᵐ[
                  volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
                  fun x ↦ if p = e0 ∧ q = e0 then Wkp.value k W00_low x
                    else Wkp.value (k + 1) (W_off p q) x := fun p q ↦ by
              have h1 := (W1p.hasWeakFDerivOn (Wkp.firstOrder k (D q))).hasWeakLineDerivOn (b p)
              by_cases hpq : p = e0 ∧ q = e0
              · rcases hpq with ⟨rfl, rfl⟩
                have h2 : HasWeakLineDerivOn volume H
                    (W1p.value (Wkp.firstOrder k (D e0))) (Wkp.value k W00_low) (b e0) := by
                  simpa only [Wkp.value_firstOrder] using hW00_low
                filter_upwards [h1.ae_eq h2] with x hx
                simpa [innerSL_apply_apply] using hx
              · have hne : p ≠ e0 ∨ q ≠ e0 := by tauto
                have h2 : HasWeakLineDerivOn volume H
                    (W1p.value (Wkp.firstOrder k (D q)))
                    (Wkp.value (k + 1) (W_off p q)) (b p) := by
                  simpa only [Wkp.value_firstOrder] using hW_off p q hne
                filter_upwards [h1.ae_eq h2] with x hx
                simpa [hpq, innerSL_apply_apply] using hx
            have hgrad_u : ∀ q : Fin n,
                (fun x ↦ ⟪W1p.gradient u x, b q⟫_ℝ) =ᵐ[
                  volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
                  Wkp.value (k + 1) (D q) := fun q ↦ by
              have h1 := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b q)
              exact (h1.ae_eq (hD1 q)).mono fun x hx ↦ by
                simpa [Wkp.value_firstOrder, innerSL_apply_apply] using hx
            -- Rewrite RHS of weak equation against `φ`
            have hF_test : ∀ j : Fin n,
                ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                  W1p.value (Wkp.firstOrder (k + 1) (F j)) x *
                    ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ =
                  -∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                    Wkp.value (k + 1) (dF j) x * φ x := fun j ↦ by
              have hφ_diff : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
                φ.contDiff.differentiable (by simp)
              have h1 : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                    W1p.value (Wkp.firstOrder (k + 1) (F j)) x *
                      ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ =
                  ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) •
                    Wkp.value (k + 2) (F j) x := by
                calc ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                      W1p.value (Wkp.firstOrder (k + 1) (F j)) x *
                        ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ
                    = ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) •
                          Wkp.value (k + 2) (F j) x := by
                      refine integral_congr_ae ?_
                      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume)
                        (Omega := H) 2 φ] with x hx
                      rw [W1p.gradient_ofTestFunctionₗ, hx, Wkp.value_firstOrder,
                        inner_gradient_left, (hφ_diff x).lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
                  _ = ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) •
                        Wkp.value (k + 2) (F j) x :=
                      setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b j)
              rw [h1, (hdF j).integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_inj]
              have hR : ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
                    Wkp.value (k + 1) (dF j) x =
                  ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                    (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • Wkp.value (k + 1) (dF j) x := by
                refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
                have h0 : φ x = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
                rw [h0, zero_smul]
              rw [hR]
              exact integral_congr_ae (Eventually.of_forall fun x ↦ by
                simp [smul_eq_mul, mul_comm])
            have hf_test : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), Wkp.value (k + 1) f x *
                W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x =
                ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), Wkp.value (k + 1) f x * φ x := by
              refine integral_congr_ae ?_
              filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := H) 2 φ] with x hx
              rw [W1p.value_ofTestFunctionₗ, hx]
            -- Expand `Wkp.value (k + 1) RHS` pointwise a.e.
            have hRHS_ae : Wkp.value (k + 1) RHS =ᵐ[
                volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦
                -(Wkp.value (k + 1) f x - ∑ j : Fin n, Wkp.value (k + 1) (dF j) x) -
                (∑ p : Fin n, ∑ q : Fin n,
                  fderiv ℝ (fun y ↦ a y p q) x (b p) * Wkp.value (k + 1) (D q) x) -
                (∑ p : Fin n, ∑ q : Fin n,
                  if p = e0 ∧ q = e0 then 0
                  else a x p q * Wkp.value (k + 1) (W_off p q) x) := by
              have hval_RHS : Wkp.value (k + 1) RHS =
                  -(Wkp.value (k + 1) f - ∑ j : Fin n, Wkp.value (k + 1) (dF j)) -
                  (∑ p : Fin n, ∑ q : Fin n, Wkp.value (k + 1) (T1 p q)) -
                  (∑ p : Fin n, ∑ q : Fin n,
                    if p = e0 ∧ q = e0 then
                      (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))))
                    else Wkp.value (k + 1) (T2 p q)) := by
                simp only [RHS, ← Wkp.valueL_apply, map_sub, map_neg, map_sum]
                congr 1
                refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
                split_ifs <;> simp
              rw [hval_RHS]
              filter_upwards [
                Lp.coeFn_sub
                  (-(Wkp.value (k + 1) f - ∑ j : Fin n, Wkp.value (k + 1) (dF j)) -
                    ∑ p : Fin n, ∑ q : Fin n, Wkp.value (k + 1) (T1 p q))
                  (∑ p : Fin n, ∑ q : Fin n,
                    if p = e0 ∧ q = e0 then
                      (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))))
                    else Wkp.value (k + 1) (T2 p q)),
                Lp.coeFn_sub
                  (-(Wkp.value (k + 1) f - ∑ j : Fin n, Wkp.value (k + 1) (dF j)))
                  (∑ p : Fin n, ∑ q : Fin n, Wkp.value (k + 1) (T1 p q)),
                Lp.coeFn_neg (Wkp.value (k + 1) f - ∑ j : Fin n, Wkp.value (k + 1) (dF j)),
                Lp.coeFn_sub (Wkp.value (k + 1) f) (∑ j : Fin n, Wkp.value (k + 1) (dF j)),
                Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ Wkp.value (k + 1) (dF j),
                Lp.coeFn_fun_finsetSum Finset.univ fun p ↦
                  ∑ q : Fin n, Wkp.value (k + 1) (T1 p q),
                ae_all_iff.mpr fun p ↦ Lp.coeFn_fun_finsetSum Finset.univ
                  fun q ↦ Wkp.value (k + 1) (T1 p q),
                Lp.coeFn_fun_finsetSum Finset.univ fun p ↦
                  ∑ q : Fin n, if p = e0 ∧ q = e0 then
                      (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))))
                    else Wkp.value (k + 1) (T2 p q),
                ae_all_iff.mpr fun p ↦ Lp.coeFn_fun_finsetSum Finset.univ fun q ↦
                  if p = e0 ∧ q = e0 then
                    (0 : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))))
                  else Wkp.value (k + 1) (T2 p q),
                Lp.coeFn_zero ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))),
                ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hT1 p q,
                ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hT2 p q]
                with x h1 h2 h3 h4 h5 h6 h7 h8 h9 hz ht1 ht2
              simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Pi.sub_apply, Pi.neg_apply]
              congr 1
              · congr 1
                refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ht1 p q
              · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
                split_ifs
                · exact hz
                · exact ht2 p q
            -- Combine LHS and RHS on `H` and simplify the integrand
            have hcomb : (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                (∑ p : Fin n, ∑ q : Fin n,
                  (fderiv ℝ (fun y ↦ a y p q) x (b p) * ⟪W1p.gradient u x, b q⟫_ℝ +
                    a x p q * ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ)) * φ x) +
                (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                  (Wkp.value (k + 1) f x - ∑ j : Fin n, Wkp.value (k + 1) (dF j) x) *
                  φ x) = 0 := by
              have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) 2
                  (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
                (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict
                  (H : Set (EuclideanSpace ℝ (Fin n)))
              have hint_f : Integrable (fun x ↦ Wkp.value (k + 1) f x * φ x)
                  (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
                (Lp.memLp (Wkp.value (k + 1) f)).integrable_mul hφ_mem
              have hint_dF : ∀ j : Fin n, Integrable (fun x ↦ Wkp.value (k + 1) (dF j) x * φ x)
                  (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := fun j ↦
                (Lp.memLp (Wkp.value (k + 1) (dF j))).integrable_mul hφ_mem
              have hR_rew : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                  (Wkp.value (k + 1) f x - ∑ j : Fin n, Wkp.value (k + 1) (dF j) x) * φ x =
                  (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), Wkp.value (k + 1) f x * φ x) -
                    ∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                      Wkp.value (k + 1) (dF j) x * φ x := by
                have hpt : (fun x ↦ (Wkp.value (k + 1) f x -
                    ∑ j : Fin n, Wkp.value (k + 1) (dF j) x) * φ x) =
                    fun x ↦ Wkp.value (k + 1) f x * φ x -
                      ∑ j : Fin n, Wkp.value (k + 1) (dF j) x * φ x :=
                  funext fun x ↦ by rw [sub_mul, Finset.sum_mul]
                rw [hpt, integral_sub hint_f (integrable_finsetSum Finset.univ fun j _ ↦ hint_dF j),
                  integral_finsetSum Finset.univ fun j _ ↦ hint_dF j]
              rw [hR_rew]
              have hsumF : (∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                  W1p.value (Wkp.firstOrder (k + 1) (F j)) x *
                    ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ) =
                  -∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                    Wkp.value (k + 1) (dF j) x * φ x := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ hF_test j
              change energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume H 2 φ) =
                (∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), Wkp.value (k + 1) f x *
                  W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x) +
                ∑ j : Fin n, ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
                  W1p.value (Wkp.firstOrder (k + 1) (F j)) x *
                    ⟪W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x, b j⟫_ℝ at hsol
              rw [hLHS, hf_test, hsumF] at hsol
              linarith
            have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) 2
                (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
              (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict
                (H : Set (EuclideanSpace ℝ (Fin n)))
            have hint_L : Integrable (fun x ↦
                (∑ p : Fin n, ∑ q : Fin n,
                  (fderiv ℝ (fun y ↦ a y p q) x (b p) * ⟪W1p.gradient u x, b q⟫_ℝ +
                    a x p q * ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ)) * φ x)
                (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
              have hpt : (fun x ↦ (∑ p : Fin n, ∑ q : Fin n,
                  (fderiv ℝ (fun y ↦ a y p q) x (b p) * ⟪W1p.gradient u x, b q⟫_ℝ +
                    a x p q * ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ)) * φ x) =
                  fun x ↦ ∑ p : Fin n, ∑ q : Fin n,
                    (fderiv ℝ (fun y ↦ a y p q) x (b p) * ⟪W1p.gradient u x, b q⟫_ℝ * φ x +
                      a x p q * ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ * φ x) :=
                funext fun x ↦ by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun p _ ↦ ?_
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun q _ ↦ by ring
              rw [hpt]
              refine integrable_finsetSum Finset.univ fun p _ ↦
                integrable_finsetSum Finset.univ fun q _ ↦ ?_
              have h1 : MemLp (fun x ↦
                  fderiv ℝ (fun y ↦ a y p q) x (b p) * ⟪W1p.gradient u x, b q⟫_ℝ) 2
                  (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
                (memLp_top_of_mem_smoothBoundedDerivatives
                  (fderiv_apply_mem_smoothBoundedDerivatives (ha.entry_bounded p q) (b p)) _).mul
                  ((Lp.memLp (W1p.gradient u)).inner_const (b q))
              have h2 : MemLp (fun x ↦
                  a x p q * ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ) 2
                  (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
                (memLp_top_of_mem_smoothBoundedDerivatives (ha.entry_bounded p q) _).mul
                  ((Lp.memLp (W1p.gradient (Wkp.firstOrder k (D q)))).inner_const (b p))
              exact (h1.integrable_mul hφ_mem).add (h2.integrable_mul hφ_mem)
            have hint_R : Integrable (fun x ↦
                (Wkp.value (k + 1) f x - ∑ j : Fin n, Wkp.value (k + 1) (dF j) x) * φ x)
                (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
              ((Lp.memLp (Wkp.value (k + 1) f)).sub
                (memLp_finsetSum Finset.univ fun j _ ↦
                  Lp.memLp (Wkp.value (k + 1) (dF j)))).integrable_mul hφ_mem
            rw [← integral_add hint_L hint_R] at hcomb
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
              (s := (H : Set (EuclideanSpace ℝ (Fin n)))) fun x hx ↦ by
                have h0 : φ x = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
                rw [h0, zero_smul]]
            rw [← hcomb]
            refine integral_congr_ae ?_
            filter_upwards [hRHS_ae, ae_all_iff.mpr hgrad_u,
              ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hgrad_D p q] with x hR hgu hgd
            rw [hR, smul_eq_mul, mul_comm (φ x)]
            have hsum_split : ∑ p : Fin n, ∑ q : Fin n,
                (fderiv ℝ (fun y ↦ a y p q) x (b p) * ⟪W1p.gradient u x, b q⟫_ℝ +
                  a x p q * ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ) =
                (∑ p : Fin n, ∑ q : Fin n,
                  fderiv ℝ (fun y ↦ a y p q) x (b p) * Wkp.value (k + 1) (D q) x) +
                (∑ p : Fin n, ∑ q : Fin n,
                  if p = e0 ∧ q = e0 then 0 else a x p q * Wkp.value (k + 1) (W_off p q) x) +
                a x e0 e0 * Wkp.value k W00_low x := by
              have h1 : ∀ p q : Fin n,
                  fderiv ℝ (fun y ↦ a y p q) x (b p) * ⟪W1p.gradient u x, b q⟫_ℝ +
                    a x p q * ⟪W1p.gradient (Wkp.firstOrder k (D q)) x, b p⟫_ℝ =
                  fderiv ℝ (fun y ↦ a y p q) x (b p) * Wkp.value (k + 1) (D q) x +
                    (if p = e0 ∧ q = e0 then 0 else a x p q * Wkp.value (k + 1) (W_off p q) x) +
                    (if p = e0 ∧ q = e0 then a x e0 e0 * Wkp.value k W00_low x else 0) := by
                intro p q
                rw [hgu q, hgd p q]
                split_ifs with hpq
                · rcases hpq with ⟨rfl, rfl⟩; ring
                · ring
              simp_rw [h1, Finset.sum_add_distrib]
              congr 1
              have hdiag : ∑ p : Fin n, ∑ q : Fin n,
                  (if p = e0 ∧ q = e0 then a x e0 e0 * Wkp.value k W00_low x else 0) =
                  a x e0 e0 * Wkp.value k W00_low x := by
                rw [Finset.sum_eq_single e0 _ (by simp)]
                · rw [Finset.sum_eq_single e0 _ (by simp)]
                  · simp
                  · intro q _ hq; simp [hq]
                · intro p _ hp; simp [hp]
              rw [hdiag]
            rw [hsum_split]
            ring
          have hloc : LocallyIntegrableOn
              (fun x ↦ a x e0 e0 * Wkp.value k W00_low x - Wkp.value (k + 1) RHS x) H volume := by
            have hm1 : MemLp (fun x ↦ a x e0 e0 * Wkp.value k W00_low x) 2
                (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
              (memLp_top_of_mem_smoothBoundedDerivatives (ha.entry_bounded e0 e0) _).mul
                (Lp.memLp (Wkp.value k W00_low))
            have hm := hm1.sub (Lp.memLp (Wkp.value (k + 1) RHS))
            exact (Lp.locallyIntegrableOn (hm.toLp _) (by norm_num)).congr hm.coeFn_toLp
          have hzero := H.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
            fun g hg hgc hgs ↦ htest_zero ⟨g, hg, hgc, hgs⟩
          rw [← ae_restrict_iff' H.isOpen.measurableSet] at hzero
          exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx
        have hW00_eq :
            Wkp.value (k + 1) W00 =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))]
              Wkp.value k W00_low := by
          filter_upwards [hW00, hpde_ae] with x h1 h2
          have hne : a x e0 e0 ≠ 0 := by
            have hlb := ha.elliptic.lower_bound (mem_univ x) (b e0)
            have hbn : ‖b e0‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 e0
            have hq : (a x).toQuadraticForm' (b e0) = a x e0 e0 := by
              rw [Matrix.toQuadraticForm'_apply]
              simp [b, dotProduct, Matrix.mulVec]
            rw [hbn, one_pow, mul_one, hq] at hlb
            exact (ha.elliptic.pos.trans_le hlb).ne'
          rw [h1, ← h2, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        exact ⟨W00, hW00_low.congr_ae_deriv hW00_eq.symm⟩
      -- Assemble `D e0` into `W^{k+2,2}(H)`
      refine Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b
        (Wkp.value (k + 1) (D e0)) (k + 1) fun r ↦ ?_
      by_cases hr : r = e0
      · subst hr; exact h00
      · exact hmix r e0 (Or.inl hr)
    -- Step 4: Assemble `U_hi ∈ W^{k+3,2}(H)` from all `n` upgraded derivatives `D i`
    have hall : ∀ i : Fin n, ∃ Di_hi : Wkp volume H 2 (k + 2),
        HasWeakLineDerivOn volume H (Wkp.value (k + 2) U)
          (Wkp.value (k + 2) Di_hi) (b i) := fun i ↦ by
      by_cases hi : i = e0
      · subst hi
        obtain ⟨D0_hi, hD0_hi⟩ := hD0_up
        exact ⟨D0_hi, hD0_hi.symm ▸ hD e0⟩
      · obtain ⟨Di_hi, hDi_hi⟩ := htan_up i hi
        exact ⟨Di_hi, hDi_hi.symm ▸ hD i⟩
    obtain ⟨U_hi, hU_hi⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b
      (Wkp.value (k + 2) U) (k + 2) hall
    refine ⟨U_hi, W1p.ext_value ?_⟩
    rw [Wkp.value_firstOrder, hU_hi, ← hU, Wkp.value_firstOrder]

end TauCeti.PDE
