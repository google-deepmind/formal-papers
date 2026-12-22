/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.L2Form
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.Normed.Module.WeakDual.Basic

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Current Duality, Weak-* Compactness, and Smooth Stokes Pairing

On a compact Hausdorff oriented smooth Riemannian manifold `(M, g, o)` of dimension `m = k + l`,
this module develops the weak-* duality framework for `L²` currents acting on continuous forms
under standard Lean axioms:

1. Bounded injective embeddings `DifferentialForm.hodgeL2ToStrongDual` and
   `DifferentialForm.hodgeL2ToWeakDual` of `TauCeti.HodgeL2 o hlk` into `StrongDual` and
   `WeakDual` of `DifferentialForm.ContinuousForm I M k`, together with weak-* density
   `DifferentialForm.denseRange_hodgeL2ToWeakDual`.
2. Second-countability, sequential compactness, and sequential closure characterization for
   norm-bounded balls in `WeakDual ℝ (DifferentialForm.ContinuousForm I M k)`.
3. Smooth Stokes integration by parts `DifferentialForm.integralTopForm_mextDeriv_wedge_eq` on
   compact boundaryless manifolds, the weak cycle equivalence
   `DifferentialForm.forall_mextDeriv_pairing_eq_zero_iff` (and top-degree vanishing
   `DifferentialForm.mextDerivₗ_top_eq_zero`), and explicit nonzero exact chart-bump witnesses
   `DifferentialForm.exists_mextDerivₗ_ne_zero`.

## Main declarations

* `DifferentialForm.hodgeL2ToStrongDual`, `DifferentialForm.hodgeL2ToStrongDual_apply`,
  `DifferentialForm.hodgeL2ToStrongDual_norm_le`, `DifferentialForm.hodgeL2ToWeakDual`,
  `DifferentialForm.hodgeL2ToWeakDual_apply`, `DifferentialForm.toStrongDual_hodgeL2ToWeakDual`,
  `DifferentialForm.hodgeL2ToStrongDual_injective`,
  `DifferentialForm.hodgeL2ToWeakDual_injective`,
  `DifferentialForm.denseRange_hodgeL2ToWeakDual`.
* `DifferentialForm.secondCountableTopology_weakDual_closedBall`,
  `DifferentialForm.isSeqCompact_weakDual_closedBall`,
  `DifferentialForm.mem_closure_weakDual_closedBall_iff_seq_limit`,
  `DifferentialForm.mem_closure_of_isBounded_weakDual_iff_seq_limit`.
* `DifferentialForm.continuousFormHodgePairing_ofSmoothForm_toH_eq_integralTopForm`,
  `DifferentialForm.integralTopForm_mextDeriv_wedge_eq`,
  `DifferentialForm.continuousFormHodgePairing_mextDerivₗ_toH`,
  `DifferentialForm.continuousFormHodgePairing_mextDerivₗ_toH_eq_pairing`,
  `DifferentialForm.forall_mextDeriv_pairing_eq_zero_iff`,
  `DifferentialForm.mextDerivₗ_top_eq_zero`,
  `DifferentialForm.exists_mextDerivₗ_ne_zero_of_le`,
  `DifferentialForm.exists_mextDerivₗ_ne_zero`.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace DifferentialForm

/-! ### Section 1: Strong and weak-* embeddings of `L²` forms -/

section DualEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ}

/-- Continuous linear embedding of `TauCeti.HodgeL2 o hlk` into
`StrongDual ℝ (ContinuousForm I M k)` sending `w` to
`ρ ↦ continuousFormHodgePairing o hkl hlk ρ w`. -/
def hodgeL2ToStrongDual [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    TauCeti.HodgeL2 o hlk →L[ℝ] StrongDual ℝ (ContinuousForm I M k) :=
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  (continuousFormHodgePairing o hkl hlk).flip

/-- Evaluation of `hodgeL2ToStrongDual` on a continuous `k`-form. -/
@[simp]
theorem hodgeL2ToStrongDual_apply [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hlk) (ρ : ContinuousForm I M k) :
    hodgeL2ToStrongDual o hkl hlk w ρ = continuousFormHodgePairing o hkl hlk ρ w := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [hodgeL2ToStrongDual]
  rfl

/-- Operator-norm bound `‖hodgeL2ToStrongDual o hkl hlk w‖ ≤ √(μ M) * ‖w‖`. -/
theorem hodgeL2ToStrongDual_norm_le [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hlk) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
     ‖hodgeL2ToStrongDual o hkl hlk w‖) ≤
      Real.sqrt
          (@MeasureTheory.Measure.real M (borel M)
            (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
             manifoldMeasure I M)
            Set.univ) *
        ‖w‖ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ ↦ ?_
  rw [hodgeL2ToStrongDual_apply, Real.norm_eq_abs]
  exact (abs_continuousFormHodgePairing_le_norm o hkl hlk ρ w).trans_eq (mul_right_comm _ _ _)

/-- Continuous linear embedding of `TauCeti.HodgeL2 o hlk` into
`WeakDual ℝ (ContinuousForm I M k)` obtained by composing `hodgeL2ToStrongDual` with the canonical
map into the weak-* dual. -/
def hodgeL2ToWeakDual [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    TauCeti.HodgeL2 o hlk →L[ℝ] WeakDual ℝ (ContinuousForm I M k) :=
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  (NormedSpace.Dual.continuousLinearMapToWeakDual (𝕜 := ℝ)
    (E := ContinuousForm I M k)).comp (hodgeL2ToStrongDual o hkl hlk)

/-- Evaluation of `hodgeL2ToWeakDual` on a continuous `k`-form. -/
@[simp]
theorem hodgeL2ToWeakDual_apply [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hlk) (ρ : ContinuousForm I M k) :
    hodgeL2ToWeakDual o hkl hlk w ρ = continuousFormHodgePairing o hkl hlk ρ w := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [hodgeL2ToWeakDual, ContinuousLinearMap.comp_apply]
  exact hodgeL2ToStrongDual_apply o hkl hlk w ρ

/-- Underlying strong-dual functional of `hodgeL2ToWeakDual o hkl hlk w`. -/
theorem toStrongDual_hodgeL2ToWeakDual [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hlk) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
     WeakDual.toStrongDual (hodgeL2ToWeakDual o hkl hlk w)) =
      hodgeL2ToStrongDual o hkl hlk w := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [hodgeL2ToWeakDual, ContinuousLinearMap.comp_apply]
  rfl

/-- `hodgeL2ToStrongDual` is injective. -/
theorem hodgeL2ToStrongDual_injective [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m) :
    Function.Injective (hodgeL2ToStrongDual o hkl hlk) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hsymm : (hodgeStarL2 o hkl hlk).symm w = 0 := by
    refine (TauCeti.denseRange_toH o hkl).eq_of_inner_right ℝ fun α ↦ ?_
    rw [inner_zero_right]
    have h0 := congrArg (fun T : StrongDual ℝ (ContinuousForm I M k) ↦
      T (ContinuousForm.ofSmoothForm α)) hw
    rw [hodgeL2ToStrongDual_apply, continuousFormHodgePairing_apply,
      ContinuousForm.hodgeStar_ofSmoothForm, ContinuousForm.toHodgeL2_ofSmoothForm,
      ← hodgeStarL2_toH o hkl hlk α, zero_apply,
      (hodgeStarL2 o hkl hlk).inner_map_eq_flip] at h0
    exact h0
  exact (hodgeStarL2 o hkl hlk).symm.injective (hsymm.trans (map_zero _).symm)

/-- `hodgeL2ToWeakDual` is injective. -/
theorem hodgeL2ToWeakDual_injective [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m) :
    Function.Injective (hodgeL2ToWeakDual o hkl hlk) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  intro w₁ w₂ h
  have h' : WeakDual.toStrongDual (hodgeL2ToWeakDual o hkl hlk w₁) =
      WeakDual.toStrongDual (hodgeL2ToWeakDual o hkl hlk w₂) :=
    congrArg (WeakDual.toStrongDual (𝕜 := ℝ) (E := ContinuousForm I M k)) h
  rw [toStrongDual_hodgeL2ToWeakDual, toStrongDual_hodgeL2ToWeakDual] at h'
  exact hodgeL2ToStrongDual_injective o hkl hlk h'

/-- `hodgeL2ToWeakDual` has weak-* dense range in `WeakDual ℝ (ContinuousForm I M k)`. -/
theorem denseRange_hodgeL2ToWeakDual [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    DenseRange (hodgeL2ToWeakDual o hkl hlk) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro T
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨⟨s, r⟩, hr, hball⟩ :=
    ((WeakDual.withSeminorms ℝ (ContinuousForm I M k)).hasBasis_ball (x := T)).mem_iff.mp hU
  let Sset : Submodule ℝ (ContinuousForm I M k) :=
    Submodule.span ℝ (s : Set (ContinuousForm I M k))
  have _ : FiniteDimensional ℝ Sset := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let d := Module.finrank ℝ Sset
  let b : Module.Basis (Fin d) ℝ Sset := Module.finBasis ℝ Sset
  let bf : Fin d → ContinuousForm I M k := fun i ↦ (b i : ContinuousForm I M k)
  let Ψ : TauCeti.HodgeL2 o hlk →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun w i ↦ continuousFormHodgePairing o hkl hlk (bf i) w
      map_add' := fun w₁ w₂ ↦ funext fun i ↦ map_add _ w₁ w₂
      map_smul' := fun c w ↦ funext fun i ↦ by simp [smul_eq_mul] }
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range Ψ) (lt_top_iff_ne_top.mpr hne)
    let c : Fin d → ℝ := fun i ↦ φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      refine LinearMap.ext fun x ↦ ?_
      have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hci : φ (Pi.single i 1) = 0 := congrFun hc0 i
        rw [hci, mul_zero]
    let ρ₀ : ContinuousForm I M k := ∑ i : Fin d, c i • bf i
    have hρ₀_ne : ρ₀ ≠ 0 := by
      intro h0
      apply hc_ne
      funext i
      have hV0 : (∑ j : Fin d, c j • b j : Sset) = 0 :=
        Subtype.ext (by simpa [ρ₀, bf] using h0)
      exact Fintype.linearIndependent_iff.1 b.linearIndependent c hV0 i
    have hpair0 (w : TauCeti.HodgeL2 o hlk) :
        continuousFormHodgePairing o hkl hlk ρ₀ w = 0 := by
      have hφΨ : φ (Ψ w) = 0 := LinearMap.mem_ker.mp (hφ_ker ⟨w, rfl⟩)
      have hΨ_repr : Ψ w = ∑ i : Fin d, (Ψ w i) • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      have hφ_sum : φ (Ψ w) =
          ∑ i : Fin d, c i * continuousFormHodgePairing o hkl hlk (bf i) w := by
        conv_lhs => rw [hΨ_repr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      have hsum0 : ∑ i : Fin d, c i * continuousFormHodgePairing o hkl hlk (bf i) w = 0 :=
        hφ_sum.symm.trans hφΨ
      rw [← hsum0]
      simp only [ρ₀, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    have hw0 := hpair0 ((ρ₀.hodgeStar o hkl).toHodgeL2 o hlk)
    rw [continuousFormHodgePairing_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at hw0
    have hstar0 : ρ₀.hodgeStar o hkl = 0 :=
      ContinuousForm.toHodgeL2_injective o hlk
        (hw0.trans (map_zero (ContinuousForm.toHodgeL2 o hlk)).symm)
    have h1 := congrArg (fun η ↦ η.hodgeStar o hlk) hstar0
    rw [ContinuousForm.hodgeStar_hodgeStar, map_zero] at h1
    exact hρ₀_ne ((smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by norm_num)))
  obtain ⟨w, hw⟩ := hsurj (fun i ↦ T (bf i))
  have hagree_V : ∀ ρ ∈ Sset, hodgeL2ToWeakDual o hkl hlk w ρ = T ρ := by
    intro ρ hρ
    let x : Sset := ⟨ρ, hρ⟩
    have hx : x = ∑ i : Fin d, b.coord i x • b i := (b.sum_repr x).symm
    have hρ_eq : ρ = ∑ i : Fin d, b.coord i x • bf i := by
      have hval := congrArg Subtype.val hx
      simp only [Submodule.coe_sum, SetLike.val_smul] at hval
      exact hval
    rw [hρ_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hodgeL2ToWeakDual_apply]
    have hwi : continuousFormHodgePairing o hkl hlk (bf i) w = T (bf i) := congrFun hw i
    rw [hwi]
  have hmem_ball :
      hodgeL2ToWeakDual o hkl hlk w ∈
        (s.sup (WeakDual.seminormFamily ℝ (ContinuousForm I M k))).ball T r := by
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr, Set.mem_iInter₂]
    intro ρ hρ
    rw [Seminorm.mem_ball, WeakDual.seminormFamily_apply]
    have heq : (hodgeL2ToWeakDual o hkl hlk w - T) ρ = 0 := by
      have hsub : (hodgeL2ToWeakDual o hkl hlk w - T) ρ =
          hodgeL2ToWeakDual o hkl hlk w ρ - T ρ := rfl
      rw [hsub, hagree_V ρ (Submodule.subset_span hρ), sub_self]
    rwa [heq, norm_zero]
  exact ⟨hodgeL2ToWeakDual o hkl hlk w, hball hmem_ball, ⟨w, rfl⟩⟩

end DualEmbedding

/-! ### Section 2: Weak-* metrizability and sequential compactness of dual balls -/

section WeakDualSequential

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [T2Space M] {k : ℕ}

/-- Every norm-closed ball in `WeakDual ℝ (ContinuousForm I M k)` is second-countable in the
weak-* topology. -/
theorem secondCountableTopology_weakDual_closedBall (r : ℝ) :
    SecondCountableTopology
      ({T : WeakDual ℝ (ContinuousForm I M k) |
        WeakDual.toStrongDual T ∈
          Metric.closedBall (0 : StrongDual ℝ (ContinuousForm I M k)) r}) := by
  let B : Set (WeakDual ℝ (ContinuousForm I M k)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (ContinuousForm I M k)) r
  have _ : CompactSpace B :=
    isCompact_iff_compactSpace.mp
      (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (ContinuousForm I M k)) r)
  let d : ℕ → ContinuousForm I M k := TopologicalSpace.denseSeq (ContinuousForm I M k)
  let Φ : B → (ℕ → ℝ) := fun T n ↦ (T : WeakDual ℝ (ContinuousForm I M k)) (d n)
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun n ↦ WeakDual.continuous_eval continuous_subtypeVal (d n)
  have hΦ_inj : Function.Injective Φ := by
    intro T₁ T₂ h
    refine Subtype.ext (DFunLike.ext' ?_)
    exact (map_continuous T₁.val).ext_on (TopologicalSpace.denseRange_denseSeq _)
      (map_continuous T₂.val) (Set.eqOn_range.mpr (funext fun n ↦ congrFun h n))
  exact (hΦ_cont.isClosedEmbedding hΦ_inj).isEmbedding.isInducing.secondCountableTopology

/-- Closed balls in `WeakDual ℝ (ContinuousForm I M k)` are sequentially compact. -/
theorem isSeqCompact_weakDual_closedBall (r : ℝ) :
    IsSeqCompact
      ({T : WeakDual ℝ (ContinuousForm I M k) |
        WeakDual.toStrongDual T ∈
          Metric.closedBall (0 : StrongDual ℝ (ContinuousForm I M k)) r}) :=
  WeakDual.isSeqCompact_closedBall ℝ (ContinuousForm I M k)
    (0 : StrongDual ℝ (ContinuousForm I M k)) r

/-- On any subset of a norm-closed ball in `WeakDual ℝ (ContinuousForm I M k)`, the weak-*
closure coincides with the sequential closure. -/
theorem mem_closure_weakDual_closedBall_iff_seq_limit {r : ℝ}
    {S : Set (WeakDual ℝ (ContinuousForm I M k))}
    (hS : S ⊆ {T : WeakDual ℝ (ContinuousForm I M k) |
      WeakDual.toStrongDual T ∈ Metric.closedBall (0 : StrongDual ℝ (ContinuousForm I M k)) r})
    {T : WeakDual ℝ (ContinuousForm I M k)} :
    T ∈ closure S ↔
      ∃ u : ℕ → WeakDual ℝ (ContinuousForm I M k),
        (∀ n, u n ∈ S) ∧ Filter.Tendsto u Filter.atTop (𝓝 T) := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · let B : Set (WeakDual ℝ (ContinuousForm I M k)) :=
      {T' : WeakDual ℝ (ContinuousForm I M k) |
        WeakDual.toStrongDual T' ∈ Metric.closedBall (0 : StrongDual ℝ (ContinuousForm I M k)) r}
    have hB_closed : IsClosed B :=
      WeakDual.isClosed_closedBall (0 : StrongDual ℝ (ContinuousForm I M k)) r
    have hTB : T ∈ B := closure_minimal hS hB_closed hT
    have _ : SecondCountableTopology B := secondCountableTopology_weakDual_closedBall r
    let S' : Set B := ((↑) : B → WeakDual ℝ (ContinuousForm I M k)) ⁻¹' S
    have hT' : (⟨T, hTB⟩ : B) ∈ closure S' := by
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_subtype, Filter.mem_comap] at hU
      obtain ⟨V, hVT, hVU⟩ := hU
      obtain ⟨y, hyV, hyS⟩ := mem_closure_iff_nhds.mp hT V hVT
      exact ⟨⟨y, hS hyS⟩, hVU hyV, hyS⟩
    obtain ⟨v, hvS, hvT⟩ := mem_closure_iff_seq_limit.mp hT'
    exact ⟨fun n ↦ (v n : WeakDual ℝ (ContinuousForm I M k)), hvS,
      (continuous_subtypeVal.tendsto ⟨T, hTB⟩).comp hvT⟩
  · rintro ⟨u, huS, huT⟩
    exact mem_closure_of_tendsto huT (Filter.Eventually.of_forall huS)

/-- On any norm-bounded subset of `WeakDual ℝ (ContinuousForm I M k)`, the weak-* closure
coincides with the sequential closure. -/
theorem mem_closure_of_isBounded_weakDual_iff_seq_limit
    {S : Set (WeakDual ℝ (ContinuousForm I M k))} (hS : Bornology.IsBounded S)
    {T : WeakDual ℝ (ContinuousForm I M k)} :
    T ∈ closure S ↔
      ∃ u : ℕ → WeakDual ℝ (ContinuousForm I M k),
        (∀ n, u n ∈ S) ∧ Filter.Tendsto u Filter.atTop (𝓝 T) := by
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ (ContinuousForm I M k))).mp
      (WeakDual.isBounded_toWeakDual_preimage_iff_isBounded.mpr hS)
  exact mem_closure_weakDual_closedBall_iff_seq_limit (r := r) (fun _ h ↦ hr h)

end WeakDualSequential

/-! ### Section 3: Smooth Stokes integration by parts, cycles, and nonzero exact forms -/

section WedgeOneForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private noncomputable def wedgeOneForms :
    (n : ℕ) → (Fin n → TauCeti.SmoothForm I M ℝ 1) → TauCeti.SmoothForm I M ℝ n
  | 0, _ => TauCeti.SmoothForm.ofFunction (ContMDiffMap.const 1)
  | n + 1, ψ =>
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q)
      (Nat.add_comm 1 n) (TauCeti.SmoothForm.wedge (ψ 0) (wedgeOneForms n fun i ↦ ψ i.succ))

private lemma mextDerivₗ_wedgeOneForms_eq_zero :
    ∀ (n : ℕ) (ψ : Fin n → TauCeti.SmoothForm I M ℝ 1),
      (∀ i : Fin n, TauCeti.mextDerivₗ I 1 (ψ i) = 0) →
      TauCeti.mextDerivₗ I n (wedgeOneForms n ψ) = 0
  | 0, _, _ => by
    apply Subtype.ext
    funext x
    rw [TauCeti.mextDerivₗ_apply, wedgeOneForms, TauCeti.SmoothForm.coe_ofFunction,
      Submodule.coe_zero, Pi.zero_apply, TauCeti.mextDeriv_ofFunction_apply_eq_zero_iff]
    exact mfderiv_const
  | n + 1, ψ, hψ => by
    have hih : TauCeti.mextDerivₗ I n (wedgeOneForms n fun i ↦ ψ i.succ) = 0 :=
      mextDerivₗ_wedgeOneForms_eq_zero n (fun i ↦ ψ i.succ) (fun i ↦ hψ i.succ)
    rw [wedgeOneForms, TauCeti.SmoothForm.mextDerivₗ_cast (Nat.add_comm 1 n),
      TauCeti.SmoothForm.mextDerivₗ_wedge, hψ 0, hih]
    simp only [LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, smul_zero,
      add_zero]

private lemma wedgeOneForms_eval_dual :
    ∀ (n : ℕ) (ψ : Fin n → TauCeti.SmoothForm I M ℝ 1) (x : M) (v : Fin n → TangentSpace I x),
      (∀ i j : Fin n, (ψ i).val x ![v j] = if i = j then 1 else 0) →
      (wedgeOneForms n ψ).val x v = 1
  | 0, _, x, v, _ => by
    rw [wedgeOneForms, TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply]
    rfl
  | n + 1, ψ, x, v, hv => by
    rw [wedgeOneForms, TauCeti.SmoothForm.cast_apply, TauCeti.SmoothForm.coe_wedge,
      TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply']
    have hv_cons : v = Matrix.vecCons (v 0) (fun j : Fin n ↦ v j.succ) := by
      ext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => rfl
    have hkill : ∀ j : Fin n, (ψ 0).val x ![v j.succ] = 0 := fun j ↦ by
      rw [hv 0 j.succ]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j)
    rw [hv_cons]
    have hpair := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      ((ψ 0).val x) ((wedgeOneForms n fun i ↦ ψ i.succ).val x) (v 0) (fun j ↦ v j.succ) hkill
    rw [hpair, ContinuousLinearMap.mul_apply', hv 0 0]
    simp only [↓reduceIte, one_mul]
    exact wedgeOneForms_eval_dual n (fun i ↦ ψ i.succ) x (fun j ↦ v j.succ) fun i j ↦ by
      rw [hv i.succ j.succ]
      simp [Fin.succ_inj]

end WedgeOneForms

section StokesAndCycles

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Representation of `continuousFormHodgePairing` on two smooth forms as
`TauCeti.integralTopForm` of their wedge product. -/
theorem continuousFormHodgePairing_ofSmoothForm_toH_eq_integralTopForm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] {m k l : ℕ} [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (β : TauCeti.SmoothForm I M ℝ k) (α : TauCeti.SmoothForm I M ℝ l) :
    continuousFormHodgePairing o hkl hlk (ContinuousForm.ofSmoothForm β) (TauCeti.toH o hlk α) =
      TauCeti.integralTopForm o
        ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hkl
          (TauCeti.SmoothForm.wedge β α)).val) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let Ω := LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hkl
    (TauCeti.SmoothForm.wedge β α)
  rw [continuousFormHodgePairing_ofSmoothForm_toH,
    integralTopForm_eq_integral_topFormRatio_manifoldMeasure o (Ω.isSmoothForm.of_le bot_le)]
  congr 1
  funext x
  dsimp only
  let _ := o.fact_finrank_tangentSpace x
  rw [topFormRatio_eq_topFormCoeff]
  symm
  refine ExteriorCalculus.topFormCoeff_eq_of_eq_mul_volumeForm (o.orientationAt x)
    (o.fact_finrank_tangentSpace x).out.symm (Ω.val x) _ fun v ↦ ?_
  have hcast : Ω.val x v = (TauCeti.SmoothForm.wedge β α).val x (v ∘ Fin.cast hkl) :=
    TauCeti.SmoothForm.cast_apply hkl (TauCeti.SmoothForm.wedge β α) x v
  rw [hcast, TauCeti.SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def,
    TauCeti.RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    ← ContinuousForm.ofSmoothForm_apply]
  have happ := ExteriorCalculus.apply_eq_topFormCoeff_mul_volumeForm (o.orientationAt x)
    (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
    (((ContinuousForm.ofSmoothForm β) x).wedge (α.val x)) (v ∘ Fin.cast hkl)
  exact happ

/-- Integration by parts for the exterior derivative on compact boundaryless oriented manifolds:
`∫_M dγ ∧ α = -(-1)^r ∫_M γ ∧ dα`. -/
theorem integralTopForm_mextDeriv_wedge_eq [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {m r l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hrl' : r + (l + 1) = m)
    (γ : TauCeti.SmoothForm I M ℝ r) (α : TauCeti.SmoothForm I M ℝ l) :
    TauCeti.integralTopForm o
        ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hrl
          (TauCeti.SmoothForm.wedge (TauCeti.mextDerivₗ I r γ) α)).val) =
      -((-1 : ℝ) ^ r) * TauCeti.integralTopForm o
        ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hrl'
          (TauCeti.SmoothForm.wedge γ (TauCeti.mextDerivₗ I l α))).val) := by
  obtain rfl : m = r + l + 1 := by omega
  let φ := TauCeti.SmoothForm.wedge γ α
  let A := LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hrl
    (TauCeti.SmoothForm.wedge (TauCeti.mextDerivₗ I r γ) α)
  let B := LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) hrl'
    (TauCeti.SmoothForm.wedge γ (TauCeti.mextDerivₗ I l α))
  have hleib : TauCeti.mextDerivₗ I (r + l) φ = A + (-1 : ℝ) ^ r • B :=
    TauCeti.SmoothForm.mextDerivₗ_wedge γ α
  have hint_zero : TauCeti.integralTopForm o (TauCeti.mextDerivₗ I (r + l) φ).val = 0 := by
    rw [TauCeti.mextDerivₗ_apply]
    exact TauCeti.integralTopForm_mextDeriv_eq_zero o (φ.isSmoothForm.of_le (by simp))
      (_root_.isClosed_tsupport _).isCompact
  have hint_sum : TauCeti.integralTopForm o (A + (-1 : ℝ) ^ r • B).val =
      TauCeti.integralTopForm o A.val + (-1 : ℝ) ^ r * TauCeti.integralTopForm o B.val := by
    rw [TauCeti.SmoothForm.add_toRoughForm,
      TauCeti.integralTopForm_add_of_compactSpace o (A.isSmoothForm.of_le bot_le)
        ((((-1 : ℝ) ^ r • B).isSmoothForm).of_le bot_le),
      Submodule.coe_smul, TauCeti.integralTopForm_smul]
  have hzero : TauCeti.integralTopForm o A.val +
      (-1 : ℝ) ^ r * TauCeti.integralTopForm o B.val = 0 := by
    rw [← hint_sum, ← hleib, hint_zero]
  linarith

/-- Smooth Stokes integration by parts expressed via `continuousFormHodgePairing` and the Hilbert
inner product `⟪hodgeStarL2 ..., toH ... (mextDerivₗ I l α)⟫`. -/
theorem continuousFormHodgePairing_mextDerivₗ_toH
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m r l : ℕ} [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hlr : l + (r + 1) = m)
    (hrl' : r + (l + 1) = m) (hlr' : (l + 1) + r = m)
    (γ : TauCeti.SmoothForm I M ℝ r) (α : TauCeti.SmoothForm I M ℝ l) :
    continuousFormHodgePairing o hrl hlr
        (ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ)) (TauCeti.toH o hlr α) =
      -((-1 : ℝ) ^ r) *
        ⟪hodgeStarL2 o hrl' hlr' (TauCeti.toH o hrl' γ),
          TauCeti.toH o hlr' (TauCeti.mextDerivₗ I l α)⟫ := by
  rw [continuousFormHodgePairing_ofSmoothForm_toH_eq_integralTopForm o hrl hlr,
    integralTopForm_mextDeriv_wedge_eq o hrl hrl',
    ← continuousFormHodgePairing_ofSmoothForm_toH_eq_integralTopForm o hrl' hlr' γ
      (TauCeti.mextDerivₗ I l α),
    continuousFormHodgePairing_apply, ContinuousForm.hodgeStar_ofSmoothForm,
    ContinuousForm.toHodgeL2_ofSmoothForm, hodgeStarL2_toH]

/-- Smooth Stokes integration by parts expressed symmetrically with `continuousFormHodgePairing`
on both sides. -/
theorem continuousFormHodgePairing_mextDerivₗ_toH_eq_pairing
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m r l : ℕ} [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hlr : l + (r + 1) = m)
    (hrl' : r + (l + 1) = m) (hlr' : (l + 1) + r = m)
    (γ : TauCeti.SmoothForm I M ℝ r) (α : TauCeti.SmoothForm I M ℝ l) :
    continuousFormHodgePairing o hrl hlr
        (ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ)) (TauCeti.toH o hlr α) =
      -((-1 : ℝ) ^ r) *
        continuousFormHodgePairing o hrl' hlr' (ContinuousForm.ofSmoothForm γ)
          (TauCeti.toH o hlr' (TauCeti.mextDerivₗ I l α)) := by
  rw [continuousFormHodgePairing_mextDerivₗ_toH o hrl hlr hrl' hlr' γ α,
    continuousFormHodgePairing_apply, ContinuousForm.hodgeStar_ofSmoothForm,
    ContinuousForm.toHodgeL2_ofSmoothForm, hodgeStarL2_toH]

/-- Smooth cycle equivalence: on a compact boundaryless oriented Riemannian manifold, a smooth
`l`-form `α` satisfies `∫_M dγ ∧ α = 0` for all smooth `r`-forms `γ` (`r + 1 + l = m`) if and
only if `dα = 0`. -/
theorem forall_mextDeriv_pairing_eq_zero_iff
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m r l : ℕ} [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hlr : l + (r + 1) = m) (α : TauCeti.SmoothForm I M ℝ l) :
    (∀ γ : TauCeti.SmoothForm I M ℝ r,
      continuousFormHodgePairing o hrl hlr
        (ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r γ)) (TauCeti.toH o hlr α) = 0) ↔
      TauCeti.mextDerivₗ I l α = 0 := by
  have hrl' : r + (l + 1) = m := by omega
  have hlr' : (l + 1) + r = m := by omega
  refine ⟨fun h ↦ ?_, fun h γ ↦ ?_⟩
  · have htest := h (TauCeti.SmoothForm.hodgeStar o hlr' (TauCeti.mextDerivₗ I l α))
    rw [continuousFormHodgePairing_mextDerivₗ_toH o hrl hlr hrl' hlr', hodgeStarL2_toH,
      TauCeti.SmoothForm.hodgeStar_hodgeStar, map_smul, inner_smul_left, TauCeti.inner_toH]
      at htest
    have hcoeff : -((-1 : ℝ) ^ r) * ((-1 : ℝ) ^ ((l + 1) * r)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num))
    have hnorm0 :
        TauCeti.hodgeInner o (TauCeti.mextDerivₗ I l α) (TauCeti.mextDerivₗ I l α) = 0 := by
      have hmul : (-((-1 : ℝ) ^ r) * ((-1 : ℝ) ^ ((l + 1) * r))) *
          TauCeti.hodgeInner o (TauCeti.mextDerivₗ I l α) (TauCeti.mextDerivₗ I l α) = 0 := by
        simpa [mul_assoc] using htest
      exact (mul_eq_zero.mp hmul).resolve_left hcoeff
    exact (TauCeti.hodgeInner_self_eq_zero_iff o hlr' (TauCeti.mextDerivₗ I l α)).mp hnorm0
  · rw [continuousFormHodgePairing_mextDerivₗ_toH o hrl hlr hrl' hlr' γ α, h, map_zero,
      inner_zero_right, mul_zero]

/-- In top degree `m` (`k = 0`, `0 + m = m`), every smooth `m`-form is closed unconditionally. -/
theorem mextDerivₗ_top_eq_zero {m : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (α : TauCeti.SmoothForm I M ℝ m) :
    TauCeti.mextDerivₗ I m α = 0 :=
  TauCeti.SmoothForm.eq_zero_of_finrank_lt
    (by rw [← o.card_eq, Fintype.card_fin]; exact Nat.lt_succ_self m)
    (TauCeti.mextDerivₗ I m α)

/-- On any nonempty Hausdorff smooth manifold of dimension at least `p + 1`, there exists a
smooth compactly supported `p`-form with nonzero exterior derivative. -/
theorem exists_mextDerivₗ_ne_zero_of_le [Nonempty M] [T2Space M] {p : ℕ}
    (hp : p + 1 ≤ Module.finrank ℝ E) :
    ∃ φ : TauCeti.SmoothForm I M ℝ p, TauCeti.mextDerivₗ I p φ ≠ 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let χ : SmoothBumpFunction I x₀ := Classical.arbitrary (SmoothBumpFunction I x₀)
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let ℓ : Fin (p + 1) → (E →L[ℝ] ℝ) := fun j ↦ (b.coord (Fin.castLE hp j)).toContinuousLinearMap
  have hg_sm (j : Fin (p + 1)) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ χ x * ℓ j (extChartAt I x₀ x)) := by
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x ↦ ℓ j (extChartAt I x₀ x)) (chartAt H x₀).source :=
      (ℓ j).contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
    simpa only [smul_eq_mul] using χ.contMDiff_smul hcomp
  let g : Fin (p + 1) → C^∞⟮I, M; ℝ⟯ := fun j ↦ ⟨_, hg_sm j⟩
  let η : Fin (p + 1) → TauCeti.SmoothForm I M ℝ 1 :=
    fun j ↦ TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction (g j))
  let v₀ : Fin (p + 1) → TangentSpace I x₀ := fun j ↦ b (Fin.castLE hp j)
  have hη_eval (i j : Fin (p + 1)) : (η i).val x₀ ![v₀ j] = if i = j then 1 else 0 := by
    dsimp only [η]
    rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction,
      TauCeti.mextDeriv_ofFunction_apply]
    have hev : (g i : M → ℝ) =ᶠ[𝓝 x₀] fun x ↦ ℓ i (extChartAt I x₀ x) :=
      χ.eventuallyEq_one.mono fun x hx ↦ by simp [g, hx]
    have hdg : HasMFDerivAt I 𝓘(ℝ, ℝ) (g i) x₀
        ((ℓ i).comp (ContinuousLinearMap.id ℝ E)) :=
      ((ℓ i).hasFDerivAt.hasMFDerivAt.comp x₀
        (TauCeti.hasMFDerivAt_extChartAt_self x₀)).congr_of_eventuallyEq hev
    have happ : mfderiv I 𝓘(ℝ, ℝ) (g i) x₀ (v₀ j) =
        b.coord (Fin.castLE hp i) (b (Fin.castLE hp j)) :=
      DFunLike.congr_fun hdg.mfderiv (v₀ j)
    rw [happ, Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  let α : TauCeti.SmoothForm I M ℝ p := wedgeOneForms p fun i ↦ η i.succ
  let φ : TauCeti.SmoothForm I M ℝ p := TauCeti.SmoothForm.funSMulₗ (g 0) α
  refine ⟨φ, fun h0 ↦ ?_⟩
  have hzero_at := congrArg (fun ω0 : TauCeti.SmoothForm I M ℝ (p + 1) ↦ ω0.val x₀ v₀) h0
  rw [Submodule.coe_zero, Pi.zero_apply] at hzero_at
  change _ = (0 : ℝ) at hzero_at
  have hd_α : TauCeti.mextDeriv α.val = 0 := by
    rw [← TauCeti.mextDerivₗ_apply I p α]
    have hα0 : TauCeti.mextDerivₗ I p α = 0 :=
      mextDerivₗ_wedgeOneForms_eq_zero p (fun i ↦ η i.succ) fun i ↦ by
        rw [← LinearMap.comp_apply (TauCeti.mextDerivₗ I 1) (TauCeti.mextDerivₗ I 0),
          TauCeti.mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply]
    rw [hα0, Submodule.coe_zero]
  have hleib : (TauCeti.mextDerivₗ I p φ).val x₀ v₀ =
      ((TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (g 0))).wedge α.val x₀
        (v₀ ∘ Fin.cast (show 0 + 1 + p = p + 1 by omega))) +
        (g 0 x₀) * (TauCeti.mextDeriv α.val x₀ v₀) := by
    rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_funSMulₗ]
    exact TauCeti.mextDeriv_fun_smul ((g 0).contMDiff.mdifferentiableAt (by simp))
      (α.mdifferentiableAt x₀) v₀
  rw [hd_α, Pi.zero_apply] at hleib
  change _ = _ + (g 0 x₀) * (0 : ℝ) at hleib
  rw [mul_zero, add_zero] at hleib
  have hv_cons : v₀ ∘ Fin.cast (show 0 + 1 + p = p + 1 by omega) =
      Matrix.vecCons (v₀ 0) (fun j : Fin p ↦ v₀ j.succ) ∘ Fin.cast (Nat.add_comm 1 p) := by
    funext ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k' => rfl
  have hkill : ∀ j : Fin p, (η 0).val x₀ ![v₀ j.succ] = 0 := fun j ↦ by
    rw [hη_eval 0 j.succ]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j)
  have hm0 : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (g 0)) x₀ = (η 0).val x₀ := by
    dsimp only [η]
    rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction]
  rw [hleib, hv_cons, TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply', hm0,
    ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall _ _ _ _ _ _ hkill,
    ContinuousLinearMap.mul_apply', hη_eval 0 0] at hzero_at
  simp only [↓reduceIte, one_mul] at hzero_at
  rw [wedgeOneForms_eval_dual p (fun i ↦ η i.succ) x₀ (fun j ↦ v₀ j.succ) fun i j ↦ by
    rw [hη_eval i.succ j.succ]
    simp [Fin.succ_inj]] at hzero_at
  exact one_ne_zero hzero_at

/-- On any nonempty Hausdorff oriented smooth `m`-manifold with `p + 1 + r = m`, there exists a
smooth `p`-form with nonzero exterior derivative. -/
theorem exists_mextDerivₗ_ne_zero [Nonempty M] [T2Space M] {m p r : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpr : p + 1 + r = m) :
    ∃ φ : TauCeti.SmoothForm I M ℝ p, TauCeti.mextDerivₗ I p φ ≠ 0 :=
  exists_mextDerivₗ_ne_zero_of_le
    (by rw [← o.card_eq, Fintype.card_fin]; omega)

end StokesAndCycles

end DifferentialForm

end
