module

public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import PaperLib.Analysis.Sobolev.TorusChannel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Planar Periodic Torus Descent, Sharp Poincaré–Wirtinger, and Ladyzhenskaya Inequalities

This module develops smooth fundamental-domain torus descent (`descendTorus`), sharp periodic
Poincaré–Wirtinger inequalities (`unitSobolevEnergy_zero_le_of_zeroMean`,
`unitSobolevEnergy_le_of_zeroMean`), the planar `L¹ → L²` Sobolev–Poincaré and `L¹`-Sobolev
inequalities (`setIntegral_sub_mean_sq_le_unitPeriodicBox_two`,
`setIntegral_sq_le_two_mul_sq_unitPeriodicBox_two`), and the planar periodic `L^{2m}`–`L²`–`H¹` and
`L⁶`–`L⁴`–`H¹` Ladyzhenskaya inequalities (`exists_unitLpNorm_two_mul_le_of_zeroMean`,
`exists_unitLpNorm_two_mul_le`, `exists_setIntegral_norm_pow_six_le_of_zeroMean`,
`exists_unitLpNorm_six_le_of_zeroMean`, `exists_unitLpNorm_six_le`).

## Main declarations

* `PeriodicBox.descendTorus`, `PeriodicBox.torusLift_descendTorus`,
  `PeriodicBox.descendTorus_coe`, `PeriodicBox.contDiff_torusLift_descendTorus`,
  `PeriodicBox.torusPartDeriv_descendTorus`, `PeriodicBox.integral_descendTorus`.
* `PeriodicBox.unitSobolevEnergy_zero_le_of_zeroMean`,
  `PeriodicBox.unitSobolevEnergy_le_of_zeroMean`,
  `PeriodicBox.setIntegral_sub_mean_sq_le_unitPeriodicBox_two`.
* `PeriodicBox.setIntegral_sq_le_two_mul_sq_unitPeriodicBox_two`,
  `PeriodicBox.exists_unitLpNorm_two_mul_le_of_zeroMean`,
  `PeriodicBox.exists_unitLpNorm_two_mul_le`,
  `PeriodicBox.exists_setIntegral_norm_pow_six_le_of_zeroMean`,
  `PeriodicBox.exists_unitLpNorm_six_le_of_zeroMean`,
  `PeriodicBox.exists_unitLpNorm_six_le`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### 1. Torus Bridge and Sharp Periodic Poincaré–Wirtinger Inequalities -/

section TorusBridge

variable {d : ℕ}

/-- Descend a `1`-periodic function `f : EuclideanSpace ℝ (Fin d) → ℝ` to `UnitAddTorus (Fin d)`
via the `(0, 1]^d` fundamental domain. -/
@[expose] def descendTorus (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : UnitAddTorus (Fin d)) : ℝ :=
  f (WithLp.toLp 2 fun j ↦ (AddCircle.equivIoc (1 : ℝ) 0 (z j)).val)

theorem descendTorus_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    descendTorus f =
      fun z ↦ f (WithLp.toLp 2 fun j ↦ (AddCircle.equivIoc (1 : ℝ) 0 (z j)).val) := rfl

@[simp, grind =]
theorem descendTorus_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : UnitAddTorus (Fin d)) :
    descendTorus f z = f (WithLp.toLp 2 fun j ↦ (AddCircle.equivIoc (1 : ℝ) 0 (z j)).val) := rfl

/-- Lifting `descendTorus f` back to `Fin d → ℝ` recovers `f` when `f` is spatially `1`-periodic. -/
theorem torusLift_descendTorus {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSpatiallyPeriodic 1 f)
    (y : Fin d → ℝ) :
    TauCeti.UnitAddTorus.torusLift (descendTorus f) y = f (WithLp.toLp 2 y) := by
  rw [TauCeti.UnitAddTorus.torusLift_apply, descendTorus_apply]
  have hm : ∀ j : Fin d, ∃ k : ℤ,
      (AddCircle.equivIoc (1 : ℝ) 0 (y j : UnitAddCircle)).val = y j + k := fun j ↦ by
    have hcoe : ((AddCircle.equivIoc (1 : ℝ) 0 (y j : UnitAddCircle)).val : UnitAddCircle) =
        (y j : UnitAddCircle) := by simp
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.1 hcoe
    have hk' : (k : ℝ) = (AddCircle.equivIoc (1 : ℝ) 0 (y j : UnitAddCircle)).val - y j := by
      simpa only [zsmul_eq_mul, mul_one] using hk
    exact ⟨k, by linarith⟩
  choose k hk using hm
  have heq : (WithLp.toLp 2 fun j ↦ (AddCircle.equivIoc (1 : ℝ) 0 (y j : UnitAddCircle)).val) =
      WithLp.toLp 2 y + ∑ j : Fin d, ((k j : ℝ) * 1) • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    have hcoord := coord_sum_smul_single (fun i ↦ (k i : ℝ) * 1) j
    change (AddCircle.equivIoc (1 : ℝ) 0 (y j : UnitAddCircle)).val =
      y j + (∑ i : Fin d, ((k i : ℝ) * 1) • EuclideanSpace.single i (1 : ℝ)) j
    rw [hcoord, mul_one]
    exact hk j
  rw [heq]
  exact hf.apply_add_sum_int (WithLp.toLp 2 y) k

/-- Evaluating `descendTorus f` on the quotient projection of `x ∈ ℝ^d` recovers `f x`. -/
theorem descendTorus_coe {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSpatiallyPeriodic 1 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    descendTorus f (fun j ↦ (x j : UnitAddCircle)) = f x := by
  simpa using torusLift_descendTorus hf (WithLp.ofLp x)

/-- Smoothness transfers from spatially `1`-periodic `f` to `torusLift (descendTorus f)`. -/
theorem contDiff_torusLift_descendTorus {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic 1 f) (hf_cd : ContDiff ℝ n f) :
    ContDiff ℝ n (TauCeti.UnitAddTorus.torusLift (descendTorus f)) := by
  rw [show TauCeti.UnitAddTorus.torusLift (descendTorus f) = fun y ↦ f (WithLp.toLp 2 y) from
    funext (torusLift_descendTorus hf_per)]
  exact hf_cd.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff

/-- Torus coordinate partial derivatives of `descendTorus f` match Euclidean `coordPartial j f`. -/
theorem torusPartDeriv_descendTorus {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic 1 f) (hf_cd : ContDiff ℝ 1 f) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.UnitAddTorus.torusPartDeriv (descendTorus f) j (fun i ↦ (x i : UnitAddCircle)) =
      coordPartial j f x := by
  have hdiff_lift : DifferentiableAt ℝ (TauCeti.UnitAddTorus.torusLift (descendTorus f))
      (WithLp.ofLp x) :=
    (contDiff_torusLift_descendTorus hf_per hf_cd).differentiable one_ne_zero _
  rw [TauCeti.UnitAddTorus.torusPartDeriv_coe_eq_fderiv hdiff_lift]
  have heq : TauCeti.UnitAddTorus.torusLift (descendTorus f) =
      f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm :=
    funext (torusLift_descendTorus hf_per)
  rw [heq, (EuclideanSpace.equiv (Fin d) ℝ).symm.comp_right_fderiv,
    ContinuousLinearMap.comp_apply]
  rfl

/-- Integral equivalence between `UnitAddTorus (Fin d)` and `unitPeriodicBox d` for spatially
`1`-periodic functions. -/
theorem integral_descendTorus {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic 1 f) :
    ∫ z : UnitAddTorus (Fin d), descendTorus f z = ∫ x in unitPeriodicBox d, f x := by
  have hL : ∫ z : UnitAddTorus (Fin d), descendTorus f z =
      ∫ x : Fin d → ℝ in {x | ∀ i, x i ∈ Set.Ioc 0 1},
        descendTorus f fun i ↦ (x i : UnitAddCircle) := by
    have h1 := UnitAddTorus.integral_preimage (descendTorus f) (0 : Fin d → ℝ)
    simp only [Pi.zero_apply, zero_add] at h1
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact h1
  rw [hL]
  have heq : (fun y : Fin d → ℝ ↦ descendTorus f fun i ↦ (y i : UnitAddCircle)) =
      fun y ↦ f (WithLp.toLp 2 y) := funext fun y ↦ by
    simpa [TauCeti.UnitAddTorus.torusLift_apply] using torusLift_descendTorus hf_per y
  simp_rw [heq]
  let S : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1}
  let Q : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ i, y i ∈ Set.Icc 0 1}
  have hSQ : S =ᵐ[volume] Q := by
    have h' : Set.univ.pi (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) =ᵐ[Measure.pi fun _ ↦ volume]
        Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) :=
      Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
        (f := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ (1 : ℝ))
    have hS : S = Set.univ.pi (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) := by ext y; simp [S]
    have hQ : Q = Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
      ext y; simp [Q, Pi.le_def, forall_and]
    rw [hS, hQ]
    exact h'
  have hpi : ∫ y : Fin d → ℝ in S, f (WithLp.toLp 2 y) =
      ∫ y : Fin d → ℝ in Q, f (WithLp.toLp 2 y) := setIntegral_congr_set hSQ
  rw [hpi]
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e ⁻¹' Q = unitPeriodicBox d := by ext x; rfl
  have hint := (hmp.setIntegral_preimage_emb e.measurableEmbedding (fun y ↦ f (WithLp.toLp 2 y))
    Q).symm
  rw [hpre] at hint
  simpa only [Function.comp_def, e, MeasurableEquiv.toLp_symm_apply, WithLp.toLp_ofLp] using hint

/-- Sharp periodic Poincaré–Wirtinger inequality on `unitPeriodicBox d`: for a `C¹` spatially
`1`-periodic field `u : ℝ^d → ℝ^m` with zero spatial mean on `unitPeriodicBox d`,
`unitSobolevEnergy 0 u ≤ (1 / (2 * π) ^ 2) * unitSobolevEnergy 1 u`. -/
theorem unitSobolevEnergy_zero_le_of_zeroMean {m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu_zm : IsPeriodicZeroMean 1 u) (hu_cd : ContDiff ℝ 1 u) :
    unitSobolevEnergy 0 u ≤ (1 / (2 * Real.pi) ^ 2) * unitSobolevEnergy 1 u := by
  have hint_u : IntegrableOn u (unitPeriodicBox d) volume :=
    hu_cd.continuous.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)
  have hcomp_zm : ∀ i : Fin m, IsPeriodicZeroMean 1 (fun x ↦ u x i) := fun i ↦
    hu_zm.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i) hint_u
  have hcomp_cd : ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ u x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd
  have hcomp_le : ∀ i : Fin m,
      ∫ x in unitPeriodicBox d, (u x i) ^ 2 ≤
        (1 / (2 * Real.pi) ^ 2) *
          ∫ x in unitPeriodicBox d, ∑ j : Fin d, (coordPartial j (fun y ↦ u y i) x) ^ 2 := by
    intro i
    let fi : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x i
    let gi := descendTorus fi
    have hgi_cd := contDiff_torusLift_descendTorus (hcomp_zm i).1 (hcomp_cd i)
    have hpw := TauCeti.UnitAddTorus.integral_sub_integral_sq_le_sum_torusPartDeriv_sq hgi_cd
    have hmean : ∫ y : UnitAddTorus (Fin d), gi y = 0 := by
      rw [integral_descendTorus (hcomp_zm i).1, ← periodicBox_one d, (hcomp_zm i).2]
    have hL : ∫ x : UnitAddTorus (Fin d), (gi x - ∫ y, gi y) ^ 2 =
        ∫ x in unitPeriodicBox d, (fi x) ^ 2 := by
      rw [hmean]
      simp_rw [sub_zero]
      have hper_sq : IsSpatiallyPeriodic 1 fun x ↦ fi x ^ 2 :=
        ((hcomp_zm i).1).comp (fun t ↦ t ^ 2)
      have heq : (fun z ↦ gi z ^ 2) = descendTorus (fun x ↦ fi x ^ 2) := by
        ext z; simp [gi, descendTorus_apply]
      rw [heq, integral_descendTorus hper_sq]
    have hR : ∫ x : UnitAddTorus (Fin d),
        ∑ j : Fin d, TauCeti.UnitAddTorus.torusPartDeriv gi j x ^ 2 =
        ∫ x in unitPeriodicBox d, ∑ j : Fin d, coordPartial j fi x ^ 2 := by
      have hper_sum : IsSpatiallyPeriodic 1 fun x ↦ ∑ j : Fin d, coordPartial j fi x ^ 2 := by
        intro x k
        exact Finset.sum_congr rfl fun j _ ↦ by rw [((hcomp_zm i).1.coordPartial j) x k]
      have heq : (fun z ↦ ∑ j : Fin d, TauCeti.UnitAddTorus.torusPartDeriv gi j z ^ 2) =
          descendTorus (fun x ↦ ∑ j : Fin d, coordPartial j fi x ^ 2) := by
        ext z
        obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        change ∑ j : Fin d, TauCeti.UnitAddTorus.torusPartDeriv gi j
            (fun l ↦ ((WithLp.toLp 2 y) l : UnitAddCircle)) ^ 2 =
          descendTorus (fun x ↦ ∑ j : Fin d, coordPartial j fi x ^ 2)
            (fun l ↦ ((WithLp.toLp 2 y) l : UnitAddCircle))
        rw [descendTorus_coe hper_sum (WithLp.toLp 2 y)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [torusPartDeriv_descendTorus (hcomp_zm i).1 (hcomp_cd i) j (WithLp.toLp 2 y)]
      rw [heq, integral_descendTorus hper_sum]
    rw [hL, hR] at hpw
    exact hpw
  have hLHS : unitSobolevEnergy 0 u = ∑ i : Fin m, ∫ x in unitPeriodicBox d, (u x i) ^ 2 := by
    rw [unitSobolevEnergy_zero]
    have hpt : ∀ x, ‖u x‖ ^ 2 = ∑ i : Fin m, (u x i) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    exact integral_finsetSum Finset.univ fun i _ ↦
      ((hcomp_cd i).continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d)
  have hRHS : unitSobolevEnergy 1 u =
      ∑ i : Fin m, ∫ x in unitPeriodicBox d, ∑ j : Fin d,
        (coordPartial j (fun y ↦ u y i) x) ^ 2 := by
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    have hpt : ∀ x, iteratedGradHSNormSq 1 u x =
        ∑ i : Fin m, ∑ j : Fin d, (coordPartial j (fun y ↦ u y i) x) ^ 2 := fun x ↦ by
      rw [iteratedGradHSNormSq_one, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs,
        coordPartial_euclidean_apply (hu_cd.differentiable one_ne_zero x) j i]
    simp_rw [hpt]
    refine integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((hcomp_cd i).coordPartial (m := 0) le_rfl j).continuous.pow 2).continuousOn
      |>.integrableOn_compact (isCompact_unitPeriodicBox d)
  rw [hLHS, hRHS, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hcomp_le i

private lemma unitSobolevEnergy_eq_sum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ n u) :
    unitSobolevEnergy n u =
      ∑ α : Fin n → Fin d, unitSobolevEnergy 0 (multiPartialDeriv α u) := by
  simp_rw [unitSobolevEnergy_zero, unitSobolevEnergy_def, periodicSobolevEnergy_def,
    periodicBox_one, iteratedGradHSNormSq_def]
  refine integral_finsetSum Finset.univ fun α _ ↦ ?_
  have hcd : ContDiff ℝ 0 (multiPartialDeriv α u) := by
    have h' : ContDiff ℝ ((0 : WithTop ℕ∞) + n) u := by simpa using hu
    exact h'.boxMultiPartialDeriv α
  exact (hcd.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)

private lemma unitSobolevEnergy_succ_eq_sum_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    unitSobolevEnergy (n + 1) u =
      ∑ α : Fin n → Fin d, unitSobolevEnergy 1 (multiPartialDeriv α u) := by
  simp_rw [unitSobolevEnergy_def, periodicSobolevEnergy_def]
  conv_lhs => enter [2, x]; rw [iteratedGradHSNormSq_succ_left]
  refine integral_finsetSum Finset.univ fun α _ ↦ ?_
  have hcd : ContDiff ℝ 1 (multiPartialDeriv α u) := by
    have h' : ContDiff ℝ ((1 : WithTop ℕ∞) + n) u := by
      have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
      exact hcast ▸ hu
    exact h'.boxMultiPartialDeriv α
  exact hcd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
    (isCompact_periodicBox d 1)

/-- Higher-order sharp periodic Poincaré–Wirtinger inequality on `unitPeriodicBox d`: for `r ≤ K`
and any `C^K` spatially `1`-periodic field `u` with zero spatial mean on `unitPeriodicBox d`,
`unitSobolevEnergy r u ≤ (1 / (2 * π) ^ 2) ^ (K - r) * unitSobolevEnergy K u`. -/
theorem unitSobolevEnergy_le_of_zeroMean {m r K : ℕ} (hrK : r ≤ K)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu_zm : IsPeriodicZeroMean 1 u) (hu_cd : ContDiff ℝ K u) :
    unitSobolevEnergy r u ≤
      (1 / (2 * Real.pi) ^ 2) ^ (K - r) * unitSobolevEnergy K u := by
  have hstep : ∀ j < K,
      unitSobolevEnergy j u ≤ (1 / (2 * Real.pi) ^ 2) * unitSobolevEnergy (j + 1) u := by
    intro j hj
    have hj1 : ContDiff ℝ (j + 1 : ℕ) u := hu_cd.of_le (Nat.cast_le.mpr hj)
    have hj0 : ContDiff ℝ j u := hu_cd.of_le (Nat.cast_le.mpr hj.le)
    rw [unitSobolevEnergy_eq_sum_zero j hj0, unitSobolevEnergy_succ_eq_sum_one j hj1,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have hα_cd : ContDiff ℝ 1 (multiPartialDeriv α u) := by
      have h' : ContDiff ℝ ((1 : WithTop ℕ∞) + j) u := by
        have hcast : ((j + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + j := by norm_cast; omega
        exact hcast ▸ hj1
      exact h'.boxMultiPartialDeriv α
    have hα_zm : IsPeriodicZeroMean 1 (multiPartialDeriv α u) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simpa using hu_zm
      · exact isPeriodicZeroMean_multiPartialDeriv zero_lt_one hj_pos α hu_zm.1 hj0
    exact unitSobolevEnergy_zero_le_of_zeroMean hα_zm hα_cd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrK
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ n ih =>
    have hn : unitSobolevEnergy r u ≤
        (1 / (2 * Real.pi) ^ 2) ^ n * unitSobolevEnergy (r + n) u :=
      ih (Nat.le_add_right r _) (hu_cd.of_le (Nat.cast_le.mpr (by omega)))
        (fun j hj ↦ hstep j (by omega))
    have htop := hstep (r + n) (by omega)
    calc unitSobolevEnergy r u
        ≤ (1 / (2 * Real.pi) ^ 2) ^ n * unitSobolevEnergy (r + n) u := hn
      _ ≤ (1 / (2 * Real.pi) ^ 2) ^ n *
            ((1 / (2 * Real.pi) ^ 2) * unitSobolevEnergy (r + n + 1) u) :=
          mul_le_mul_of_nonneg_left htop (by positivity)
      _ = (1 / (2 * Real.pi) ^ 2) ^ (n + 1) * unitSobolevEnergy (r + (n + 1)) u := by
          rw [pow_succ, Nat.add_assoc]; ring

/-- Planar `L¹ → L²` Sobolev–Poincaré inequality on `unitPeriodicBox 2`: for `C¹` spatially
`1`-periodic `φ : ℝ² → ℝ`, `∫ (φ - ∫ φ)² ≤ (∫ (|∂₀ φ| + |∂₁ φ|))²`. -/
theorem setIntegral_sub_mean_sq_le_unitPeriodicBox_two
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_per : IsSpatiallyPeriodic 1 φ)
    (hφ_cd : ContDiff ℝ 1 φ) :
    ∫ x in unitPeriodicBox 2, (φ x - ∫ y in unitPeriodicBox 2, φ y) ^ 2 ≤
      (∫ x in unitPeriodicBox 2, ∑ j : Fin 2, |coordPartial j φ x|) ^ 2 := by
  let g := descendTorus φ
  have hg_cd := contDiff_torusLift_descendTorus hφ_per hφ_cd
  have hsp :=
    TauCeti.UnitAddTorus.integral_sub_integral_sq_le_sq_integral_sum_abs_torusPartDeriv_two hg_cd
  have hmean : ∫ y : UnitAddTorus (Fin 2), g y = ∫ y in unitPeriodicBox 2, φ y :=
    integral_descendTorus hφ_per
  have hL : ∫ x : UnitAddTorus (Fin 2), (g x - ∫ y : UnitAddTorus (Fin 2), g y) ^ 2 =
      ∫ x in unitPeriodicBox 2, (φ x - ∫ y in unitPeriodicBox 2, φ y) ^ 2 := by
    rw [hmean]
    have hper' : IsSpatiallyPeriodic 1 fun x ↦ (φ x - ∫ y in unitPeriodicBox 2, φ y) ^ 2 :=
      (hφ_per.sub (isSpatiallyPeriodic_const 1 _)).comp (fun t ↦ t ^ 2)
    have heq : (fun z ↦ (g z - ∫ y in unitPeriodicBox 2, φ y) ^ 2) =
        descendTorus (fun x ↦ (φ x - ∫ y in unitPeriodicBox 2, φ y) ^ 2) := by
      ext z; simp [g, descendTorus_apply]
    rw [heq, integral_descendTorus hper']
  have hR : ∫ x : UnitAddTorus (Fin 2),
      (|TauCeti.UnitAddTorus.torusPartDeriv g 0 x| + |TauCeti.UnitAddTorus.torusPartDeriv g 1 x|) =
      ∫ x in unitPeriodicBox 2, ∑ j : Fin 2, |coordPartial j φ x| := by
    have hper' : IsSpatiallyPeriodic 1 fun x ↦ ∑ j : Fin 2, |coordPartial j φ x| := fun x k ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [(hφ_per.coordPartial j) x k]
    have heq : (fun z ↦ |TauCeti.UnitAddTorus.torusPartDeriv g 0 z| +
        |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|) =
        descendTorus (fun x ↦ ∑ j : Fin 2, |coordPartial j φ x|) := by
      ext z
      obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      change |TauCeti.UnitAddTorus.torusPartDeriv g 0
          (fun l ↦ ((WithLp.toLp 2 y) l : UnitAddCircle))| +
        |TauCeti.UnitAddTorus.torusPartDeriv g 1
          (fun l ↦ ((WithLp.toLp 2 y) l : UnitAddCircle))| =
        descendTorus (fun x ↦ ∑ j : Fin 2, |coordPartial j φ x|)
          (fun l ↦ ((WithLp.toLp 2 y) l : UnitAddCircle))
      rw [descendTorus_coe hper' (WithLp.toLp 2 y), Fin.sum_univ_two,
        torusPartDeriv_descendTorus hφ_per hφ_cd 0 (WithLp.toLp 2 y),
        torusPartDeriv_descendTorus hφ_per hφ_cd 1 (WithLp.toLp 2 y)]
    rw [heq, integral_descendTorus hper']
  rw [hL, hR] at hsp
  exact hsp

end TorusBridge

/-! ### 2. Planar Periodic `L¹`-Sobolev Inequality and Ladyzhenskaya Ladder -/

section PlanarLadyzhenskaya

private lemma integrableOn_box {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    IntegrableOn f (unitPeriodicBox d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)

private lemma sq_setIntegral_mul_le_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {K : Set E} (hK : IsCompact K)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in K, f x * g x) ^ 2 ≤ (∫ x in K, f x ^ 2) * (∫ x in K, g x ^ 2) := by
  have hf2 : IntegrableOn (fun x ↦ f x ^ 2) K volume :=
    (hf.pow 2).continuousOn.integrableOn_compact hK
  have hg2 : IntegrableOn (fun x ↦ g x ^ 2) K volume :=
    (hg.pow 2).continuousOn.integrableOn_compact hK
  have hfg : IntegrableOn (fun x ↦ f x * g x) K volume :=
    (hf.mul hg).continuousOn.integrableOn_compact hK
  set A := ∫ x in K, f x ^ 2; set B := ∫ x in K, f x * g x; set C := ∫ x in K, g x ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have h1 : 0 ≤ ∫ x in K, ((t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2) :=
      integral_nonneg fun x ↦ by
        rw [show (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 = (t * f x + g x) ^ 2 by ring]
        exact sq_nonneg _
    have h12 : IntegrableOn (fun x ↦ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) K volume :=
      (hf2.const_mul _).add (hfg.const_mul _)
    rw [integral_add h12 hg2, integral_add (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add, show 2 * (-(C + 1) / (2 * B)) * B + C = -1 by field_simp; ring]
        at h
      linarith
    simp [hA0, hB0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-B / A)
    rw [show (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A by field_simp; ring,
      le_div_iff₀ hA_pos] at h
    linarith

private lemma rpow_add_le_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    cases le_total a b <;> linarith [le_max_left a b, le_max_right a b]
  refine ((Real.rpow_le_rpow (by positivity) hmax hp).trans_eq
    (Real.mul_rpow zero_le_two (le_max_of_le_left ha))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
  · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

private lemma rpow_add_subadditive {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  · by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0, Real.zero_rpow hθ_pos.ne']
    · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      have hdiv : ∀ c : ℝ, 0 ≤ c → c ≤ a + b → c / (a + b) ≤ (c / (a + b)) ^ θ := fun c hc hle ↦ by
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · simp [Real.zero_rpow hθ_pos.ne']
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hc_pos hpos)
            (div_le_one_of_le₀ hle hpos.le) hθ1
      have h1 : (1 : ℝ) ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
        calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp
          _ ≤ _ := add_le_add (hdiv a ha (by linarith)) (hdiv b hb (by linarith))
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le θ)
      rwa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha hpos.le) hpos.le,
        ← Real.mul_rpow (div_nonneg hb hpos.le) hpos.le,
        div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul

/-- Planar periodic `L¹`-Sobolev inequality on `unitPeriodicBox 2`: for any `C¹` spatially
`1`-periodic function `φ : ℝ² → ℝ`,
`∫_{V_2} φ² ≤ 2 (∫_{V_2} |φ| + ∫_{V_2} |∇φ|_{HS})²`. -/
theorem setIntegral_sq_le_two_mul_sq_unitPeriodicBox_two
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_per : IsSpatiallyPeriodic 1 φ)
    (hφ_cd : ContDiff ℝ 1 φ) :
    ∫ x in unitPeriodicBox 2, φ x ^ 2 ≤
      2 * ((∫ x in unitPeriodicBox 2, |φ x|) +
        ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x) ^ 2 := by
  set μ : ℝ := ∫ y in unitPeriodicBox 2, φ y
  have hφ_int : IntegrableOn φ (unitPeriodicBox 2) volume := integrableOn_box hφ_cd.continuous
  have hφ2_int : IntegrableOn (fun x ↦ φ x ^ 2) (unitPeriodicBox 2) volume :=
    integrableOn_box (hφ_cd.continuous.pow 2)
  have hvar : ∫ x in unitPeriodicBox 2, (φ x - μ) ^ 2 =
      (∫ x in unitPeriodicBox 2, φ x ^ 2) - μ ^ 2 := by
    have hexp : ∀ x, (φ x - μ) ^ 2 = (φ x ^ 2 - (2 * μ) * φ x) + μ ^ 2 := fun _ ↦ by ring
    have hsub : IntegrableOn (fun x ↦ φ x ^ 2 - (2 * μ) * φ x) (unitPeriodicBox 2) volume :=
      Integrable.sub hφ2_int (hφ_int.const_mul (2 * μ))
    simp_rw [hexp]
    rw [integral_add hsub (integrableOn_const (by simp)),
      integral_sub hφ2_int (hφ_int.const_mul (2 * μ)),
      integral_const_mul, setIntegral_const, volume_unitPeriodicBox 2, one_smul]
    ring
  have hμ_le : μ ^ 2 ≤ (∫ x in unitPeriodicBox 2, |φ x|) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg μ)
      (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm φ) 2
  have hgrad_pt : ∀ x, ∑ j : Fin 2, |coordPartial j φ x| ≤
      Real.sqrt 2 * iteratedGradHSNorm 1 φ x := fun x ↦ by
    rw [Fin.sum_univ_two, iteratedGradHSNorm_def, iteratedGradHSNormSq_one, Fin.sum_univ_two]
    simp_rw [Real.norm_eq_abs]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |coordPartial 0 φ x| + |coordPartial 1 φ x|),
      ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (|coordPartial 0 φ x| - |coordPartial 1 φ x|)])
  have hgrad_int_le : ∫ x in unitPeriodicBox 2, ∑ j : Fin 2, |coordPartial j φ x| ≤
      Real.sqrt 2 * ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦
      integrableOn_box ((hφ_cd.coordPartial (m := 0) le_rfl j).continuous.abs))
      ((integrableOn_box hφ_cd.continuous_iteratedGradHSNorm).const_mul _) hgrad_pt
  have hgrad_sq : (∫ x in unitPeriodicBox 2, ∑ j : Fin 2, |coordPartial j φ x|) ^ 2 ≤
      2 * (∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x) ^ 2 := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      hgrad_int_le 2
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at h1
  have hsp := setIntegral_sub_mean_sq_le_unitPeriodicBox_two hφ_per hφ_cd
  have hA_nn : 0 ≤ ∫ x in unitPeriodicBox 2, |φ x| := integral_nonneg fun _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x :=
    integral_nonneg fun _ ↦ iteratedGradHSNorm_nonneg 1 φ _
  linarith [mul_nonneg hA_nn hB_nn, sq_nonneg (∫ x in unitPeriodicBox 2, |φ x|)]

private lemma regularizedAmp_props {k : ℕ} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u) {ε r : ℝ} (hε : 0 < ε)
    (hr : 1 ≤ r) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖u x‖ ^ 2 + ε ^ 2) ^ (r / 2)
    IsSpatiallyPeriodic 1 φ ∧ ContDiff ℝ 1 φ ∧
      ∀ x, iteratedGradHSNorm 1 φ x ≤
        r * (‖u x‖ ^ 2 + ε ^ 2) ^ ((r - 1) / 2) * iteratedGradHSNorm 1 u x := by
  intro φ
  have hr0 : 0 ≤ r := by linarith
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪u x, u x⟫_ℝ + ε ^ 2
  have hs_eq : ∀ x, s x = ‖u x‖ ^ 2 + ε ^ 2 := fun x ↦ by simp [s]
  have hφ_eq : φ = fun x ↦ s x ^ (r / 2) := funext fun x ↦ by simp [φ, hs_eq]
  have hs_pos : ∀ x, 0 < s x := fun x ↦ by rw [hs_eq]; positivity
  have hs_cd : ContDiff ℝ 1 s := (hu_cd.inner ℝ hu_cd).add contDiff_const
  refine ⟨((hu_per.norm.comp (fun t ↦ t ^ 2)).add (isSpatiallyPeriodic_const 1 (ε ^ 2))).comp
    (fun t ↦ t ^ (r / 2)),
    by rw [hφ_eq]; exact hs_cd.rpow_const_of_ne fun x ↦ (hs_pos x).ne', fun x ↦ ?_⟩
  have hpart : ∀ j : Fin 2, |coordPartial j φ x| ≤
      r * (‖u x‖ ^ 2 + ε ^ 2) ^ ((r - 1) / 2) * ‖coordPartial j u x‖ := fun j ↦ by
    have hu_diff := hu_cd.differentiable one_ne_zero x
    have hfd_φ : HasFDerivAt φ (((r / 2) * s x ^ (r / 2 - 1)) • fderiv ℝ s x) x := by
      rw [hφ_eq]; exact (hs_cd.differentiable one_ne_zero x).hasFDerivAt.rpow_const
        (Or.inl (hs_pos x).ne')
    have hcp_s : coordPartial j s x = 2 * ⟪u x, coordPartial j u x⟫_ℝ := by
      have h1 := coordPartial_add (hu_diff.inner ℝ hu_diff) (differentiableAt_const (ε ^ 2)) j
      change coordPartial j s x = _ at h1
      rw [h1, coordPartial_const, Pi.zero_apply, add_zero, coordPartial_inner hu_diff hu_diff j,
        real_inner_comm (coordPartial j u x) (u x)]; ring
    have hcp_φ : coordPartial j φ x = r * s x ^ (r / 2 - 1) * ⟪u x, coordPartial j u x⟫_ℝ := by
      rw [coordPartial_apply, hfd_φ.fderiv, smul_apply, smul_eq_mul, ← coordPartial_apply, hcp_s]
      ring
    have hnorm_le : ‖u x‖ ≤ s x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (sq_nonneg _) (by rw [hs_eq]; linarith [sq_pos_of_pos hε])
        (by positivity)
    have hcoef_nn : 0 ≤ r * s x ^ (r / 2 - 1) := mul_nonneg hr0 (Real.rpow_nonneg (hs_pos x).le _)
    rw [hcp_φ, abs_mul, abs_mul, abs_of_nonneg hr0,
      abs_of_nonneg (Real.rpow_nonneg (hs_pos x).le _)]
    calc r * s x ^ (r / 2 - 1) * |⟪u x, coordPartial j u x⟫_ℝ|
        ≤ r * s x ^ (r / 2 - 1) * (s x ^ (1 / 2 : ℝ) * ‖coordPartial j u x‖) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))) hcoef_nn
      _ = r * (‖u x‖ ^ 2 + ε ^ 2) ^ ((r - 1) / 2) * ‖coordPartial j u x‖ := by
          rw [← mul_assoc, mul_assoc r, ← Real.rpow_add (hs_pos x),
            show r / 2 - 1 + 1 / 2 = (r - 1) / 2 by ring, hs_eq]
  set A : ℝ := r * (‖u x‖ ^ 2 + ε ^ 2) ^ ((r - 1) / 2)
  have hA_nn : 0 ≤ A := mul_nonneg hr0 (Real.rpow_nonneg (by positivity) _)
  have hsq : iteratedGradHSNormSq 1 φ x ≤ A ^ 2 * iteratedGradHSNormSq 1 u x := by
    rw [iteratedGradHSNormSq_one, iteratedGradHSNormSq_one, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [Real.norm_eq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hpart j) 2
  rw [iteratedGradHSNorm_def, iteratedGradHSNorm_def, ← Real.sqrt_sq hA_nn,
    ← Real.sqrt_mul (sq_nonneg A)]
  exact Real.sqrt_le_sqrt hsq

private lemma eq_zero_on_unitPeriodicBox_of_setIntegral_rpow_eq_zero {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {u : EuclideanSpace ℝ (Fin d) → E} (hc : Continuous u) {p : ℝ}
    (hp : 0 < p) (h0 : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p = 0) :
    ∀ x ∈ unitPeriodicBox d, u x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (u x)) p)
    (integrableOn_box (hc.norm.rpow_const fun _ ↦ Or.inr hp.le))).mp h0
  intro x hx; by_contra hux
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (hc.norm.rpow_const fun _ ↦ Or.inr hp.le)) x
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hux) p)
  let δ : ℝ := min (r / (2 * Real.sqrt (d : ℝ) + 1)) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  let I : Fin d → Set ℝ := fun j ↦ Set.Icc (if x j ≤ 1 / 2 then x j else x j - δ)
    (if x j ≤ 1 / 2 then x j + δ else x j)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, y j ∈ I j}
  have hS_sub_box : S ⊆ unitPeriodicBox d := fun y hy j ↦ by
    have hxj := hx j; have hyj := hy j; simp only [I, Set.mem_Icc] at hxj hyj ⊢
    split_ifs at hyj <;> constructor <;>
      linarith [min_le_right (r / (2 * Real.sqrt (d : ℝ) + 1)) (1 / 2)]
  have hS_sub_U : ∀ y ∈ S, 0 < ‖u y‖ ^ p := fun y hy ↦ hr_sub (Metric.mem_ball.mpr (by
    have hsq : ‖y - x‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖(y - x) j‖ ^ 2
          ≤ ∑ _j : Fin d, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hyj := hy j; simp only [I, Set.mem_Icc] at hyj
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by split_ifs at hyj <;> exact abs_le.mpr ⟨by linarith, by linarith⟩) 2
        _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
    have hnorm : ‖y - x‖ ≤ Real.sqrt (d : ℝ) * δ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hδ_pos.le,
        ← Real.sqrt_mul (Nat.cast_nonneg d)]
      exact Real.sqrt_le_sqrt hsq
    calc ‖y - x‖ ≤ Real.sqrt (d : ℝ) * (r / (2 * Real.sqrt (d : ℝ) + 1)) :=
          hnorm.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _))
      _ < r := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg (d : ℝ)]))
  have hS_vol : volume S = ENNReal.ofReal (δ ^ d) := by
    have hpre : S = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.univ.pi I := by
      ext z; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi,
      Finset.prod_congr rfl fun j _ ↦ show volume (I j) = ENNReal.ofReal δ by
        dsimp only [I]; rw [Real.volume_Icc]; congr 1; split_ifs <;> ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hδ_pos.le]
  have hS_null : volume S = 0 := by
    have hzero : (volume.restrict (unitPeriodicBox d)) {y | ‖u y‖ ^ p ≠ 0} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply' (measurableSet_unitPeriodicBox d)] at hzero
    exact measure_mono_null (fun y hy ↦ Set.mem_inter (hS_sub_U y hy).ne' (hS_sub_box hy)) hzero
  rw [hS_null] at hS_vol
  exact (ENNReal.ofReal_pos.mpr (pow_pos hδ_pos d)).ne' hS_vol.symm

/-- Zero-mean planar periodic `L^{2m}`–`L²`–`H¹` Ladyzhenskaya ladder (`m ≥ 1`):
`‖u‖_{L^{2m}(V_2)} ≤ C_m * H_1(u)^{(m - 1) / (2m)} * H_0(u)^{1 / (2m)}`. -/
theorem exists_unitLpNorm_two_mul_le_of_zeroMean {k m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 1 u →
        unitLpNorm (2 * (m : ℝ)) u ≤
          C * unitSobolevEnergy 1 u ^ (((m : ℝ) - 1) / (2 * m)) *
            unitSobolevEnergy 0 u ^ (1 / (2 * (m : ℝ))) := by
  have hint_ladder : ∀ n : ℕ, 1 ≤ n →
      ∃ A > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
        IsPeriodicZeroMean 1 u → ContDiff ℝ 1 u →
          ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * n) ≤
            A * unitSobolevEnergy 1 u ^ (n - 1) * unitSobolevEnergy 0 u := by
    intro n hn; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero => exact ⟨1, zero_lt_one, fun u _ _ ↦ by simp [unitSobolevEnergy_zero]⟩
    | succ j ih =>
      obtain ⟨A, hA_pos, hA⟩ := ih (Nat.le_add_right 1 j)
      set n' : ℕ := 1 + j
      have hn'_pos : 1 ≤ n' := Nat.le_add_right 1 j
      let B : ℝ := (2 : ℝ) ^ n' * (A + (1 / (2 * Real.pi) ^ 2) ^ (n' - 1))
      have hB_pos : 0 < B := by positivity
      let A' : ℝ := 2 * (Real.sqrt B * Real.sqrt (2 / (2 * Real.pi) ^ 2) +
        (n' + 1 : ℝ) * Real.sqrt B) ^ 2
      refine ⟨A', by positivity, fun u hu_zm hu_cd ↦ ?_⟩
      have hH0_nn := unitSobolevEnergy_nonneg 0 u
      have hH1_nn := unitSobolevEnergy_nonneg 1 u
      rcases eq_or_lt_of_le hH0_nn with hH0_zero | hH0_pos
      · have hu0 := eq_zero_on_unitPeriodicBox_of_setIntegral_rpow_eq_zero hu_cd.continuous
          zero_lt_two (by simpa [unitSobolevEnergy_zero, Real.rpow_two] using hH0_zero.symm)
        rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [hu0 x hx, norm_zero, zero_pow (by omega)]]
        positivity
      · set ε : ℝ := Real.sqrt (unitSobolevEnergy 0 u)
        have hε_pos : 0 < ε := Real.sqrt_pos.mpr hH0_pos
        have hε_sq : ε ^ 2 = unitSobolevEnergy 0 u := Real.sq_sqrt hH0_nn
        obtain ⟨hφ_per, hφ_cd, hφ_grad⟩ :=
          regularizedAmp_props hu_zm.1 hu_cd hε_pos (r := (n' + 1 : ℝ)) (by linarith)
        let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
          fun x ↦ (‖u x‖ ^ 2 + ε ^ 2) ^ ((n' + 1 : ℝ) / 2)
        have hpw := unitSobolevEnergy_zero_le_of_zeroMean hu_zm hu_cd
        have hpow_int : ∫ x in unitPeriodicBox 2, (‖u x‖ ^ 2 + ε ^ 2) ^ n' ≤
            B * unitSobolevEnergy 1 u ^ (n' - 1) * unitSobolevEnergy 0 u := by
          have hi_u2n : IntegrableOn (fun x ↦ ‖u x‖ ^ (2 * n')) (unitPeriodicBox 2) volume :=
            integrableOn_box (hu_cd.continuous.norm.pow (2 * n'))
          have hε_pow : ε ^ (2 * n') ≤ (1 / (2 * Real.pi) ^ 2) ^ (n' - 1) *
              unitSobolevEnergy 1 u ^ (n' - 1) * unitSobolevEnergy 0 u := by
            rw [pow_mul, hε_sq, show unitSobolevEnergy 0 u ^ n' =
              unitSobolevEnergy 0 u ^ (n' - 1) * unitSobolevEnergy 0 u by
                rw [← pow_succ, Nat.sub_add_cancel hn'_pos], ← mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH0_nn hpw (n' - 1)) hH0_nn
          calc ∫ x in unitPeriodicBox 2, (‖u x‖ ^ 2 + ε ^ 2) ^ n'
              ≤ ∫ x in unitPeriodicBox 2, (2 : ℝ) ^ n' * (‖u x‖ ^ (2 * n') + ε ^ (2 * n')) :=
                integral_mono (integrableOn_box
                  (((hu_cd.continuous.norm.pow 2).add continuous_const).pow n'))
                  ((hi_u2n.add (integrableOn_const (by simp))).const_mul _) fun x ↦ by
                    simpa only [Real.rpow_natCast, ← pow_mul] using
                      rpow_add_le_mul_add (sq_nonneg ‖u x‖) (sq_nonneg ε) (Nat.cast_nonneg n')
            _ = (2 : ℝ) ^ n' * ((∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * n')) + ε ^ (2 * n')) := by
                rw [integral_const_mul, integral_add hi_u2n (integrableOn_const (by simp)),
                  setIntegral_const, volume_unitPeriodicBox 2, one_smul]
            _ ≤ B * unitSobolevEnergy 1 u ^ (n' - 1) * unitSobolevEnergy 0 u := by
                have hsum := add_le_add (hA u hu_zm hu_cd) hε_pow
                calc _ ≤ (2 : ℝ) ^ n' * _ := mul_le_mul_of_nonneg_left hsum (by positivity)
                  _ = _ := by simp only [B]; ring
        let f_half : EuclideanSpace ℝ (Fin 2) → ℝ :=
          fun x ↦ (‖u x‖ ^ 2 + ε ^ 2) ^ ((n' : ℝ) / 2)
        let g_one : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖u x‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)
        have hf_cont : Continuous f_half :=
          ((hu_cd.continuous.norm.pow 2).add continuous_const).rpow_const fun _ ↦
            Or.inr (by positivity)
        have hg_cont : Continuous g_one :=
          ((hu_cd.continuous.norm.pow 2).add continuous_const).rpow_const fun _ ↦
            Or.inr (by positivity)
        have hf_sq : ∫ x in unitPeriodicBox 2, f_half x ^ 2 =
            ∫ x in unitPeriodicBox 2, (‖u x‖ ^ 2 + ε ^ 2) ^ n' :=
          setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
            rw [← Real.rpow_natCast (f_half x) 2,
              ← Real.rpow_mul (by positivity : 0 ≤ ‖u x‖ ^ 2 + ε ^ 2),
              show ((n' : ℝ) / 2) * ((2 : ℕ) : ℝ) = (n' : ℝ) by push_cast; ring, Real.rpow_natCast]
        have hp_succ : unitSobolevEnergy 1 u ^ (n' - 1) * unitSobolevEnergy 1 u =
            unitSobolevEnergy 1 u ^ n' := by rw [← pow_succ, Nat.sub_add_cancel hn'_pos]
        have hφ_int_le : ∫ x in unitPeriodicBox 2, |φ x| ≤
            Real.sqrt B * Real.sqrt (2 / (2 * Real.pi) ^ 2) *
              Real.sqrt (unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u) := by
          have hprod : ∀ x, |φ x| = f_half x * g_one x := fun x ↦ by
            have hpos : 0 < ‖u x‖ ^ 2 + ε ^ 2 := by positivity
            rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
            simp only [f_half, g_one, ← Real.rpow_add hpos]; congr 1; ring
          simp_rw [hprod]
          have hcs := sq_setIntegral_mul_le_of_isCompact (isCompact_unitPeriodicBox 2)
            hf_cont hg_cont
          have hg_sq : ∫ x in unitPeriodicBox 2, g_one x ^ 2 ≤
              (2 / (2 * Real.pi) ^ 2) * unitSobolevEnergy 1 u := by
            have hpt : ∀ x, g_one x ^ 2 = ‖u x‖ ^ 2 + ε ^ 2 := fun x ↦ by
              simpa only [g_one, Real.sqrt_eq_rpow] using
                Real.sq_sqrt (by positivity : 0 ≤ ‖u x‖ ^ 2 + ε ^ 2)
            have hi_u2 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (unitPeriodicBox 2) volume :=
              integrableOn_box (hu_cd.continuous.norm.pow 2)
            simp_rw [hpt]
            rw [integral_add hi_u2 (integrableOn_const (by simp)), setIntegral_const,
              volume_unitPeriodicBox 2, one_smul, ← unitSobolevEnergy_zero, hε_sq,
              show (2 : ℝ) / (2 * Real.pi) ^ 2 = 2 * (1 / (2 * Real.pi) ^ 2) by ring]
            linarith [hpw]
          rw [hf_sq] at hcs
          refine le_of_sq_le_sq ?_ (by positivity)
          calc (∫ x in unitPeriodicBox 2, f_half x * g_one x) ^ 2
              ≤ (B * unitSobolevEnergy 1 u ^ (n' - 1) * unitSobolevEnergy 0 u) *
                  ((2 / (2 * Real.pi) ^ 2) * unitSobolevEnergy 1 u) :=
                hcs.trans (mul_le_mul hpow_int hg_sq
                  (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
            _ = (Real.sqrt B * Real.sqrt (2 / (2 * Real.pi) ^ 2) *
                  Real.sqrt (unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u)) ^ 2 := by
                rw [mul_pow (Real.sqrt B * _), mul_pow (Real.sqrt B), Real.sq_sqrt hB_pos.le,
                  Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← hp_succ]; ring
        have hgrad_int_le : ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x ≤
            (n' + 1 : ℝ) * Real.sqrt B *
              Real.sqrt (unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u) := by
          have hcs := sq_setIntegral_mul_le_of_isCompact (isCompact_unitPeriodicBox 2)
            hf_cont hu_cd.continuous_iteratedGradHSNorm
          rw [hf_sq, show ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 u x ^ 2 =
            unitSobolevEnergy 1 u by simp [unitSobolevEnergy_def, periodicSobolevEnergy_def]] at hcs
          have hle2 : ∫ x in unitPeriodicBox 2, f_half x * iteratedGradHSNorm 1 u x ≤
              Real.sqrt B * Real.sqrt (unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u) := by
            refine le_of_sq_le_sq ?_ (by positivity)
            calc (∫ x in unitPeriodicBox 2, f_half x * iteratedGradHSNorm 1 u x) ^ 2
                ≤ (B * unitSobolevEnergy 1 u ^ (n' - 1) * unitSobolevEnergy 0 u) *
                    unitSobolevEnergy 1 u := hcs.trans (mul_le_mul_of_nonneg_right hpow_int hH1_nn)
              _ = (Real.sqrt B *
                    Real.sqrt (unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hB_pos.le, Real.sq_sqrt (by positivity), ← hp_succ]
                  ring
          calc ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x
              ≤ (n' + 1 : ℝ) * ∫ x in unitPeriodicBox 2, f_half x * iteratedGradHSNorm 1 u x := by
                rw [← integral_const_mul]
                refine integral_mono (integrableOn_box hφ_cd.continuous_iteratedGradHSNorm)
                  ((integrableOn_box (hf_cont.mul hu_cd.continuous_iteratedGradHSNorm)).const_mul _)
                  fun x ↦ ?_
                have h := hφ_grad x
                rw [show ((n' + 1 : ℝ) - 1) / 2 = (n' : ℝ) / 2 by ring] at h
                simpa only [f_half, mul_assoc] using h
            _ ≤ (n' + 1 : ℝ) * Real.sqrt B *
                  Real.sqrt (unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle2 (by positivity)
        have hdom : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * (n' + 1)) ≤
            ∫ x in unitPeriodicBox 2, φ x ^ 2 :=
          integral_mono (integrableOn_box (hu_cd.continuous.norm.pow _))
            (integrableOn_box (hφ_cd.continuous.pow 2)) fun x ↦ by
            have hφ2 : φ x ^ 2 = (‖u x‖ ^ 2 + ε ^ 2) ^ (n' + 1) := by
              rw [← Real.rpow_natCast (φ x) 2,
                ← Real.rpow_mul (by positivity : 0 ≤ ‖u x‖ ^ 2 + ε ^ 2),
                show ((n' + 1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((n' + 1 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]
            rw [pow_mul, hφ2]
            exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg ε]) (n' + 1)
        have hsq_sum := pow_le_pow_left₀
          (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
            (integral_nonneg fun _ ↦ iteratedGradHSNorm_nonneg 1 φ _))
          (by linarith [hφ_int_le, hgrad_int_le] :
            (∫ x in unitPeriodicBox 2, |φ x|) +
              (∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x) ≤
              (Real.sqrt B * Real.sqrt (2 / (2 * Real.pi) ^ 2) + (n' + 1 : ℝ) * Real.sqrt B) *
                Real.sqrt (unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u)) 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_sum
        change ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * (n' + 1)) ≤
          A' * unitSobolevEnergy 1 u ^ ((n' + 1) - 1) * unitSobolevEnergy 0 u
        rw [Nat.add_sub_cancel]
        calc ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * (n' + 1))
            ≤ 2 * ((∫ x in unitPeriodicBox 2, |φ x|) +
                ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x) ^ 2 :=
              hdom.trans (setIntegral_sq_le_two_mul_sq_unitPeriodicBox_two hφ_per hφ_cd)
          _ ≤ A' * unitSobolevEnergy 1 u ^ n' * unitSobolevEnergy 0 u := by
              simp only [A', mul_assoc] at hsq_sum ⊢; linarith
  obtain ⟨A, hA_pos, hA⟩ := hint_ladder m hm
  refine ⟨A ^ (1 / (2 * (m : ℝ))), Real.rpow_pos_of_pos hA_pos _, fun u hu_zm hu_cd ↦ ?_⟩
  have hpow_eq : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * (m : ℝ)) =
      ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * m) :=
    setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, hpow_eq]
  refine (Real.rpow_le_rpow (integral_nonneg fun x ↦ pow_nonneg (norm_nonneg (u x)) _)
    (hA u hu_zm hu_cd) (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))).trans (le_of_eq ?_)
  have hH1_nn := unitSobolevEnergy_nonneg 1 u
  have hH0_nn := unitSobolevEnergy_nonneg 0 u
  rw [Real.mul_rpow (mul_nonneg hA_pos.le (pow_nonneg hH1_nn _)) hH0_nn,
    Real.mul_rpow hA_pos.le (pow_nonneg hH1_nn _),
    ← Real.rpow_natCast (unitSobolevEnergy 1 u) (m - 1),
    ← Real.rpow_mul hH1_nn, Nat.cast_sub hm, Nat.cast_one]
  ring_nf

/-- Arbitrary-mean planar periodic `L^{2m}`–`L²`–`H¹` Ladyzhenskaya inequality (`m ≥ 1`):
`‖u‖_{L^{2m}(V_2)} ≤ C_m * (H_1(u)^{(m - 1)/(2m)} * H_0(u)^{1/(2m)} + ‖u‖_{L²(V_2)})`. -/
theorem exists_unitLpNorm_two_mul_le {k m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 1 u →
        unitLpNorm (2 * (m : ℝ)) u ≤
          C * (unitSobolevEnergy 1 u ^ (((m : ℝ) - 1) / (2 * m)) *
            unitSobolevEnergy 0 u ^ (1 / (2 * (m : ℝ))) + unitLpNorm 2 u) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_two_mul_le_of_zeroMean (k := k) hm
  let C : ℝ := 2 * max (C₀ * (4 : ℝ) ^ (1 / (2 * (m : ℝ)))) 1
  refine ⟨C, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  set ū : EuclideanSpace ℝ (Fin k) := ∫ y in unitPeriodicBox 2, u y
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k) := fun x ↦ u x - ū
  have hv_zm : IsPeriodicZeroMean 1 v := by
    simpa only [one_pow, inv_one, one_smul, periodicBox_one] using
      hu_per.isPeriodicZeroMean_sub_mean zero_lt_one hu_cd.continuous
  have hv_cd : ContDiff ℝ 1 v := hu_cd.sub contDiff_const
  have hv_H1 : unitSobolevEnergy 1 v = unitSobolevEnergy 1 u := by
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, unitSobolevEnergy_def,
      periodicSobolevEnergy_def]
    refine setIntegral_congr_fun (measurableSet_periodicBox 2 1) fun x _ ↦ ?_
    rw [iteratedGradHSNormSq_one, iteratedGradHSNormSq_one]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [coordPartial_sub (hu_cd.differentiable one_ne_zero x) (differentiableAt_const ū) j,
        coordPartial_const, Pi.zero_apply, sub_zero]
  have hū_sq : ‖ū‖ ^ 2 ≤ unitSobolevEnergy 0 u := by
    have hcs := sq_setIntegral_mul_le_of_isCompact (isCompact_unitPeriodicBox 2)
      (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ ‖u x‖) continuous_const hu_cd.continuous.norm
    have h1 : ∫ y in unitPeriodicBox 2, (1 : ℝ) ^ 2 = 1 := by simp
    rw [h1, one_mul, ← unitSobolevEnergy_zero] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [one_mul] using norm_integral_le_integral_norm u) 2).trans hcs
  have hū_l2 : ‖ū‖ ≤ unitLpNorm 2 u := by
    have hrpow : unitLpNorm 2 u ^ 2 = unitSobolevEnergy 0 u := by
      rw [← Real.rpow_two, unitLpNorm_rpow zero_lt_two, unitSobolevEnergy_zero]
      exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun _ _ ↦ Real.rpow_two _
    exact le_of_sq_le_sq (hrpow ▸ hū_sq) (unitLpNorm_nonneg 2 u)
  have hv_H0 : unitSobolevEnergy 0 v ≤ 4 * unitSobolevEnergy 0 u := by
    rw [unitSobolevEnergy_zero]
    have hu2 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (unitPeriodicBox 2) volume :=
      integrableOn_box (hu_cd.continuous.norm.pow 2)
    calc ∫ x in unitPeriodicBox 2, ‖v x‖ ^ 2
        ≤ ∫ x in unitPeriodicBox 2, (2 * ‖u x‖ ^ 2 + 2 * ‖ū‖ ^ 2) :=
          integral_mono (integrableOn_box (hv_cd.continuous.norm.pow 2))
            ((hu2.const_mul 2).add (integrableOn_const (by simp))) fun x ↦ by
              nlinarith [pow_le_pow_left₀ (norm_nonneg (v x)) (norm_sub_le (u x) ū) 2,
                sq_nonneg (‖u x‖ - ‖ū‖)]
      _ = 2 * unitSobolevEnergy 0 u + 2 * ‖ū‖ ^ 2 := by
          rw [integral_add (hu2.const_mul 2) (integrableOn_const (by simp)), integral_const_mul,
            setIntegral_const, volume_unitPeriodicBox 2, one_smul, ← unitSobolevEnergy_zero]
      _ ≤ 4 * unitSobolevEnergy 0 u := by linarith
  set p : ℝ := 2 * (m : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_ge_one : 1 ≤ p := by simp only [p]; norm_cast; omega
  have hlp_tri : unitLpNorm p u ≤ 2 * (unitLpNorm p v + ‖ū‖) := by
    have hi_v : IntegrableOn (fun x ↦ ‖v x‖ ^ p) (unitPeriodicBox 2) volume :=
      integrableOn_box (hv_cd.continuous.norm.rpow_const fun _ ↦ Or.inr hp_pos.le)
    have hint_decomp : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ p ≤
        (2 : ℝ) ^ p * ((∫ x in unitPeriodicBox 2, ‖v x‖ ^ p) + ‖ū‖ ^ p) := by
      have hpt : ∀ x, ‖u x‖ ^ p ≤ (2 : ℝ) ^ p * (‖v x‖ ^ p + ‖ū‖ ^ p) := fun x ↦ by
        have htri : ‖u x‖ ≤ ‖v x‖ + ‖ū‖ := by
          simpa only [v, sub_add_cancel] using norm_add_le (v x) ū
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
          (rpow_add_le_mul_add (norm_nonneg _) (norm_nonneg _) hp_pos.le)
      calc ∫ x in unitPeriodicBox 2, ‖u x‖ ^ p
          ≤ ∫ x in unitPeriodicBox 2, (2 : ℝ) ^ p * (‖v x‖ ^ p + ‖ū‖ ^ p) :=
            integral_mono (integrableOn_box
              (hu_cd.continuous.norm.rpow_const fun _ ↦ Or.inr hp_pos.le))
              ((hi_v.add (integrableOn_const (by simp))).const_mul _) hpt
        _ = (2 : ℝ) ^ p * ((∫ x in unitPeriodicBox 2, ‖v x‖ ^ p) + ‖ū‖ ^ p) := by
            rw [integral_const_mul, integral_add hi_v (integrableOn_const (by simp)),
              setIntegral_const, volume_unitPeriodicBox 2, one_smul]
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    have hr := Real.rpow_le_rpow
      (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_decomp
      (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (by positivity)
      (add_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (norm_nonneg _) p)),
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine (rpow_add_subadditive
      (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) p) (by positivity)
      (div_le_one_of_le₀ hp_ge_one hp_pos.le)).trans ?_
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]; rfl
  have hv_bound : unitLpNorm p v ≤
      C₀ * (4 : ℝ) ^ (1 / p) *
        (unitSobolevEnergy 1 u ^ (((m : ℝ) - 1) / p) * unitSobolevEnergy 0 u ^ (1 / p)) := by
    calc unitLpNorm p v
        ≤ C₀ * unitSobolevEnergy 1 v ^ (((m : ℝ) - 1) / p) * unitSobolevEnergy 0 v ^ (1 / p) :=
          hC₀ v hv_zm hv_cd
      _ ≤ C₀ * unitSobolevEnergy 1 u ^ (((m : ℝ) - 1) / p) *
            ((4 * unitSobolevEnergy 0 u) ^ (1 / p)) := by
          rw [hv_H1]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (unitSobolevEnergy_nonneg 0 v) hv_H0 (by positivity))
            (mul_nonneg hC₀_pos.le (Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 u) _))
      _ = _ := by rw [Real.mul_rpow (by positivity) (unitSobolevEnergy_nonneg 0 u)]; ring
  set X : ℝ := unitSobolevEnergy 1 u ^ (((m : ℝ) - 1) / p) * unitSobolevEnergy 0 u ^ (1 / p)
  have hX_nn : 0 ≤ X := mul_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 u) _)
    (Real.rpow_nonneg (unitSobolevEnergy_nonneg 0 u) _)
  calc unitLpNorm p u
      ≤ 2 * (C₀ * (4 : ℝ) ^ (1 / p) * X + unitLpNorm 2 u) :=
        hlp_tri.trans (mul_le_mul_of_nonneg_left (add_le_add hv_bound hū_l2) zero_le_two)
    _ ≤ C * (X + unitLpNorm 2 u) := by
        simp only [C]
        nlinarith [mul_le_mul_of_nonneg_right (le_max_left (C₀ * (4 : ℝ) ^ (1 / p)) 1) hX_nn,
          mul_le_mul_of_nonneg_right (le_max_right (C₀ * (4 : ℝ) ^ (1 / p)) 1)
            (unitLpNorm_nonneg 2 u)]

private lemma setIntegral_norm_pow_six_le_aux {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u) :
    ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 ≤
      176 * (unitSobolevEnergy 1 u * (∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4) +
        (∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4) ^ (3 / 2 : ℝ)) := by
  set A : ℝ := ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ pow_nonneg (norm_nonneg (u x)) 4
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hA0' : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ) = 0 := by
      rw [hA0]
      exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hu0 := eq_zero_on_unitPeriodicBox_of_setIntegral_rpow_eq_zero hu_cd.continuous
      (by norm_num : (0 : ℝ) < 4) hA0'
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hu0 x hx, norm_zero]; norm_num]
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (unitSobolevEnergy_nonneg 1 u) hA_nn) (Real.rpow_nonneg hA_nn _))
  · set ε : ℝ := A ^ (1 / 4 : ℝ)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hA_pos _
    have hε4 : ε ^ 4 = A := by
      rw [← Real.rpow_natCast ε 4, ← Real.rpow_mul hA_nn,
        show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hε6 : ε ^ 6 = A ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ε 6, ← Real.rpow_mul hA_nn,
        show (1 / 4 : ℝ) * ((6 : ℕ) : ℝ) = 3 / 2 by norm_num]
    obtain ⟨hφ_per, hφ_cd, hφ_grad⟩ :=
      regularizedAmp_props hu_per hu_cd hε_pos (r := 3) (by norm_num)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖u x‖ ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)
    let s1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖u x‖ ^ 2 + ε ^ 2
    let s_half : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖u x‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)
    have hs1_cont : Continuous s1 := (hu_cd.continuous.norm.pow 2).add continuous_const
    have hsh_cont : Continuous s_half := hs1_cont.rpow_const fun _ ↦ Or.inr (by positivity)
    have hs1_sq : ∫ x in unitPeriodicBox 2, s1 x ^ 2 ≤ 4 * ε ^ 4 := by
      have hi_u4 : IntegrableOn (fun x ↦ ‖u x‖ ^ 4) (unitPeriodicBox 2) volume :=
        integrableOn_box (hu_cd.continuous.norm.pow 4)
      calc ∫ x in unitPeriodicBox 2, s1 x ^ 2
          ≤ ∫ x in unitPeriodicBox 2, (2 * ‖u x‖ ^ 4 + 2 * ε ^ 4) :=
            integral_mono (integrableOn_box (hs1_cont.pow 2))
              ((hi_u4.const_mul 2).add (integrableOn_const (by simp))) fun x ↦ by
                simp only [s1]; nlinarith [sq_nonneg (‖u x‖ ^ 2 - ε ^ 2)]
        _ = 2 * A + 2 * ε ^ 4 := by
            rw [integral_add (hi_u4.const_mul 2) (integrableOn_const (by simp)), integral_const_mul,
              setIntegral_const, volume_unitPeriodicBox 2, one_smul]
        _ = 4 * ε ^ 4 := by linarith [hε4]
    have hu2_le : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 2 ≤ ε ^ 2 := by
      have hcs := sq_setIntegral_mul_le_of_isCompact (isCompact_unitPeriodicBox 2)
        (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ ‖u x‖ ^ 2) continuous_const
        (hu_cd.continuous.norm.pow 2)
      simp only [one_mul, one_pow, setIntegral_const, volume_unitPeriodicBox 2, one_smul,
        ← pow_mul] at hcs
      have h22 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * 2) = A := rfl
      exact le_of_sq_le_sq (hcs.trans_eq (by rw [h22, ← hε4]; ring)) (sq_nonneg ε)
    have hφ_l1_sq : (∫ x in unitPeriodicBox 2, |φ x|) ^ 2 ≤ 8 * A ^ (3 / 2 : ℝ) := by
      have hprod : ∀ x, |φ x| = s1 x * s_half x := fun x ↦ by
        have hpos : 0 < ‖u x‖ ^ 2 + ε ^ 2 := by positivity
        rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
        simp only [s1, s_half]
        conv_lhs => rw [show (‖u x‖ ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) =
          (‖u x‖ ^ 2 + ε ^ 2) ^ (1 + (1 / 2 : ℝ)) by norm_num]
        rw [Real.rpow_add hpos, Real.rpow_one]
      simp_rw [hprod]
      have hcs := sq_setIntegral_mul_le_of_isCompact (isCompact_unitPeriodicBox 2) hs1_cont hsh_cont
      have hsh_sq : ∫ x in unitPeriodicBox 2, s_half x ^ 2 ≤ 2 * ε ^ 2 := by
        have hpt : ∀ x, s_half x ^ 2 = ‖u x‖ ^ 2 + ε ^ 2 := fun x ↦ by
          simpa only [s_half, Real.sqrt_eq_rpow] using
            Real.sq_sqrt (by positivity : 0 ≤ ‖u x‖ ^ 2 + ε ^ 2)
        have hi_u2 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (unitPeriodicBox 2) volume :=
          integrableOn_box (hu_cd.continuous.norm.pow 2)
        simp_rw [hpt]
        rw [integral_add hi_u2 (integrableOn_const (by simp)), setIntegral_const,
          volume_unitPeriodicBox 2, one_smul]
        linarith [hu2_le]
      calc (∫ x in unitPeriodicBox 2, s1 x * s_half x) ^ 2
          ≤ (4 * ε ^ 4) * (2 * ε ^ 2) :=
            hcs.trans (mul_le_mul hs1_sq hsh_sq
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
        _ = 8 * A ^ (3 / 2 : ℝ) := by rw [← hε6]; ring
    have hgrad_sq : (∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x) ^ 2 ≤
        36 * unitSobolevEnergy 1 u * A := by
      have hle1 : ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x ≤
          3 * ∫ x in unitPeriodicBox 2, s1 x * iteratedGradHSNorm 1 u x := by
        rw [← integral_const_mul]
        refine integral_mono (integrableOn_box hφ_cd.continuous_iteratedGradHSNorm)
          ((integrableOn_box (hs1_cont.mul hu_cd.continuous_iteratedGradHSNorm)).const_mul 3)
          fun x ↦ ?_
        have h := hφ_grad x
        rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one] at h
        simpa only [s1, mul_assoc] using h
      have hcs := sq_setIntegral_mul_le_of_isCompact (isCompact_unitPeriodicBox 2)
        hs1_cont hu_cd.continuous_iteratedGradHSNorm
      rw [show ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 u x ^ 2 = unitSobolevEnergy 1 u by
        simp [unitSobolevEnergy_def, periodicSobolevEnergy_def]] at hcs
      have hsq1 := pow_le_pow_left₀ (integral_nonneg fun x ↦ iteratedGradHSNorm_nonneg 1 φ x) hle1 2
      calc (∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x) ^ 2
          ≤ 9 * (∫ x in unitPeriodicBox 2, s1 x * iteratedGradHSNorm 1 u x) ^ 2 := by linarith
        _ ≤ 9 * ((4 * ε ^ 4) * unitSobolevEnergy 1 u) := mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_right hs1_sq (unitSobolevEnergy_nonneg 1 u)))
            (by positivity)
        _ = 36 * unitSobolevEnergy 1 u * A := by rw [hε4]; ring
    have hdom : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 ≤ ∫ x in unitPeriodicBox 2, φ x ^ 2 :=
      integral_mono (integrableOn_box (hu_cd.continuous.norm.pow 6))
        (integrableOn_box (hφ_cd.continuous.pow 2)) fun x ↦ by
        have hφ2 : φ x ^ 2 = (‖u x‖ ^ 2 + ε ^ 2) ^ 3 := by
          rw [← Real.rpow_natCast (φ x) 2, ← Real.rpow_mul (by positivity : 0 ≤ ‖u x‖ ^ 2 + ε ^ 2),
            show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [show ‖u x‖ ^ 6 = (‖u x‖ ^ 2) ^ 3 by ring, hφ2]
        exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg ε]) 3
    set I1 := ∫ x in unitPeriodicBox 2, |φ x|
    set I2 := ∫ x in unitPeriodicBox 2, iteratedGradHSNorm 1 φ x
    have hsob := setIntegral_sq_le_two_mul_sq_unitPeriodicBox_two hφ_per hφ_cd
    have hnn1 : 0 ≤ unitSobolevEnergy 1 u * A := mul_nonneg (unitSobolevEnergy_nonneg 1 u) hA_nn
    have hnn2 : 0 ≤ A ^ (3 / 2 : ℝ) := Real.rpow_nonneg hA_nn _
    nlinarith [sq_nonneg (I1 - I2)]

/-- Zero-mean sixth-power integral Ladyzhenskaya inequality on `unitPeriodicBox 2`:
`∫_{V_2} ‖u‖⁶ ≤ C * H_1(u) * ∫_{V_2} ‖u‖⁴`. -/
theorem exists_setIntegral_norm_pow_six_le_of_zeroMean {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 1 u →
        ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 ≤
          C * unitSobolevEnergy 1 u * ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4 := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_unitLpNorm_two_mul_le_of_zeroMean (k := k) (m := 2)
    (by norm_num)
  let C : ℝ := 176 * (1 + C₂ ^ 2 / (2 * Real.pi))
  refine ⟨C, by positivity, fun u hu_zm hu_cd ↦ ?_⟩
  set A : ℝ := ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ pow_nonneg (norm_nonneg (u x)) 4
  have hl4 : A ^ (1 / 2 : ℝ) ≤ (C₂ ^ 2 / (2 * Real.pi)) * unitSobolevEnergy 1 u := by
    have h2 := hC₂ u hu_zm hu_cd
    simp only [Nat.cast_ofNat] at h2
    rw [show (2 * (2 : ℝ)) = 4 by norm_num, show ((2 : ℝ) - 1) / 4 = 1 / 4 by norm_num] at h2
    have hsq := pow_le_pow_left₀ (unitLpNorm_nonneg 4 u) h2 2
    have hL : unitLpNorm 4 u ^ 2 = A ^ (1 / 2 : ℝ) := by
      rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (u x)) 4),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]
      congr 1; exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hH0_le : unitSobolevEnergy 0 u ^ (1 / 2 : ℝ) ≤
        (1 / (2 * Real.pi)) * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * Real.pi)), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by simpa only [one_div, inv_pow] using
        unitSobolevEnergy_zero_le_of_zeroMean hu_zm hu_cd)
    have hhalf : ∀ n, (unitSobolevEnergy n u ^ (1 / 4 : ℝ)) ^ 2 =
        unitSobolevEnergy n u ^ (1 / 2 : ℝ) := fun n ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (unitSobolevEnergy_nonneg n u)]; norm_num
    rw [hL, mul_pow, mul_pow, hhalf 1, hhalf 0] at hsq
    calc A ^ (1 / 2 : ℝ)
        ≤ C₂ ^ 2 * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ) *
            ((1 / (2 * Real.pi)) * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) :=
          hsq.trans (mul_le_mul_of_nonneg_left hH0_le
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 u) _)))
      _ = (C₂ ^ 2 / (2 * Real.pi)) * unitSobolevEnergy 1 u := by
          rw [show C₂ ^ 2 * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ) *
            ((1 / (2 * Real.pi)) * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) =
            (C₂ ^ 2 / (2 * Real.pi)) *
              (unitSobolevEnergy 1 u ^ (1 / 2 : ℝ) * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) by ring,
            ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (unitSobolevEnergy_nonneg 1 u)]
  have hA32 : A ^ (3 / 2 : ℝ) ≤ (C₂ ^ 2 / (2 * Real.pi)) * unitSobolevEnergy 1 u * A := by
    have hsplit : A ^ (3 / 2 : ℝ) = A ^ (1 / 2 : ℝ) * A := by
      rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
      · rw [← hA0]; norm_num
      · rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hA_pos, Real.rpow_one]
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hl4 hA_nn
  calc ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6
      ≤ 176 * (unitSobolevEnergy 1 u * A + A ^ (3 / 2 : ℝ)) :=
        setIntegral_norm_pow_six_le_aux hu_zm.1 hu_cd
    _ ≤ 176 * (unitSobolevEnergy 1 u * A + (C₂ ^ 2 / (2 * Real.pi)) * unitSobolevEnergy 1 u * A) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hA32) (by positivity)
    _ = C * unitSobolevEnergy 1 u * A := by simp only [C]; ring

/-- Zero-mean planar periodic `L⁶`–`L⁴`–`H¹` Ladyzhenskaya inequality:
`‖u‖_{L⁶(V_2)} ≤ C * H_1(u)^{1/6} * ‖u‖_{L⁴(V_2)}^{2/3}`. -/
theorem exists_unitLpNorm_six_le_of_zeroMean {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 1 u →
        unitLpNorm 6 u ≤
          C * unitSobolevEnergy 1 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_setIntegral_norm_pow_six_le_of_zeroMean (k := k)
  refine ⟨C₀ ^ (1 / 6 : ℝ), Real.rpow_pos_of_pos hC₀_pos _, fun u hu_zm hu_cd ↦ ?_⟩
  have h := hC₀ u hu_zm hu_cd
  have h6 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (6 : ℝ) = ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 :=
    setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4 = unitLpNorm 4 u ^ (4 : ℝ) := by
    rw [unitLpNorm_rpow (by positivity)]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, h6]
  rw [h4] at h
  refine (Real.rpow_le_rpow (integral_nonneg fun x ↦ pow_nonneg (norm_nonneg (u x)) 6) h
    (by positivity : 0 ≤ (1 / 6 : ℝ))).trans (le_of_eq ?_)
  rw [Real.mul_rpow (mul_nonneg hC₀_pos.le (unitSobolevEnergy_nonneg 1 u))
      (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) 4),
    Real.mul_rpow hC₀_pos.le (unitSobolevEnergy_nonneg 1 u),
    ← Real.rpow_mul (unitLpNorm_nonneg 4 u)]
  norm_num

/-- Arbitrary-mean planar periodic `L⁶`–`L⁴`–`H¹` Ladyzhenskaya inequality:
`‖u‖_{L⁶(V_2)} ≤ C * (H_1(u)^{1/6} * ‖u‖_{L⁴(V_2)}^{2/3} + ‖u‖_{L⁴(V_2)})`. -/
theorem exists_unitLpNorm_six_le {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 1 u →
        unitLpNorm 6 u ≤
          C * (unitSobolevEnergy 1 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) +
            unitLpNorm 4 u) := by
  refine ⟨(176 : ℝ) ^ (1 / 6 : ℝ), Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 176) _,
    fun u hu_per hu_cd ↦ ?_⟩
  have h := setIntegral_norm_pow_six_le_aux hu_per hu_cd
  have h6 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (6 : ℝ) = ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 :=
    setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4 = unitLpNorm 4 u ^ (4 : ℝ) := by
    rw [unitLpNorm_rpow (by positivity)]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, h6]
  rw [h4] at h
  have h_nn1 : 0 ≤ unitSobolevEnergy 1 u * unitLpNorm 4 u ^ (4 : ℝ) :=
    mul_nonneg (unitSobolevEnergy_nonneg 1 u) (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) 4)
  have h_nn2 : 0 ≤ (unitLpNorm 4 u ^ (4 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) 4) _
  have hr := Real.rpow_le_rpow (integral_nonneg fun x ↦ pow_nonneg (norm_nonneg (u x)) 6) h
    (by positivity : 0 ≤ (1 / 6 : ℝ))
  rw [Real.mul_rpow (by positivity) (add_nonneg h_nn1 h_nn2)] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (rpow_add_subadditive h_nn1 h_nn2 (by positivity) (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (unitSobolevEnergy_nonneg 1 u) (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) 4),
    ← Real.rpow_mul (unitLpNorm_nonneg 4 u), ← Real.rpow_mul (unitLpNorm_nonneg 4 u),
    ← Real.rpow_mul (unitLpNorm_nonneg 4 u)]
  norm_num

end PlanarLadyzhenskaya

end PeriodicBox
