module

public import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Approximate Finite-Dimensionality Implies Injectivity and Universe Reduction

This module establishes the converse direction of Connes–Haagerup (`IsAFD.isInjective`) for
arbitrary concrete von Neumann algebras on complex Hilbert spaces via Haar averaging over the
compact unitary groups of an increasing sequence of finite-dimensional $*$-subalgebras, together
with universe reduction for separable Hilbert spaces.

## Main declarations

* `VonNeumannAlgebra.IsAFD.isInjective`: every approximately finite-dimensional concrete von
  Neumann algebra on an arbitrary complex Hilbert space is injective.
* `VonNeumannAlgebra.isInjective_iff_isAFD_of_universeZero`: reduces `IsInjective ↔ IsAFD` for
  arbitrary separable Hilbert spaces in universe `u` to universe `0`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace ENNReal Pointwise Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section AFDToInjective

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma finiteDim_starSubalgebra_isClosed (F : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ F] : IsClosed (F : Set (H →L[ℂ] H)) :=
  F.toSubmodule.isClosed_of_finiteDimensional

private lemma compactSpace_unitary_of_finiteDimensional (F : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ F] : CompactSpace (unitary F) := by
  have _ : ProperSpace F := FiniteDimensional.proper ℂ F
  have hclosed : IsClosed (unitary F : Set F) := by
    have h1 : IsClosed {u : F | star u * u = 1} :=
      isClosed_eq (continuous_star.mul continuous_id) continuous_const
    have h2 : IsClosed {u : F | u * star u = 1} :=
      isClosed_eq (continuous_id.mul continuous_star) continuous_const
    convert h1.inter h2 using 1
    ext u; simp [Unitary.mem_iff]
  have hsub : (unitary F : Set F) ⊆ Metric.closedBall (0 : F) 1 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(u : H →L[ℂ] H)‖ ≤ 1
    have hu1 : star (u : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 := congrArg Subtype.val hu.1
    have hsq : ‖(u : H →L[ℂ] H)‖ * ‖(u : H →L[ℂ] H)‖ = ‖(1 : H →L[ℂ] H)‖ := by
      calc ‖(u : H →L[ℂ] H)‖ * ‖(u : H →L[ℂ] H)‖
          = ‖star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)‖ := (CStarRing.norm_star_mul_self).symm
        _ = ‖(1 : H →L[ℂ] H)‖ := by rw [hu1]
    have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    nlinarith [norm_nonneg (u : H →L[ℂ] H)]
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : F) 1).of_isClosed_subset hclosed hsub)

private lemma exists_sum_four_unitary_clm (F : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ F] {a : H →L[ℂ] H} (ha : a ∈ F) :
    ∃ (us : Fin 4 → H →L[ℂ] H) (cs : Fin 4 → ℂ),
      a = ∑ i : Fin 4, cs i • us i ∧
      (∀ i, us i ∈ F ∧ star (us i) * us i = 1 ∧ us i * star (us i) = 1) := by
  obtain ⟨us, cs, hsum⟩ :=
    @CStarAlgebra.exists_sum_four_unitary F
      (StarSubalgebra.cstarAlgebra F (h_closed := finiteDim_starSubalgebra_isClosed F))
      (⟨a, ha⟩ : F)
  have hcoe_zero : ((0 : F) : H →L[ℂ] H) = 0 := rfl
  have hcoe_add (x y : F) : ((x + y : F) : H →L[ℂ] H) = x.val + y.val := rfl
  have hcoe_smul (c : ℂ) (x : F) : ((c • x : F) : H →L[ℂ] H) = c • x.val := rfl
  have hcoe_mul (x y : F) : ((x * y : F) : H →L[ℂ] H) = x.val * y.val := rfl
  have hcoe_star (x : F) : ((star x : F) : H →L[ℂ] H) = star x.val := rfl
  have hcoe_one : ((1 : F) : H →L[ℂ] H) = 1 := rfl
  have hcoe_sum (s : Finset (Fin 4)) (f : Fin 4 → F) :
      ((∑ i ∈ s, f i : F) : H →L[ℂ] H) = ∑ i ∈ s, (f i).val := by
    refine Finset.induction_on s hcoe_zero fun i t hi ih ↦ ?_
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hcoe_add, ih]
  refine ⟨fun i ↦ (us i).val.val, cs, ?_, fun i ↦ ⟨(us i).val.property, ?_, ?_⟩⟩
  · have h1 : a = ((@Finset.sum (Fin 4) F _ Finset.univ
        (fun i ↦ @HSMul.hSMul ℂ F F _ (cs i) (us i).val) : F) : H →L[ℂ] H) :=
      congrArg (fun x : F ↦ (x : H →L[ℂ] H)) hsum.1
    change a = ((∑ i : Fin 4, cs i • (us i : F) : F) : H →L[ℂ] H) at h1
    rw [hcoe_sum] at h1
    simpa only [hcoe_smul] using h1
  · have h1 : ((star (us i : F) * (us i : F) : F) : H →L[ℂ] H) = ((1 : F) : H →L[ℂ] H) :=
      congrArg (fun x : F ↦ (x : H →L[ℂ] H)) (us i).property.1
    rwa [hcoe_mul, hcoe_star, hcoe_one] at h1
  · have h2 : (((us i : F) * star (us i : F) : F) : H →L[ℂ] H) = ((1 : F) : H →L[ℂ] H) :=
      congrArg (fun x : F ↦ (x : H →L[ℂ] H)) (us i).property.2
    rwa [hcoe_mul, hcoe_star, hcoe_one] at h2

private noncomputable def unitaryHaarAvgCP (F : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ F] :
    { Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H) //
      (∀ T, ‖Φ T‖ ≤ ‖T‖) ∧
      (∀ T, Φ T ∈ (F : Set (H →L[ℂ] H)).centralizer) ∧
      (∀ b ∈ (F : Set (H →L[ℂ] H)).centralizer, Φ b = b) } := by
  classical
  have _ : CompactSpace (unitary F) := compactSpace_unitary_of_finiteDimensional F
  let G := unitary F
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hμ_univ : μ Set.univ = 1 := by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G)))
  have hμ_fin : μ Set.univ ≠ ⊤ := by rw [hμ_univ]; exact ENNReal.one_ne_top
  let _ : IsFiniteMeasure μ := ⟨by rw [lt_top_iff_ne_top]; exact hμ_fin⟩
  let act (u : G) (T : H →L[ℂ] H) : H →L[ℂ] H := u.val.val * T * star u.val.val
  have hnorm_u (u : G) : ‖(u.val.val : H →L[ℂ] H)‖ ≤ 1 := by
    have hu1 : star (u.val.val : H →L[ℂ] H) * (u.val.val : H →L[ℂ] H) = 1 :=
      congrArg Subtype.val u.property.1
    have hsq : ‖(u.val.val : H →L[ℂ] H)‖ * ‖(u.val.val : H →L[ℂ] H)‖ = ‖(1 : H →L[ℂ] H)‖ := by
      calc ‖(u.val.val : H →L[ℂ] H)‖ * ‖(u.val.val : H →L[ℂ] H)‖
          = ‖star (u.val.val : H →L[ℂ] H) * (u.val.val : H →L[ℂ] H)‖ :=
            (CStarRing.norm_star_mul_self).symm
        _ = ‖(1 : H →L[ℂ] H)‖ := by rw [hu1]
    have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    nlinarith [norm_nonneg (u.val.val : H →L[ℂ] H)]
  have hnorm_act (u : G) (T : H →L[ℂ] H) : ‖act u T‖ ≤ ‖T‖ := by
    calc ‖u.val.val * T * star u.val.val‖
        ≤ ‖u.val.val * T‖ * ‖star u.val.val‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖u.val.val‖ * ‖T‖) * ‖u.val.val‖ := by
          rw [norm_star]
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖T‖) * 1 := by gcongr <;> exact hnorm_u u
      _ = ‖T‖ := by ring
  have hcont_act (T : H →L[ℂ] H) (x y : H) :
      Continuous fun u : G ↦ ⟪x, act u T y⟫_ℂ := by
    have h1 : Continuous fun u : G ↦ (u.val.val : H →L[ℂ] H) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have h2 : Continuous fun u : G ↦ star (u.val.val : H →L[ℂ] H) y :=
      ((ContinuousLinearMap.apply ℂ H y).continuous.comp (continuous_star.comp h1))
    have h3 : Continuous fun u : G ↦ T (star (u.val.val : H →L[ℂ] H) y) :=
      T.continuous.comp h2
    have h4 : Continuous fun u : G ↦ act u T y := by
      change Continuous fun u : G ↦ u.val.val (T (star u.val.val y))
      exact Continuous.clm_apply h1 h3
    exact continuous_const.inner h4
  have hint (T : H →L[ℂ] H) (x y : H) : Integrable (fun u : G ↦ ⟪x, act u T y⟫_ℂ) μ :=
    (hcont_act T x y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (T : H →L[ℂ] H) (x y : H) :
      ‖∫ u : G, ⟪x, act u T y⟫_ℂ ∂μ‖ ≤ ‖T‖ * ‖y‖ * ‖x‖ := by
    calc ‖∫ u : G, ⟪x, act u T y⟫_ℂ ∂μ‖
        ≤ ∫ u : G, ‖⟪x, act u T y⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : G, ‖T‖ * ‖y‖ * ‖x‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun u ↦ ?_)
          calc ‖⟪x, act u T y⟫_ℂ‖ ≤ ‖x‖ * ‖act u T y‖ := norm_inner_le_norm _ _
            _ ≤ ‖x‖ * (‖act u T‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left ((act u T).le_opNorm y) (norm_nonneg _)
            _ ≤ ‖x‖ * (‖T‖ * ‖y‖) := by gcongr; exact hnorm_act u T
            _ = ‖T‖ * ‖y‖ * ‖x‖ := by ring
      _ = (μ Set.univ).toReal * (‖T‖ * ‖y‖ * ‖x‖) := by simp [Measure.real]
      _ = ‖T‖ * ‖y‖ * ‖x‖ := by simp [hμ_univ]
  let φ_func (T : H →L[ℂ] H) (y : H) : StrongDual ℂ H :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ starRingEnd ℂ (∫ u : G, ⟪x, act u T y⟫_ℂ ∂μ)
        map_add' := fun x₁ x₂ ↦ by
          have hadd : (fun u : G ↦ ⟪x₁ + x₂, act u T y⟫_ℂ) =
              (fun u : G ↦ ⟪x₁, act u T y⟫_ℂ + ⟪x₂, act u T y⟫_ℂ) := by
            ext u; exact inner_add_left x₁ x₂ _
          rw [hadd, integral_add (hint T x₁ y) (hint T x₂ y), map_add]
        map_smul' := fun c x ↦ by
          have hsm : (fun u : G ↦ ⟪c • x, act u T y⟫_ℂ) =
              (fun u : G ↦ starRingEnd ℂ c * ⟪x, act u T y⟫_ℂ) := by
            ext u; exact inner_smul_left x (act u T y) c
          rw [hsm, integral_const_mul, map_mul, Complex.conj_conj]
          simp only [RingHom.id_apply, smul_eq_mul] }
      (‖T‖ * ‖y‖) fun x ↦ by
        change ‖starRingEnd ℂ (∫ u : G, ⟪x, act u T y⟫_ℂ ∂μ)‖ ≤ ‖T‖ * ‖y‖ * ‖x‖
        rw [RCLike.norm_conj]
        exact hbound T x y
  have hΦ_norm_pt (T : H →L[ℂ] H) (y : H) :
      ‖(InnerProductSpace.toDual ℂ H).symm (φ_func T y)‖ ≤ ‖T‖ * ‖y‖ := by
    rw [(InnerProductSpace.toDual ℂ H).symm.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  let Φfun (T : H →L[ℂ] H) : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ (InnerProductSpace.toDual ℂ H).symm (φ_func T y)
        map_add' := fun y₁ y₂ ↦ ext_inner_right ℂ fun x ↦ by
          rw [inner_add_left]
          have h (w : H) : ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func T w), x⟫_ℂ =
              starRingEnd ℂ (∫ u : G, ⟪x, act u T w⟫_ℂ ∂μ) := by
            have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
              ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func T w))
            rw [InnerProductSpace.toDual_apply_apply] at h0
            exact h0
          rw [h, h, h]
          have hadd : (fun u : G ↦ ⟪x, act u T (y₁ + y₂)⟫_ℂ) =
              (fun u : G ↦ ⟪x, act u T y₁⟫_ℂ + ⟪x, act u T y₂⟫_ℂ) := by
            ext u; rw [map_add, inner_add_right]
          rw [hadd, integral_add (hint T x y₁) (hint T x y₂), map_add]
        map_smul' := fun c y ↦ ext_inner_right ℂ fun x ↦ by
          rw [RingHom.id_apply, inner_smul_left]
          have h (w : H) : ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func T w), x⟫_ℂ =
              starRingEnd ℂ (∫ u : G, ⟪x, act u T w⟫_ℂ ∂μ) := by
            have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
              ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func T w))
            rw [InnerProductSpace.toDual_apply_apply] at h0
            exact h0
          rw [h, h]
          have hsm : (fun u : G ↦ ⟪x, act u T (c • y)⟫_ℂ) =
              (fun u : G ↦ c * ⟪x, act u T y⟫_ℂ) := by
            ext u; rw [map_smul, inner_smul_right]
          rw [hsm, integral_const_mul, map_mul] }
      ‖T‖ (hΦ_norm_pt T)
  have hΦ_inner (T : H →L[ℂ] H) (x y : H) :
      ⟪x, Φfun T y⟫_ℂ = ∫ u : G, ⟪x, act u T y⟫_ℂ ∂μ := by
    have h0 : ⟪Φfun T y, x⟫_ℂ = starRingEnd ℂ (∫ u : G, ⟪x, act u T y⟫_ℂ ∂μ) := by
      have h := congrArg (fun f : StrongDual ℂ H ↦ f x)
        ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func T y))
      rw [InnerProductSpace.toDual_apply_apply] at h
      exact h
    rw [← inner_conj_symm, h0, Complex.conj_conj]
  have hΦ_add (T S : H →L[ℂ] H) : Φfun (T + S) = Φfun T + Φfun S :=
    ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ by
      rw [add_apply, inner_add_right, hΦ_inner, hΦ_inner, hΦ_inner]
      have h : (fun u : G ↦ ⟪x, act u (T + S) y⟫_ℂ) =
          (fun u : G ↦ ⟪x, act u T y⟫_ℂ + ⟪x, act u S y⟫_ℂ) := by
        ext u; simp [act, mul_add, add_mul]
      rw [h, integral_add (hint T x y) (hint S x y)]
  have hΦ_smul (c : ℂ) (T : H →L[ℂ] H) : Φfun (c • T) = c • Φfun T :=
    ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ by
      rw [smul_apply, inner_smul_right, hΦ_inner, hΦ_inner]
      have h : (fun u : G ↦ ⟪x, act u (c • T) y⟫_ℂ) =
          (fun u : G ↦ c * ⟪x, act u T y⟫_ℂ) := by
        ext u; simp [act]
      rw [h, integral_const_mul]
  let Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    { toLinearMap := { toFun := Φfun, map_add' := hΦ_add, map_smul' := hΦ_smul }
      map_cstarMatrix_nonneg' := fun k Y hY ↦ by
        rw [CStarMatrix.nonneg_iff_forall_sum_inner_nonneg]
        intro v
        have hsum_int : Integrable (fun u : G ↦
            ∑ i : Fin k, ∑ j : Fin k, ⟪v i, act u (Y i j) (v j)⟫_ℂ) μ :=
          integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            hint (Y i j) (v i) (v j)
        have hsum_eq : (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φfun (Y i j) (v j)⟫_ℂ) =
            ∫ u : G, ∑ i : Fin k, ∑ j : Fin k, ⟪v i, act u (Y i j) (v j)⟫_ℂ ∂μ := by
          simp_rw [hΦ_inner]
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            hint (Y i j) (v i) (v j)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (integral_finsetSum _ fun j _ ↦ hint (Y i j) (v i) (v j)).symm
        change 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φfun (Y i j) (v j)⟫_ℂ
        rw [hsum_eq]
        have hpt (u : G) :
            0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, act u (Y i j) (v j)⟫_ℂ := by
          have heq : (∑ i : Fin k, ∑ j : Fin k, ⟪v i, act u (Y i j) (v j)⟫_ℂ) =
              ∑ i : Fin k, ∑ j : Fin k,
                ⟪(star (u.val.val : H →L[ℂ] H)) (v i), Y i j ((star u.val.val) (v j))⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [act, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint]
            exact (ContinuousLinearMap.adjoint_inner_left (u.val.val : H →L[ℂ] H) _ _).symm
          rw [heq]
          exact CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp hY
            (fun i ↦ (star (u.val.val : H →L[ℂ] H)) (v i))
        have hre_eq : (∫ u : G, ∑ i : Fin k, ∑ j : Fin k,
            ⟪v i, act u (Y i j) (v j)⟫_ℂ ∂μ).re =
            ∫ u : G, (∑ i : Fin k, ∑ j : Fin k,
              ⟪v i, act u (Y i j) (v j)⟫_ℂ).re ∂μ :=
          (Complex.reCLM.integral_comp_comm hsum_int).symm
        have him_eq : (∫ u : G, ∑ i : Fin k, ∑ j : Fin k,
            ⟪v i, act u (Y i j) (v j)⟫_ℂ ∂μ).im =
            ∫ u : G, (∑ i : Fin k, ∑ j : Fin k,
              ⟪v i, act u (Y i j) (v j)⟫_ℂ).im ∂μ :=
          (Complex.imCLM.integral_comp_comm hsum_int).symm
        rw [Complex.nonneg_iff, hre_eq, him_eq]
        refine ⟨integral_nonneg fun u ↦ (Complex.nonneg_iff.mp (hpt u)).1, ?_⟩
        have hz : (fun u : G ↦ (∑ i : Fin k, ∑ j : Fin k,
            ⟪v i, act u (Y i j) (v j)⟫_ℂ).im) = 0 := by
          ext u; exact (Complex.nonneg_iff.mp (hpt u)).2.symm
        rw [hz]
        simp }
  refine ⟨Φ, fun T ↦ LinearMap.mkContinuous_norm_le _ (norm_nonneg T) (hΦ_norm_pt T), ?_, ?_⟩
  · intro T
    rw [Set.mem_centralizer_iff]
    intro a ha
    obtain ⟨us, cs, ha_eq, hus⟩ := exists_sum_four_unitary_clm F ha
    have hcomm_u (v : G) : v.val.val * Φfun T = Φfun T * v.val.val := by
      have hv1 : star v.val.val * v.val.val = 1 := congrArg Subtype.val v.property.1
      have hv_eq : v.val.val * Φfun T = (v.val.val * Φfun T * star v.val.val) * v.val.val := by
        calc v.val.val * Φfun T
            = (v.val.val * Φfun T) * (star v.val.val * v.val.val) := by rw [hv1, mul_one]
          _ = (v.val.val * Φfun T * star v.val.val) * v.val.val := by simp only [mul_assoc]
      have hconj : v.val.val * Φfun T * star v.val.val = Φfun T :=
        ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ by
          change ⟪x, v.val.val (Φfun T (star v.val.val y))⟫_ℂ = ⟪x, Φfun T y⟫_ℂ
          rw [ContinuousLinearMap.star_eq_adjoint]
          have h1 : ⟪x, v.val.val (Φfun T (v.val.val.adjoint y))⟫_ℂ =
              ⟪v.val.val.adjoint x, Φfun T (v.val.val.adjoint y)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left v.val.val _ _).symm
          rw [h1, hΦ_inner, hΦ_inner]
          have hfn : (fun u : G ↦ ⟪v.val.val.adjoint x, act u T (v.val.val.adjoint y)⟫_ℂ) =
              fun u : G ↦ ⟪x, act (v * u) T y⟫_ℂ := by
            ext u
            have hvu : (v * u).val.val = v.val.val * u.val.val := rfl
            have hvus : star (v * u).val.val = star u.val.val * star v.val.val := by
              rw [hvu, star_mul]
            change _ = ⟪x, (v.val.val * u.val.val) (T (star (v * u).val.val y))⟫_ℂ
            rw [mul_apply_eq_comp, hvus, mul_apply_eq_comp,
              ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
              ContinuousLinearMap.star_eq_adjoint]
            rfl
          rw [hfn]
          exact MeasureTheory.integral_mul_left_eq_self (μ := μ)
            (fun w : G ↦ ⟪x, act w T y⟫_ℂ) v
      rw [hv_eq, hconj]
    rw [ha_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    let ui : G := ⟨⟨us i, (hus i).1⟩, Subtype.ext (hus i).2.1, Subtype.ext (hus i).2.2⟩
    exact congrArg (cs i • ·) (hcomm_u ui)
  · intro b hb
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Φfun b y⟫_ℂ = ⟪x, b y⟫_ℂ
    rw [hΦ_inner]
    have hconst : (fun u : G ↦ ⟪x, act u b y⟫_ℂ) = fun _ : G ↦ ⟪x, b y⟫_ℂ := by
      ext u
      have hcomm : b * u.val.val = u.val.val * b :=
        (Set.mem_centralizer_iff.mp hb u.val.val u.val.property).symm
      have hu1 : u.val.val * star u.val.val = 1 := congrArg Subtype.val u.property.2
      have hact : act u b = b := by
        dsimp only [act]
        rw [← hcomm, mul_assoc, hu1, mul_one]
      rw [hact]
    rw [hconst, MeasureTheory.integral_const]
    simp [Measure.real, hμ_univ]

/-- Every approximately finite-dimensional concrete von Neumann algebra is injective. -/
theorem IsAFD.isInjective {M : VonNeumannAlgebra H} (hM : M.IsAFD) : M.IsInjective := by
  classical
  obtain ⟨F, hmono, hfin, hadj⟩ := hM
  let Φ : ℕ → (H →L[ℂ] H) →CP (H →L[ℂ] H) := fun n ↦ by
    have _ := hfin n
    exact (unitaryHaarAvgCP (F n)).val
  have hΦ_norm (n : ℕ) (T : H →L[ℂ] H) : ‖Φ n T‖ ≤ ‖T‖ := by
    have _ := hfin n
    exact (unitaryHaarAvgCP (F n)).property.1 T
  have hΦ_cent (n : ℕ) (T : H →L[ℂ] H) : Φ n T ∈ (F n : Set (H →L[ℂ] H)).centralizer := by
    have _ := hfin n
    exact (unitaryHaarAvgCP (F n)).property.2.1 T
  have hΦ_fix (n : ℕ) {b : H →L[ℂ] H} (hb : b ∈ (F n : Set (H →L[ℂ] H)).centralizer) :
      Φ n b = b := by
    have _ := hfin n
    exact (unitaryHaarAvgCP (F n)).property.2.2 b hb
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hex_lim (T : H →L[ℂ] H) : ∃ S : H →L[ℂ] H, ‖S‖ ≤ ‖T‖ ∧
      Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ n T)) (𝒰 : Filter ℕ)
        (𝓝 (ContinuousLinearMapWOT.ofCLM S)) := by
    let K : Set (H →WOT[ℂ] H) :=
      ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) ‖T‖
    have hK_comp : IsCompact K := ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 ‖T‖
    have hmemK : K ∈ 𝒰.map (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ n T)) := by
      refine Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ ?_)
      exact ⟨Φ n T, mem_closedBall_zero_iff.mpr (hΦ_norm n T), rfl⟩
    obtain ⟨w, ⟨S, hSball, rfl⟩, hw⟩ :=
      hK_comp.ultrafilter_le_nhds _ (le_principal_iff.mpr hmemK)
    exact ⟨S, mem_closedBall_zero_iff.mp hSball, by rwa [Ultrafilter.coe_map] at hw⟩
  choose Ψfun hΨ_norm hΨ_lim using hex_lim
  have hΨ_comm (T : H →L[ℂ] H) : Ψfun T ∈ M.commutant := by
    rw [← hadj, ← SetLike.mem_coe, coe_commutant_adjoin]
    have hstar : star (⋃ n, (F n : Set (H →L[ℂ] H))) ⊆ ⋃ n, (F n : Set (H →L[ℂ] H)) := by
      rintro x hx
      rcases Set.mem_iUnion.mp (Set.mem_star.mp hx) with ⟨m, hm⟩
      exact Set.mem_iUnion.mpr ⟨m, by simpa using star_mem hm⟩
    rw [Set.union_eq_self_of_subset_right hstar, Set.mem_centralizer_iff]
    intro a ha
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    change ⟪ξ, a (Ψfun T η)⟫_ℂ = ⟪ξ, Ψfun T (a η)⟫_ℂ
    have h1 : Tendsto (fun n ↦ ⟪(star a) ξ, Φ n T η⟫_ℂ) (𝒰 : Filter ℕ)
        (𝓝 ⟪(star a) ξ, Ψfun T η⟫_ℂ) :=
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp (hΨ_lim T)) η ((star a) ξ)
    have h2 : Tendsto (fun n ↦ ⟪ξ, Φ n T (a η)⟫_ℂ) (𝒰 : Filter ℕ)
        (𝓝 ⟪ξ, Ψfun T (a η)⟫_ℂ) :=
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp (hΨ_lim T)) (a η) ξ
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ⟪(star a) ξ, Φ n T η⟫_ℂ = ⟪ξ, Φ n T (a η)⟫_ℂ := by
      refine h𝒰_le (Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
      have ha_n : a ∈ F n := hmono hn hm
      have hcomm := Set.mem_centralizer_iff.mp (hΦ_cent n T) a ha_n
      have hLHS : ⟪(star a) ξ, Φ n T η⟫_ℂ = ⟪ξ, (a * Φ n T) η⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        rfl
      rw [hLHS, hcomm]
      rfl
    have heq := tendsto_nhds_unique (h1.congr' hev) h2
    have hLHS' : ⟪(star a) ξ, Ψfun T η⟫_ℂ = ⟪ξ, a (Ψfun T η)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rwa [← hLHS']
  let Ψlin : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := Ψfun
      map_add' := fun T S ↦ ContinuousLinearMapWOT.ofCLM_injective <|
        tendsto_nhds_unique (hΨ_lim (T + S)) <| by
          simpa only [map_add, ContinuousLinearMapWOT.ofCLM_add] using (hΨ_lim T).add (hΨ_lim S)
      map_smul' := fun c T ↦ ContinuousLinearMapWOT.ofCLM_injective <|
        tendsto_nhds_unique (hΨ_lim (c • T)) <| by
          simpa only [map_smul, ContinuousLinearMapWOT.ofCLM_smul, RingHom.id_apply] using
            (hΨ_lim T).const_smul c }
  let Ψ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    { toLinearMap := Ψlin
      map_cstarMatrix_nonneg' := fun k Y hY ↦ by
        rw [CStarMatrix.nonneg_iff_forall_sum_inner_nonneg]
        intro v
        have hnonneg (n : ℕ) :
            0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ n (Y i j) (v j)⟫_ℂ :=
          CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp
            ((Φ n).map_cstarMatrix_nonneg Y hY) v
        have htend : Tendsto (fun n ↦
            ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ n (Y i j) (v j)⟫_ℂ)
            (𝒰 : Filter ℕ)
            (𝓝 (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Ψfun (Y i j) (v j)⟫_ℂ)) :=
          tendsto_finsetSum Finset.univ fun i _ ↦
            tendsto_finsetSum Finset.univ fun j _ ↦
              (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
                (hΨ_lim (Y i j))) (v j) (v i)
        have htend_re : Tendsto (fun n ↦
            (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ n (Y i j) (v j)⟫_ℂ).re)
            (𝒰 : Filter ℕ)
            (𝓝 (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Ψfun (Y i j) (v j)⟫_ℂ).re) :=
          Complex.continuous_re.continuousAt.tendsto.comp htend
        have hre : (0 : ℝ) ≤ (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Ψfun (Y i j) (v j)⟫_ℂ).re :=
          le_of_tendsto_of_tendsto tendsto_const_nhds htend_re
            (Eventually.of_forall fun n ↦ (Complex.nonneg_iff.mp (hnonneg n)).1)
        have him : (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Ψfun (Y i j) (v j)⟫_ℂ).im = 0 :=
          tendsto_nhds_unique ((Complex.continuous_im.continuousAt.tendsto.comp htend).congr
            fun n ↦ (Complex.nonneg_iff.mp (hnonneg n)).2.symm) tendsto_const_nhds
        exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩ }
  have hM'_inj : M.commutant.IsInjective := by
    refine PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection Ψ hΨ_comm fun b hb ↦ ?_
    have hb_cent : ∀ n, b ∈ (F n : Set (H →L[ℂ] H)).centralizer := fun n ↦ by
      have hb' : b ∈ (adjoin (⋃ k, (F k : Set (H →L[ℂ] H)))).commutant := by rwa [hadj]
      rw [← SetLike.mem_coe, coe_commutant_adjoin] at hb'
      exact Set.mem_centralizer_iff.mpr fun a ha ↦
        Set.mem_centralizer_iff.mp hb' a (Or.inl (Set.mem_iUnion.mpr ⟨n, ha⟩))
    have hconst : (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ n b)) =
        fun _ ↦ ContinuousLinearMapWOT.ofCLM b := by
      ext n; rw [hΦ_fix n (hb_cent n)]
    have h1 := hΨ_lim b
    rw [hconst] at h1
    exact ContinuousLinearMapWOT.ofCLM_injective (tendsto_nhds_unique h1 tendsto_const_nhds)
  exact (connes_injective_commutant_iff_proof M).mpr hM'_inj

end AFDToInjective

section UniverseReduction

private lemma countable_of_orthonormal_sep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeparableSpace H] {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) :
    Countable ι := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hchoose (i : ι) : ∃ d ∈ D, dist d (e i) < (1 : ℝ) / 2 := by
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense (e i) (1 / 2) (by norm_num)
    exact ⟨d, hdD, by simpa [Metric.mem_ball] using hdB⟩
  let f : ι → D := fun i ↦ ⟨(hchoose i).choose, (hchoose i).choose_spec.1⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hd_eq : (hchoose i).choose = (hchoose j).choose := congrArg Subtype.val hij
    have h1 : dist (hchoose i).choose (e i) < 1 / 2 := (hchoose i).choose_spec.2
    have h2 : dist (hchoose j).choose (e j) < 1 / 2 := (hchoose j).choose_spec.2
    rw [← hd_eq] at h2
    have hdist : dist (e i) (e j) < 1 := calc
      dist (e i) (e j) ≤ dist (e i) (hchoose i).choose + dist (hchoose i).choose (e j) :=
        dist_triangle _ _ _
      _ = dist (hchoose i).choose (e i) + dist (hchoose i).choose (e j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
    have hsq : ‖e i - e j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, he.1 i, he.1 j, he.2 hne]
      norm_num
    rw [dist_eq_norm] at hdist
    nlinarith [norm_nonneg (e i - e j)]
  have _ : Countable D := hD_cnt.to_subtype
  exact Function.Injective.countable hf_inj

/-- **Universe reduction**: if `IsInjective → IsAFD` holds for all concrete von Neumann algebras
acting on separable complex Hilbert spaces in universe `0`, then `IsInjective ↔ IsAFD` holds in
arbitrary universe `u`. -/
theorem isInjective_iff_isAFD_of_universeZero
    (h0 : ∀ {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
      [SeparableSpace H₀] (M₀ : VonNeumannAlgebra H₀), M₀.IsInjective → M₀.IsAFD)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (M : VonNeumannAlgebra H) :
    M.IsInjective ↔ M.IsAFD := by
  classical
  refine ⟨fun hM ↦ ?_, IsAFD.isInjective⟩
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have _ : Countable w := countable_of_orthonormal_sep b.orthonormal
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat w
  let e : w ≃ Set.range f := Equiv.ofInjective f hf
  have hortho : Orthonormal ℂ (fun x : Set.range f ↦ b (e.symm x)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [orthonormal_iff_ite.mp b.orthonormal]
    simp [e.symm.injective.eq_iff]
  have hdense : ⊤ ≤ (Submodule.span ℂ
      (Set.range (fun x : Set.range f ↦ b (e.symm x)))).topologicalClosure := by
    have hrange : Set.range (fun x : Set.range f ↦ b (e.symm x)) = Set.range b := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨e.symm x, rfl⟩
      · rintro ⟨z, rfl⟩; exact ⟨e z, by simp⟩
    rw [hrange]
    exact b.dense_span.ge
  let b' : HilbertBasis (Set.range f) ℂ H := HilbertBasis.mk hortho hdense
  let U : H ≃ₗᵢ[ℂ] lp (fun _ : Set.range f ↦ ℂ) 2 := b'.repr
  have _ : SeparableSpace (lp (fun _ : Set.range f ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  rw [← isAFD_mapLinearIsometryEquiv_iff U]
  exact h0 (M.mapLinearIsometryEquiv U) ((isInjective_mapLinearIsometryEquiv_iff U).mpr hM)

end UniverseReduction

end VonNeumannAlgebra
