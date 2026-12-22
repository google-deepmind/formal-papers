module

public import PaperLib.Analysis.NonlinearParabolicRegularity.DomainRegularity
public import PaperLib.Analysis.NonlinearParabolicRegularity.SeeleyExtension
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Compactness
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative

/-!
# Spectral Resolution of the Neumann Laplacian on Smooth Connected Domains

This module develops the complete `L²` spectral theory and smooth eigenfunction estimates for the
Neumann Laplacian `-Δ_N` on a smooth bounded connected domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **Rellich–Kondrachov compactness and Poincaré–Wirtinger inequality** on smooth bounded domains
   (`isCompactOperator_valueL_smoothDomain`, `exists_poincare_wirtinger_smoothDomain`).
2. **Neumann resolvent and all-order elliptic bootstrap** (`shiftedNeumannForm`,
   `neumannResolventMap`,
   `exists_neumannResolventLift`, `exists_neumannIterResolvent`) lifting `(-Δ_N + I)⁻¹` continuously
   from `W^{k,2}(Ω)` to `W^{k+2,2}(Ω)` via `exists_wkp_of_isDomainDivSol` and the closed-graph
   theorem.
3. **Compactly supported global `C^∞(ℝⁿ)` representatives with uniform Sobolev `C^j(ℝⁿ)` bounds**
   (`exists_globalCompactSmooth_sobolev_bounds`), reusable for both scalar Neumann and tangential
   Hodge eigenfunctions.
4. **Neumann eigenbasis (`NeumannEigenbasis`, `exists_neumannEigenbasis`)**: orthonormal
   Hilbert basis `{φ_i}` of `L²(Ω)` with eigenvalues `λ_i ≥ 0`, unique zero-mode `zeroIdx` with
   `φ_{zeroIdx} = ±|Ω|^{-1/2}` on `closure Ω`, strict Poincaré spectral gap `gap > 0` on
   `i ≠ zeroIdx`, classical eigenfunction equation `-Δ φ_i = λ_i φ_i` on `closure Ω`, homogeneous
   Neumann boundary condition `⟨∇ φ_i, ∇ρ⟩ = 0` on `frontier Ω`, global polynomial `C^j(ℝⁿ)` bounds
   `‖D^j φ_i(x)‖ ≤ C_j (1 + λ_i)^{d_j}`, and trace-class summability `∑_i (1 + λ_i)^{-N} < ∞`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal ZeroAtInfty

namespace TauCeti.PDE

private theorem ae_of_ae_restrict_top {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {p : E → Prop}
    (h : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens E) : Set E)), p x) : ∀ᵐ x ∂μ, p x := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

/-! ### Section 1: Rellich–Kondrachov and Poincaré–Wirtinger on Smooth Domains -/

/-- **Rellich–Kondrachov compactness on smooth bounded domains**: `W^{1,2}(Ω) → L²(Ω)` is a
compact operator. -/
theorem isCompactOperator_valueL_smoothDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (Omega := Ω) (p := 2)) := by
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension hn hΩ
  let E1 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 := E 1
  have hK : IsCompactOperator
      ((W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := Ω) (p := 2)).comp
        (W1p.restrictL (le_top : Ω ≤ ⊤))) :=
    W1p.isCompactOperator_value_restrictL hΩ.isCompact_closure (subset_univ _)
  have heq : (W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (Omega := Ω) (p := 2)) =
      ((W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (Omega := Ω) (p := 2)).comp (W1p.restrictL (le_top : Ω ≤ ⊤))).comp E1 := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h1 : W1p.restrictL (le_top : Ω ≤ ⊤) (E1 u) = u := by
      refine W1p.ext_value (Lp.ext ?_)
      let u' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 1 := u
      have hA := W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (E1 u)
      have hB := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) 1 (E 1 u')
      rw [hres 1 u', Wkp.value_one u', Wkp.value_one (E 1 u')] at hB
      exact hA.trans hB.symm
    rw [h1]
  rw [heq]
  exact hK.comp_clm E1

/-- The embedding `W^{1,2}(Ω) → L²(Ω)` has dense range. -/
theorem denseRange_valueL_smoothDomain {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    DenseRange (W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (Omega := Ω) (p := 2)) := by
  refine (W1p0.denseRange_valueL_two (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (Omega := Ω)).mono ?_
  rintro _ ⟨⟨u, _⟩, rfl⟩
  exact ⟨u, by rw [W1p0.valueL_apply]⟩

/-- **Poincaré–Wirtinger inequality on smooth connected domains**: there exists `C ≥ 0` such that
every `u ∈ W^{1,2}(Ω)` satisfies `‖u - ⨍_Ω u‖_{L²(Ω)} ≤ C ‖∇u‖_{L²(Ω)}`. -/
theorem exists_poincare_wirtinger_smoothDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2),
        ‖W1p.value u - Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u y)‖ ≤
          C * ‖W1p.gradient u‖ := by
  have hK := isCompactOperator_valueL_smoothDomain hn hΩ.isSmoothBoundedDomain
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ≠ (⊤ : ℝ≥0∞) :=
    hΩ.isBounded.measure_lt_top.ne
  have hpos : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    (Ω.isOpen.measure_pos volume hΩ.nonempty).ne'
  obtain ⟨C, hC_nn, hPW⟩ := W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator
    hK hΩ.isConnected.isPreconnected hfin Subset.rfl hpos
  refine ⟨C, hC_nn, fun u ↦ ?_⟩
  let avg : ℝ := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u y
  let d : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    W1p.value u - Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) avg
  have h1 := hPW u
  have heq : (fun x ↦ W1p.value u x - avg) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      (d : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [Lp.coeFn_sub (W1p.value u) (Lp.const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) avg),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) avg] with x hsub hc
    dsimp only [d]
    rw [hsub, Pi.sub_apply, hc, Function.const_apply]
  rw [eLpNorm_congr_ae heq, ← Lp.eNorm_def] at h1
  have h2 : ENNReal.ofReal ‖d‖ ≤ ENNReal.ofReal (C * ‖W1p.gradient u‖) := by
    rw [ENNReal.ofReal_mul hC_nn, ofReal_norm, ofReal_norm]
    exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (norm_nonneg _))).mp h2

/-! ### Section 2: Neumann Bilinear Form, Resolvent, and Elliptic Bootstrap -/

/-- The shifted Neumann Dirichlet form `B(u, v) = ∫_Ω ⟨∇u, ∇v⟩ + ∫_Ω u v`, which coincides with
the Hilbert inner product on `W^{1,2}(Ω)`. -/
def shiftedNeumannForm {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ] ℝ :=
  innerSL ℝ

@[simp] theorem shiftedNeumannForm_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    shiftedNeumannForm Ω u v = ⟪u, v⟫_ℝ := by rw [shiftedNeumannForm]; rfl

theorem neumannForm_eq_integrals {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    shiftedNeumannForm Ω u v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u x * W1p.value v x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) := by
  rw [shiftedNeumannForm_apply, W1p.inner_eq_inner_value_add_inner_gradient,
    W1p.inner_value_eq_setIntegral, L2.inner_def]

theorem isCoercive_shiftedNeumannForm {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsCoercive (shiftedNeumannForm Ω) :=
  ⟨1, zero_lt_one, fun u ↦ by
    rw [shiftedNeumannForm_apply, real_inner_self_eq_norm_sq, one_mul, sq]⟩

theorem shiftedNeumannForm_symm {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    shiftedNeumannForm Ω u v = shiftedNeumannForm Ω v u :=
  real_inner_comm v u

/-- The Neumann resolvent map `(-Δ_N + I)⁻¹ : L²(Ω) →L[ℝ] W^{1,2}(Ω)`. -/
def neumannResolventMap {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
  (isCoercive_shiftedNeumannForm Ω).formSolutionMap W1p.value

/-- The Neumann resolvent operator `(-Δ_N + I)⁻¹ : L²(Ω) →L[ℝ] L²(Ω)`. -/
def neumannResolventOp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (isCoercive_shiftedNeumannForm Ω).formSolutionOperator W1p.value

theorem neumannResolventOp_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    neumannResolventOp Ω h = W1p.value (neumannResolventMap Ω h) := by
  rw [neumannResolventOp, neumannResolventMap,
    (isCoercive_shiftedNeumannForm Ω).formSolutionOperator_apply]

theorem neumannResolventMap_weak {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    (∫ x in (Ω : Set _), ⟪W1p.gradient (neumannResolventMap Ω h) x, W1p.gradient v x⟫_ℝ) +
      (∫ x in (Ω : Set _), W1p.value (neumannResolventMap Ω h) x * W1p.value v x) =
      ∫ x in (Ω : Set _), h x * W1p.value v x := by
  have h1 := (isCoercive_shiftedNeumannForm Ω).apply_formSolutionMap W1p.value h v
  change shiftedNeumannForm Ω (neumannResolventMap Ω h) v = ⟪h, W1p.value v⟫_ℝ at h1
  rw [neumannForm_eq_integrals, add_comm] at h1
  rw [h1, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

theorem eq_neumannResolventMap_of_weak {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      (∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
        (∫ x in (Ω : Set _), W1p.value u x * W1p.value v x) =
        ∫ x in (Ω : Set _), h x * W1p.value v x) :
    u = neumannResolventMap Ω h := by
  let w := neumannResolventMap Ω h
  have hinner : ∀ v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      ⟪u, v⟫_ℝ = ⟪w, v⟫_ℝ := fun v ↦ by
    rw [← shiftedNeumannForm_apply, neumannForm_eq_integrals, add_comm, hu v,
      ← neumannResolventMap_weak Ω h v, add_comm, ← neumannForm_eq_integrals,
      shiftedNeumannForm_apply]
  have hd : ⟪u - w, u - w⟫_ℝ = 0 := by rw [inner_sub_left, hinner (u - w), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)

/-- Helper: existence of the `W^{k+2,2}(Ω)` lift of `neumannResolventMap Ω (Wkp.value k f)`. -/
private theorem exists_neumannResolvent_wkp {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∀ (k : ℕ) (f : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k),
      ∃ U : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 2),
        Wkp.firstOrder (k + 1) U = neumannResolventMap Ω (Wkp.value k f)
  | 0, f => by
    let u := neumannResolventMap Ω (Wkp.value 0 f)
    let rhs : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 0 := f - W1p.value u
    have hsol : IsDomainDivSol Ω false (Wkp.value 0 rhs)
        (fun _ ↦ Wkp.firstOrder 0 (0 : Wkp volume Ω 2 1)) u := by
      rw [isDomainDivSol_iff]
      refine ⟨(fun h ↦ by cases h), fun v _ ↦ ?_⟩
      have hw := neumannResolventMap_weak Ω (Wkp.value 0 f) v
      have hG0 : ∀ j : Fin n, ∫ x in (Ω : Set _),
          W1p.value (Wkp.firstOrder 0 (0 : Wkp volume Ω 2 1)) x *
            ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0 := fun j ↦ by
        refine integral_eq_zero_of_ae ?_
        filter_upwards
          [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
        have h0 : W1p.value (Wkp.firstOrder 0 (0 : Wkp volume Ω 2 1)) = 0 := by
          rw [Wkp.value_firstOrder 0 (0 : Wkp volume Ω 2 1), ← Wkp.valueL_apply, map_zero]
        rw [h0, hx, Pi.zero_apply, zero_mul]
      simp_rw [hG0, Finset.sum_const_zero, add_zero]
      have hint1 : IntegrableOn (fun x ↦ Wkp.value 0 f x * W1p.value v x) (Ω : Set _) :=
        (Lp.memLp (Wkp.value 0 f)).integrable_mul (Lp.memLp (W1p.value v))
      have hint2 : IntegrableOn (fun x ↦ W1p.value u x * W1p.value v x) (Ω : Set _) :=
        (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))
      have hrhs : ∫ x in (Ω : Set _), Wkp.value 0 rhs x * W1p.value v x =
          (∫ x in (Ω : Set _), Wkp.value 0 f x * W1p.value v x) -
          (∫ x in (Ω : Set _), W1p.value u x * W1p.value v x) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f (W1p.value u)] with x hx
        rw [Wkp.value_zero, Wkp.value_zero, hx, Pi.sub_apply, sub_mul]
      rw [hrhs]
      linarith
    exact exists_wkp_of_isDomainDivSol hn hΩ false 0 rhs 0 u hsol
  | k + 1, f => by
    obtain ⟨Uprev, hUprev⟩ := exists_neumannResolvent_wkp hn hΩ k (Wkp.lowerOrder k f)
    let u := neumannResolventMap Ω (Wkp.value (k + 1) f)
    have hUprev' : Wkp.firstOrder (k + 1) Uprev = u := by
      simpa only [u, Wkp.value_succ] using hUprev
    let rhs : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 1) :=
      f - Wkp.lowerOrder (k + 1) Uprev
    have hsol : IsDomainDivSol Ω false (Wkp.value (k + 1) rhs)
        (fun _ ↦ Wkp.firstOrder (k + 1) (0 : Wkp volume Ω 2 (k + 2))) u := by
      rw [isDomainDivSol_iff]
      refine ⟨(fun h ↦ by cases h), fun v _ ↦ ?_⟩
      have hw := neumannResolventMap_weak Ω (Wkp.value (k + 1) f) v
      have hG0 : ∀ j : Fin n, ∫ x in (Ω : Set _),
          W1p.value (Wkp.firstOrder (k + 1) (0 : Wkp volume Ω 2 (k + 2))) x *
            ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0 := fun j ↦ by
        refine integral_eq_zero_of_ae ?_
        filter_upwards
          [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
        have h0 : W1p.value (Wkp.firstOrder (k + 1) (0 : Wkp volume Ω 2 (k + 2))) = 0 := by
          simp [← Wkp.firstOrderL_apply]
        rw [h0, hx, Pi.zero_apply, zero_mul]
      simp_rw [hG0, Finset.sum_const_zero, add_zero]
      have hint1 : IntegrableOn (fun x ↦ Wkp.value (k + 1) f x * W1p.value v x) (Ω : Set _) :=
        (Lp.memLp (Wkp.value (k + 1) f)).integrable_mul (Lp.memLp (W1p.value v))
      have hint2 : IntegrableOn (fun x ↦ W1p.value u x * W1p.value v x) (Ω : Set _) :=
        (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))
      have hrhs : ∫ x in (Ω : Set _), Wkp.value (k + 1) rhs x * W1p.value v x =
          (∫ x in (Ω : Set _), Wkp.value (k + 1) f x * W1p.value v x) -
          (∫ x in (Ω : Set _), W1p.value u x * W1p.value v x) := by
        rw [← integral_sub hint1 hint2]
        have hval_rhs : Wkp.value (k + 1) rhs = Wkp.value (k + 1) f - W1p.value u := by
          have hsub : Wkp.value (k + 1) rhs =
              Wkp.value (k + 1) f - Wkp.value (k + 1) (Wkp.lowerOrder (k + 1) Uprev) := by
            simp only [rhs, ← Wkp.valueL_apply, map_sub]
          rw [hsub, ← Wkp.value_succ (k + 1) Uprev, ← Wkp.value_firstOrder (k + 1) Uprev, hUprev']
        rw [hval_rhs]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Wkp.value (k + 1) f) (W1p.value u)] with x hx
        rw [hx, Pi.sub_apply, sub_mul]
      rw [hrhs]
      linarith
    exact exists_wkp_of_isDomainDivSol hn hΩ false (k + 1) rhs 0 u hsol

/-- **Continuous Neumann resolvent lift**: for every `k : ℕ`, `(-Δ_N + I)⁻¹` lifts to a continuous
linear operator `W^{k,2}(Ω) →L[ℝ] W^{k+2,2}(Ω)`. -/
theorem exists_neumannResolventLift {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) (k : ℕ) :
    ∃ R : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k →L[ℝ]
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 2),
      ∀ f, Wkp.firstOrder (k + 1) (R f) = neumannResolventMap Ω (Wkp.value k f) := by
  choose lift hlift using exists_neumannResolvent_wkp hn hΩ k
  let g : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k →ₗ[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 2) :=
    { toFun := lift
      map_add' := fun f₁ f₂ ↦ Wkp.ext (k + 2) <| by
        rw [← Wkp.value_firstOrder (k + 1), hlift (f₁ + f₂)]
        have hv1 : Wkp.value (k + 2) (lift f₁ + lift f₂) =
            W1p.value (Wkp.firstOrder (k + 1) (lift f₁)) +
            W1p.value (Wkp.firstOrder (k + 1) (lift f₂)) := by
          have ha : Wkp.value (k + 2) (lift f₁ + lift f₂) =
              Wkp.value (k + 2) (lift f₁) + Wkp.value (k + 2) (lift f₂) := by
            rw [← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
          rw [ha, ← Wkp.value_firstOrder (k + 1), ← Wkp.value_firstOrder (k + 1)]
        rw [hv1, hlift f₁, hlift f₂]
        simp only [← Wkp.valueL_apply, map_add]
      map_smul' := fun c f ↦ Wkp.ext (k + 2) <| by
        rw [RingHom.id_apply, ← Wkp.value_firstOrder (k + 1), hlift (c • f)]
        have hv1 : Wkp.value (k + 2) (c • lift f) =
            c • W1p.value (Wkp.firstOrder (k + 1) (lift f)) := by
          have hs : Wkp.value (k + 2) (c • lift f) = c • Wkp.value (k + 2) (lift f) := by
            rw [← Wkp.valueL_apply, map_smul, Wkp.valueL_apply]
          rw [hs, ← Wkp.value_firstOrder (k + 1)]
        rw [hv1, hlift f]
        simp only [← Wkp.valueL_apply, map_smul] }
  let R : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 2) :=
    ContinuousLinearMap.ofSeqClosedGraph (g := g) fun seq x y hx hy ↦ by
      have hval1 : Tendsto (fun m ↦ Wkp.value (k + 2) (g (seq m))) atTop
          (𝓝 (Wkp.value (k + 2) y)) := by
        have ht : Tendsto (fun m ↦ Wkp.valueL (k + 2) (g (seq m))) atTop
            (𝓝 (Wkp.valueL (k + 2) y)) :=
          ((Wkp.valueL (k + 2)).continuous.tendsto y).comp hy
        have hfun : (fun m ↦ Wkp.valueL (k + 2) (g (seq m))) =
            fun m ↦ Wkp.value (k + 2) (g (seq m)) := funext fun m ↦ Wkp.valueL_apply (k + 2) _
        rw [hfun, Wkp.valueL_apply] at ht
        exact ht
      have hval2 : Tendsto (fun m ↦ Wkp.value (k + 2) (g (seq m))) atTop
          (𝓝 (Wkp.value (k + 2) (g x))) := by
        have hcomp : (fun m ↦ Wkp.value (k + 2) (g (seq m))) =
            fun m ↦ (W1p.value.comp ((neumannResolventMap Ω).comp (Wkp.valueL k))) (seq m) := by
          funext m
          simp only [ContinuousLinearMap.comp_apply, Wkp.valueL_apply]
          rw [← Wkp.value_firstOrder (k + 1)]
          exact congrArg W1p.value (hlift (seq m))
        have hgx : Wkp.value (k + 2) (g x) =
            (W1p.value.comp ((neumannResolventMap Ω).comp (Wkp.valueL k))) x := by
          simp only [ContinuousLinearMap.comp_apply, Wkp.valueL_apply]
          rw [← Wkp.value_firstOrder (k + 1)]
          exact congrArg W1p.value (hlift x)
        rw [hcomp, hgx]
        exact ((W1p.value.comp ((neumannResolventMap Ω).comp (Wkp.valueL k))).continuous.tendsto
          x).comp hx
      exact Wkp.ext (k + 2) (tendsto_nhds_unique hval1 hval2)
  refine ⟨R, fun f ↦ ?_⟩
  change Wkp.firstOrder (k + 1) (g f) = neumannResolventMap Ω (Wkp.value k f)
  exact hlift f

/-- **Iterated Neumann resolvent**: for every `m : ℕ`, `((-Δ_N + I)⁻¹)^m` lifts to a continuous
linear operator `L²(Ω) →L[ℝ] W^{2m,2}(Ω)`. -/
theorem exists_neumannIterResolvent {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ) :
    ∃ Rm : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (2 * m),
      (Wkp.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := Ω) (p := 2)
        (2 * m)).comp Rm = (neumannResolventOp Ω) ^ m := by
  induction m with
  | zero =>
    refine ⟨ContinuousLinearMap.id ℝ _, ContinuousLinearMap.ext fun h ↦ ?_⟩
    simp only [Nat.mul_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      pow_zero, one_apply_eq_self]
    exact (Wkp.valueL_apply 0 (h : Wkp volume Ω 2 0)).trans (Wkp.value_zero (h : Wkp volume Ω 2 0))
  | succ m ih =>
    obtain ⟨Rm, hRm⟩ := ih
    obtain ⟨Rstep, hRstep⟩ := exists_neumannResolventLift hn hΩ (2 * m)
    refine ⟨Rstep.comp Rm, ContinuousLinearMap.ext fun h ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Wkp.valueL_apply (2 * (m + 1))]
    have hv : Wkp.value (2 * (m + 1)) (Rstep (Rm h)) =
        W1p.value (Wkp.firstOrder (2 * m + 1) (Rstep (Rm h))) :=
      (Wkp.value_firstOrder (2 * m + 1) (Rstep (Rm h))).symm
    have hRm_h : Wkp.value (2 * m) (Rm h) = ((neumannResolventOp Ω) ^ m) h := by
      have hc := congrArg (fun T ↦ T h) hRm
      simpa only [ContinuousLinearMap.comp_apply, Wkp.valueL_apply] using hc
    have hpow : ((neumannResolventOp Ω) ^ (m + 1)) h =
        neumannResolventOp Ω (((neumannResolventOp Ω) ^ m) h) := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [hv, hRstep (Rm h), hRm_h, hpow, neumannResolventOp_apply]

/-! ### Section 3: Compactly Supported Global `C^∞(ℝⁿ)` Representatives and `C^j(ℝⁿ)` Bounds -/

private theorem prod_le_prod_nonneg_spec {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    refine mul_le_mul (hfg a (Finset.mem_cons_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      ((hf a (Finset.mem_cons_self a t)).trans (hfg a (Finset.mem_cons_self a t)))

private theorem norm_multilinear_le_sum_basis_spec {n j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ‖M‖ ≤ ∑ I : Fin j → Fin n,
      |M (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  have hv : ∀ r : Fin j, v r = ∑ k : Fin n, (v r k) • EuclideanSpace.single k (1 : ℝ) := by
    intro r; ext i; simp [Pi.single_apply]
  have hexp : M v = ∑ I : Fin j → Fin n,
      (∏ r : Fin j, v r (I r)) * M (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ)) := by
    have hv_eq : v = fun r ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)),
        (v r k) • EuclideanSpace.single k (1 : ℝ) := funext hv
    conv_lhs => rw [hv_eq]
    rw [M.map_sum_finset]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simpa only [smul_eq_mul] using
      M.map_smul_univ (fun r ↦ v r (I r)) (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
  rw [Real.norm_eq_abs, hexp, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
  rw [abs_mul, Finset.abs_prod, mul_comm |M _|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine prod_le_prod_nonneg_spec (fun r _ ↦ abs_nonneg (v r (I r))) fun r _ ↦ ?_
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (I r)

private def partialTestSpec {n j : ℕ} (I : Fin j → Fin n)
    (f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ
      (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
  TestFunction.mk
    (fun x ↦ ev (iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x))
    (ev.contDiff.comp (f.contDiff.iteratedFDeriv_right (by simp)))
    (HasCompactSupport.comp_left (f.hasCompactSupport.iteratedFDeriv j) (map_zero ev))
    (subset_univ _)

private theorem norm_iteratedFDeriv_iteratedFDeriv_eq_spec {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (j r : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → F) (x : E),
      ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (r + j) f x‖
  | 0, r, F, _, _, f, x => by
    have heq : iteratedFDeriv ℝ 0 f = (continuousMultilinearCurryFin0 ℝ E F).symm ∘ f := by
      ext y v; simp [iteratedFDeriv_zero_apply]
    rw [heq, (continuousMultilinearCurryFin0 ℝ E F).symm.norm_iteratedFDeriv_comp_left, add_zero]
  | j + 1, r, F, _, _, f, x => by
    have heq : iteratedFDeriv ℝ (j + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ j E F).symm ∘ iteratedFDeriv ℝ j (fderiv ℝ f) :=
      funext fun y ↦ iteratedFDeriv_succ_eq_comp_right
    rw [heq, (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_iteratedFDeriv_eq_spec j r (fderiv ℝ f) x, norm_iteratedFDeriv_fderiv,
      Nat.add_assoc]

private theorem norm_ofTestFunctionₗ_partialTest_le_spec {n k j : ℕ} (I : Fin j → Fin n)
    (f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) k
        (partialTestSpec I f)‖ ≤
      (k + 1 : ℝ) *
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) (k + j)
          f‖ := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ
      (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
  have hev_norm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ ?_
    have h1 := M.le_opNorm (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
    have hprod : ∏ r : Fin j, ‖EuclideanSpace.single (I r) (1 : ℝ)‖ = 1 :=
      Finset.prod_eq_one fun r _ ↦ by
        rw [EuclideanSpace.norm_eq]
        simp [PiLp.single_apply]
    simpa [ev, hprod] using h1
  let topO : Opens (EuclideanSpace ℝ (Fin n)) := ⊤
  let wf := Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
    (k + j) f
  let wp := Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
    k (partialTestSpec I f)
  have hwf_ae : (Wkp.value (k + j) wf : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (topO : Set (EuclideanSpace ℝ (Fin n)))] (f : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 f
  have hwp_ae : (Wkp.value k wp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (topO : Set (EuclideanSpace ℝ (Fin n)))]
      (partialTestSpec I f : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 (partialTestSpec I f)
  have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k wp
    ((partialTestSpec I f).contDiff.of_le (by simp)).contDiffOn hwp_ae
  refine hsum.trans ?_
  calc
    ∑ r ∈ Finset.range (k + 1),
        lpNorm (iteratedFDeriv ℝ r (partialTestSpec I f : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n))))
        ≤ ∑ r ∈ Finset.range (k + 1),
            lpNorm (iteratedFDeriv ℝ (r + j) (f : EuclideanSpace ℝ (Fin n) → ℝ)) 2
              (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfin : eLpNorm (iteratedFDeriv ℝ (r + j) (f : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n)))) ≠ (⊤ : ℝ≥0∞) :=
        (Wkp.memLp_iteratedFDeriv_of_contDiffOn (k + j) wf (f.contDiff.of_le (by simp)).contDiffOn
          hwf_ae (r + j) (by omega)).eLpNorm_ne_top
      have hmeas_r : AEStronglyMeasurable
          (iteratedFDeriv ℝ r (partialTestSpec I f : EuclideanSpace ℝ (Fin n) → ℝ))
          (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n)))) :=
        ((partialTestSpec I f).contDiff.continuous_iteratedFDeriv
          (WithTop.coe_le_coe.mpr le_top)).aestronglyMeasurable
      refine ENNReal.toReal_mono hfin (eLpNorm_mono_ae hmeas_r (Eventually.of_forall fun x ↦ ?_))
      have h1 : ‖iteratedFDeriv ℝ r (partialTestSpec I f : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
          ‖ev‖ *
            ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ)) x‖ :=
        ev.norm_iteratedFDeriv_comp_left (n := r)
          ((f.contDiff.iteratedFDeriv_right (by simp)).contDiffAt) (WithTop.coe_le_coe.mpr le_top)
      have h2 : ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ)) x‖ =
          ‖iteratedFDeriv ℝ (r + j) (f : EuclideanSpace ℝ (Fin n) → ℝ) x‖ :=
        norm_iteratedFDeriv_iteratedFDeriv_eq_spec j r (f : EuclideanSpace ℝ (Fin n) → ℝ) x
      exact h1.trans (by rw [h2]; exact mul_le_of_le_one_left (norm_nonneg _) hev_norm)
    _ ≤ ∑ _ ∈ Finset.range (k + 1), ‖wf‖ :=
      Finset.sum_le_sum fun r hr ↦
        Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn (k + j) wf
          (f.contDiff.of_le (by simp)).contDiffOn hwf_ae (r + j)
          (by have := Finset.mem_range.mp hr; omega)
    _ = (k + 1 : ℝ) * ‖wf‖ := by simp

private theorem norm_iteratedFDeriv_testFunction_le_spec {n j : ℕ}
    (hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * (n / 2 + 1))
    (f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
      (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
        ((n / 2 + 1 : ℕ) + 1 : ℝ) *
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
          ((n / 2 + 1) + j) f‖ := by
  let k : ℕ := n / 2 + 1
  refine (norm_multilinear_le_sum_basis_spec _).trans ?_
  have hI : ∀ I : Fin j → Fin n,
      |iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x
        (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))| ≤
      ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * (k + 1 : ℝ) *
        ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖ := by
    intro I
    let wI := Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
      k (partialTestSpec I f)
    have hcont_eq : (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI :
        EuclideanSpace ℝ (Fin n) → ℝ) = partialTestSpec I f := by
      have hae : (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] partialTestSpec I f := by
        refine (Wkp.value_ae_eq_toZeroAtInfty hk wI).symm.trans ?_
        rw [Wkp.value_ofTestFunctionₗ]
        exact ae_of_ae_restrict_top (testFunctionLp_apply_ae
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 (partialTestSpec I f))
      exact Measure.eq_of_ae_eq hae (Wkp.toZeroAtInfty hk wI).continuous
        (partialTestSpec I f).continuous
    have hpt : |partialTestSpec I f x| ≤
        ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI‖ := by
      rw [← hcont_eq, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (Wkp.toZeroAtInfty hk wI).toBCF.norm_coe_le_norm x
    have hpart := norm_ofTestFunctionₗ_partialTest_le_spec (k := k) I f
    calc
      |iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x
          (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))|
          = |partialTestSpec I f x| := rfl
      _ ≤ ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI‖ := hpt
      _ ≤ ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ‖wI‖ :=
          (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk).le_opNorm wI
      _ ≤ ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
            ((k + 1 : ℝ) * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖) :=
          mul_le_mul_of_nonneg_left hpart (norm_nonneg _)
      _ = ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * (k + 1 : ℝ) *
            ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖ := by ring
  calc
    ∑ I : Fin j → Fin n,
        |iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x
          (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))|
        ≤ ∑ _ : Fin j → Fin n,
            (‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * (k + 1 : ℝ) *
              ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖) :=
          Finset.sum_le_sum fun I _ ↦ hI I
    _ = (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
          ((k : ℝ) + 1) * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖ := by
          simp [Fintype.card_fin, mul_assoc]

/-- **Global compactly supported `C^∞(ℝⁿ)` representatives with uniform `C^j(ℝⁿ)` Sobolev bounds**:
on a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), there exist universal constants `C : ℕ → ℝ` such
that any function `u` admitting compatible lifts `w m ∈ W^{m,2}(Ω)` for every `m` has a compactly
supported smooth representative `g ∈ C_c^∞(ℝⁿ)` agreeing with `u` a.e. on `Ω` and satisfying
`‖D^j g(x)‖ ≤ C j * ‖w ((n / 2 + 1) + j)‖` for EVERY `j : ℕ` and EVERY `x ∈ ℝⁿ`. -/
theorem exists_globalCompactSmooth_sobolev_bounds {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (w : ∀ m, Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m),
        (∀ m, (Wkp.value m (w m) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin n)))] u) →
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
          u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] g ∧
          ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)),
            ‖iteratedFDeriv ℝ j g x‖ ≤ C j * ‖w ((n / 2 + 1) + j)‖ := by
  obtain ⟨E, hres, hlow⟩ := exists_smoothDomainSeeleyExtension hn hΩ
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hcl_sub : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) :=
    closure_minimal (hR₀.trans (Metric.closedBall_subset_closedBall
      (by linarith [le_max_right 1 R₀]))) Metric.isClosed_closedBall
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨R + 1, R + 2, by linarith, by linarith⟩
  let B₃ : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 3), Metric.isOpen_ball⟩
  have hB₃_cpt : IsCompact (closure (B₃ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isCompact_closedBall 0 (R + 3)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  let M : ∀ m, Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) B₃ 2 m →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) B₃ 2 m := fun m ↦
    Wkp.contDiffOnSMulL uniqueDiffOn_univ hB₃_cpt (subset_univ _) m χ.contDiff.contDiffOn
  let k : ℕ := n / 2 + 1
  have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * k := by
    rw [finrank_euclideanSpace_fin]; omega
  let C : ℕ → ℝ := fun j ↦
    (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ((k : ℝ) + 1) *
      (‖M (k + j)‖ * ‖Wkp.restrictL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (le_top : B₃ ≤ ⊤) (p := 2) (k + j)‖ * ‖E (k + j)‖)
  refine ⟨C, fun j ↦ by positivity, fun u w hw ↦ ?_⟩
  have hw_low : ∀ m, Wkp.lowerOrder m (w (m + 1)) = w m := fun m ↦ by
    refine Wkp.ext m (Lp.ext ?_)
    rw [← Wkp.value_succ]
    exact (hw (m + 1)).trans (hw m).symm
  have hE_val : ∀ m, Wkp.value m (E m (w m)) = Wkp.value 0 (E 0 (w 0)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Wkp.value_succ, hlow m (w (m + 1)), hw_low m, ih]
  obtain ⟨g₀, hg₀_on, hvg₀⟩ := TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp
    (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (u := (Wkp.value 0 (E 0 (w 0)) : EuclideanSpace ℝ (Fin n) → ℝ))
    fun m ↦ ⟨E m (w m), by rw [hE_val m]⟩
  have hg₀_cd : ContDiff ℝ ∞ g₀ := contDiffOn_univ.mp hg₀_on
  have hvg₀_m : ∀ m, (Wkp.value m (E m (w m)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g₀ :=
    fun m ↦ by
      rw [hE_val m]
      exact ae_of_ae_restrict_top hvg₀
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * g₀ x
  have hg_cd : ContDiff ℝ ∞ g := χ.contDiff.mul hg₀_cd
  have hg_cs : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hg_ts : tsupport g ⊆ (B₃ : Set (EuclideanSpace ℝ (Fin n))) := by
    refine (tsupport_mul_subset_left (f := χ) (g := g₀)).trans ?_
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by linarith)
  have hu_ae_g : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] g := by
    have hres0 : Wkp.restrictL (le_top : Ω ≤ ⊤) 0 (E 0 (w 0)) = w 0 := hres 0 (w 0)
    have hval_res := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) 0 (E 0 (w 0))
    rw [hres0] at hval_res
    filter_upwards [hw 0, hval_res,
      ae_restrict_of_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (hvg₀_m 0),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hxΩ
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (hcl_sub (subset_closure hxΩ))
    change u x = χ x * g₀ x
    rw [hχ1, one_mul]
    exact h1.symm.trans (h2.trans h3)
  refine ⟨g, hg_cd, hg_cs, hu_ae_g, fun j x ↦ ?_⟩
  let φ_B₃ : 𝓓(B₃, ℝ) := TestFunction.mk g hg_cd hg_cs hg_ts
  let φ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.mk g hg_cd hg_cs (subset_univ _)
  have hB₃_eq : Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (p := 2) (k + j) φ_B₃ =
      M (k + j) (Wkp.restrictL (le_top : B₃ ≤ ⊤) (k + j) (E (k + j) (w (k + j)))) := by
    refine Wkp.ext (k + j) (Lp.ext ?_)
    rw [Wkp.value_ofTestFunctionₗ]
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ_B₃,
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hB₃_cpt (subset_univ _) (k + j)
        χ.contDiff.contDiffOn (Wkp.restrictL (le_top : B₃ ≤ ⊤) (k + j) (E (k + j) (w (k + j)))),
      Wkp.value_restrictL_ae (le_top : B₃ ≤ ⊤) (k + j) (E (k + j) (w (k + j))),
      ae_restrict_of_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (hvg₀_m (k + j))] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]; rfl
  have htop_eq : Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (p := 2) (k + j) φ_top =
      (Wkp0.extendByZeroₗᵢ (le_top : B₃ ≤ ⊤) (k + j)
        ⟨Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) φ_B₃,
          Wkp.ofTestFunctionₗ_mem_wkp0Submodule (k + j) φ_B₃⟩ :
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 (k + j)) := by
    refine Wkp.ext (k + j) (Lp.ext ?_)
    rw [Wkp.value_ofTestFunctionₗ, Wkp0.value_extendByZeroₗᵢ, Wkp.value_ofTestFunctionₗ]
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ_top,
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ B₃.isOpen.nullMeasurableSet (subset_univ _)
        (testFunctionLp (mu := volume) 2 φ_B₃),
      ae_restrict_of_ae (μ := volume)
        ((ae_restrict_iff' B₃.isOpen.measurableSet).mp
          (testFunctionLp_apply_ae (mu := volume) 2 φ_B₃))] with y h1 h2 h3
    rw [h1, h2]
    by_cases hy : y ∈ (B₃ : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hy, h3 hy]; rfl
    · rw [indicator_of_notMem hy]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hg_ts hmem)
  have hnorm_top : ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (p := 2) (k + j) φ_top‖ ≤
      ‖M (k + j)‖ * ‖Wkp.restrictL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (le_top : B₃ ≤ ⊤) (p := 2) (k + j)‖ * ‖E (k + j)‖ * ‖w (k + j)‖ := by
    rw [htop_eq, Submodule.norm_coe, LinearIsometry.norm_map]
    change ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) φ_B₃‖ ≤ _
    rw [hB₃_eq]
    calc
      ‖M (k + j) (Wkp.restrictL (le_top : B₃ ≤ ⊤) (k + j) (E (k + j) (w (k + j))))‖
          ≤ ‖M (k + j)‖ * ‖Wkp.restrictL (le_top : B₃ ≤ ⊤) (k + j) (E (k + j) (w (k + j)))‖ :=
        (M (k + j)).le_opNorm _
      _ ≤ ‖M (k + j)‖ * (‖Wkp.restrictL (mu := volume) (le_top : B₃ ≤ ⊤) (p := 2) (k + j)‖ *
            ‖E (k + j) (w (k + j))‖) :=
        mul_le_mul_of_nonneg_left ((Wkp.restrictL _ _).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖M (k + j)‖ * (‖Wkp.restrictL (mu := volume) (le_top : B₃ ≤ ⊤) (p := 2) (k + j)‖ *
            (‖E (k + j)‖ * ‖w (k + j)‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((E (k + j)).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  refine (norm_iteratedFDeriv_testFunction_le_spec hk φ_top x).trans ?_
  calc
    (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ((k : ℝ) + 1) *
        ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) φ_top‖
        ≤ (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ((k : ℝ) + 1) *
            (‖M (k + j)‖ * ‖Wkp.restrictL (mu := volume) (le_top : B₃ ≤ ⊤) (p := 2) (k + j)‖ *
              ‖E (k + j)‖ * ‖w (k + j)‖) :=
      mul_le_mul_of_nonneg_left hnorm_top (by positivity)
    _ = C j * ‖w ((n / 2 + 1) + j)‖ := by simp only [C, k]; ring

/-! ### Section 4: Complete Neumann Spectral Resolution and Trace Summability -/

/-- Complete spectral eigenbasis of the Neumann Laplacian `-Δ_N` on a smooth connected domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) with global smooth defining function `ρ`. -/
structure NeumannEigenbasis {n : ℕ} (hn : 2 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- Index set of orthonormal eigenfunctions in `L²(Ω)`. -/
  idx : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  /-- Orthonormal Hilbert basis of `L²(Ω)` consisting of Neumann eigenfunctions. -/
  basis : HilbertBasis idx ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  /-- Nonnegative Neumann eigenvalues `λ_i ≥ 0`. -/
  eigval : idx → ℝ
  /-- `W^{1,2}(Ω)` lifts of the eigenfunctions. -/
  eigfunW1 : idx → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2
  /-- Smooth compactly supported global `C^∞(ℝⁿ)` representatives `φ_i`. -/
  eigfun : idx → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Strict Poincaré spectral gap `λ₁(Ω) > 0` for non-constant eigenfunctions. -/
  gap : ℝ
  gap_pos : 0 < gap
  /-- Index of the unique constant zero-mode eigenfunction. -/
  zeroIdx : idx
  /-- Sign `±1` of the constant zero-mode eigenfunction. -/
  zeroSign : ℝ
  zeroSign_sq : zeroSign ^ 2 = 1
  eigval_nonneg : ∀ i, 0 ≤ eigval i
  eigval_zeroIdx : eigval zeroIdx = 0
  gap_le : ∀ i, i ≠ zeroIdx → gap ≤ eigval i
  eigfun_zeroIdx : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
    eigfun zeroIdx x =
      zeroSign * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹
  basis_val : ∀ i, W1p.value (eigfunW1 i) = basis i
  eigfun_contDiff : ∀ i, ContDiff ℝ ∞ (eigfun i)
  eigfun_compactSupport : ∀ i, HasCompactSupport (eigfun i)
  eigfun_ae : ∀ i, (basis i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
    (Ω : Set (EuclideanSpace ℝ (Fin n)))] eigfun i
  eigfun_weak : ∀ (i : idx) (v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2),
    ∫ x in (Ω : Set _), ⟪W1p.gradient (eigfunW1 i) x, W1p.gradient v x⟫_ℝ =
      eigval i * ∫ x in (Ω : Set _), basis i x * W1p.value v x
  eigfun_laplacian : ∀ i, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
    Laplacian.laplacian (eigfun i) x = -(eigval i) * eigfun i x
  eigfun_neumann : ∀ i, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ⟪gradient (eigfun i) x, gradient ρ x⟫_ℝ = 0
  /-- Constant `C_j ≥ 0` in the polynomial `C^j(ℝⁿ)` eigenfunction bound. -/
  polyBoundC : ℕ → ℝ
  /-- Polynomial exponent `d_j` in the `C^j(ℝⁿ)` eigenfunction bound. -/
  polyBoundDeg : ℕ → ℕ
  polyBoundC_nonneg : ∀ j, 0 ≤ polyBoundC j
  eigfun_iteratedFDeriv_le : ∀ (j : ℕ) (i : idx) (x : EuclideanSpace ℝ (Fin n)),
    ‖iteratedFDeriv ℝ j (eigfun i) x‖ ≤ polyBoundC j * (1 + eigval i) ^ (polyBoundDeg j)
  /-- Trace-class summability exponent `N` with `∑_i (1 + λ_i)^{-N} < ∞`. -/
  traceOrder : ℕ
  summable_inv_pow : Summable (fun i : idx ↦ (1 + eigval i)⁻¹ ^ traceOrder)

/-- Helper: classical Laplacian PDE and homogeneous Neumann BC from the weak eigenfunction
equation for a smooth compactly supported representative `g`. -/
private theorem classical_neumann_eigenfun_of_weak {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hug : (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] g)
    {lam : ℝ}
    (hweak : ∀ v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ =
        lam * ∫ x in (Ω : Set _), W1p.value u x * W1p.value v x) :
    (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Laplacian.laplacian g x = -lam * g x) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪gradient g x, gradient ρ x⟫_ℝ = 0) := by
  -- Identify `u` with the restriction of `g` to `Ω`, hence `W1p.gradient u =ᵐ ∇g`.
  let φg : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.mk g hg_cd hg_cs (subset_univ _)
  have hu_eq : u = W1p.restrictL (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) φg) := by
    refine W1p.ext_value (Lp.ext ?_)
    exact hug.trans (W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φg).symm
  have hgrad_ae : (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Ω : Set _)] gradient g := by
    rw [hu_eq]
    have h1 := W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) φg)
    have h2 : (W1p.gradient (W1p.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) φg) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] gradient g := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact ae_of_ae_restrict_top (gradientTestFunctionLp_apply_ae (mu := volume) 2 φg)
    exact h1.trans (ae_restrict_of_ae h2)
  have hg_cont2 : ContDiff ℝ 2 g := hg_cd.of_le (by simp)
  have hlap_cont : Continuous (Laplacian.laplacian g) := hg_cont2.continuous_laplacian
  -- Step 1: test against compactly supported `ψ` on `Ω` to get `Δg + lam g = 0` on `closure Ω`.
  have hzero_ae :
      (fun x ↦ Laplacian.laplacian g x + lam * g x) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    have hloc : LocallyIntegrableOn (fun x ↦ Laplacian.laplacian g x + lam * g x) (Ω : Set _) :=
      (hlap_cont.add (continuous_const.mul hg_cd.continuous)).continuousOn.locallyIntegrableOn
        Ω.isOpen.measurableSet
    have hvan := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        fun ψ hψ_cd hψ_cs hψ_sub ↦ by
      let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
        TestFunction.mk ψ hψ_cd hψ_cs (subset_univ _)
      let v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
        W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
      have hv_ae := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : Ω ≤ ⊤) φ
      have hgv_ae : (W1p.gradient v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
          volume.restrict (Ω : Set _)] gradient ψ := by
        have h1 := W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
        have h2 : (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] gradient ψ := by
          rw [W1p.gradient_ofTestFunctionₗ]
          exact ae_of_ae_restrict_top (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
        exact h1.trans (ae_restrict_of_ae h2)
      have hgreen := greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hg_cont2
        (hψ_cd.of_le (by simp))
      have hbd0 : ∫ x, ψ x * ⟪gradient g x, gradient ρ x⟫_ℝ ∂(surfaceMeasure (Ω : Set _)) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))] with x hxfr
        have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hxfr.2 (Ω.isOpen.interior_eq.symm ▸ hψ_sub hmem)
        simp [hψ0]
      rw [hbd0, sub_zero] at hgreen
      have hwv := hweak v
      have hL : ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ =
          ∫ x in (Ω : Set _), ⟪gradient g x, gradient ψ x⟫_ℝ :=
        integral_congr_ae (hgrad_ae.mp (hgv_ae.mono fun x h2 h1 ↦ by dsimp only; rw [h1, h2]))
      have hR : ∫ x in (Ω : Set _), W1p.value u x * W1p.value v x =
          ∫ x in (Ω : Set _), g x * ψ x :=
        integral_congr_ae (hug.mp (hv_ae.mono fun x h2 h1 ↦ by
          dsimp only [v]
          rw [h1, h2]
          rfl))
      rw [hL, hR] at hwv
      have hint_tot : ∫ x, ψ x • (Laplacian.laplacian g x + lam * g x) =
          ∫ x in (Ω : Set _), ψ x * (Laplacian.laplacian g x + lam * g x) := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hψ_sub hmem)
          simp [hψ0]
      have hint_a : IntegrableOn (fun x ↦ Laplacian.laplacian g x * ψ x) (Ω : Set _) :=
        (hlap_cont.mul hψ_cd.continuous).continuousOn.integrableOn_compact
          hΩ.isCompact_closure |>.mono_set subset_closure
      have hint_b : IntegrableOn (fun x ↦ lam * (g x * ψ x)) (Ω : Set _) :=
        ((continuous_const.mul (hg_cd.continuous.mul hψ_cd.continuous)).continuousOn
          |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
      rw [hint_tot]
      have hsplit : (∫ x in (Ω : Set _), ψ x * (Laplacian.laplacian g x + lam * g x)) =
          (∫ x in (Ω : Set _), Laplacian.laplacian g x * ψ x) +
          lam * (∫ x in (Ω : Set _), g x * ψ x) := by
        rw [← integral_const_mul, ← integral_add hint_a hint_b]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [hsplit, hgreen, hwv, neg_add_cancel]
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    exact hvan
  have hlap_Ω : EqOn (Laplacian.laplacian g) (fun x ↦ -lam * g x) (Ω : Set _) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ Ω.isOpen hlap_cont.continuousOn
      (continuous_const.mul hg_cd.continuous).continuousOn
    exact hzero_ae.mono fun x hx ↦ by
      have hx' : Laplacian.laplacian g x + lam * g x = 0 := hx
      linarith
  have hlap_cl : ∀ x ∈ closure (Ω : Set _), Laplacian.laplacian g x = -lam * g x :=
    closure_minimal hlap_Ω
      (isClosed_eq hlap_cont (continuous_const.mul hg_cd.continuous))
  -- Step 2: test against compactly supported smooth `v : ℝⁿ → ℝ` to get Neumann BC on `frontier Ω`.
  refine ⟨hlap_cl, neumann_eq_zero_of_greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hg_cont2 fun v hv_cd hv_cs ↦ ?_⟩
  let φv : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.mk v hv_cd hv_cs (subset_univ _)
  let wv : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φv)
  have hwv_val := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : Ω ≤ ⊤) φv
  have hwv_grad : (W1p.gradient wv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Ω : Set _)] gradient v := by
    have h1 := W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φv)
    have h2 : (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φv) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] gradient v := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact ae_of_ae_restrict_top (gradientTestFunctionLp_apply_ae (mu := volume) 2 φv)
    exact h1.trans (ae_restrict_of_ae h2)
  have h1 := hweak wv
  have hL : ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient wv x⟫_ℝ =
      ∫ x in (Ω : Set _), ⟪gradient g x, gradient v x⟫_ℝ :=
    integral_congr_ae (hgrad_ae.mp (hwv_grad.mono fun x h2 h1 ↦ by dsimp only; rw [h1, h2]))
  have hR : ∫ x in (Ω : Set _), W1p.value u x * W1p.value wv x =
      ∫ x in (Ω : Set _), g x * v x :=
    integral_congr_ae (hug.mp (hwv_val.mono fun x h2 h1 ↦ by
      dsimp only [wv]
      rw [h1, h2]
      rfl))
  rw [hL, hR] at h1
  have hlap_int : ∫ x in (Ω : Set _), Laplacian.laplacian g x * v x =
      -(lam * ∫ x in (Ω : Set _), g x * v x) := by
    rw [← neg_mul, ← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [hlap_Ω hx]; ring
  rw [hlap_int, ← h1]

/-- Helper: trace-class summability `∑_i (1 + λ_i)^{-2M} < ∞` via Bessel's inequality on the
point-evaluation functional of `((−Δ_N + I)⁻¹)^M : L²(Ω) → C₀(ℝⁿ)`. -/
private theorem summable_inv_pow_of_spectral_eval {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {s : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (lam : s → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (φ : s → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_ae : ∀ i, (b i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] φ i)
    (hres_eig : ∀ i, neumannResolventOp Ω (b i) = (1 + lam i)⁻¹ • b i) :
    Summable (fun i : s ↦ (1 + lam i)⁻¹ ^ (2 * (n / 4 + 1))) := by
  let M : ℕ := n / 4 + 1
  have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * (2 * M) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨Rm, hRm⟩ := exists_neumannIterResolvent hn hΩ M
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension hn hΩ
  let S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      C₀(EuclideanSpace ℝ (Fin n), ℝ) :=
    (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk).comp ((E (2 * M)).comp Rm)
  -- For each `i : s`, `S (b i) = (1 + lam i)⁻¹ ^ M * φ i` on `Ω`.
  have hS_eig : ∀ i : s, ∀ x ∈ (Ω : Set _), S (b i) x = (1 + lam i)⁻¹ ^ M * φ i x := by
    intro i
    have hpow : ((neumannResolventOp Ω) ^ M) (b i) = (1 + lam i)⁻¹ ^ M • b i := by
      clear hRm S
      induction M with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ih, map_smul, hres_eig i, smul_smul, ← pow_succ]
    have hae : (S (b i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ (1 + lam i)⁻¹ ^ M * φ i x := by
      have h1 := ae_restrict_of_ae (μ := volume) (s := (Ω : Set _))
        (Wkp.value_ae_eq_toZeroAtInfty hk (E (2 * M) (Rm (b i))))
      have h2 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) (2 * M) (E (2 * M) (Rm (b i)))
      have hRm_bi : Wkp.value (2 * M) (Rm (b i)) = ((neumannResolventOp Ω) ^ M) (b i) := by
        have hc := congrArg (fun T ↦ T (b i)) hRm
        simpa only [ContinuousLinearMap.comp_apply, Wkp.valueL_apply] using hc
      rw [hres (2 * M) (Rm (b i)), hRm_bi, hpow] at h2
      filter_upwards [h1, h2, Lp.coeFn_smul ((1 + lam i)⁻¹ ^ M) (b i), hφ_ae i]
        with x hx1 hx2 hs hφx
      dsimp only [S]
      simp only [ContinuousLinearMap.comp_apply]
      rw [← hx1, ← hx2, hs, Pi.smul_apply, smul_eq_mul, hφx]
    exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen (S (b i)).continuous.continuousOn
      (continuous_const.mul (hφ_cont i)).continuousOn
  -- Pointwise Bessel bound: for every finite `F : Finset s` and `x ∈ Ω`,
  -- `∑ i ∈ F, ((1 + lam i)⁻¹ ^ M * φ i x) ^ 2 ≤ ‖S‖ ^ 2`.
  have hpt_bessel : ∀ (F : Finset s), ∀ x ∈ (Ω : Set _),
      ∑ i ∈ F, ((1 + lam i)⁻¹ ^ M * φ i x) ^ 2 ≤ ‖S‖ ^ 2 := by
    intro F x hxΩ
    let evPt : C₀(EuclideanSpace ℝ (Fin n), ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ f x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun f ↦ by
          rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact f.toBCF.norm_coe_le_norm x
    let ev_x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ] ℝ :=
      evPt.comp S
    let Kx : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (InnerProductSpace.toDual ℝ _).symm ev_x
    have hKx_norm : ‖Kx‖ ≤ ‖S‖ := by
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun h ↦ ?_
      change |S h x| ≤ ‖S‖ * ‖h‖
      rw [← Real.norm_eq_abs]
      calc ‖S h x‖ ≤ ‖S h‖ := by
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact (S h).toBCF.norm_coe_le_norm x
        _ ≤ ‖S‖ * ‖h‖ := S.le_opNorm h
    have hKx_inner : ∀ i : s, ⟪Kx, b i⟫_ℝ = (1 + lam i)⁻¹ ^ M * φ i x := fun i ↦ by
      have h1 : ⟪Kx, b i⟫_ℝ = ev_x (b i) := InnerProductSpace.toDual_symm_apply
      rw [h1]
      exact hS_eig i x hxΩ
    have hsum := b.hasSum_inner_mul_inner Kx Kx
    have hle : ∑ i ∈ F, ⟪Kx, b i⟫_ℝ * ⟪b i, Kx⟫_ℝ ≤ ⟪Kx, Kx⟫_ℝ :=
      sum_le_hasSum F (fun i _ ↦ by
        rw [real_inner_comm Kx (b i)]; exact mul_self_nonneg _) hsum
    have hlhs : ∑ i ∈ F, ((1 + lam i)⁻¹ ^ M * φ i x) ^ 2 =
        ∑ i ∈ F, ⟪Kx, b i⟫_ℝ * ⟪b i, Kx⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_comm Kx (b i), hKx_inner i, sq]
    rw [hlhs]
    refine hle.trans ?_
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hKx_norm 2
  -- Integrate the Bessel bound over `Ω` to bound every finite partial sum!
  refine summable_of_sum_le (fun i ↦ by have := hlam_nn i; positivity)
    (c := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖S‖ ^ 2) fun F ↦ ?_
  have hphi_int : ∀ i : s, ∫ x in (Ω : Set _), (φ i x) ^ 2 = 1 := fun i ↦ by
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hsq : ∫ x in (Ω : Set _), (b i x) ^ 2 = 1 := by
      have h : ⟪b i, b i⟫_ℝ = ∫ x in (Ω : Set _), ⟪b i x, b i x⟫_ℝ := L2.inner_def (b i) (b i)
      rw [real_inner_self_eq_norm_sq, hbi_norm, one_pow] at h
      rw [h]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    rw [← hsq]
    exact integral_congr_ae ((hφ_ae i).mono fun x hx ↦ by dsimp only; rw [← hx])
  have hint_term : ∀ i : s,
      IntegrableOn (fun x ↦ ((1 + lam i)⁻¹ ^ M * φ i x) ^ 2) (Ω : Set _) := fun i ↦
    (((continuous_const.mul (hφ_cont i)).pow 2).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hlhs : ∑ i ∈ F, (1 + lam i)⁻¹ ^ (2 * M) =
      ∫ x in (Ω : Set _), ∑ i ∈ F, ((1 + lam i)⁻¹ ^ M * φ i x) ^ 2 := by
    rw [integral_finsetSum F fun i _ ↦ hint_term i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (fun x ↦ ((1 + lam i)⁻¹ ^ M * φ i x) ^ 2) =
        fun x ↦ (1 + lam i)⁻¹ ^ (2 * M) * (φ i x) ^ 2 := funext fun x ↦ by
      rw [mul_pow, ← pow_mul, mul_comm M 2]
    rw [hmul, integral_const_mul, hphi_int i, mul_one]
  rw [hlhs]
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ ‖S‖ ^ 2) (Ω : Set _) :=
    integrableOn_const hΩ.isBounded.measure_lt_top.ne
  calc
    ∫ x in (Ω : Set _), ∑ i ∈ F, ((1 + lam i)⁻¹ ^ M * φ i x) ^ 2
        ≤ ∫ _ in (Ω : Set _), ‖S‖ ^ 2 :=
      setIntegral_mono_on (integrable_finsetSum F fun i _ ↦ hint_term i) hconst_int
        Ω.isOpen.measurableSet fun x hx ↦ hpt_bessel F x hx
    _ = volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖S‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]

/-- Helper: weak Neumann eigen-equation implies the resolvent eigenvalue equation. -/
private theorem neumannResolventOp_eq_smul_of_weak {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2} {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hweak : ∀ v : W1p volume Ω 2,
      ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ =
        lam * ∫ x in (Ω : Set _), W1p.value u x * W1p.value v x) :
    neumannResolventOp Ω (W1p.value u) = (1 + lam)⁻¹ • W1p.value u := by
  have hpos1 : (0 : ℝ) < 1 + lam := by linarith
  have hgs : W1p.gradient ((1 + lam)⁻¹ • u) = (1 + lam)⁻¹ • W1p.gradient u :=
    W1p.gradient.map_smul (1 + lam)⁻¹ u
  have hvs : W1p.value ((1 + lam)⁻¹ • u) = (1 + lam)⁻¹ • W1p.value u :=
    W1p.value.map_smul (1 + lam)⁻¹ u
  have h1 : (1 + lam)⁻¹ • u = neumannResolventMap Ω (W1p.value u) := by
    refine eq_neumannResolventMap_of_weak Ω fun v ↦ ?_
    have hg : ∫ x in (Ω : Set _), ⟪W1p.gradient ((1 + lam)⁻¹ • u) x, W1p.gradient v x⟫_ℝ =
        (1 + lam)⁻¹ * ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
      rw [hgs, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (1 + lam)⁻¹ (W1p.gradient u)] with x hx
      rw [hx, Pi.smul_apply, real_inner_smul_left]
    have hv : ∫ x in (Ω : Set _), W1p.value ((1 + lam)⁻¹ • u) x * W1p.value v x =
        (1 + lam)⁻¹ * ∫ x in (Ω : Set _), W1p.value u x * W1p.value v x := by
      rw [hvs, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (1 + lam)⁻¹ (W1p.value u)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hg, hv, hweak v]
    field_simp [hpos1.ne']
    ring
  rw [neumannResolventOp_apply, ← h1, hvs]

/-- Helper (Step 1): compact symmetric spectral decomposition of the Neumann form. -/
private theorem exists_neumann_hilbertBasis {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (s : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (lam : s → ℝ) (u : s → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2),
      (∀ i, W1p.value (u i) = b i) ∧
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, lam i = ‖W1p.gradient (u i)‖ ^ 2) ∧
      (∀ (i : s) (v : W1p volume Ω 2),
        ∫ x in (Ω : Set _), ⟪W1p.gradient (u i) x, W1p.gradient v x⟫_ℝ =
          lam i * ∫ x in (Ω : Set _), b i x * W1p.value v x) ∧
      (∀ i, neumannResolventOp Ω (b i) = (1 + lam i)⁻¹ • b i) := by
  obtain ⟨s, b, kappa, u, hb_coe, _, _, hJu, hBu, _⟩ :=
    (isCoercive_shiftedNeumannForm Ω).exists_hilbertBasis_forall_apply_eq_smul_inner
      (J := W1p.value (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := Ω) (p := 2))
      (isCompactOperator_valueL_smoothDomain hn hΩb)
      denseRange_valueL_smoothDomain
      (shiftedNeumannForm_symm Ω)
  have hval_u : ∀ i : s, W1p.value (u i) = b i := fun i ↦ by
    rw [hb_coe]; exact hJu i
  let lam : s → ℝ := fun i ↦ kappa i - 1
  have hweak_eig : ∀ (i : s) (v : W1p volume Ω 2),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (u i) x, W1p.gradient v x⟫_ℝ =
        lam i * ∫ x in (Ω : Set _), b i x * W1p.value v x := fun i v ↦ by
    have h1 := hBu i v
    rw [neumannForm_eq_integrals, hval_u i, L2.inner_def] at h1
    have h2 : ∫ x in (Ω : Set _), ⟪b i x, W1p.value v x⟫_ℝ =
        ∫ x in (Ω : Set _), b i x * W1p.value v x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ Real.inner_apply (b i x) (W1p.value v x))
    rw [h2] at h1
    dsimp only [lam]; linarith
  have hlam_eq_grad : ∀ i : s, lam i = ‖W1p.gradient (u i)‖ ^ 2 := fun i ↦ by
    have h1 := hweak_eig i (u i)
    simp_rw [real_inner_self_eq_norm_sq] at h1
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at h1
    have hbi_sq : ∫ x in (Ω : Set _), b i x * W1p.value (u i) x = 1 := by
      rw [hval_u i]
      have hsq : ⟪b i, b i⟫_ℝ = ∫ x in (Ω : Set _), ⟪b i x, b i x⟫_ℝ := L2.inner_def (b i) (b i)
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow] at hsq
      rw [hsq]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (Real.inner_apply (b i x) (b i x)).symm)
    rw [hbi_sq, mul_one] at h1
    exact h1.symm
  have hlam_nn : ∀ i : s, 0 ≤ lam i := fun i ↦ by rw [hlam_eq_grad i]; positivity
  refine ⟨s, b, lam, u, hval_u, hlam_nn, hlam_eq_grad, hweak_eig, fun i ↦ ?_⟩
  rw [← hval_u i]
  exact neumannResolventOp_eq_smul_of_weak (hlam_nn i)
    (fun v ↦ by rw [hval_u i]; exact hweak_eig i v)

/-- Helper (Step 2a): unit constant mode `e0`, zero-mean for `lam i ≠ 0`, and `lam i = 0`
characterization via Poincaré–Wirtinger. -/
private theorem neumann_zeroMode_classification {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {s : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (lam : s → ℝ) (u : s → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)
    (hval_u : ∀ i, W1p.value (u i) = b i)
    (hlam_eq_grad : ∀ i, lam i = ‖W1p.gradient (u i)‖ ^ 2)
    (hweak_eig : ∀ (i : s) (v : W1p volume Ω 2),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (u i) x, W1p.gradient v x⟫_ℝ =
        lam i * ∫ x in (Ω : Set _), b i x * W1p.value v x)
    {Cpw : ℝ} (hPW : ∀ w : W1p volume Ω 2,
      ‖W1p.value w - Lp.const 2 (volume.restrict (Ω : Set _))
        (⨍ y in (Ω : Set _), W1p.value w y)‖ ≤ Cpw * ‖W1p.gradient w‖) :
    ∃ e0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖e0‖ = 1 ∧
      ((e0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹) ∧
      (∀ i : s, lam i ≠ 0 → ∫ x in (Ω : Set _), b i x = 0) ∧
      (∀ i : s, lam i = 0 → ∃ sgn : ℝ, sgn ^ 2 = 1 ∧ b i = sgn • e0) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  have hfin : volume SΩ ≠ (⊤ : ℝ≥0∞) := hΩ.isBounded.measure_lt_top.ne
  have hvol_pos : 0 < volume.real SΩ :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ.nonempty).ne' hfin
  let oneW : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 := W1p.const 1
  let c1 : Lp ℝ 2 (volume.restrict SΩ) := Lp.const 2 (volume.restrict SΩ) (1 : ℝ)
  let e0 : Lp ℝ 2 (volume.restrict SΩ) := (Real.sqrt (volume.real SΩ))⁻¹ • c1
  have he0_norm : ‖e0‖ = 1 := by
    have hconst1 : ‖c1‖ ^ 2 = volume.real SΩ := by
      have h : ⟪c1, c1⟫_ℝ = ∫ x in SΩ, ⟪c1 x, c1 x⟫_ℝ := L2.inner_def c1 c1
      rw [real_inner_self_eq_norm_sq] at h; rw [h]
      have h1 : ∫ x in SΩ, ⟪c1 x, c1 x⟫_ℝ = ∫ _ in SΩ, (1 : ℝ) :=
        integral_congr_ae ((Lp.coeFn_const 2 (volume.restrict SΩ) (1 : ℝ)).mono fun x hx ↦ by
          dsimp only [c1]; rw [hx, Function.const_apply]; simp)
      rw [h1, setIntegral_const, smul_eq_mul, mul_one]
    have hsq : ‖e0‖ ^ 2 = 1 := by
      dsimp only [e0]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hvol_pos.le, hconst1, inv_mul_cancel₀ hvol_pos.ne']
    nlinarith [norm_nonneg e0]
  have he0_ae : (e0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict SΩ]
      fun _ ↦ (Real.sqrt (volume.real SΩ))⁻¹ := by
    filter_upwards [Lp.coeFn_smul ((Real.sqrt (volume.real SΩ))⁻¹) c1,
      Lp.coeFn_const 2 (volume.restrict SΩ) (1 : ℝ)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, Function.const_apply, smul_eq_mul, mul_one]
  refine ⟨e0, he0_norm, he0_ae, fun i hne ↦ ?_, fun i h0 ↦ ?_⟩
  · have h1 := hweak_eig i oneW
    have hgrad0 : ∫ x in SΩ, ⟪W1p.gradient (u i) x, W1p.gradient oneW x⟫_ℝ = 0 :=
      integral_eq_zero_of_ae ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict SΩ)).mono fun x hx ↦ by
          dsimp only [oneW]; rw [W1p.gradient_const, hx]; simp)
    have hrhs : ∫ x in SΩ, b i x * W1p.value oneW x = ∫ x in SΩ, b i x :=
      integral_congr_ae ((Lp.coeFn_const 2 (volume.restrict SΩ) (1 : ℝ)).mono fun x hx ↦ by
        dsimp only [oneW]; rw [W1p.value_const, hx, Function.const_apply, mul_one])
    rw [hgrad0, hrhs] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hne
  · have hgrad0 : W1p.gradient (u i) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← hlam_eq_grad i, h0]))
    have hpw := hPW (u i)
    rw [hgrad0, norm_zero, mul_zero] at hpw
    have hsub0 : W1p.value (u i) = Lp.const 2 (volume.restrict SΩ)
        (⨍ y in SΩ, W1p.value (u i) y) :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hpw (norm_nonneg _)))
    set c : ℝ := ⨍ y in SΩ, W1p.value (u i) y
    have hbi_eq : b i = (c * Real.sqrt (volume.real SΩ)) • e0 := by
      rw [← hval_u i, hsub0]; dsimp only [e0]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hvol_pos).ne', mul_one]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict SΩ) c, Lp.coeFn_smul c c1,
        Lp.coeFn_const 2 (volume.restrict SΩ) (1 : ℝ)] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, Function.const_apply, Function.const_apply,
        smul_eq_mul, mul_one]
    refine ⟨c * Real.sqrt (volume.real SΩ), ?_, hbi_eq⟩
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi_eq, norm_smul, he0_norm, mul_one, Real.norm_eq_abs] at hbi_norm
    nlinarith [sq_abs (c * Real.sqrt (volume.real SΩ))]

/-- Helper (Step 2b): existence/uniqueness of the zero-mode `i0` and gap `gap > 0`. -/
private theorem exists_neumann_zeroMode_and_gap {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {s : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (lam : s → ℝ) (u : s → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)
    (hval_u : ∀ i, W1p.value (u i) = b i) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_eq_grad : ∀ i, lam i = ‖W1p.gradient (u i)‖ ^ 2)
    (hweak_eig : ∀ (i : s) (v : W1p volume Ω 2),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (u i) x, W1p.gradient v x⟫_ℝ =
        lam i * ∫ x in (Ω : Set _), b i x * W1p.value v x) :
    ∃ (i0 : s) (sgn0 gap : ℝ),
      0 < gap ∧ sgn0 ^ 2 = 1 ∧ lam i0 = 0 ∧ (∀ i, i ≠ i0 → gap ≤ lam i) ∧
      ((b i0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ sgn0 * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹) := by
  obtain ⟨Cpw, hCpw_nn, hPW⟩ := exists_poincare_wirtinger_smoothDomain hn hΩ
  obtain ⟨e0, he0_norm, he0_ae, hint_zero_of_ne, hconst_of_lam0⟩ :=
    neumann_zeroMode_classification hΩ b lam u hval_u hlam_eq_grad hweak_eig hPW
  have hex_zero : ∃ i0 : s, lam i0 = 0 := by
    by_contra hno
    push Not at hno
    have horth : ∀ i : s, b.repr e0 i = 0 := fun i ↦ by
      rw [b.repr_apply_apply, L2.inner_def]
      have h1 : ∫ x in (Ω : Set _), ⟪b i x, e0 x⟫_ℝ =
          (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹ *
            ∫ x in (Ω : Set _), b i x := by
        rw [← integral_const_mul]
        exact integral_congr_ae (he0_ae.mono fun x hx ↦ by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial])
      rw [h1, hint_zero_of_ne i (hno i), mul_zero]
    have he0_zero : e0 = 0 := b.repr.injective (by ext i; rw [map_zero]; exact horth i)
    rw [he0_zero, norm_zero] at he0_norm; norm_num at he0_norm
  obtain ⟨i0, hi0_lam⟩ := hex_zero
  obtain ⟨sgn0, hsgn0_sq, hbi0_eq⟩ := hconst_of_lam0 i0 hi0_lam
  have hne_lam_ne : ∀ i : s, i ≠ i0 → lam i ≠ 0 := fun i hne h0 ↦ by
    obtain ⟨sgn1, hsgn1_sq, hbi1_eq⟩ := hconst_of_lam0 i h0
    have hinner0 : ⟪b i, b i0⟫_ℝ = 0 := b.orthonormal.2 hne
    rw [hbi1_eq, hbi0_eq, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      he0_norm, one_pow, mul_one] at hinner0
    have hprod_sq : (sgn1 * sgn0) ^ 2 = 1 := by rw [mul_pow, hsgn1_sq, hsgn0_sq, one_mul]
    have hprod0 : sgn1 * sgn0 = 0 := by simpa using hinner0
    rw [hprod0, zero_pow (by norm_num)] at hprod_sq; norm_num at hprod_sq
  let gap : ℝ := (Cpw ^ 2 + 1)⁻¹
  have hbi0_ae : (b i0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ sgn0 * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹ := by
    filter_upwards [Lp.coeFn_smul sgn0 e0, he0_ae] with x h1 h2
    rw [hbi0_eq, h1, Pi.smul_apply, h2, smul_eq_mul]
  have hgap_pos : 0 < gap :=
    inv_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg Cpw) zero_lt_one)
  have hgap_le : ∀ i, i ≠ i0 → gap ≤ lam i := by
    intro i hne
    have havg0 : ⨍ y in (Ω : Set _), W1p.value (u i) y = 0 := by
      rw [setAverage_eq, hval_u i, hint_zero_of_ne i (hne_lam_ne i hne), smul_zero]
    let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
    have hconst0 : Lp.const 2 μΩ (0 : ℝ) = 0 := Lp.ext <| by
      filter_upwards [Lp.coeFn_const 2 μΩ (0 : ℝ), Lp.coeFn_zero ℝ 2 μΩ] with x h1 h2
      rw [h1, h2, Function.const_apply, Pi.zero_apply]
    have hpw := hPW (u i)
    rw [havg0, hconst0, sub_zero, hval_u i, b.orthonormal.1 i] at hpw
    have hsq : 1 ≤ Cpw ^ 2 * lam i := by
      rw [hlam_eq_grad i, ← mul_pow]
      exact (one_pow 2).symm.trans_le (pow_le_pow_left₀ zero_le_one hpw 2)
    have hsq' : 1 ≤ (Cpw ^ 2 + 1) * lam i := by
      rw [add_mul, one_mul]; exact hsq.trans (le_add_of_nonneg_right (hlam_nn i))
    exact (inv_le_iff_one_le_mul₀' (add_pos_of_nonneg_of_pos (sq_nonneg Cpw) zero_lt_one)).mpr hsq'
  exact ⟨i0, sgn0, gap, hgap_pos, hsgn0_sq, hi0_lam, hgap_le, hbi0_ae⟩

/-- **Existence of a complete Neumann eigenbasis** on any smooth connected bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) with global smooth defining function `ρ`. -/
theorem exists_neumannEigenbasis {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    Nonempty (NeumannEigenbasis hn Ω hΩ ρ) := by
  have hΩb : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hΩ.isSmoothBoundedDomain
  have hfinM : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨s, b, lam, u, hval_u, hlam_nn, hlam_eq_grad, hweak_eig, hres_eig⟩ :=
    exists_neumann_hilbertBasis hn hΩb
  obtain ⟨i0, sgn0, gap, hgap_pos, hsgn0_sq, hi0_lam, hgap_le, hbi0_ae⟩ :=
    @exists_neumann_zeroMode_and_gap n hn Ω hΩ hfinM s b lam u
      hval_u hlam_nn hlam_eq_grad hweak_eig
  -- Step 3: All-order bootstrap via `exists_neumannIterResolvent` + global compact `C^∞` bounds.
  choose Rm hRm using exists_neumannIterResolvent hn hΩb
  obtain ⟨Csob, hCsob_nn, hglob⟩ := exists_globalCompactSmooth_sobolev_bounds hn hΩb
  have hlift_all : ∀ (i : s) (m : ℕ),
      ∃ wm : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m,
        (Wkp.value m wm : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] b i ∧
        ‖wm‖ ≤ ‖Rm ((m + 1) / 2)‖ * (1 + lam i) ^ ((m + 1) / 2) := by
    intro i m
    let q : ℕ := (m + 1) / 2
    have hpow : ((neumannResolventOp Ω) ^ q) (b i) = (1 + lam i)⁻¹ ^ q • b i := by
      clear hRm
      induction q with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ih, map_smul, hres_eig i, smul_smul, ← pow_succ]
    let w2q : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (2 * q) :=
      (1 + lam i) ^ q • Rm q (b i)
    have hval_w2q : Wkp.value (2 * q) w2q = b i := by
      have hsmul : Wkp.value (2 * q) w2q = (1 + lam i) ^ q • Wkp.value (2 * q) (Rm q (b i)) := by
        simpa only [Wkp.valueL_apply] using
          (Wkp.valueL (2 * q)).map_smul ((1 + lam i) ^ q) (Rm q (b i))
      have hRm_bi : Wkp.value (2 * q) (Rm q (b i)) = ((neumannResolventOp Ω) ^ q) (b i) := by
        simpa only [ContinuousLinearMap.comp_apply, Wkp.valueL_apply] using
          congrArg (fun T ↦ T (b i)) (hRm q)
      rw [hsmul, hRm_bi, hpow, smul_smul, ← mul_pow,
        mul_inv_cancel₀ (by linarith [hlam_nn i]), one_pow, one_smul]
    have hnorm_w2q : ‖w2q‖ ≤ ‖Rm q‖ * (1 + lam i) ^ q := by
      dsimp only [w2q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := hlam_nn i; positivity)]
      calc (1 + lam i) ^ q * ‖Rm q (b i)‖
          ≤ (1 + lam i) ^ q * (‖Rm q‖ * ‖b i‖) :=
            mul_le_mul_of_nonneg_left ((Rm q).le_opNorm _) (by have := hlam_nn i; positivity)
        _ = ‖Rm q‖ * (1 + lam i) ^ q := by rw [b.orthonormal.1 i, mul_one]; ring
    have hlower : ∀ (k : ℕ) (_ : m ≤ k)
        (z : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k),
        ∃ wm : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m,
          Wkp.value m wm = Wkp.value k z ∧ ‖wm‖ ≤ ‖z‖ := by
      intro k
      induction k with
      | zero =>
        intro hk z
        obtain rfl : m = 0 := Nat.le_zero.mp hk
        exact ⟨z, rfl, le_rfl⟩
      | succ k ih =>
        intro hk z
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact ⟨z, rfl, le_rfl⟩
        · obtain ⟨wm, hv, hn⟩ := ih (Nat.le_of_lt_succ hlt) (Wkp.lowerOrder k z)
          exact ⟨wm, hv.trans (Wkp.value_succ k z).symm, hn.trans (Wkp.norm_lowerOrder_le k z)⟩
    obtain ⟨wm, hwm_val, hwm_norm⟩ := hlower (2 * q) (by omega) w2q
    refine ⟨wm, ?_, hwm_norm.trans hnorm_w2q⟩
    rw [hwm_val, hval_w2q]
  choose wm hwm_ae hwm_norm using hlift_all
  choose φ hφ_cd hφ_cs hφ_ae hφ_bd using fun i : s ↦ hglob (b i) (wm i) (hwm_ae i)
  -- Step 4: Verify classical PDE, Neumann BC, zero-mode formula, and trace summability.
  have hclass : ∀ i : s,
      (∀ x ∈ closure (Ω : Set _), Laplacian.laplacian (φ i) x = -(lam i) * φ i x) ∧
      (∀ x ∈ frontier (Ω : Set _), ⟪gradient (φ i) x, gradient ρ x⟫_ℝ = 0) := fun i ↦
    classical_neumann_eigenfun_of_weak hn hΩb hρ_cd hρ_pos hρ_zero hρ_norm
      (hφ_cd i) (hφ_cs i) (by rw [hval_u i]; exact hφ_ae i)
      (fun v ↦ by rw [hval_u i]; exact hweak_eig i v)
  have hφ_i0 : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      φ i0 x = sgn0 * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹ := by
    have hae : φ i0 =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ sgn0 * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹ :=
      (hφ_ae i0).symm.trans hbi0_ae
    have hΩ_eq : EqOn (φ i0)
        (fun _ ↦ sgn0 * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹)
        (Ω : Set _) :=
      Measure.eqOn_open_of_ae_eq hae Ω.isOpen (hφ_cd i0).continuous.continuousOn continuousOn_const
    exact closure_minimal hΩ_eq (isClosed_eq (hφ_cd i0).continuous continuous_const)
  have htrace := summable_inv_pow_of_spectral_eval hn hΩb b lam hlam_nn φ
    (fun i ↦ (hφ_cd i).continuous) hφ_ae hres_eig
  let deg : ℕ → ℕ := fun j ↦ ((n / 2 + 1 + j) + 1) / 2
  let polyC : ℕ → ℝ := fun j ↦ Csob j * ‖Rm (deg j)‖
  exact ⟨{
    idx := s, basis := b, eigval := lam, eigfunW1 := u, eigfun := φ,
    gap := gap, gap_pos := hgap_pos, zeroIdx := i0, zeroSign := sgn0, zeroSign_sq := hsgn0_sq,
    eigval_nonneg := hlam_nn, eigval_zeroIdx := hi0_lam, gap_le := hgap_le, eigfun_zeroIdx := hφ_i0,
    basis_val := hval_u, eigfun_contDiff := hφ_cd, eigfun_compactSupport := hφ_cs,
    eigfun_ae := hφ_ae, eigfun_weak := hweak_eig,
    eigfun_laplacian := fun i ↦ (hclass i).1, eigfun_neumann := fun i ↦ (hclass i).2,
    polyBoundC := polyC, polyBoundDeg := deg,
    polyBoundC_nonneg := fun j ↦ mul_nonneg (hCsob_nn j) (norm_nonneg _),
    eigfun_iteratedFDeriv_le := fun j i x ↦ by
      refine (hφ_bd i j x).trans ?_
      calc Csob j * ‖wm i ((n / 2 + 1) + j)‖
          ≤ Csob j * (‖Rm (deg j)‖ * (1 + lam i) ^ (deg j)) :=
            mul_le_mul_of_nonneg_left (hwm_norm i ((n / 2 + 1) + j)) (hCsob_nn j)
        _ = polyC j * (1 + lam i) ^ (deg j) := by dsimp only [polyC]; ring,
    traceOrder := 2 * (n / 4 + 1), summable_inv_pow := htrace
  }⟩

/-! ### Section 5: Convenience Spectral Identities and Exponential Summability -/

namespace NeumannEigenbasis

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (S : NeumannEigenbasis hn Ω hΩ ρ)

theorem eigfun_zeroIdx_mul {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hy : y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    S.eigfun S.zeroIdx x * S.eigfun S.zeroIdx y =
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))⁻¹ := by
  rw [S.eigfun_zeroIdx x hx, S.eigfun_zeroIdx y hy]
  have hnn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := ENNReal.toReal_nonneg
  let v := Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have halg : S.zeroSign * v⁻¹ * (S.zeroSign * v⁻¹) = S.zeroSign ^ 2 * (v ^ 2)⁻¹ := by ring
  rw [halg, S.zeroSign_sq, one_mul, Real.sq_sqrt hnn]

theorem eigfun_inner_self (i : S.idx) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), S.eigfun i x * S.eigfun i x = 1 := by
  have h1 : ∫ x in (Ω : Set _), S.eigfun i x * S.eigfun i x = ⟪S.basis i, S.basis i⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [S.eigfun_ae i] with x hx; rw [hx]; simp [sq]
  rw [h1, real_inner_self_eq_norm_sq, S.basis.orthonormal.1 i, one_pow]

theorem eigfun_inner_ne {i j : S.idx} (hij : i ≠ j) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), S.eigfun i x * S.eigfun j x = 0 := by
  have h1 : ∫ x in (Ω : Set _), S.eigfun i x * S.eigfun j x = ⟪S.basis i, S.basis j⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [S.eigfun_ae i, S.eigfun_ae j] with x h1 h2
    rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]
  rw [h1]; exact S.basis.orthonormal.2 hij

theorem eigfun_integral_zero {i : S.idx} (hi : i ≠ S.zeroIdx) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), S.eigfun i x = 0 := by
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ.nonempty).ne' hΩ.isBounded.measure_lt_top.ne
  let v := Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have horth := S.eigfun_inner_ne hi
  have hmul : ∫ x in (Ω : Set _), S.eigfun i x * S.eigfun S.zeroIdx x =
      (S.zeroSign * v⁻¹) * ∫ x in (Ω : Set _), S.eigfun i x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [S.eigfun_zeroIdx x (subset_closure hx)]; ring
  rw [hmul] at horth
  have hne : S.zeroSign * v⁻¹ ≠ 0 :=
    mul_ne_zero (fun h ↦ by have := S.zeroSign_sq; rw [h] at this; norm_num at this)
      (inv_ne_zero (Real.sqrt_pos.mpr hvol_pos).ne')
  exact (mul_eq_zero.mp horth).resolve_left hne

/-- Elementary polynomial-exponential absorption: for `m : ℕ`, `t > 0`, and `λ ≥ 0`,
`(1 + λ)^m * exp(-λ t) ≤ (m! / t^m) * exp(t)`. -/
theorem pow_mul_exp_neg_le (m : ℕ) {t lam : ℝ} (ht : 0 < t) (hlam : 0 ≤ lam) :
    (1 + lam) ^ m * Real.exp (-lam * t) ≤ ((Nat.factorial m : ℝ) / t ^ m) * Real.exp t := by
  have h1 := Real.pow_div_factorial_le_exp ((1 + lam) * t) (by positivity) m
  have hfac : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2 : (1 + lam) ^ m ≤ ((Nat.factorial m : ℝ) / t ^ m) * Real.exp ((1 + lam) * t) := by
    rw [mul_pow, div_le_iff₀ hfac] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht m)]; linarith
  calc (1 + lam) ^ m * Real.exp (-lam * t)
      ≤ ((Nat.factorial m : ℝ) / t ^ m) * Real.exp ((1 + lam) * t) * Real.exp (-lam * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = ((Nat.factorial m : ℝ) / t ^ m) * Real.exp t := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- For EVERY polynomial degree `d : ℕ` and EVERY `t > 0`, the weighted spectral series
`∑_i (1 + λ_i)^d exp(-λ_i t)` is summable. -/
theorem summable_poly_exp (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun i : S.idx ↦ (1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * t)) := by
  let M : ℕ := d + S.traceOrder
  let K : ℝ := ((Nat.factorial M : ℝ) / t ^ M) * Real.exp t
  refine Summable.of_nonneg_of_le (fun i ↦ by have := S.eigval_nonneg i; positivity) (fun i ↦ ?_)
    (S.summable_inv_pow.mul_left K)
  have h1 : 0 < 1 + S.eigval i := by linarith [S.eigval_nonneg i]
  have heq : (1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * t) =
      ((1 + S.eigval i) ^ M * Real.exp (-(S.eigval i) * t)) *
        (1 + S.eigval i)⁻¹ ^ S.traceOrder := by
    dsimp only [M]; rw [pow_add, inv_pow]; field_simp [h1.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le M ht (S.eigval_nonneg i)) (by positivity)

end NeumannEigenbasis

end TauCeti.PDE
