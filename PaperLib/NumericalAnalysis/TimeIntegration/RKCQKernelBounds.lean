module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Composition
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle

/-!
# Holomorphic Functional Calculus Bounds for Convolution Quadrature Kernels

This module establishes algebraic identities, uniform contour bounds, and right-half-plane
Cauchy derivative estimates for the holomorphic functional calculus applied to scaled operators
and matrices, tailored to Runge--Kutta convolution quadrature error analysis.

## Main results

* `PaperLib.NumericalAnalysis.holomorphicCalculusOn_mulVec_of_eigenvector`: action of `K(M)` on an
  eigenvector `M *ᵥ v = lam₀ • v` yields `K lam₀ • v`.
* `PaperLib.NumericalAnalysis.holomorphicCalculusOn_mul_eq_mul_of_intertwine` and
  `PaperLib.NumericalAnalysis.holomorphicCalculusOn_mul_right_eq_of_commute`: intertwining and
  projection-commutation identities `K(B) * Q = Q * K(M)` and `K(M) * Q = K(B) * Q`.
* `PaperLib.NumericalAnalysis.holomorphicCalculusOn_smul_eq_comp`: scaling identity equating
  `K(h⁻¹ • M)` on `{w | σ₀ < w.re}` with `(z ↦ K (h⁻¹ * z))(M)` on `{w | σ₀ * h < w.re}`.
* `PaperLib.NumericalAnalysis.exists_norm_holomorphicCalculusOn_smul_le_of_compact_family`: uniform
  rectangle-contour norm bound `‖K(h⁻¹ • M x)‖ ≤ C * h ^ (-μ)` for compact families of
  Banach-algebra elements with uniformly bounded spectra in the open right half-plane.
* `PaperLib.NumericalAnalysis.exists_norm_deriv_le_of_halfPlane_bound` and
  `PaperLib.NumericalAnalysis.exists_norm_sub_le_of_halfPlane_bound`: Cauchy derivative and local
  Lipschitz bounds on shifted right half-planes for polynomially bounded holomorphic kernels.

All results are proved under standard Lean axioms.

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

open Complex Filter Metric Set TopologicalSpace Topology
open scoped Real Matrix Matrix.Norms.Operator

public section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Algebraic Identities for the Holomorphic Functional Calculus -/

section AlgebraicIdentities

private lemma mem_spectrum_of_mulVec_eq_smul {s : ℕ} {M : Matrix (Fin s) (Fin s) ℂ}
    {lam₀ : ℂ} {v : Fin s → ℂ} (hv : v ≠ 0) (heig : M *ᵥ v = lam₀ • v) :
    lam₀ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  intro hunit
  rcases hunit with ⟨u, hu⟩
  have hzero : (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) lam₀ - M) *ᵥ v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      heig, sub_self]
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix (Fin s) (Fin s) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((↑u⁻¹ : Matrix (Fin s) (Fin s) ℂ) * (u : Matrix (Fin s) (Fin s) ℂ)) *ᵥ v := by
        rw [Units.inv_mul]
      _ = (↑u⁻¹ : Matrix (Fin s) (Fin s) ℂ) *ᵥ
            ((algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) lam₀ - M) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hu]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact hv hv0

private lemma resolvent_mulVec_of_eigenvector {s : ℕ} {M : Matrix (Fin s) (Fin s) ℂ}
    {lam₀ w : ℂ} {v : Fin s → ℂ} (hv : v ≠ 0) (heig : M *ᵥ v = lam₀ • v)
    (hw : w ∈ resolventSet ℂ M) :
    resolvent M w *ᵥ v = (w - lam₀)⁻¹ • v := by
  have hlam₀ : lam₀ ∈ spectrum ℂ M := mem_spectrum_of_mulVec_eq_smul hv heig
  have hw_ne : w - lam₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    subst h
    exact (spectrum.notMem_iff.mpr hw) hlam₀
  have hmul : (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w - M) *ᵥ v = (w - lam₀) • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      heig, sub_smul]
  have hinv : resolvent M w * (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w - M) = 1 :=
    Ring.inverse_mul_cancel _ hw
  have h1 : (w - lam₀) • (resolvent M w *ᵥ v) = v := by
    calc
      (w - lam₀) • (resolvent M w *ᵥ v) = resolvent M w *ᵥ ((w - lam₀) • v) := by
        rw [Matrix.mulVec_smul]
      _ = resolvent M w *ᵥ ((algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w - M) *ᵥ v) := by
        rw [hmul]
      _ = (resolvent M w * (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w - M)) *ᵥ v := by
        rw [Matrix.mulVec_mulVec]
      _ = v := by rw [hinv, Matrix.one_mulVec]
  calc
    resolvent M w *ᵥ v = (w - lam₀)⁻¹ • ((w - lam₀) • (resolvent M w *ᵥ v)) := by
      rw [smul_smul, inv_mul_cancel₀ hw_ne, one_smul]
    _ = (w - lam₀)⁻¹ • v := by rw [h1]

private lemma isIn_resolventSet_of_diff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {a : A} {U : Set ℂ} {Γ : TauCeti.Contour.Cycle}
    (hΓ : Γ.IsIn (U \ spectrum ℂ a)) : Γ.IsIn (resolventSet ℂ a) :=
  TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
    spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2

private lemma continuousOn_calculusIntegrand_local {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {a : A} {U : TopologicalSpace.Opens ℂ} (f : TauCeti.holomorphicFunctions U)
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ a)) :
    ContinuousOn (fun z ↦ TauCeti.HolomorphicFunctions.extend f z • resolvent a z)
      (TauCeti.Contour.Cycle.trace Γ) :=
  ((TauCeti.HolomorphicFunctions.differentiableOn_extend f).continuousOn.mono
    fun _ hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1).smul
    (TauCeti.Contour.Cycle.continuousOn_resolvent (isIn_resolventSet_of_diff hΓ))

/-- Action of the holomorphic functional calculus on an eigenvector of a complex matrix:
if `M *ᵥ v = lam₀ • v` with `v ≠ 0`, then `K(M) *ᵥ v = K lam₀ • v`. -/
theorem holomorphicCalculusOn_mulVec_of_eigenvector {s : ℕ}
    {M : Matrix (Fin s) (Fin s) ℂ} {U : TopologicalSpace.Opens ℂ}
    (hM : spectrum ℂ M ⊆ (U : Set ℂ)) (K : ℂ → ℂ)
    (hK : DifferentiableOn ℂ K (U : Set ℂ)) {lam₀ : ℂ} {v : Fin s → ℂ}
    (hv : v ≠ 0) (heig : M *ᵥ v = lam₀ • v) :
    (TauCeti.holomorphicCalculusOn M U hM
      (TauCeti.HolomorphicFunctions.of U K hK)) *ᵥ v = K lam₀ • v := by
  have hlam₀ : lam₀ ∈ spectrum ℂ M := mem_spectrum_of_mulVec_eq_smul hv heig
  have hspec_sub : spectrum ℂ lam₀ ⊆ spectrum ℂ M := by
    intro z hz
    have hzeq : z = lam₀ := by
      simpa [spectrum.mem_iff, sub_eq_zero] using hz
    rwa [hzeq]
  have hlam₀U : spectrum ℂ lam₀ ⊆ (U : Set ℂ) := hspec_sub.trans hM
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    (spectrum.isCompact ℂ M).exists_cycle_windingNumber_eq_one U.isOpen hM
  set f : TauCeti.holomorphicFunctions U := TauCeti.HolomorphicFunctions.of U K hK
  let Llin : Matrix (Fin s) (Fin s) ℂ →ₗ[ℂ] (Fin s → ℂ) :=
    { toFun := fun X ↦ X *ᵥ v
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y v
      map_smul' := fun c X ↦ Matrix.smul_mulVec c X v }
  let L : Matrix (Fin s) (Fin s) ℂ →L[ℂ] (Fin s → ℂ) :=
    Llin.mkContinuous ‖v‖ fun X ↦ by
      simpa [Llin, mul_comm] using Matrix.linfty_opNorm_mulVec X v
  have hL_apply : ∀ X, L X = X *ᵥ v := fun _ ↦ rfl
  have hcont := continuousOn_calculusIntegrand_local f hΓ
  have hint := fun (γ : TauCeti.Contour.AbsolutelyContinuousClosedCurve)
      (hγ : γ ∈ FreeAddCommGroup.support Γ) ↦
    TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont hγ
  have hΓlam : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ lam₀) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1,
        fun hmem ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2 (hspec_sub hmem)⟩
  have hwlam : ∀ z ∈ spectrum ℂ lam₀, TauCeti.Contour.Cycle.windingNumber z Γ = 1 :=
    fun z hz ↦ hw z (hspec_sub hz)
  have hKlam₀ :
      K lam₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun w ↦ TauCeti.HolomorphicFunctions.extend f w * (w - lam₀)⁻¹) Γ := by
    have hcalc := TauCeti.holomorphicCalculusOn_eq_integral lam₀ U hlam₀U f Γ hΓlam hn hwlam
    have heval := TauCeti.holomorphicCalculusOn_complex lam₀ U hlam₀U f
    rw [heval] at hcalc
    have hval : f.val ⟨lam₀, hlam₀U (by simp [spectrum.mem_iff])⟩ = K lam₀ :=
      TauCeti.HolomorphicFunctions.of_apply K hK _
    rw [hval] at hcalc
    rw [hcalc]
    simp only [smul_eq_mul]
    congr 1
    apply TauCeti.Contour.Cycle.integral_congr
    intro w _
    simp only [resolvent, Algebra.algebraMap_self, RingHom.id_apply, Ring.inverse_eq_inv']
  rw [TauCeti.holomorphicCalculusOn_eq_integral M U hM f Γ hΓ hn hw]
  calc
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun w ↦ TauCeti.HolomorphicFunctions.extend f w • resolvent M w) Γ) *ᵥ v
      = L ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral
            (fun w ↦ TauCeti.HolomorphicFunctions.extend f w • resolvent M w) Γ) := rfl
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral
            (fun w ↦ L (TauCeti.HolomorphicFunctions.extend f w • resolvent M w)) Γ := by
        rw [map_smul]
        exact congrArg _ (TauCeti.Contour.Cycle.integral_comp_comm hint L).symm
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral
            (fun w ↦ (TauCeti.HolomorphicFunctions.extend f w * (w - lam₀)⁻¹) • v) Γ := by
        congr 1
        apply TauCeti.Contour.Cycle.integral_congr
        intro w hw_tr
        have hw_res : w ∈ resolventSet ℂ M :=
          spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hw_tr).2
        dsimp only
        rw [hL_apply, Matrix.smul_mulVec, resolvent_mulVec_of_eigenvector hv heig hw_res, smul_smul]
    _ = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          TauCeti.Contour.Cycle.integral
            (fun w ↦ TauCeti.HolomorphicFunctions.extend f w * (w - lam₀)⁻¹) Γ) • v := by
        rw [TauCeti.Contour.Cycle.integral_smul_const, smul_smul]
    _ = K lam₀ • v := by rw [← hKlam₀]

private lemma resolvent_mul_eq_mul_resolvent_of_intertwine {A : Type*}
    [Ring A] [Algebra ℂ A] {M B Q : A} {w : ℂ}
    (hBQ : B * Q = Q * M) (hwM : w ∈ resolventSet ℂ M) (hwB : w ∈ resolventSet ℂ B) :
    resolvent B w * Q = Q * resolvent M w := by
  have hsub :
      (algebraMap ℂ A w - B) * Q = Q * (algebraMap ℂ A w - M) := by
    rw [sub_mul, mul_sub, Algebra.commutes, hBQ]
  have hinvB : resolvent B w * (algebraMap ℂ A w - B) = 1 :=
    Ring.inverse_mul_cancel _ hwB
  have hinvM : (algebraMap ℂ A w - M) * resolvent M w = 1 :=
    Ring.mul_inverse_cancel _ hwM
  calc
    resolvent B w * Q = (resolvent B w * Q) * 1 := (mul_one _).symm
    _ = resolvent B w * Q * ((algebraMap ℂ A w - M) * resolvent M w) := by rw [hinvM]
    _ = resolvent B w * (Q * (algebraMap ℂ A w - M)) * resolvent M w := by simp only [mul_assoc]
    _ = resolvent B w * ((algebraMap ℂ A w - B) * Q) * resolvent M w := by rw [hsub]
    _ = (resolvent B w * (algebraMap ℂ A w - B)) * (Q * resolvent M w) := by simp only [mul_assoc]
    _ = Q * resolvent M w := by rw [hinvB, one_mul]

/-- Intertwining property of the holomorphic functional calculus in a complex Banach algebra:
if `B * Q = Q * M`, then `K(B) * Q = Q * K(M)`. -/
theorem holomorphicCalculusOn_mul_eq_mul_of_intertwine {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {M B Q : A} {U : TopologicalSpace.Opens ℂ}
    (hM : spectrum ℂ M ⊆ (U : Set ℂ)) (hB : spectrum ℂ B ⊆ (U : Set ℂ))
    (K : ℂ → ℂ) (hK : DifferentiableOn ℂ K (U : Set ℂ))
    (hBQ : B * Q = Q * M) :
    TauCeti.holomorphicCalculusOn B U hB (TauCeti.HolomorphicFunctions.of U K hK) * Q =
      Q * TauCeti.holomorphicCalculusOn M U hM (TauCeti.HolomorphicFunctions.of U K hK) := by
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    ((spectrum.isCompact ℂ M).union (spectrum.isCompact ℂ B)).exists_cycle_windingNumber_eq_one
      U.isOpen (Set.union_subset hM hB)
  have hΓM : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ M) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1,
        fun hmem ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2 (Or.inl hmem)⟩
  have hΓB : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ B) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1,
        fun hmem ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2 (Or.inr hmem)⟩
  have hwM : ∀ z ∈ spectrum ℂ M, TauCeti.Contour.Cycle.windingNumber z Γ = 1 :=
    fun z hz ↦ hw z (Or.inl hz)
  have hwB : ∀ z ∈ spectrum ℂ B, TauCeti.Contour.Cycle.windingNumber z Γ = 1 :=
    fun z hz ↦ hw z (Or.inr hz)
  set f : TauCeti.holomorphicFunctions U := TauCeti.HolomorphicFunctions.of U K hK
  let mulR : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip Q
  let mulL : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A Q
  have hintB : ∀ γ ∈ FreeAddCommGroup.support Γ,
      IntervalIntegrable
        (fun t ↦ deriv γ t • (TauCeti.HolomorphicFunctions.extend f (γ t) • resolvent B (γ t)))
        MeasureTheory.volume γ.a γ.b :=
    fun γ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support
      (continuousOn_calculusIntegrand_local f hΓB) hγ
  have hintM : ∀ γ ∈ FreeAddCommGroup.support Γ,
      IntervalIntegrable
        (fun t ↦ deriv γ t • (TauCeti.HolomorphicFunctions.extend f (γ t) • resolvent M (γ t)))
        MeasureTheory.volume γ.a γ.b :=
    fun γ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support
      (continuousOn_calculusIntegrand_local f hΓM) hγ
  rw [TauCeti.holomorphicCalculusOn_eq_integral B U hB f Γ hΓB hn hwB,
    TauCeti.holomorphicCalculusOn_eq_integral M U hM f Γ hΓM hn hwM]
  change mulR ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral
        (fun w ↦ TauCeti.HolomorphicFunctions.extend f w • resolvent B w) Γ) =
    mulL ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral
        (fun w ↦ TauCeti.HolomorphicFunctions.extend f w • resolvent M w) Γ)
  rw [map_smul, map_smul, ← TauCeti.Contour.Cycle.integral_comp_comm hintB mulR,
    ← TauCeti.Contour.Cycle.integral_comp_comm hintM mulL]
  congr 1
  apply TauCeti.Contour.Cycle.integral_congr
  intro w hw_tr
  have hwM_res : w ∈ resolventSet ℂ M :=
    spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓM hw_tr).2
  have hwB_res : w ∈ resolventSet ℂ B :=
    spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓB hw_tr).2
  change (TauCeti.HolomorphicFunctions.extend f w • resolvent B w) * Q =
    Q * (TauCeti.HolomorphicFunctions.extend f w • resolvent M w)
  rw [smul_mul_assoc, mul_smul_comm,
    resolvent_mul_eq_mul_resolvent_of_intertwine hBQ hwM_res hwB_res]

/-- Right multiplication compatibility for the holomorphic functional calculus: if `M` commutes
with `Q` and `M * Q = B * Q`, then `K(M) * Q = K(B) * Q`. -/
theorem holomorphicCalculusOn_mul_right_eq_of_commute {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {M B Q : A} {U : TopologicalSpace.Opens ℂ}
    (hM : spectrum ℂ M ⊆ (U : Set ℂ)) (hB : spectrum ℂ B ⊆ (U : Set ℂ))
    (K : ℂ → ℂ) (hK : DifferentiableOn ℂ K (U : Set ℂ))
    (hMQ : Commute M Q) (hMB : M * Q = B * Q) :
    TauCeti.holomorphicCalculusOn M U hM (TauCeti.HolomorphicFunctions.of U K hK) * Q =
      TauCeti.holomorphicCalculusOn B U hB (TauCeti.HolomorphicFunctions.of U K hK) * Q := by
  have hcomm :
      Commute Q (TauCeti.holomorphicCalculusOn M U hM (TauCeti.HolomorphicFunctions.of U K hK)) :=
    Commute.holomorphicCalculusOn_right hMQ.symm U hM (TauCeti.HolomorphicFunctions.of U K hK)
  have hint := holomorphicCalculusOn_mul_eq_mul_of_intertwine hM hB K hK (hMB.symm.trans hMQ.eq)
  exact hcomm.symm.eq.trans hint.symm

/-- Spectral inclusion for `h⁻¹ • M` in `{w | σ₀ < w.re}` is equivalent to spectral inclusion
for `M` in `{w | σ₀ * h < w.re}` when `h > 0`. -/
theorem spectrum_inv_smul_subset_halfPlane_iff {A : Type*} [Ring A] [Algebra ℂ A]
    {M : A} {h σ₀ : ℝ} (hh : 0 < h) :
    spectrum ℂ ((h⁻¹ : ℂ) • M) ⊆ {w : ℂ | σ₀ < w.re} ↔
      spectrum ℂ M ⊆ {w : ℂ | σ₀ * h < w.re} := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  let u : ℂˣ := Units.mk0 (h⁻¹ : ℂ) (inv_ne_zero hhC)
  constructor
  · intro hsub z hz
    have hu : (u : ℂ) • z ∈ spectrum ℂ ((u : ℂ) • M) := spectrum.smul_mem_smul_iff.mpr hz
    have hmem : σ₀ < ((h⁻¹ : ℂ) * z).re := hsub hu
    have hre : ((h⁻¹ : ℂ) * z).re = h⁻¹ * z.re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [hre] at hmem
    have hmul := mul_lt_mul_of_pos_right hmem hh
    rwa [mul_comm h⁻¹ z.re, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at hmul
  · intro hsub w hw
    have hw' : (u : ℂ) • ((h : ℂ) * w) ∈ spectrum ℂ ((u : ℂ) • M) := by
      simpa [u, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hhC] using hw
    have hz : (h : ℂ) * w ∈ spectrum ℂ M := spectrum.smul_mem_smul_iff.mp hw'
    have hmem : σ₀ * h < ((h : ℂ) * w).re := hsub hz
    rw [Complex.re_ofReal_mul] at hmem
    have hmul := mul_lt_mul_of_pos_right hmem (inv_pos.mpr hh)
    rwa [mul_assoc, mul_inv_cancel₀ hh.ne', mul_one, mul_comm h w.re, mul_assoc,
      mul_inv_cancel₀ hh.ne', mul_one] at hmul

/-- Differentiability of the rescaled kernel `z ↦ K (h⁻¹ * z)` on `{w | σ₀ * h < w.re}`. -/
theorem differentiableOn_comp_inv_mul_halfPlane {h σ₀ : ℝ} (hh : 0 < h)
    {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re}) :
    DifferentiableOn ℂ (fun z : ℂ ↦ K ((h⁻¹ : ℂ) * z)) {w : ℂ | σ₀ * h < w.re} := by
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ (h⁻¹ : ℂ) * z) {w : ℂ | σ₀ * h < w.re} :=
    ((differentiable_const _).mul differentiable_id).differentiableOn
  have hmaps : MapsTo (fun z : ℂ ↦ (h⁻¹ : ℂ) * z) {w : ℂ | σ₀ * h < w.re} {w : ℂ | σ₀ < w.re} := by
    intro z hz
    change σ₀ < ((h⁻¹ : ℂ) * z).re
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hmul := mul_lt_mul_of_pos_left hz (inv_pos.mpr hh)
    rwa [← mul_assoc, mul_comm h⁻¹ σ₀, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at hmul
  exact hK.comp hf hmaps

/-- Scaling identity for the holomorphic functional calculus on right half-planes:
`K(h⁻¹ • M)` on `{w | σ₀ < w.re}` equals `(z ↦ K (h⁻¹ * z))(M)` on `{w | σ₀ * h < w.re}`. -/
theorem holomorphicCalculusOn_smul_eq_comp {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {M : A} {h σ₀ : ℝ} (hh : 0 < h) {K : ℂ → ℂ}
    (hK : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hM : spectrum ℂ ((h⁻¹ : ℂ) • M) ⊆ {w : ℂ | σ₀ < w.re})
    (hM_scaled : spectrum ℂ M ⊆ {w : ℂ | σ₀ * h < w.re}) :
    TauCeti.holomorphicCalculusOn ((h⁻¹ : ℂ) • M)
        ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
        hM (TauCeti.HolomorphicFunctions.of _ K hK) =
      TauCeti.holomorphicCalculusOn M
        ⟨{w : ℂ | σ₀ * h < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
        hM_scaled
        (TauCeti.HolomorphicFunctions.of _ (fun z ↦ K ((h⁻¹ : ℂ) * z))
          (differentiableOn_comp_inv_mul_halfPlane hh hK)) := by
  let U : TopologicalSpace.Opens ℂ :=
    ⟨{w : ℂ | σ₀ * h < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  let V : TopologicalSpace.Opens ℂ :=
    ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  let f : ℂ → ℂ := fun z ↦ (h⁻¹ : ℂ) * z
  have hf : DifferentiableOn ℂ f U :=
    ((differentiable_const _).mul differentiable_id).differentiableOn
  have hfV : MapsTo f U V := by
    intro z hz
    change σ₀ < ((h⁻¹ : ℂ) * z).re
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hmul := mul_lt_mul_of_pos_left hz (inv_pos.mpr hh)
    rwa [← mul_assoc, mul_comm h⁻¹ σ₀, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at hmul
  have hcalc_f :
      TauCeti.holomorphicCalculusOn M U hM_scaled (TauCeti.HolomorphicFunctions.of U f hf) =
        (h⁻¹ : ℂ) • M := by
    have hfeq :
        TauCeti.HolomorphicFunctions.of U f hf =
          (h⁻¹ : ℂ) • TauCeti.HolomorphicFunctions.of U id differentiableOn_id := by
      ext z
      simp [f]
    rw [hfeq, map_smul, TauCeti.holomorphicCalculusOn_id]
  have hb : spectrum ℂ
      (TauCeti.holomorphicCalculusOn M U hM_scaled (TauCeti.HolomorphicFunctions.of U f hf)) ⊆
      (V : Set ℂ) := by
    rw [hcalc_f]
    exact hM
  have hcomp := TauCeti.holomorphicCalculusOn_of_comp M hM_scaled f hf hfV hb K hK
  have hfg :
      TauCeti.HolomorphicFunctions.of U (K ∘ f) (hK.comp hf hfV) =
        TauCeti.HolomorphicFunctions.of U (fun z ↦ K ((h⁻¹ : ℂ) * z))
          (differentiableOn_comp_inv_mul_halfPlane hh hK) := by
    ext z
    rfl
  rw [hfg] at hcomp
  simpa only [hcalc_f] using hcomp

end AlgebraicIdentities

/-! ### 2. Uniform Rectangle-Contour Norm Bound for Scaled Families -/

section UniformContourBound

private lemma rpow_le_max_endpoints {a b x μ : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ μ ≤ max (a ^ μ) (b ^ μ) := by
  rcases le_total 0 μ with hμ | hμ
  · exact (Real.rpow_le_rpow (ha.le.trans hax) hxb hμ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hax hμ).trans (le_max_left _ _)

private lemma continuousOn_resolvent_prod {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {X : Type*} [TopologicalSpace X] {S : Set X} {T : Set ℂ}
    {M : X → A} (hM_cont : ContinuousOn M S)
    (havoid : ∀ x ∈ S, ∀ ζ ∈ T, ζ ∉ spectrum ℂ (M x)) :
    ContinuousOn (fun p : X × ℂ ↦ resolvent (M p.1) p.2) (S ×ˢ T) := by
  have hsub_cont : ContinuousOn (fun p : X × ℂ ↦ algebraMap ℂ A p.2 - M p.1) (S ×ˢ T) := by
    have h1 : Continuous (fun p : X × ℂ ↦ algebraMap ℂ A p.2) := by
      simp_rw [Algebra.algebraMap_eq_smul_one]
      exact continuous_snd.smul continuous_const
    exact h1.continuousOn.sub (hM_cont.comp continuousOn_fst fun p hp ↦ hp.1)
  intro p hp
  have hunit : IsUnit (algebraMap ℂ A p.2 - M p.1) :=
    spectrum.notMem_iff.mp (havoid p.1 hp.1 p.2 hp.2)
  rcases hunit with ⟨u, hu⟩
  have hinv_cont : ContinuousAt Ring.inverse (algebraMap ℂ A p.2 - M p.1) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact hinv_cont.comp_continuousWithinAt
    (f := fun q : X × ℂ ↦ algebraMap ℂ A q.2 - M q.1) (hsub_cont p hp)

/-- Uniform rectangle-contour norm bound for `K(h⁻¹ • M x)` over a compact parameter set `S`.
If the spectra of `M x` stay inside `{ζ | c₁ ≤ ζ.re ∧ ‖ζ‖ ≤ C₁}` with `c₁ > 0`, and `K` is
holomorphic on `{w | σ₀ < w.re}` (`σ₀ > 0`) with `‖K w‖ ≤ C_K * ‖w‖ ^ μ`, then for all
sufficiently small `h > 0` and all `x ∈ S`, `spectrum ℂ (h⁻¹ • M x) ⊆ {w | σ₀ < w.re}` and
`‖K(h⁻¹ • M x)‖ ≤ C * h ^ (-μ)` uniformly in `x` and `h`. -/
theorem exists_norm_holomorphicCalculusOn_smul_le_of_compact_family {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {M : X → A} (hM_cont : ContinuousOn M S)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ x ∈ S, ∀ ζ ∈ spectrum ℂ (M x), c₁ ≤ ζ.re ∧ ‖ζ‖ ≤ C₁)
    {K : ℂ → ℂ} {σ₀ C_K μ : ℝ} (hσ₀ : 0 < σ₀)
    (hK : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h ∈ Set.Ioc 0 h₀, ∀ x ∈ S,
        (spectrum ℂ ((h⁻¹ : ℂ) • M x) ⊆ {w : ℂ | σ₀ < w.re}) ∧
        ∀ (hsp : spectrum ℂ ((h⁻¹ : ℂ) • M x) ⊆ {w : ℂ | σ₀ < w.re}),
          ‖TauCeti.holomorphicCalculusOn ((h⁻¹ : ℂ) • M x)
            ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
            hsp (TauCeti.HolomorphicFunctions.of _ K hK)‖ ≤ C * h ^ (-μ) := by
  let Rbox : ℝ := max c₁ C₁ + 1
  have hc₁_lt_Rbox : c₁ < Rbox := by
    dsimp [Rbox]
    linarith [le_max_left c₁ C₁]
  have hC₁_lt_Rbox : C₁ < Rbox := by
    dsimp [Rbox]
    linarith [le_max_right c₁ C₁]
  have hRbox_pos : 0 < Rbox := hc₁.trans hc₁_lt_Rbox
  let z₀ : ℂ := ((c₁ / 2 : ℝ) : ℂ) + ((-Rbox : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := (Rbox : ℂ) + (Rbox : ℂ) * Complex.I
  have hz₀_re : z₀.re = c₁ / 2 := by simp [z₀]
  have hz₀_im : z₀.im = -Rbox := by simp [z₀]
  have hw₀_re : w₀.re = Rbox := by simp [w₀]
  have hw₀_im : w₀.im = Rbox := by simp [w₀]
  have hz₀w₀_re : z₀.re ≤ w₀.re := by linarith
  have hz₀w₀_im : z₀.im ≤ w₀.im := by linarith
  let poly := Complex.rectPolygon z₀ w₀
  let Γ : TauCeti.Contour.Cycle := poly.contourCycle
  have htrace : TauCeti.Contour.Cycle.trace Γ = frontier (Complex.Rectangle z₀ w₀) := by
    rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have hrect_mem : ∀ z ∈ Complex.Rectangle z₀ w₀,
      c₁ / 2 ≤ z.re ∧ z.re ≤ Rbox ∧ -Rbox ≤ z.im ∧ z.im ≤ Rbox := by
    intro z hz
    rw [Complex.mem_rectangle_iff hz₀w₀_re hz₀w₀_im, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have htrace_sub_rect : TauCeti.Contour.Cycle.trace Γ ⊆ Complex.Rectangle z₀ w₀ := by
    rw [htrace]
    exact (Complex.isClosed_rectangle z₀ w₀).frontier_subset
  have hspec_int : ∀ x ∈ S, ∀ ζ ∈ spectrum ℂ (M x),
      ζ ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im := by
    intro x hx ζ hζ
    obtain ⟨hre, hnorm⟩ := hspec x hx ζ hζ
    have hre_le : ζ.re ≤ C₁ := (Complex.re_le_norm ζ).trans hnorm
    have him_abs : |ζ.im| ≤ C₁ := (Complex.abs_im_le_norm ζ).trans hnorm
    rw [abs_le] at him_abs
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have havoid : ∀ x ∈ S, ∀ ζ ∈ TauCeti.Contour.Cycle.trace Γ, ζ ∉ spectrum ℂ (M x) := by
    intro x hx ζ hζ hmem
    have hint : ζ ∈ interior (Complex.Rectangle z₀ w₀) := by
      rw [Complex.interior_rectangle hz₀w₀_re hz₀w₀_im]
      exact hspec_int x hx ζ hmem
    rw [htrace] at hζ
    exact hζ.2 hint
  have hres_cont : ContinuousOn (fun p : X × ℂ ↦ resolvent (M p.1) p.2)
      (S ×ˢ TauCeti.Contour.Cycle.trace Γ) :=
    continuousOn_resolvent_prod hM_cont havoid
  obtain ⟨Rres₀, hRres₀⟩ :=
    (hS.prod (TauCeti.Contour.Cycle.isCompact_trace Γ)).exists_bound_of_continuousOn hres_cont
  let Rres : ℝ := max Rres₀ 0
  have hRres_nonneg : 0 ≤ Rres := le_max_right _ _
  have hRres : ∀ x ∈ S, ∀ ζ ∈ TauCeti.Contour.Cycle.trace Γ, ‖resolvent (M x) ζ‖ ≤ Rres :=
    fun x hx ζ hζ ↦ (hRres₀ (x, ζ) ⟨hx, hζ⟩).trans (le_max_left _ _)
  let LΓ : ℝ := ∑ γ ∈ FreeAddCommGroup.support Γ,
    |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Set.uIoc γ.a γ.b, ‖deriv γ t‖
  have hLΓ_nonneg : 0 ≤ LΓ := by
    refine Finset.sum_nonneg fun γ _ ↦ mul_nonneg (abs_nonneg _) ?_
    exact MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  let h₀ : ℝ := c₁ / (4 * σ₀)
  have hh₀ : 0 < h₀ := div_pos hc₁ (by positivity)
  let M_end : ℝ := max ((c₁ / 2) ^ μ) ((2 * Rbox) ^ μ)
  have hM_end_nonneg : 0 ≤ M_end := le_trans (Real.rpow_nonneg (by positivity) μ) (le_max_left _ _)
  let C : ℝ := ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (LΓ * (C_K * M_end * Rres)) + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have hterm : 0 ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (LΓ * (C_K * M_end * Rres)) :=
      mul_nonneg (norm_nonneg _)
        (mul_nonneg hLΓ_nonneg (mul_nonneg (mul_nonneg hC_K hM_end_nonneg) hRres_nonneg))
    linarith
  have hwind_eq : ∀ p : ℂ, TauCeti.Contour.Cycle.windingNumber p Γ =
      TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p := by
    intro p
    rw [show Γ = FreeAddCommGroup.of poly.contourCurve from Polygon.contourCycle_def poly,
      Polygon.contourCurve_def, TauCeti.Contour.Cycle.windingNumber_of_raw]
    simp only [Nat.cast_ofNat]
    rw [← Complex.rectBoundary_def]
  refine ⟨h₀, hh₀, C, hC_pos, fun h hh x hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ h₀ := hh.2
  have hσh_lt : σ₀ * h < c₁ / 2 := by
    have h1 : σ₀ * h ≤ σ₀ * (c₁ / (4 * σ₀)) := mul_le_mul_of_nonneg_left hh_le hσ₀.le
    have h2 : σ₀ * (c₁ / (4 * σ₀)) = c₁ / 4 := by
      field_simp [hσ₀.ne']
    linarith
  have hM_scaled : spectrum ℂ (M x) ⊆ {w : ℂ | σ₀ * h < w.re} := by
    intro ζ hζ
    have hre : c₁ ≤ ζ.re := (hspec x hx ζ hζ).1
    change σ₀ * h < ζ.re
    linarith
  have hsp0 : spectrum ℂ ((h⁻¹ : ℂ) • M x) ⊆ {w : ℂ | σ₀ < w.re} :=
    (spectrum_inv_smul_subset_halfPlane_iff hh_pos).mpr hM_scaled
  refine ⟨hsp0, fun hsp ↦ ?_⟩
  rw [holomorphicCalculusOn_smul_eq_comp hh_pos hK hsp hM_scaled]
  let Uh : TopologicalSpace.Opens ℂ :=
    ⟨{w : ℂ | σ₀ * h < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  let fh : TauCeti.holomorphicFunctions Uh :=
    TauCeti.HolomorphicFunctions.of Uh (fun z ↦ K ((h⁻¹ : ℂ) * z))
      (differentiableOn_comp_inv_mul_halfPlane hh_pos hK)
  have hrect_sub_Uh : Complex.Rectangle z₀ w₀ ⊆ (Uh : Set ℂ) := by
    intro z hz
    have hre := (hrect_mem z hz).1
    change σ₀ * h < z.re
    linarith
  have hΓ_in : Γ.IsIn ((Uh : Set ℂ) \ spectrum ℂ (M x)) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun ζ hζ ↦
      ⟨hrect_sub_Uh (htrace_sub_rect hζ), havoid x hx ζ hζ⟩
  have hΓ_null : Γ.IsNullHomologous (Uh : Set ℂ) := by
    rw [show Γ = FreeAddCommGroup.of poly.contourCurve from Polygon.contourCycle_def poly,
      Polygon.contourCurve_def, TauCeti.Contour.Cycle.isNullHomologous_of_raw_iff]
    simp only [Nat.cast_ofNat]
    rw [← Complex.rectBoundary_def]
    exact TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub_Uh
  have hΓ_wind : ∀ ζ ∈ spectrum ℂ (M x), TauCeti.Contour.Cycle.windingNumber ζ Γ = 1 := by
    intro ζ hζ
    rw [hwind_eq ζ]
    exact TauCeti.Contour.windingNumber_rectBoundary_eq_one (hspec_int x hx ζ hζ)
  have hf_bound : ∀ ζ ∈ TauCeti.Contour.Cycle.trace Γ,
      ‖TauCeti.HolomorphicFunctions.extend fh ζ‖ ≤ (C_K * M_end) * h ^ (-μ) := by
    intro ζ hζ
    have hζ_rect := hrect_mem ζ (htrace_sub_rect hζ)
    have hζ_Uh : ζ ∈ (Uh : Set ℂ) := hrect_sub_Uh (htrace_sub_rect hζ)
    rw [TauCeti.HolomorphicFunctions.extend_apply fh ⟨ζ, hζ_Uh⟩,
      TauCeti.HolomorphicFunctions.of_apply]
    have hre_scaled : σ₀ < ((h⁻¹ : ℂ) * ζ).re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hσh_lt hζ_rect.1) (inv_pos.mpr hh_pos)
      rwa [← mul_assoc, mul_comm h⁻¹ σ₀, mul_assoc, inv_mul_cancel₀ hh_pos.ne', mul_one] at hmul
    have hζ_lo : c₁ / 2 ≤ ‖ζ‖ := hζ_rect.1.trans (Complex.re_le_norm ζ)
    have hζ_hi : ‖ζ‖ ≤ 2 * Rbox := by
      have hre_abs : |ζ.re| ≤ Rbox := abs_le.mpr ⟨by linarith, hζ_rect.2.1⟩
      have him_abs : |ζ.im| ≤ Rbox := abs_le.mpr ⟨hζ_rect.2.2.1, hζ_rect.2.2.2⟩
      linarith [Complex.norm_le_abs_re_add_abs_im ζ]
    have hnorm_scaled : ‖(h⁻¹ : ℂ) * ζ‖ = h⁻¹ * ‖ζ‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
    have hrpow : ‖(h⁻¹ : ℂ) * ζ‖ ^ μ = h ^ (-μ) * ‖ζ‖ ^ μ := by
      rw [hnorm_scaled, Real.mul_rpow (inv_nonneg.mpr hh_pos.le) (norm_nonneg _),
        Real.inv_rpow hh_pos.le μ, ← Real.rpow_neg hh_pos.le μ]
    have hζ_rpow : ‖ζ‖ ^ μ ≤ M_end := rpow_le_max_endpoints (by positivity) hζ_lo hζ_hi
    calc
      ‖K ((h⁻¹ : ℂ) * ζ)‖ ≤ C_K * ‖(h⁻¹ : ℂ) * ζ‖ ^ μ := hK_bound _ hre_scaled
      _ = C_K * (h ^ (-μ) * ‖ζ‖ ^ μ) := by rw [hrpow]
      _ ≤ C_K * (h ^ (-μ) * M_end) := by
        gcongr
      _ = (C_K * M_end) * h ^ (-μ) := by ring
  have hnorm_le := TauCeti.norm_holomorphicCalculusOn_le (M x) Uh hM_scaled fh Γ hΓ_in hΓ_null
    hΓ_wind hf_bound (hRres x hx)
  have hrpow_pos : 0 < h ^ (-μ) := Real.rpow_pos_of_pos hh_pos (-μ)
  calc
    ‖TauCeti.holomorphicCalculusOn (M x) Uh hM_scaled fh‖
      ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
          (LΓ * ((C_K * M_end * h ^ (-μ)) * Rres)) := hnorm_le
    _ = (‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (LΓ * (C_K * M_end * Rres))) * h ^ (-μ) := by
        ring
    _ ≤ C * h ^ (-μ) := by
        apply mul_le_mul_of_nonneg_right _ hrpow_pos.le
        dsimp [C]
        linarith

end UniformContourBound

/-! ### 3. Right-Half-Plane Cauchy Derivative and Local Lipschitz Bounds -/

section HalfPlaneCauchyBounds

/-- Cauchy derivative estimate on a shifted right half-plane `{w | σ₀' ≤ w.re}` (`0 < σ₀ < σ₀'`)
for a holomorphic function `K` satisfying `‖K w‖ ≤ C_K * ‖w‖ ^ μ` on `{w | σ₀ < w.re}`. -/
theorem exists_norm_deriv_le_of_halfPlane_bound {K : ℂ → ℂ} {σ₀ σ₀' C_K μ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ' : σ₀ < σ₀')
    (hK : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, σ₀' ≤ w.re → ‖deriv K w‖ ≤ C * ‖w‖ ^ μ := by
  have hσ₀'_pos : 0 < σ₀' := hσ₀.trans hσ'
  let ρ : ℝ := min ((σ₀' - σ₀) / 2) (σ₀' / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ_le_diff : ρ ≤ (σ₀' - σ₀) / 2 := min_le_left _ _
  have hρ_le_half : ρ ≤ σ₀' / 2 := min_le_right _ _
  let M_fac : ℝ := max ((1 / 2 : ℝ) ^ μ) ((2 : ℝ) ^ μ)
  have hM_fac_pos : 0 < M_fac := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) μ)
    (le_max_left _ _)
  let C : ℝ := C_K * M_fac / ρ + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 ≤ C_K * M_fac / ρ := div_nonneg (mul_nonneg hC_K hM_fac_pos.le) hρ_pos.le
    linarith
  refine ⟨C, hC_pos, fun w hw ↦ ?_⟩
  have hw_pos : 0 < ‖w‖ := hσ₀'_pos.trans_le (hw.trans (Complex.re_le_norm w))
  have hρ_le_w : ρ ≤ ‖w‖ / 2 := by
    have : σ₀' ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
    linarith
  have hball_sub : Metric.closedBall w ρ ⊆ {z : ℂ | σ₀ < z.re} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff : w.re - z.re ≤ ρ := by
      calc
        w.re - z.re = (w - z).re := (Complex.sub_re w z).symm
        _ ≤ ‖w - z‖ := Complex.re_le_norm (w - z)
        _ = ‖z - w‖ := norm_sub_rev w z
        _ ≤ ρ := hz
    change σ₀ < z.re
    linarith
  have hdiff' : DiffContOnCl ℂ K (Metric.ball w ρ) := by
    refine ⟨hK.mono (Metric.ball_subset_closedBall.trans hball_sub), ?_⟩
    exact (hK.mono hball_sub).continuousOn.mono Metric.closure_ball_subset_closedBall
  have hsphere_bound : ∀ z ∈ Metric.sphere w ρ, ‖K z‖ ≤ C_K * M_fac * ‖w‖ ^ μ := by
    intro z hz
    have hz_ball : z ∈ Metric.closedBall w ρ := Metric.sphere_subset_closedBall hz
    have hz_re : σ₀ < z.re := hball_sub hz_ball
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hz_lo : ‖w‖ / 2 ≤ ‖z‖ := by
      have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
        calc
          ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le z (w - z)
          _ = ‖z‖ + ‖z - w‖ := by rw [norm_sub_rev]
      rw [hz] at htri
      linarith
    have hz_hi : ‖z‖ ≤ 2 * ‖w‖ := by
      have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa using norm_add_le (z - w) w
      rw [hz] at htri
      linarith
    have hz_rpow : ‖z‖ ^ μ ≤ M_fac * ‖w‖ ^ μ := by
      have hdiv_lo : (1 / 2 : ℝ) ≤ ‖z‖ / ‖w‖ := by
        rw [le_div_iff₀ hw_pos]
        linarith
      have hdiv_hi : ‖z‖ / ‖w‖ ≤ 2 := by
        rw [div_le_iff₀ hw_pos]
        linarith
      have hratio := rpow_le_max_endpoints (μ := μ) (by norm_num : (0 : ℝ) < 1 / 2) hdiv_lo hdiv_hi
      have hdecomp : ‖z‖ = (‖z‖ / ‖w‖) * ‖w‖ := (div_mul_cancel₀ _ hw_pos.ne').symm
      calc
        ‖z‖ ^ μ = ((‖z‖ / ‖w‖) * ‖w‖) ^ μ := by rw [← hdecomp]
        _ = (‖z‖ / ‖w‖) ^ μ * ‖w‖ ^ μ :=
          Real.mul_rpow (div_nonneg (norm_nonneg _) hw_pos.le) hw_pos.le
        _ ≤ M_fac * ‖w‖ ^ μ :=
          mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hw_pos.le μ)
    calc
      ‖K z‖ ≤ C_K * ‖z‖ ^ μ := hK_bound z hz_re
      _ ≤ C_K * (M_fac * ‖w‖ ^ μ) := mul_le_mul_of_nonneg_left hz_rpow hC_K
      _ = C_K * M_fac * ‖w‖ ^ μ := by ring
  have hcauchy :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdiff' hsphere_bound
  calc
    ‖deriv K w‖ ≤ C_K * M_fac * ‖w‖ ^ μ / ρ := hcauchy
    _ = (C_K * M_fac / ρ) * ‖w‖ ^ μ := by ring
    _ ≤ C * ‖w‖ ^ μ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hw_pos.le μ)
      dsimp [C]
      linarith

/-- Local Lipschitz bound on a shifted right half-plane `{w | σ₀' ≤ w.re}` (`0 < σ₀ < σ₀'`)
for a holomorphic function `K` satisfying `‖K w‖ ≤ C_K * ‖w‖ ^ μ` on `{w | σ₀ < w.re}`. -/
theorem exists_norm_sub_le_of_halfPlane_bound {K : ℂ → ℂ} {σ₀ σ₀' C_K μ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ' : σ₀ < σ₀')
    (hK : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s s' : ℂ, σ₀' ≤ s.re → σ₀' ≤ s'.re →
      ‖s' - s‖ ≤ ‖s‖ / 2 → ‖K s - K s'‖ ≤ C * ‖s‖ ^ μ * ‖s - s'‖ := by
  have hσ₀'_pos : 0 < σ₀' := hσ₀.trans hσ'
  obtain ⟨Cd, hCd_pos, hderiv⟩ :=
    exists_norm_deriv_le_of_halfPlane_bound hσ₀ hσ' hK hC_K hK_bound
  let M_fac : ℝ := max ((1 / 2 : ℝ) ^ μ) ((2 : ℝ) ^ μ)
  have hM_fac_pos : 0 < M_fac := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) μ)
    (le_max_left _ _)
  let C : ℝ := Cd * M_fac
  have hC_pos : 0 < C := mul_pos hCd_pos hM_fac_pos
  have hopen : IsOpen {w : ℂ | σ₀ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨C, hC_pos, fun s s' hs hs' hdist ↦ ?_⟩
  have hs_pos : 0 < ‖s‖ := hσ₀'_pos.trans_le (hs.trans (Complex.re_le_norm s))
  have hseg_prop : ∀ w ∈ segment ℝ s s',
      σ₀' ≤ w.re ∧ ‖s‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖s‖ := by
    intro w hw
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    have hw_re : σ₀' ≤ (a • s + b • s').re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      nlinarith
    have hdiff_eq : a • s + b • s' - s = b • (s' - s) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      simp only [Complex.real_smul]
      push_cast
      ring
    have hb_le : b ≤ 1 := by linarith
    have hws_le : ‖a • s + b • s' - s‖ ≤ ‖s‖ / 2 := by
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hb]
      calc
        b * ‖s' - s‖ ≤ 1 * (‖s‖ / 2) :=
          mul_le_mul hb_le hdist (norm_nonneg _) zero_le_one
        _ = ‖s‖ / 2 := one_mul _
    have hw_lo : ‖s‖ / 2 ≤ ‖a • s + b • s'‖ := by
      have htri : ‖s‖ ≤ ‖a • s + b • s'‖ + ‖a • s + b • s' - s‖ := by
        calc
          ‖s‖ = ‖(a • s + b • s') - (a • s + b • s' - s)‖ := by ring_nf
          _ ≤ ‖a • s + b • s'‖ + ‖a • s + b • s' - s‖ := norm_sub_le _ _
      linarith
    have hw_hi : ‖a • s + b • s'‖ ≤ 2 * ‖s‖ := by
      have htri : ‖a • s + b • s'‖ ≤ ‖a • s + b • s' - s‖ + ‖s‖ := by
        calc
          ‖a • s + b • s'‖ = ‖(a • s + b • s' - s) + s‖ := by ring_nf
          _ ≤ ‖a • s + b • s' - s‖ + ‖s‖ := norm_add_le _ _
      linarith
    exact ⟨hw_re, hw_lo, hw_hi⟩
  have hdiff_seg : ∀ w ∈ segment ℝ s s', DifferentiableAt ℂ K w := by
    intro w hw
    have hw_re : σ₀ < w.re := lt_of_lt_of_le hσ' (hseg_prop w hw).1
    exact hK.differentiableAt (hopen.mem_nhds hw_re)
  have hbound_seg : ∀ w ∈ segment ℝ s s', ‖deriv K w‖ ≤ C * ‖s‖ ^ μ := by
    intro w hw
    obtain ⟨hw_re, hw_lo, hw_hi⟩ := hseg_prop w hw
    have hdiv_lo : (1 / 2 : ℝ) ≤ ‖w‖ / ‖s‖ := by
      rw [le_div_iff₀ hs_pos]
      linarith
    have hdiv_hi : ‖w‖ / ‖s‖ ≤ 2 := by
      rw [div_le_iff₀ hs_pos]
      linarith
    have hratio := rpow_le_max_endpoints (μ := μ) (by norm_num : (0 : ℝ) < 1 / 2) hdiv_lo hdiv_hi
    have hdecomp : ‖w‖ = (‖w‖ / ‖s‖) * ‖s‖ := (div_mul_cancel₀ _ hs_pos.ne').symm
    have hw_rpow : ‖w‖ ^ μ ≤ M_fac * ‖s‖ ^ μ := by
      calc
        ‖w‖ ^ μ = ((‖w‖ / ‖s‖) * ‖s‖) ^ μ := by rw [← hdecomp]
        _ = (‖w‖ / ‖s‖) ^ μ * ‖s‖ ^ μ :=
          Real.mul_rpow (div_nonneg (norm_nonneg _) hs_pos.le) hs_pos.le
        _ ≤ M_fac * ‖s‖ ^ μ :=
          mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hs_pos.le μ)
    calc
      ‖deriv K w‖ ≤ Cd * ‖w‖ ^ μ := hderiv w hw_re
      _ ≤ Cd * (M_fac * ‖s‖ ^ μ) := mul_le_mul_of_nonneg_left hw_rpow hCd_pos.le
      _ = C * ‖s‖ ^ μ := by dsimp [C]; ring
  exact (convex_segment s s').norm_image_sub_le_of_norm_deriv_le
    hdiff_seg hbound_seg (right_mem_segment ℝ s s') (left_mem_segment ℝ s s')

end HalfPlaneCauchyBounds

end PaperLib.NumericalAnalysis
