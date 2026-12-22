/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Bimodule
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Density States, Completely Positive Maps, and Trace-Norm Contraction

This module develops positive trace-class operators, Schrödinger-picture density states, and
completely positive, trace-preserving (CPTP) bounded superoperators on
`PaperLib.OperatorIdeal.TraceClassEnd H` over an arbitrary complete complex Hilbert space `H`
under standard Lean axioms: intrinsic `CStarMatrix` complete positivity, Kraus operator sums and
projective pinchings, closure under composition, conic/convex combinations, Bochner
`intervalIntegral`, and norm limits, global trace-norm contraction (`‖Φ ρ‖ ≤ ‖ρ‖`, `‖Φ‖ ≤ 1`, and
`‖Φ‖ = 1` when `[Nontrivial H]`), and witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `PaperLib.OperatorIdeal.IsTraceClassPositive`, `PaperLib.OperatorIdeal.IsDensityState`,
  `PaperLib.OperatorIdeal.IsTraceClassPositive.traceClassTraceCLM_eq_ofReal_norm`,
  `PaperLib.OperatorIdeal.IsDensityState.norm_eq_one`.
- `PaperLib.OperatorIdeal.IsTracePreserving`, `PaperLib.OperatorIdeal.IsTraceClassCP`,
  `PaperLib.OperatorIdeal.IsTraceClassCPTP`, `PaperLib.OperatorIdeal.krausSumCLM`,
  `PaperLib.OperatorIdeal.isTraceClassCPTP_krausSumCLM`,
  `PaperLib.OperatorIdeal.isTraceClassCPTP_pinching`,
  `PaperLib.OperatorIdeal.isTraceClassCP_intervalIntegral`,
  `PaperLib.OperatorIdeal.IsTraceClassCPTP.convex_add`,
  `PaperLib.OperatorIdeal.isTraceClassCPTP_of_tendsto`.
- `PaperLib.OperatorIdeal.IsTraceClassCP.map_adjoint`,
  `PaperLib.OperatorIdeal.IsTraceClassCPTP.norm_apply_le`,
  `PaperLib.OperatorIdeal.IsTraceClassCPTP.norm_le_one`,
  `PaperLib.OperatorIdeal.IsTraceClassCPTP.norm_eq_one`.

## References

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics*,
  Springer, 1997, doi:10.1007/978-3-662-03444-6.
- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., AMS, 2010, doi:10.1090/surv/120.
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Comm. Math. Phys. **48**
  (1976), 119–130, doi:10.1007/bf01608499.
- E. B. Davies, *Quantum dynamical semigroups and the neutron diffusion equation*, Rep. Math.
  Phys. **11** (1977), 169–188, doi:10.1016/0034-4877(77)90059-3.
- V. Gorini, A. Kossakowski, and E. C. G. Sudarshan, *Completely positive dynamical semigroups
  of N-level systems*, J. Math. Phys. **17** (1976), 821–825, doi:10.1063/1.522979.
* Bogdan Mielnik, Jesús Fuentes, *Conceptual Problems in Quantum Squeezing*, arXiv:2406.06529
  (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Set TauCeti intervalIntegral
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.OperatorIdeal

universe u

section TraceClassCPTP

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isPositive_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hF : ∀ᶠ a in l, (F a).IsPositive) (hlim : Tendsto F l (𝓝 A)) : A.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro x
  let psi : H →L[ℝ] ℂ :=
    (Complex.conjCLE.toContinuousLinearMap).comp ((innerSL ℂ x).restrictScalars ℝ)
  have hpsi : ∀ y : H, psi y = ⟪y, x⟫_ℂ := fun y ↦ by simp [psi, inner_conj_symm]
  have h_in : Tendsto (fun a ↦ ⟪F a x, x⟫_ℂ) l (𝓝 ⟪A x, x⟫_ℂ) := by
    have h1 := ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto A).comp hlim
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, hpsi] using
      (psi.continuous.tendsto (A x)).comp h1
  have h_re : Tendsto (fun a ↦ RCLike.re ⟪F a x, x⟫_ℂ) l (𝓝 (RCLike.re ⟪A x, x⟫_ℂ)) :=
    (RCLike.reCLM.continuous.tendsto _).comp h_in
  have h_coe : Tendsto (fun a ↦ (RCLike.re ⟪F a x, x⟫_ℂ : ℂ)) l (𝓝 (RCLike.re ⟪A x, x⟫_ℂ : ℂ)) :=
    (Complex.ofRealCLM.continuous.tendsto _).comp h_re
  have h_eq : ∀ᶠ a in l, ⟪F a x, x⟫_ℂ = (RCLike.re ⟪F a x, x⟫_ℂ : ℂ) :=
    hF.mono fun a ha ↦ ((ContinuousLinearMap.isPositive_iff_complex (F a)).1 ha x).1.symm
  exact ⟨tendsto_nhds_unique h_coe (h_in.congr' h_eq),
    ge_of_tendsto h_re (hF.mono fun a ha ↦
      ((ContinuousLinearMap.isPositive_iff_complex (F a)).1 ha x).2)⟩

omit [CompleteSpace H] in
private theorem exists_norm_eq_one [Nontrivial H] : ∃ u : H, ‖u‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by simp [norm_smul, norm_ne_zero_iff.2 hx]⟩

private theorem nuclearENorm_toContinuousLinearMap_ne_top (ρ : TraceClassEnd H) :
    ρ.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
  simpa [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using ρ.mem_finiteSubmodule

private theorem real_smul_traceClassEnd (r : ℝ) (ρ : TraceClassEnd H) : r • ρ = (r : ℂ) • ρ := by
  rw [← algebraMap_smul ℂ r ρ, Complex.coe_algebraMap]

private theorem intervalIntegrable_of_Icc_volume {E : Type*} [NormedAddCommGroup E] {s t : ℝ}
    (hst : s ≤ t) {g : ℝ → E} (hg : ContinuousOn g (Icc s t)) : IntervalIntegrable g volume s t :=
  hg.intervalIntegrable_of_Icc hst

/-- An element `ρ : TraceClassEnd H` is positive (`0 ≤ ρ`) if `ρ.toContinuousLinearMap` is positive
in `H →L[ℂ] H`. -/
def IsTraceClassPositive (ρ : TraceClassEnd H) : Prop := ρ.toContinuousLinearMap.IsPositive

@[simp, grind =] theorem isTraceClassPositive_iff {ρ : TraceClassEnd H} :
    IsTraceClassPositive ρ ↔ ρ.toContinuousLinearMap.IsPositive := Iff.rfl

/-- Bridge between `IsTraceClassPositive` and `0 ≤ ρ.toContinuousLinearMap`. -/
theorem isTraceClassPositive_iff_nonneg {ρ : TraceClassEnd H} :
    IsTraceClassPositive ρ ↔ 0 ≤ ρ.toContinuousLinearMap :=
  ContinuousLinearMap.nonneg_iff_isPositive.symm

/-- The zero trace-class operator is positive. -/
theorem isTraceClassPositive_zero : IsTraceClassPositive (0 : TraceClassEnd H) := by simp

/-- Every symmetric rank-one operator `|u⟩⟨u|` in `TraceClassEnd H` is positive. -/
theorem isTraceClassPositive_traceClassRankOne_self (u : H) :
    IsTraceClassPositive (traceClassRankOne u u) := by simp

/-- Every positive trace-class operator is invariant under `traceClassAdjointLIE`. -/
theorem IsTraceClassPositive.adjoint_eq {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    traceClassAdjointLIE ρ = ρ :=
  OperatorGauge.Carrier.ext ((toContinuousLinearMap_traceClassAdjointLIE ρ).trans hρ.isSelfAdjoint)

/-- Positive trace-class operators are closed under addition. -/
theorem IsTraceClassPositive.add {ρ σ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) (hσ : IsTraceClassPositive σ) : IsTraceClassPositive (ρ + σ) :=
  ContinuousLinearMap.IsPositive.add hρ hσ

/-- Positive trace-class operators are closed under nonnegative real scalar multiplication. -/
theorem IsTraceClassPositive.smul_of_nonneg {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) {c : ℝ} (hc : 0 ≤ c) : IsTraceClassPositive (c • ρ) := by
  change ((c : ℂ) • ρ.toContinuousLinearMap).IsPositive
  exact ContinuousLinearMap.IsPositive.smul_of_nonneg hρ (RCLike.ofReal_nonneg.2 hc)

/-- **Trace-norm identity for positive trace-class operators:** `tr ρ = (‖ρ‖ : ℂ)`. -/
theorem IsTraceClassPositive.traceClassTraceCLM_eq_ofReal_norm {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) : traceClassTraceCLM ℂ H ρ = (‖ρ‖ : ℂ) := by
  set T : H →L[ℂ] H := ρ.toContinuousLinearMap
  have hT_sym : T.IsSymmetric := hρ.isSymmetric
  have hTc : IsCompactOperator T :=
    T.isCompactOperator_of_nuclearENorm_ne_top (nuclearENorm_toContinuousLinearMap_ne_top ρ)
  obtain ⟨s, b, ν, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hT_sym
  have hTb (i : s) : T (b i) = ν i • b i := by simpa [hb] using (hev i).apply_eq_smul
  have hinner' (i : s) : ⟪b i, T (b i)⟫_ℂ = ν i := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hν_real (i : s) : (RCLike.re (ν i) : ℂ) = ν i ∧ 0 ≤ RCLike.re (ν i) := by
    have hpos := (ContinuousLinearMap.isPositive_iff_complex T).1 hρ (b i)
    have hinner : ⟪T (b i), b i⟫_ℂ = star (ν i) := by
      rw [hTb i, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    have hsym : star (ν i) = ν i := hinner.symm.trans ((hT_sym (b i) (b i)).trans (hinner' i))
    rwa [hinner, hsym] at hpos
  have hnorm_b (i : s) : ‖T (b i)‖ = RCLike.re (ν i) := by
    calc ‖T (b i)‖ = ‖((RCLike.re (ν i) : ℝ) : ℂ)‖ := by
          rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one, (hν_real i).1]
      _ = RCLike.re (ν i) := by rw [Complex.norm_real, Real.norm_of_nonneg (hν_real i).2]
  have hinner_b (i : s) : ⟪b i, T (b i)⟫_ℂ = (‖T (b i)‖ : ℂ) := by
    rw [hinner' i, hnorm_b i, (hν_real i).1]
  have hpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    change ⟪T (b i), T (b j)⟫_ℂ = 0
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm_eq : ‖ρ‖ = ∑' i : s, ‖T (b i)‖ := by
    rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_def,
      ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    have hcoe : (fun n : ℕ ↦ (ENNReal.ofNNReal (T.singularValue n)).toReal) =
        fun n : ℕ ↦ decreasingRearrangement (fun i : s ↦ ‖T (b i)‖) n :=
      funext fun n ↦ b.singularValue_eq_decreasingRearrangement hpair n
    rw [hcoe]
    exact tsum_decreasingRearrangement (fun _ ↦ norm_nonneg _)
      (b.orthonormal.tendsto_norm_apply_cofinite hTc)
  rw [traceClassTraceCLM_apply, ← T.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    ρ.mem_finiteSubmodule b]
  simp_rw [hinner_b]; rw [hnorm_eq, Complex.ofReal_tsum]

/-- For a positive trace-class operator `ρ`, `‖ρ‖ = (traceClassTraceCLM ℂ H ρ).re`. -/
theorem IsTraceClassPositive.norm_eq_re_traceClassTraceCLM {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) : ‖ρ‖ = (traceClassTraceCLM ℂ H ρ).re := by
  rw [hρ.traceClassTraceCLM_eq_ofReal_norm, Complex.ofReal_re]

/-- For a positive trace-class operator `ρ`, `0 ≤ traceClassTraceCLM ℂ H ρ` in `ℂ`. -/
theorem IsTraceClassPositive.traceClassTraceCLM_nonneg {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) : 0 ≤ traceClassTraceCLM ℂ H ρ := by
  rw [hρ.traceClassTraceCLM_eq_ofReal_norm]; exact RCLike.ofReal_nonneg.2 (norm_nonneg ρ)

/-- A **density state** on `H` is a positive trace-class operator of trace `1`. -/
def IsDensityState (ρ : TraceClassEnd H) : Prop :=
  IsTraceClassPositive ρ ∧ traceClassTraceCLM ℂ H ρ = 1

/-- Characterization of `IsDensityState` as positivity together with unit trace. -/
@[grind =] theorem isDensityState_iff {ρ : TraceClassEnd H} :
    IsDensityState ρ ↔ IsTraceClassPositive ρ ∧ traceClassTraceCLM ℂ H ρ = 1 := Iff.rfl

/-- Every density state has trace norm equal to `1`. -/
theorem IsDensityState.norm_eq_one {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) : ‖ρ‖ = 1 := by
  rw [hρ.1.norm_eq_re_traceClassTraceCLM, hρ.2, Complex.one_re]

/-- For any unit vector `u : H` (`‖u‖ = 1`), `|u⟩⟨u|` is a density state. -/
theorem isDensityState_traceClassRankOne {u : H} (hu : ‖u‖ = 1) :
    IsDensityState (traceClassRankOne u u) :=
  ⟨isTraceClassPositive_traceClassRankOne_self u, by simp [inner_self_eq_norm_sq_to_K, hu]⟩

/-- A bounded superoperator `Φ` on `TraceClassEnd H` is **trace-preserving** if
`tr (Φ ρ) = tr ρ` for all `ρ : TraceClassEnd H`. -/
def IsTracePreserving (Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H) : Prop :=
  ∀ ρ : TraceClassEnd H, traceClassTraceCLM ℂ H (Φ ρ) = traceClassTraceCLM ℂ H ρ

/-- Pointwise trace-preservation characterization of `IsTracePreserving`. -/
@[grind =] theorem isTracePreserving_iff {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H} :
    IsTracePreserving Φ ↔
      ∀ ρ : TraceClassEnd H, traceClassTraceCLM ℂ H (Φ ρ) = traceClassTraceCLM ℂ H ρ := Iff.rfl

/-- A bounded superoperator `Φ` on `TraceClassEnd H` is **completely positive** if entrywise
application of `Φ` preserves matrix positivity in `CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)`. -/
def IsTraceClassCP (Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (TraceClassEnd H)),
    0 ≤ M.map OperatorGauge.Carrier.toContinuousLinearMap →
      0 ≤ (M.map Φ).map OperatorGauge.Carrier.toContinuousLinearMap

/-- Matrix-positivity characterization of `IsTraceClassCP`. -/
@[grind =] theorem isTraceClassCP_iff {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H} :
    IsTraceClassCP Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (TraceClassEnd H)),
        0 ≤ M.map OperatorGauge.Carrier.toContinuousLinearMap →
          0 ≤ (M.map Φ).map OperatorGauge.Carrier.toContinuousLinearMap := Iff.rfl

/-- A bounded superoperator `Φ` on `TraceClassEnd H` is **CPTP** if it is both completely positive
and trace-preserving. -/
def IsTraceClassCPTP (Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H) : Prop :=
  IsTraceClassCP Φ ∧ IsTracePreserving Φ

/-- Characterization of `IsTraceClassCPTP` as complete positivity and trace preservation. -/
@[grind =] theorem isTraceClassCPTP_iff {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H} :
    IsTraceClassCPTP Φ ↔ IsTraceClassCP Φ ∧ IsTracePreserving Φ := Iff.rfl

@[simp] theorem isTracePreserving_id :
    IsTracePreserving (ContinuousLinearMap.id ℂ (TraceClassEnd H)) := fun _ ↦ rfl

@[simp] theorem isTracePreserving_one :
    IsTracePreserving (1 : TraceClassEnd H →L[ℂ] TraceClassEnd H) := fun _ ↦ rfl

/-- Composition of trace-preserving superoperators is trace-preserving. -/
theorem IsTracePreserving.comp {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) : IsTracePreserving (Φ.comp Ψ) :=
  fun ρ ↦ (hΦ (Ψ ρ)).trans (hΨ ρ)

/-- Multiplicative product of trace-preserving superoperators is trace-preserving. -/
theorem IsTracePreserving.mul {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) : IsTracePreserving (Φ * Ψ) := hΦ.comp hΨ

/-- An affine combination of trace-preserving superoperators with unit weight sum is
trace-preserving. -/
theorem isTracePreserving_sum_smul {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    {Φ : ι → TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hw : ∑ i ∈ s, w i = 1) (hΦ : ∀ i ∈ s, IsTracePreserving (Φ i)) :
    IsTracePreserving (∑ i ∈ s, w i • Φ i) := fun ρ ↦ by
  rw [sum_apply, map_sum]
  calc ∑ i ∈ s, traceClassTraceCLM ℂ H ((w i • Φ i) ρ)
      = ∑ i ∈ s, (w i : ℂ) * traceClassTraceCLM ℂ H ρ := Finset.sum_congr rfl fun i hi ↦ by
          rw [smul_apply, real_smul_traceClassEnd, map_smul, smul_eq_mul, hΦ i hi ρ]
    _ = (↑(∑ i ∈ s, w i) : ℂ) * traceClassTraceCLM ℂ H ρ := by
        rw [← Finset.sum_mul, Complex.ofReal_sum]
    _ = traceClassTraceCLM ℂ H ρ := by rw [hw, Complex.ofReal_one, one_mul]

/-- Trace preservation is closed under limits in `TraceClassEnd H →L[ℂ] TraceClassEnd H`. -/
theorem isTracePreserving_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → TraceClassEnd H →L[ℂ] TraceClassEnd H} {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hF : ∀ᶠ a in l, IsTracePreserving (F a)) (hlim : Tendsto F l (𝓝 Φ)) :
    IsTracePreserving Φ := fun ρ ↦ by
  have h1 := (traceClassTraceCLM ℂ H).continuous.tendsto _ |>.comp
    ((ContinuousLinearMap.apply ℂ (TraceClassEnd H) ρ).continuous.tendsto _ |>.comp hlim)
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hF.mono fun a ha ↦ (ha ρ).symm))

@[simp] theorem isTraceClassCP_zero :
    IsTraceClassCP (0 : TraceClassEnd H →L[ℂ] TraceClassEnd H) := by
  intro k M _; rw [show (M.map (0 : TraceClassEnd H →L[ℂ] TraceClassEnd H)).map
    OperatorGauge.Carrier.toContinuousLinearMap = 0 by ext i j; rfl]

@[simp] theorem isTraceClassCP_id :
    IsTraceClassCP (ContinuousLinearMap.id ℂ (TraceClassEnd H)) := by
  intro k M hM; simpa [CStarMatrix.ext_iff] using hM

@[simp] theorem isTraceClassCP_one :
    IsTraceClassCP (1 : TraceClassEnd H →L[ℂ] TraceClassEnd H) := isTraceClassCP_id

@[simp] theorem isTraceClassCPTP_id :
    IsTraceClassCPTP (ContinuousLinearMap.id ℂ (TraceClassEnd H)) :=
  ⟨isTraceClassCP_id, isTracePreserving_id⟩

@[simp] theorem isTraceClassCPTP_one :
    IsTraceClassCPTP (1 : TraceClassEnd H →L[ℂ] TraceClassEnd H) :=
  ⟨isTraceClassCP_one, isTracePreserving_one⟩

/-- Complete positivity is closed under composition. -/
theorem IsTraceClassCP.comp {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCP Φ) (hΨ : IsTraceClassCP Ψ) : IsTraceClassCP (Φ.comp Ψ) := by
  intro k M hM; rw [show M.map (Φ.comp Ψ) = (M.map Ψ).map Φ by ext i j; rfl]
  exact hΦ k (M.map Ψ) (hΨ k M hM)

/-- Complete positivity is closed under superoperator multiplication. -/
theorem IsTraceClassCP.mul {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCP Φ) (hΨ : IsTraceClassCP Ψ) : IsTraceClassCP (Φ * Ψ) := hΦ.comp hΨ

/-- CPTP superoperators are closed under composition. -/
theorem IsTraceClassCPTP.comp {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCPTP Φ) (hΨ : IsTraceClassCPTP Ψ) : IsTraceClassCPTP (Φ.comp Ψ) :=
  ⟨hΦ.1.comp hΨ.1, hΦ.2.comp hΨ.2⟩

/-- CPTP superoperators are closed under superoperator multiplication. -/
theorem IsTraceClassCPTP.mul {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCPTP Φ) (hΨ : IsTraceClassCPTP Ψ) : IsTraceClassCPTP (Φ * Ψ) := hΦ.comp hΨ

/-- Complete positivity is closed under addition. -/
theorem IsTraceClassCP.add {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCP Φ) (hΨ : IsTraceClassCP Ψ) : IsTraceClassCP (Φ + Ψ) := by
  intro k M hM
  have hmap : (M.map (Φ + Ψ)).map OperatorGauge.Carrier.toContinuousLinearMap =
      (M.map Φ).map OperatorGauge.Carrier.toContinuousLinearMap +
      (M.map Ψ).map OperatorGauge.Carrier.toContinuousLinearMap := by ext i j; rfl
  rw [hmap]; exact add_nonneg (hΦ k M hM) (hΨ k M hM)

/-- Complete positivity is closed under finite sums. -/
theorem isTraceClassCP_sum {ι : Type*} (s : Finset ι)
    {Φ : ι → TraceClassEnd H →L[ℂ] TraceClassEnd H} (hΦ : ∀ i ∈ s, IsTraceClassCP (Φ i)) :
    IsTraceClassCP (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hΦ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hΦ i (Finset.mem_insert_of_mem hi))

/-- Complete positivity is closed under nonnegative real scalar multiplication. -/
theorem IsTraceClassCP.smul_of_nonneg {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCP Φ) {c : ℝ} (hc : 0 ≤ c) : IsTraceClassCP (c • Φ) := by
  intro k M hM
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro B
  have hpos := (CStarMatrix.nonneg_iff_forall_sum_nonneg.1 (hΦ k M hM)) B
  have hrew : (∑ i, ∑ j, star (B i) *
        ((M.map (c • Φ)).map OperatorGauge.Carrier.toContinuousLinearMap i j) * B j) =
      (c : ℂ) • ∑ i, ∑ j, star (B i) *
        ((M.map Φ).map OperatorGauge.Carrier.toContinuousLinearMap i j) * B j := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change star (B i) * ((c : ℂ) • (Φ (M i j)).toContinuousLinearMap) * B j =
      (c : ℂ) • (star (B i) * (Φ (M i j)).toContinuousLinearMap * B j)
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hrew, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.1 hpos).smul_of_nonneg
    (RCLike.ofReal_nonneg.2 hc)

/-- CPTP superoperators are closed under binary convex combinations. -/
theorem IsTraceClassCPTP.convex_add {Φ Ψ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCPTP Φ) (hΨ : IsTraceClassCPTP Ψ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsTraceClassCPTP (a • Φ + b • Ψ) :=
  ⟨(hΦ.1.smul_of_nonneg ha).add (hΨ.1.smul_of_nonneg hb), fun ρ ↦ by
    rw [add_apply, smul_apply, smul_apply, map_add, real_smul_traceClassEnd,
      real_smul_traceClassEnd, map_smul, map_smul, hΦ.2 ρ, hΨ.2 ρ, ← add_smul,
      ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]⟩

/-- CPTP superoperators are closed under finite convex combinations. -/
theorem isTraceClassCPTP_sum_smul {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    {Φ : ι → TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hΦ : ∀ i ∈ s, IsTraceClassCPTP (Φ i)) : IsTraceClassCPTP (∑ i ∈ s, w i • Φ i) :=
  ⟨isTraceClassCP_sum s fun i hi ↦ (hΦ i hi).1.smul_of_nonneg (hw₀ i hi),
    isTracePreserving_sum_smul s hw₁ fun i hi ↦ (hΦ i hi).2⟩

/-- Complete positivity is closed under limits in `TraceClassEnd H →L[ℂ] TraceClassEnd H`. -/
theorem isTraceClassCP_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → TraceClassEnd H →L[ℂ] TraceClassEnd H} {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hF : ∀ᶠ a in l, IsTraceClassCP (F a)) (hlim : Tendsto F l (𝓝 Φ)) : IsTraceClassCP Φ := by
  intro k M hM
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro B
  have hterm (i j : Fin k) : Tendsto
      (fun a ↦ star (B i) * (F a (M i j)).toContinuousLinearMap * B j) l
      (𝓝 (star (B i) * (Φ (M i j)).toContinuousLinearMap * B j)) := by
    let ev : (TraceClassEnd H →L[ℂ] TraceClassEnd H) →L[ℂ] (H →L[ℂ] H) :=
      (OperatorGauge.Carrier.toContinuousLinearMapL _).comp
        (ContinuousLinearMap.apply ℂ (TraceClassEnd H) (M i j))
    have hev : Tendsto (fun a ↦ (F a (M i j)).toContinuousLinearMap) l
        (𝓝 (Φ (M i j)).toContinuousLinearMap) := by
      simpa only [Function.comp_def, ev, ContinuousLinearMap.comp_apply,
        OperatorGauge.Carrier.toContinuousLinearMapL_apply, ContinuousLinearMap.apply_apply] using
        (ev.continuous.tendsto Φ).comp hlim
    exact (hev.const_mul (star (B i))).mul_const (B j)
  have hsum : Tendsto
      (fun a ↦ ∑ i, ∑ j, star (B i) * (F a (M i j)).toContinuousLinearMap * B j) l
      (𝓝 (∑ i, ∑ j, star (B i) * (Φ (M i j)).toContinuousLinearMap * B j)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact isPositive_of_tendsto (hF.mono fun a ha ↦
    ContinuousLinearMap.nonneg_iff_isPositive.1
      ((CStarMatrix.nonneg_iff_forall_sum_nonneg.1 (ha k M hM)) B)) hsum

/-- Complete positivity is closed under norm-convergent infinite series (`HasSum`). -/
theorem isTraceClassCP_of_hasSum {ι : Type*}
    {F : ι → TraceClassEnd H →L[ℂ] TraceClassEnd H} {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hF : ∀ i, IsTraceClassCP (F i)) (hsum : HasSum F Φ) : IsTraceClassCP Φ :=
  isTraceClassCP_of_tendsto (Eventually.of_forall fun s ↦ isTraceClassCP_sum s fun i _ ↦ hF i) hsum

/-- CPTP superoperators are closed under limits in the superoperator norm. -/
theorem isTraceClassCPTP_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → TraceClassEnd H →L[ℂ] TraceClassEnd H} {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hF : ∀ᶠ a in l, IsTraceClassCPTP (F a)) (hlim : Tendsto F l (𝓝 Φ)) : IsTraceClassCPTP Φ :=
  ⟨isTraceClassCP_of_tendsto (hF.mono fun _ h ↦ h.1) hlim,
    isTracePreserving_of_tendsto (hF.mono fun _ h ↦ h.2) hlim⟩

/-- Complete positivity is closed under Bochner `intervalIntegral` over `[s, t]` when `s ≤ t`. -/
theorem isTraceClassCP_intervalIntegral {s t : ℝ} (hst : s ≤ t)
    {Φ : ℝ → TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hcont : ContinuousOn Φ (Icc s t)) (hCP : ∀ u ∈ Icc s t, IsTraceClassCP (Φ u)) :
    IsTraceClassCP (∫ u in s..t, Φ u) := by
  intro k M hM; rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro B
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hev_cont (i j : Fin k) : ContinuousOn (fun u ↦ Φ u (M i j)) (Icc s t) :=
    ((ContinuousLinearMap.apply ℂ (TraceClassEnd H) (M i j)).continuous).comp_continuousOn hcont
  have hentry_cont (i j : Fin k) :
      ContinuousOn (fun u ↦ (Φ u (M i j)).toContinuousLinearMap) (Icc s t) := by
    simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      (OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.comp_continuousOn (hev_cont i j)
  have heval (i j : Fin k) : ((∫ u in s..t, Φ u) (M i j)).toContinuousLinearMap =
      ∫ u in s..t, (Φ u (M i j)).toContinuousLinearMap := by
    have h1 : (∫ u in s..t, Φ u) (M i j) = ∫ u in s..t, Φ u (M i j) :=
      (((ContinuousLinearMap.apply ℂ (TraceClassEnd H) (M i j)).restrictScalars
        ℝ).intervalIntegral_comp_comm (intervalIntegrable_of_Icc_volume hst hcont)).symm
    rw [h1, toContinuousLinearMap_intervalIntegral
      (intervalIntegrable_of_Icc_volume hst (hev_cont i j))]
  have hterm_cont (i j : Fin k) :
      ContinuousOn (fun u ↦ star (B i) * (Φ u (M i j)).toContinuousLinearMap * B j) (Icc s t) :=
    (continuousOn_const.mul (hentry_cont i j)).mul continuousOn_const
  have hrow_cont (i : Fin k) :
      ContinuousOn (fun u ↦ ∑ j, star (B i) * (Φ u (M i j)).toContinuousLinearMap * B j)
        (Icc s t) := continuousOn_finsetSum Finset.univ fun j _ ↦ hterm_cont i j
  set q : ℝ → H →L[ℂ] H := fun u ↦
    ∑ i, ∑ j, star (B i) * (Φ u (M i j)).toContinuousLinearMap * B j
  have hq_cont : ContinuousOn q (Icc s t) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ hrow_cont i
  have hsum_int : (∑ i, ∑ j, star (B i) *
        ((M.map ⇑(∫ u in s..t, Φ u)).map OperatorGauge.Carrier.toContinuousLinearMap i j) * B j) =
      ∫ u in s..t, q u := by
    simp only [CStarMatrix.map_apply, heval]
    have hmul_comm (i j : Fin k) :
        star (B i) * (∫ u in s..t, (Φ u (M i j)).toContinuousLinearMap) * B j =
          ∫ u in s..t, star (B i) * (Φ u (M i j)).toContinuousLinearMap * B j := by
      let L := ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (star (B i)) (B j)
      simpa [L] using (L.intervalIntegral_comp_comm
        (intervalIntegrable_of_Icc_volume hst (hentry_cont i j))).symm
    have hrow (i : Fin k) :
        (∑ j, ∫ u in s..t, star (B i) * (Φ u (M i j)).toContinuousLinearMap * B j) =
          ∫ u in s..t, ∑ j, star (B i) * (Φ u (M i j)).toContinuousLinearMap * B j :=
      (intervalIntegral.integral_finsetSum fun j _ ↦
        intervalIntegrable_of_Icc_volume hst (hterm_cont i j)).symm
    simp_rw [hmul_comm, hrow]
    exact (intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_of_Icc_volume hst (hrow_cont i)).symm
  rw [hsum_int]
  have hqx_cont : ContinuousOn (fun u ↦ q u x) (Icc s t) :=
    ((ContinuousLinearMap.apply ℂ H x).continuous).comp_continuousOn hq_cont
  let psi : H →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ x).restrictScalars ℝ)
  have hpsi : ∀ y : H, psi y = ⟪y, x⟫_ℂ := fun y ↦ by simp [psi, inner_conj_symm]
  have happly : (∫ u in s..t, q u) x = ∫ u in s..t, q u x :=
    (((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).intervalIntegral_comp_comm
      (intervalIntegrable_of_Icc_volume hst hq_cont)).symm
  have hinner : ⟪∫ u in s..t, q u x, x⟫_ℂ = ∫ u in s..t, ⟪q u x, x⟫_ℂ := by
    simpa only [hpsi] using
      (psi.intervalIntegral_comp_comm (intervalIntegrable_of_Icc_volume hst hqx_cont)).symm
  rw [happly, hinner]
  have hpoint (u : ℝ) (hu : u ∈ Icc s t) :
      (RCLike.re ⟪q u x, x⟫_ℂ : ℂ) = ⟪q u x, x⟫_ℂ ∧ 0 ≤ RCLike.re ⟪q u x, x⟫_ℂ :=
    (ContinuousLinearMap.isPositive_iff_complex (q u)).1
      (ContinuousLinearMap.nonneg_iff_isPositive.1
        ((CStarMatrix.nonneg_iff_forall_sum_nonneg.1 (hCP u hu k M hM)) B)) x
  have him_cont : ContinuousOn (fun u ↦ ⟪q u x, x⟫_ℂ) (Icc s t) := by
    simpa only [Function.comp_def, hpsi] using psi.continuous.comp_continuousOn hqx_cont
  have hre_comm : RCLike.re (∫ u in s..t, ⟪q u x, x⟫_ℂ) =
      ∫ u in s..t, RCLike.re ⟪q u x, x⟫_ℂ := by
    simpa only [RCLike.reCLM_apply] using (RCLike.reCLM.intervalIntegral_comp_comm
      (intervalIntegrable_of_Icc_volume hst him_cont)).symm
  refine ⟨?_, ?_⟩
  · rw [hre_comm]
    have hcoe' : ((∫ u in s..t, RCLike.re ⟪q u x, x⟫_ℂ : ℝ) : ℂ) =
        ∫ u in s..t, (RCLike.re ⟪q u x, x⟫_ℂ : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, Function.comp_def, RCLike.reCLM_apply] using
        (Complex.ofRealCLM.intervalIntegral_comp_comm (intervalIntegrable_of_Icc_volume hst
          (RCLike.reCLM.continuous.comp_continuousOn him_cont))).symm
    exact hcoe'.trans (intervalIntegral.integral_congr fun u hu ↦
      (hpoint u (by rwa [uIcc_of_le hst] at hu)).1)
  · rw [hre_comm]; exact intervalIntegral.integral_nonneg hst fun u hu ↦ (hpoint u hu).2

/-- Every single-Kraus conjugation `unitaryConjCLM K` (`ρ ↦ K ∘L ρ ∘L K†`) is completely
positive on `TraceClassEnd H`. -/
theorem isTraceClassCP_unitaryConjCLM (K : H →L[ℂ] H) : IsTraceClassCP (unitaryConjCLM K) := by
  intro k M hM; rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢; intro B
  have hrew : (∑ i, ∑ j, star (B i) *
        ((M.map (unitaryConjCLM K)).map OperatorGauge.Carrier.toContinuousLinearMap i j) * B j) =
      ∑ i, ∑ j, star (ContinuousLinearMap.adjoint K * B i) *
        (M i j).toContinuousLinearMap * (ContinuousLinearMap.adjoint K * B j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [CStarMatrix.map_apply, toContinuousLinearMap_unitaryConjCLM]
    change star (B i) * (K * (M i j).toContinuousLinearMap * star K) * B j =
      star (star K * B i) * (M i j).toContinuousLinearMap * (star K * B j)
    simp [star_mul, mul_assoc]
  rw [hrew]; exact hM fun i ↦ ContinuousLinearMap.adjoint K * B i

/-- Finite Kraus superoperator `ρ ↦ ∑ l, K l ∘L ρ ∘L (K l)†` on `TraceClassEnd H`. -/
def krausSumCLM {ι : Type*} [Fintype ι] (K : ι → H →L[ℂ] H) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H := ∑ l, unitaryConjCLM (K l)

/-- Definitional characterization of `PaperLib.OperatorIdeal.krausSumCLM`. -/
theorem krausSumCLM_def {ι : Type*} [Fintype ι] (K : ι → H →L[ℂ] H) :
    krausSumCLM K = ∑ l, unitaryConjCLM (K l) := by rfl

/-- Pointwise evaluation of `krausSumCLM K` on a trace-class operator `ρ`. -/
@[grind =] theorem krausSumCLM_apply {ι : Type*} [Fintype ι] (K : ι → H →L[ℂ] H)
    (ρ : TraceClassEnd H) : krausSumCLM K ρ = ∑ l, unitaryConjCLM (K l) ρ := by
  rw [krausSumCLM_def, sum_apply]

@[simp, grind =] theorem toContinuousLinearMap_krausSumCLM {ι : Type*} [Fintype ι]
    (K : ι → H →L[ℂ] H) (ρ : TraceClassEnd H) :
    (krausSumCLM K ρ).toContinuousLinearMap =
      ∑ l, K l ∘L ρ.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (K l) := by
  rw [krausSumCLM_apply, ← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
  simp only [OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    toContinuousLinearMap_unitaryConjCLM]

/-- Every finite Kraus sum `krausSumCLM K` is completely positive on `TraceClassEnd H`. -/
theorem isTraceClassCP_krausSumCLM {ι : Type*} [Fintype ι] (K : ι → H →L[ℂ] H) :
    IsTraceClassCP (krausSumCLM K) :=
  isTraceClassCP_sum Finset.univ fun l _ ↦ isTraceClassCP_unitaryConjCLM (K l)

/-- If `∑ l, (K l)† ∘L K l = 1`, then `krausSumCLM K` is CPTP on `TraceClassEnd H`. -/
theorem isTraceClassCPTP_krausSumCLM {ι : Type*} [Fintype ι] {K : ι → H →L[ℂ] H}
    (hK : ∑ l, ContinuousLinearMap.adjoint (K l) ∘L K l = 1) :
    IsTraceClassCPTP (krausSumCLM K) := by
  refine ⟨isTraceClassCP_krausSumCLM K, fun ρ ↦ ?_⟩
  rw [krausSumCLM_apply, map_sum]; simp_rw [unitaryConjCLM_def, traceClassTraceCLM_sandwichCLM]
  have hsum_left : (∑ l, mulLeftCLM (ContinuousLinearMap.adjoint (K l) ∘L K l) ρ) =
      mulLeftCLM (∑ l, ContinuousLinearMap.adjoint (K l) ∘L K l) ρ := by
    apply OperatorGauge.Carrier.ext
    rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]; ext x; simp [sum_apply]
  rw [← map_sum, hsum_left, hK, mulLeftCLM_one, ContinuousLinearMap.id_apply]

/-- Unitary conjugation `unitaryConjCLM U` is CPTP when `U ∈ unitary (H →L[ℂ] H)`. -/
theorem isTraceClassCPTP_unitaryConjCLM {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsTraceClassCPTP (unitaryConjCLM U) :=
  ⟨isTraceClassCP_unitaryConjCLM U, traceClassTraceCLM_unitaryConjCLM_of_mem_unitary hU⟩

/-- Projective pinching `ρ ↦ ∑ l, P l ∘L ρ ∘L P l` by self-adjoint operators satisfying
`∑ l, P l ∘L P l = 1` is CPTP. -/
theorem isTraceClassCPTP_pinching {ι : Type*} [Fintype ι] {P : ι → H →L[ℂ] H}
    (hsa : ∀ l, IsSelfAdjoint (P l)) (hsum : ∑ l, P l ∘L P l = 1) :
    IsTraceClassCPTP (∑ l, sandwichCLM (P l) (P l)) := by
  rw [show (∑ l, sandwichCLM (P l) (P l)) = krausSumCLM P from Finset.sum_congr rfl fun l _ ↦ by
    rw [unitaryConjCLM_def, show ContinuousLinearMap.adjoint (P l) = P l from hsa l]]
  exact isTraceClassCPTP_krausSumCLM
    (by simpa only [show ∀ l, ContinuousLinearMap.adjoint (P l) = P l from hsa] using hsum)

/-- Every completely positive superoperator `Φ` preserves `IsTraceClassPositive` (`k = 1`). -/
theorem IsTraceClassCP.map_isTraceClassPositive {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCP Φ) {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (Φ ρ) := by
  let M : CStarMatrix (Fin 1) (Fin 1) (TraceClassEnd H) := CStarMatrix.ofMatrix fun _ _ ↦ ρ
  have hM : 0 ≤ M.map OperatorGauge.Carrier.toContinuousLinearMap := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro B
    simp only [Fin.sum_univ_one, CStarMatrix.map_apply, M]
    exact ContinuousLinearMap.nonneg_iff_isPositive.2 (hρ.adjoint_conj (B 0))
  have hΦM := (CStarMatrix.nonneg_iff_forall_sum_nonneg.1 (hΦ 1 M hM)) fun _ ↦ 1
  simp only [Fin.sum_univ_one, CStarMatrix.map_apply, M, star_one, one_mul, mul_one] at hΦM
  exact ContinuousLinearMap.nonneg_iff_isPositive.1 hΦM

private theorem isTraceClassPositive_tsum_rankOne_self {ι : Type*} (u : ι → H)
    {μ : ι → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (hμ_s : Summable (fun i : ι ↦ μ i • traceClassRankOne (u i) (u i))) :
    IsTraceClassPositive (∑' i : ι, μ i • traceClassRankOne (u i) (u i)) := by
  have hhas : HasSum (fun i : ι ↦ (μ i : ℂ) • rankOne ℂ (u i) (u i))
      (∑' i : ι, μ i • traceClassRankOne (u i) (u i)).toContinuousLinearMap := by
    simpa using (OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum hμ_s.hasSum
  exact isPositive_of_tendsto (Eventually.of_forall fun F ↦
    ContinuousLinearMap.isPositive_sum F fun i _ ↦
      (isPositive_rankOne_self (u i)).smul_of_nonneg (RCLike.ofReal_nonneg.2 (hμ0 i))) hhas

private theorem exists_sub_of_isSelfAdjoint_traceClass {S : TraceClassEnd H}
    (hS : traceClassAdjointLIE S = S) :
    ∃ S_pos S_neg : TraceClassEnd H,
      IsTraceClassPositive S_pos ∧ IsTraceClassPositive S_neg ∧ S = S_pos - S_neg := by
  set T : H →L[ℂ] H := S.toContinuousLinearMap
  have hT_sym : T.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    ((toContinuousLinearMap_traceClassAdjointLIE S).symm.trans
      (congrArg OperatorGauge.Carrier.toContinuousLinearMap hS))
  have hfin := nuclearENorm_toContinuousLinearMap_ne_top S
  have hTc : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨s, b, ν, hb, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hT_sym
  have hTb (i : s) : T (b i) = ν i • b i := by simpa [hb] using (hev i).apply_eq_smul
  have hν_eq (i : s) : ν i = (RCLike.re (ν i) : ℂ) :=
    (RCLike.conj_eq_iff_re.1 (LinearMap.IsSymmetric.conj_eigenvalue_eq_self hT_sym
      (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))).symm
  have hnorm_b (i : s) : |RCLike.re (ν i)| = ‖T (b i)‖ := by
    rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one]
    nth_rw 2 [hν_eq i]; rw [Complex.norm_real, Real.norm_eq_abs]
  have hpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    change ⟪T (b i), T (b j)⟫_ℂ = 0
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnorm_sum : Summable (fun i : s ↦ ‖T (b i)‖) :=
    (summable_decreasingRearrangement_iff (fun _ ↦ norm_nonneg _)
      (b.orthonormal.tendsto_norm_apply_cofinite hTc)).1 <|
      (NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hfin)).congr
        fun n ↦ b.singularValue_eq_decreasingRearrangement hpair n
  let μ_pos : s → ℝ := fun i ↦ max (RCLike.re (ν i)) 0
  let μ_neg : s → ℝ := fun i ↦ max (-RCLike.re (ν i)) 0
  have hμ_sum (μ : s → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : ∀ i, μ i ≤ |RCLike.re (ν i)|) :
      Summable (fun i : s ↦ μ i • traceClassRankOne (b i) (b i)) :=
    .of_norm_bounded hnorm_sum fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hμ0 i), norm_traceClassRankOne,
        b.orthonormal.1 i, mul_one, mul_one, ← hnorm_b i]; exact hμ_le i
  have hμ_pos_sum := hμ_sum μ_pos (fun _ ↦ le_max_right _ _)
    (fun _ ↦ max_le_iff.2 ⟨le_abs_self _, abs_nonneg _⟩)
  have hμ_neg_sum := hμ_sum μ_neg (fun _ ↦ le_max_right _ _)
    (fun _ ↦ max_le_iff.2 ⟨neg_le_abs _, abs_nonneg _⟩)
  let S_pos := ∑' i : s, μ_pos i • traceClassRankOne (b i) (b i)
  let S_neg := ∑' i : s, μ_neg i • traceClassRankOne (b i) (b i)
  refine ⟨S_pos, S_neg,
    isTraceClassPositive_tsum_rankOne_self (fun i ↦ b i) (fun _ ↦ le_max_right _ _) hμ_pos_sum,
    isTraceClassPositive_tsum_rankOne_self (fun i ↦ b i) (fun _ ↦ le_max_right _ _) hμ_neg_sum, ?_⟩
  apply OperatorGauge.Carrier.ext; ext x
  let evx : TraceClassEnd H →L[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H x).comp (OperatorGauge.Carrier.toContinuousLinearMapL _)
  have hdiff_x : HasSum
      (fun i : s ↦ evx (μ_pos i • traceClassRankOne (b i) (b i) -
        μ_neg i • traceClassRankOne (b i) (b i)))
      ((S_pos - S_neg).toContinuousLinearMap x) := by
    simpa [evx, S_pos, S_neg] using evx.hasSum (hμ_pos_sum.hasSum.sub hμ_neg_sum.hasSum)
  refine ((T.hasSum_smul_repr_of_apply_eq_smul b ν hTb x).congr_fun fun i ↦ ?_).unique hdiff_x
  have hμ_diff : μ_pos i - μ_neg i = RCLike.re (ν i) := by
    simp only [μ_pos, μ_neg]
    rcases le_total 0 (RCLike.re (ν i)) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub, neg_neg]
  simp only [evx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    OperatorGauge.Carrier.toContinuousLinearMapL_apply, ← sub_smul, hμ_diff]
  rw [real_smul_traceClassEnd, OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne, ← hν_eq i, smul_apply, rankOne_apply,
    b.repr_apply_apply, smul_comm]

/-- Every completely positive superoperator `Φ` commutes with `traceClassAdjointLIE`. -/
theorem IsTraceClassCP.map_adjoint {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCP Φ) (ρ : TraceClassEnd H) :
    traceClassAdjointLIE (Φ ρ) = Φ (traceClassAdjointLIE ρ) := by
  have hsa_map (S : TraceClassEnd H) (hS : traceClassAdjointLIE S = S) :
      traceClassAdjointLIE (Φ S) = Φ S := by
    obtain ⟨S_pos, S_neg, hpos, hneg, rfl⟩ := exists_sub_of_isSelfAdjoint_traceClass hS
    rw [map_sub, map_sub, (hΦ.map_isTraceClassPositive hpos).adjoint_eq,
      (hΦ.map_isTraceClassPositive hneg).adjoint_eq]
  have hmain (H₁ H₂ : TraceClassEnd H) (hH₁ : traceClassAdjointLIE H₁ = H₁)
      (hH₂ : traceClassAdjointLIE H₂ = H₂) (hdecomp : ρ = H₁ + Complex.I • H₂) :
      traceClassAdjointLIE (Φ ρ) = Φ (traceClassAdjointLIE ρ) := by
    have hdecomp_adj : traceClassAdjointLIE ρ = H₁ - Complex.I • H₂ := by
      rw [hdecomp, map_add, traceClassAdjointLIE.map_smulₛₗ, hH₁, hH₂, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    rw [hdecomp_adj, map_sub, map_smul, hdecomp, map_add, map_smul, map_add,
      traceClassAdjointLIE.map_smulₛₗ, hsa_map H₁ hH₁, hsa_map H₂ hH₂,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  refine hmain ((2⁻¹ : ℂ) • (ρ + traceClassAdjointLIE ρ))
    ((-Complex.I / 2 : ℂ) • (ρ - traceClassAdjointLIE ρ)) ?_ ?_ ?_
  · rw [traceClassAdjointLIE.map_smulₛₗ, map_add, traceClassAdjointLIE_apply_apply,
      map_inv₀, Complex.conj_ofNat, add_comm]
  · rw [traceClassAdjointLIE.map_smulₛₗ, map_sub, traceClassAdjointLIE_apply_apply]
    apply OperatorGauge.Carrier.ext; ext x
    simp only [OperatorGauge.Carrier.toContinuousLinearMap_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_sub, smul_apply, sub_apply,
      Complex.conj_I, map_div₀, map_neg, Complex.conj_ofNat]; module
  · apply OperatorGauge.Carrier.ext; ext x
    simp only [OperatorGauge.Carrier.toContinuousLinearMap_add,
      OperatorGauge.Carrier.toContinuousLinearMap_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_sub, add_apply, smul_apply, sub_apply]
    have hI : Complex.I * (-Complex.I / 2) = (2⁻¹ : ℂ) := by
      rw [← mul_div_assoc, mul_neg, Complex.I_mul_I]; norm_num
    rw [smul_smul, hI]; module

/-- Every CPTP superoperator maps density states to density states. -/
theorem IsTraceClassCPTP.map_isDensityState {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCPTP Φ) {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) :
    IsDensityState (Φ ρ) := ⟨hΦ.1.map_isTraceClassPositive hρ.1, (hΦ.2 ρ).trans hρ.2⟩

private def twoByTwoCStar {α : Type*} (a b c d : α) : CStarMatrix (Fin 2) (Fin 2) α :=
  fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private theorem sum_twoByTwoCStar_map {α : Type*} (a b c d : α) (f : α → H →L[ℂ] H)
    (B : Fin 2 → H →L[ℂ] H) :
    (∑ i : Fin 2, ∑ j : Fin 2, star (B i) * (twoByTwoCStar a b c d).map f i j * B j) =
      (star (B 0) * f a * B 0 + star (B 0) * f b * B 1) +
      (star (B 1) * f c * B 0 + star (B 1) * f d * B 1) := by
  simp [Fin.sum_univ_two, twoByTwoCStar, add_assoc]

private theorem twoByTwoCStar_svd_nonneg {ι : Type*} (e f : ι → H) {σ : ι → ℝ}
    (hσ₀ : ∀ i, 0 ≤ σ i) {D₁ D₂ ρ : TraceClassEnd H}
    (hD₁ : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (e i) (e i)) D₁.toContinuousLinearMap)
    (hρ_adj : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (e i) (f i))
      (traceClassAdjointLIE ρ).toContinuousLinearMap)
    (hρ : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) ρ.toContinuousLinearMap)
    (hD₂ : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (f i) (f i)) D₂.toContinuousLinearMap) :
    0 ≤ (twoByTwoCStar D₁ (traceClassAdjointLIE ρ) ρ D₂).map
      OperatorGauge.Carrier.toContinuousLinearMap := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro B
  rw [sum_twoByTwoCStar_map, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]; intro x
  have h_in (A_op : H →L[ℂ] H) (u v : ι → H)
      (hA : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (u i) (v i)) A_op) (p q : Fin 2) :
      HasSum (fun i : ι ↦ (σ i : ℂ) * (star ⟪v i, B q x⟫_ℂ * ⟪u i, B p x⟫_ℂ))
        ⟪(star (B p) * A_op * B q) x, x⟫_ℂ := by
    let psi : H →L[ℝ] ℂ :=
      (Complex.conjCLE.toContinuousLinearMap).comp ((innerSL ℂ (B p x)).restrictScalars ℝ)
    have hpsi : ∀ y : H, psi y = ⟪y, B p x⟫_ℂ := fun y ↦ by simp [psi, inner_conj_symm]
    have h2 : HasSum (fun i : ι ↦ ⟪((σ i : ℂ) • rankOne ℂ (u i) (v i)) (B q x), B p x⟫_ℂ)
        ⟪A_op (B q x), B p x⟫_ℂ := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, hpsi] using
        psi.hasSum ((ContinuousLinearMap.apply ℂ H (B q x)).hasSum hA)
    have h3 : ⟪(star (B p) * A_op * B q) x, x⟫_ℂ = ⟪A_op (B q x), B p x⟫_ℂ := by
      change ⟪ContinuousLinearMap.adjoint (B p) (A_op (B q x)), x⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [h3]; refine h2.congr_fun fun i ↦ ?_; symm
    rw [smul_apply, rankOne_apply, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, RCLike.star_def]
  have hsum4 := ((h_in _ e e hD₁ 0 0).add (h_in _ e f hρ_adj 0 1)).add
    ((h_in _ f e hρ 1 0).add (h_in _ f f hD₂ 1 1))
  have htot : HasSum
      (fun i : ι ↦ ((σ i * ‖⟪e i, B 0 x⟫_ℂ + ⟪f i, B 1 x⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      ⟪((star (B 0) * D₁.toContinuousLinearMap * B 0 +
          star (B 0) * (traceClassAdjointLIE ρ).toContinuousLinearMap * B 1) +
        (star (B 1) * ρ.toContinuousLinearMap * B 0 +
          star (B 1) * D₂.toContinuousLinearMap * B 1)) x, x⟫_ℂ := by
    simpa only [add_apply, inner_add_left] using hsum4.congr_fun fun i ↦ by
      set a : ℂ := ⟪e i, B 0 x⟫_ℂ; set b' : ℂ := ⟪f i, B 1 x⟫_ℂ
      have hsq : ((‖a + b'‖ ^ 2 : ℝ) : ℂ) = (star a + star b') * (a + b') :=
        (Complex.ofReal_pow _ 2).trans <| (RCLike.mul_conj (a + b')).symm.trans <| by
          rw [mul_comm, ← RCLike.star_def, star_add]
      symm; change (σ i : ℂ) * (star a * a) + (σ i : ℂ) * (star b' * a) +
          ((σ i : ℂ) * (star a * b') + (σ i : ℂ) * (star b' * b')) =
        ((σ i * ‖a + b'‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_mul, hsq]; ring
  rw [← htot.tsum_eq, ← Complex.ofReal_tsum]
  have hre : RCLike.re ((∑' i : ι, σ i * ‖⟪e i, B 0 x⟫_ℂ + ⟪f i, B 1 x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      ∑' i : ι, σ i * ‖⟪e i, B 0 x⟫_ℂ + ⟪f i, B 1 x⟫_ℂ‖ ^ 2 := RCLike.ofReal_re (K := ℂ) _
  rw [hre]; exact ⟨rfl, tsum_nonneg fun i ↦ mul_nonneg (hσ₀ i) (sq_nonneg _)⟩

private theorem tsum_eq_norm_of_singularValue {ι : Type*} {σ : ι → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i)
    (hσ_null : Tendsto σ cofinite (𝓝 0)) (X : TraceClassEnd H)
    (hsing : ∀ n : ℕ, (X.toContinuousLinearMap.singularValue n : ℝ) =
      decreasingRearrangement σ n) : (∑' i, σ i) = ‖X‖ := by
  rw [← tsum_decreasingRearrangement hσ₀ hσ_null]
  have hcoe : (fun n : ℕ ↦ decreasingRearrangement σ n) =
      fun n : ℕ ↦ (ENNReal.ofNNReal (X.toContinuousLinearMap.singularValue n)).toReal :=
    funext fun n ↦ (hsing n).symm
  rw [hcoe, OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_def,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]

private theorem sum_re_inner_le_norm_of_isTraceClassCPTP
    {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H} (hΦ : IsTraceClassCPTP Φ)
    {D ρ : TraceClassEnd H} (hD_pos : IsTraceClassPositive D)
    (htr : traceClassTraceCLM ℂ H D = (‖ρ‖ : ℂ)) {κ : Type*} (F : Finset κ) (u : κ → H)
    (hu : Orthonormal ℂ u) :
    (∑ l ∈ F, RCLike.re ⟪u l, (Φ D).toContinuousLinearMap (u l)⟫_ℂ) ≤ ‖ρ‖ := by
  have hΦD_norm : ‖Φ D‖ = ‖ρ‖ := by
    rw [(hΦ.1.map_isTraceClassPositive hD_pos).norm_eq_re_traceClassTraceCLM,
      hΦ.2 D, htr, Complex.ofReal_re]
  have huF : Orthonormal ℂ (fun l : F ↦ u l.val) := hu.comp _ Subtype.val_injective
  rw [← Finset.sum_coe_sort F]
  calc (∑ l : F, RCLike.re ⟪u l.val, (Φ D).toContinuousLinearMap (u l.val)⟫_ℂ)
      = RCLike.re (∑ l : F, ⟪u l.val, (Φ D).toContinuousLinearMap (u l.val)⟫_ℂ) := by
        simpa only [RCLike.reCLM_apply] using (map_sum (RCLike.reCLM (K := ℂ))
          (fun l : F ↦ ⟪u l.val, (Φ D).toContinuousLinearMap (u l.val)⟫_ℂ) Finset.univ).symm
    _ ≤ ‖∑ l : F, ⟪u l.val, (Φ D).toContinuousLinearMap (u l.val)⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ((Φ D).toContinuousLinearMap.kyFanGauge (Fintype.card F) : ℝ) :=
        (Φ D).toContinuousLinearMap.norm_sum_inner_le_kyFanGauge huF huF
    _ ≤ ‖Φ D‖ := (ENNReal.toReal_mono (nuclearENorm_toContinuousLinearMap_ne_top (Φ D))
        ((Φ D).toContinuousLinearMap.kyFanGauge_le_nuclearENorm _)).trans_eq
        (by rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
          OperatorIdealFamily.gauge_traceClass])
    _ = ‖ρ‖ := hΦD_norm

/-- **Trace-Norm Contraction Theorem (pointwise).** Every CPTP superoperator `Φ` on
`TraceClassEnd H` satisfies `‖Φ ρ‖ ≤ ‖ρ‖` for every `ρ : TraceClassEnd H`. -/
theorem IsTraceClassCPTP.norm_apply_le {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCPTP Φ) (ρ : TraceClassEnd H) : ‖Φ ρ‖ ≤ ‖ρ‖ := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · simp [(OperatorGauge.Carrier.ext (by ext x; exact Subsingleton.elim _ _) : Φ ρ = 0)]
  obtain ⟨z, hz⟩ := exists_norm_eq_one (H := H)
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hT_sum, hsing⟩ :=
    (ρ.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
      (nuclearENorm_toContinuousLinearMap_ne_top ρ)).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ := (summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
    simpa only [hsing] using NNReal.summable_coe.2
      ((ρ.toContinuousLinearMap.nuclearENorm_ne_top_iff_summable).1
        (nuclearENorm_toContinuousLinearMap_ne_top ρ))
  have htsum_σ : (∑' i, σ i) = ‖ρ‖ := tsum_eq_norm_of_singularValue hσ₀ hσ_null ρ hsing
  have hsumm_rk (u v : ι → H) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
      Summable (fun i : ι ↦ σ i • traceClassRankOne (u i) (v i)) :=
    .of_norm_bounded hσ_sum fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hσ₀ i), norm_traceClassRankOne, hu.1 i, hv.1 i,
        mul_one, mul_one]
  have hD₁_sum := hsumm_rk e e he he; have hD₂_sum := hsumm_rk f f hf hf
  let D₁ := ∑' i : ι, σ i • traceClassRankOne (e i) (e i)
  let D₂ := ∑' i : ι, σ i • traceClassRankOne (f i) (f i)
  have hD₁_clm : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (e i) (e i)) D₁.toContinuousLinearMap :=
    by simpa [D₁] using (OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum hD₁_sum.hasSum
  have hD₂_clm : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (f i) (f i)) D₂.toContinuousLinearMap :=
    by simpa [D₂] using (OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum hD₂_sum.hasSum
  have hρ_adj_clm : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (e i) (f i))
      (traceClassAdjointLIE ρ).toContinuousLinearMap := by
    rw [toContinuousLinearMap_traceClassAdjointLIE]
    refine (hT_sum.map ContinuousLinearMap.adjoint
      ContinuousLinearMap.adjoint.continuous).congr_fun fun i ↦ ?_; symm
    change ContinuousLinearMap.adjoint ((σ i : ℂ) • rankOne ℂ (f i) (e i)) =
      (σ i : ℂ) • rankOne ℂ (e i) (f i)
    rw [map_smulₛₗ, adjoint_rankOne, Complex.conj_ofReal]
  have htr_diag (u : ι → H) (hu : Orthonormal ℂ u)
      (hD_s : Summable (fun i : ι ↦ σ i • traceClassRankOne (u i) (u i))) :
      traceClassTraceCLM ℂ H (∑' i : ι, σ i • traceClassRankOne (u i) (u i)) = (‖ρ‖ : ℂ) := by
    have h' : HasSum (fun i : ι ↦ (σ i : ℂ))
        (traceClassTraceCLM ℂ H (∑' i : ι, σ i • traceClassRankOne (u i) (u i))) :=
      ((traceClassTraceCLM ℂ H).hasSum hD_s.hasSum).congr_fun fun i ↦ by
        symm; change traceClassTraceCLM ℂ H ((σ i : ℂ) • traceClassRankOne (u i) (u i)) = (σ i : ℂ)
        rw [map_smul, traceClassTraceCLM_traceClassRankOne,
          inner_self_eq_norm_sq_to_K, hu.1 i]; simp
    rw [← h'.tsum_eq, ← Complex.ofReal_tsum, htsum_σ]
  have hM_pos := twoByTwoCStar_svd_nonneg e f hσ₀ hD₁_clm hρ_adj_clm hT_sum hD₂_clm
  have hΦM_map : ((twoByTwoCStar D₁ (traceClassAdjointLIE ρ) ρ D₂).map Φ).map
      OperatorGauge.Carrier.toContinuousLinearMap =
      (twoByTwoCStar (Φ D₁) (Φ (traceClassAdjointLIE ρ)) (Φ ρ) (Φ D₂)).map
        OperatorGauge.Carrier.toContinuousLinearMap := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hΦM := CStarMatrix.nonneg_iff_forall_sum_nonneg.1
    (hΦM_map ▸ hΦ.1 2 (twoByTwoCStar D₁ (traceClassAdjointLIE ρ) ρ D₂) hM_pos)
  set S : H →L[ℂ] H := (Φ ρ).toContinuousLinearMap
  obtain ⟨κ, y, w, τ, _, hy, hw, hτ_pos, hτ_null, hS_sum, hS_sing⟩ :=
    (S.isCompactOperator_of_nuclearENorm_ne_top
      (nuclearENorm_toContinuousLinearMap_ne_top (Φ ρ))).exists_orthonormal_hasSum_rankOne
  have hτ₀ (l : κ) : 0 ≤ τ l := (hτ_pos l).le
  have hτ_sum : Summable τ := (summable_decreasingRearrangement_iff hτ₀ hτ_null).1 <| by
    simpa only [hS_sing] using NNReal.summable_coe.2
      ((S.nuclearENorm_ne_top_iff_summable).1 (nuclearENorm_toContinuousLinearMap_ne_top (Φ ρ)))
  have hSwy (l : κ) : ⟪w l, S (y l)⟫_ℂ = (τ l : ℂ) := by
    refine ((innerSL ℂ (w l)).hasSum
      ((ContinuousLinearMap.apply ℂ H (y l)).hasSum hS_sum)).unique ?_
    classical
    convert hasSum_ite_eq l (τ l : ℂ) with m
    by_cases hml : m = l
    · subst hml; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, hy.1 m, hw.1 m]
    · simp [hml, rankOne_apply, hy.2 hml]
  have hBz (u : H) : rankOne ℂ u z z = u := by simp [rankOne_apply, inner_self_eq_norm_sq_to_K, hz]
  have hquad (u v : H) (A : H →L[ℂ] H) :
      ⟪z, (star (rankOne ℂ u z) * A * rankOne ℂ v z) z⟫_ℂ = ⟪u, A v⟫_ℂ := by
    change ⟪z, ContinuousLinearMap.adjoint (rankOne ℂ u z) (A ((rankOne ℂ v z) z))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, hBz, hBz]
  have hadj : (Φ (traceClassAdjointLIE ρ)).toContinuousLinearMap = ContinuousLinearMap.adjoint S :=
    by rw [← hΦ.1.map_adjoint ρ, toContinuousLinearMap_traceClassAdjointLIE]
  have hpoint_τ (l : κ) : 2 * τ l ≤ RCLike.re ⟪y l, (Φ D₁).toContinuousLinearMap (y l)⟫_ℂ +
      RCLike.re ⟪w l, (Φ D₂).toContinuousLinearMap (w l)⟫_ℂ := by
    let B : Fin 2 → H →L[ℂ] H := fun i ↦ if i = 0 then -rankOne ℂ (y l) z else rankOne ℂ (w l) z
    have hQ0 := hΦM B; rw [sum_twoByTwoCStar_map] at hQ0
    have hQ := (ContinuousLinearMap.nonneg_iff_isPositive.1 hQ0).re_inner_nonneg_right z
    have hB0 : B 0 = -rankOne ℂ (y l) z := rfl; have hB1 : B 1 = rankOne ℂ (w l) z := rfl
    have hS_def : (Φ ρ).toContinuousLinearMap = S := rfl; rw [hB0, hB1, hS_def] at hQ
    have hre_τ : RCLike.re (τ l : ℂ) = τ l := RCLike.ofReal_re (K := ℂ) (τ l)
    simp only [add_apply, inner_add_right, map_add, star_neg, neg_mul, mul_neg, neg_neg,
      neg_apply, inner_neg_right, map_neg, hquad, hadj, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (S (y l)) (w l), hSwy l, Complex.conj_ofReal, hre_τ] at hQ
    linarith
  rw [← tsum_eq_norm_of_singularValue hτ₀ hτ_null (Φ ρ) hS_sing]
  refine hτ_sum.tsum_le_of_sum_le fun F ↦ ?_
  have hsum_F : 2 * ∑ l ∈ F, τ l ≤
      (∑ l ∈ F, RCLike.re ⟪y l, (Φ D₁).toContinuousLinearMap (y l)⟫_ℂ) +
      (∑ l ∈ F, RCLike.re ⟪w l, (Φ D₂).toContinuousLinearMap (w l)⟫_ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun l _ ↦ hpoint_τ l
  have h1 := sum_re_inner_le_norm_of_isTraceClassCPTP hΦ
    (isTraceClassPositive_tsum_rankOne_self e hσ₀ hD₁_sum) (htr_diag e he hD₁_sum) F y hy
  have h2 := sum_re_inner_le_norm_of_isTraceClassCPTP hΦ
    (isTraceClassPositive_tsum_rankOne_self f hσ₀ hD₂_sum) (htr_diag f hf hD₂_sum) F w hw
  linarith

/-- **Trace-Norm Contraction Theorem (operator norm).** Every CPTP superoperator `Φ` on
`TraceClassEnd H` satisfies `‖Φ‖ ≤ 1`. -/
theorem IsTraceClassCPTP.norm_le_one {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCPTP Φ) : ‖Φ‖ ≤ 1 :=
  Φ.opNorm_le_bound zero_le_one fun ρ ↦ (hΦ.norm_apply_le ρ).trans_eq (one_mul ‖ρ‖).symm

/-- On any nontrivial Hilbert space `H`, every CPTP superoperator `Φ` has `‖Φ‖ = 1`. -/
theorem IsTraceClassCPTP.norm_eq_one [Nontrivial H] {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : IsTraceClassCPTP Φ) : ‖Φ‖ = 1 := by
  refine le_antisymm hΦ.norm_le_one ?_; obtain ⟨u, hu⟩ := exists_norm_eq_one (H := H)
  have hs := isDensityState_traceClassRankOne hu; have hle := Φ.le_opNorm (traceClassRankOne u u)
  rwa [(hΦ.map_isDensityState hs).norm_eq_one, hs.norm_eq_one, mul_one] at hle

/-! ### Positive and Negative Witnesses on Nontrivial Spaces and `EuclideanSpace ℂ (Fin 2)` -/

private theorem not_isTraceClassPositive_neg_of_isDensityState {ρ : TraceClassEnd H}
    (hρ : IsDensityState ρ) : ¬ IsTraceClassPositive (-ρ) := fun hneg ↦ by
  have h0 := (Complex.nonneg_iff.1 hneg.traceClassTraceCLM_nonneg).1
  rw [map_neg, hρ.2] at h0; norm_num at h0

/-- On any nontrivial Hilbert space `H`, `-id` on `TraceClassEnd H` is neither completely positive
nor trace-preserving, hence fails `IsTraceClassCPTP`. -/
theorem not_isTraceClassCPTP_neg_id [Nontrivial H] :
    ¬ IsTraceClassCP (-(ContinuousLinearMap.id ℂ (TraceClassEnd H))) ∧
    ¬ IsTracePreserving (-(ContinuousLinearMap.id ℂ (TraceClassEnd H))) ∧
    ¬ IsTraceClassCPTP (-(ContinuousLinearMap.id ℂ (TraceClassEnd H))) := by
  obtain ⟨u, hu⟩ := exists_norm_eq_one (H := H); have hρ := isDensityState_traceClassRankOne hu
  have hnotCP : ¬ IsTraceClassCP (-(ContinuousLinearMap.id ℂ (TraceClassEnd H))) := fun hcp ↦
    not_isTraceClassPositive_neg_of_isDensityState hρ (hcp.map_isTraceClassPositive hρ.1)
  have hnotTP : ¬ IsTracePreserving (-(ContinuousLinearMap.id ℂ (TraceClassEnd H))) := fun htp ↦ by
    have heq := htp (traceClassRankOne u u)
    simp only [neg_apply, ContinuousLinearMap.id_apply, map_neg, hρ.2] at heq; norm_num at heq
  exact ⟨hnotCP, hnotTP, fun h ↦ hnotCP h.1⟩

/-- Doubling `(2 : ℂ) • id` on `TraceClassEnd H` is completely positive, whereas on any nontrivial
Hilbert space `H` it fails `IsTracePreserving` and `IsTraceClassCPTP`. -/
theorem not_isTraceClassCPTP_two_smul_id [Nontrivial H] :
    IsTraceClassCP ((2 : ℂ) • ContinuousLinearMap.id ℂ (TraceClassEnd H)) ∧
    ¬ IsTracePreserving ((2 : ℂ) • ContinuousLinearMap.id ℂ (TraceClassEnd H)) ∧
    ¬ IsTraceClassCPTP ((2 : ℂ) • ContinuousLinearMap.id ℂ (TraceClassEnd H)) := by
  have hCP : IsTraceClassCP ((2 : ℂ) • ContinuousLinearMap.id ℂ (TraceClassEnd H)) := by
    rw [two_smul]; exact isTraceClassCP_id.add isTraceClassCP_id
  obtain ⟨u, hu⟩ := exists_norm_eq_one (H := H); have hρ := isDensityState_traceClassRankOne hu
  have hnotTP :
      ¬ IsTracePreserving ((2 : ℂ) • ContinuousLinearMap.id ℂ (TraceClassEnd H)) := fun htp ↦ by
    have heq := htp (traceClassRankOne u u)
    simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, hρ.2, smul_eq_mul,
      mul_one] at heq; norm_num at heq
  exact ⟨hCP, hnotTP, fun h ↦ hnotTP h.2⟩

/-- Domain-authentic positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` separating
`IsTraceClassPositive`, `IsDensityState`, `IsTracePreserving`, `IsTraceClassCP`, and
`IsTraceClassCPTP`, and exhibiting projective pinching as a non-identity CPTP channel. -/
private theorem exists_cptp_and_non_cptp_euclidFinTwo_witness :
    ∃ (ρ₀ ρ_coh : TraceClassEnd (EuclideanSpace ℂ (Fin 2)))
      (Φ_pinch : TraceClassEnd (EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        TraceClassEnd (EuclideanSpace ℂ (Fin 2))),
      IsDensityState ρ₀ ∧ ¬ IsTraceClassPositive (-ρ₀) ∧
      IsTraceClassPositive ((2 : ℝ) • ρ₀) ∧ ¬ IsDensityState ((2 : ℝ) • ρ₀) ∧
      IsTraceClassCPTP (ContinuousLinearMap.id ℂ (TraceClassEnd (EuclideanSpace ℂ (Fin 2)))) ∧
      IsTraceClassCPTP Φ_pinch ∧
      Φ_pinch ≠ ContinuousLinearMap.id ℂ (TraceClassEnd (EuclideanSpace ℂ (Fin 2))) ∧
      ρ_coh ≠ 0 ∧ Φ_pinch ρ_coh = 0 ∧
      ¬ IsTraceClassCPTP (-(ContinuousLinearMap.id ℂ (TraceClassEnd (EuclideanSpace ℂ (Fin 2))))) ∧
      IsTraceClassCP
        ((2 : ℂ) • ContinuousLinearMap.id ℂ (TraceClassEnd (EuclideanSpace ℂ (Fin 2)))) ∧
      ¬ IsTraceClassCPTP
        ((2 : ℂ) • ContinuousLinearMap.id ℂ (TraceClassEnd (EuclideanSpace ℂ (Fin 2)))) := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun i ↦ rankOne ℂ (e i) (e i)
  let ρ₀ := traceClassRankOne (e 0) (e 0); let ρ_coh := traceClassRankOne (e 0) (e 1)
  let Φ_pinch := ∑ i : Fin 2, sandwichCLM (P i) (P i)
  have he_norm (i : Fin 2) : ‖e i‖ = 1 := by simp [e]
  have hρ₀ : IsDensityState ρ₀ := isDensityState_traceClassRankOne (he_norm 0)
  have hP_sum : ∑ i : Fin 2, P i ∘L P i = 1 := by
    ext x j; fin_cases j <;> simp [Fin.sum_univ_two, P, e, rankOne_apply,
      EuclideanSpace.inner_single_left]
  have hcoh_ne : ρ_coh ≠ 0 := fun h0 ↦ by
    simpa [ρ_coh, norm_traceClassRankOne, he_norm] using congrArg norm h0
  have hpinch_coh : Φ_pinch ρ_coh = 0 := by
    apply OperatorGauge.Carrier.ext; rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply]
    simp only [Φ_pinch, sum_apply, map_sum, OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      toContinuousLinearMap_sandwichCLM, ρ_coh, toContinuousLinearMap_traceClassRankOne]
    ext x j; fin_cases j <;> simp [Fin.sum_univ_two, P, e, rankOne_apply,
      EuclideanSpace.inner_single_left]
  refine ⟨ρ₀, ρ_coh, Φ_pinch, hρ₀, not_isTraceClassPositive_neg_of_isDensityState hρ₀,
    hρ₀.1.smul_of_nonneg (by positivity), fun h2 ↦ ?_, isTraceClassCPTP_id,
    isTraceClassCPTP_pinching (fun i ↦ (isPositive_rankOne_self (e i)).isSelfAdjoint) hP_sum,
    fun heq ↦ hcoh_ne ((congrArg (· ρ_coh) heq).symm.trans hpinch_coh), hcoh_ne, hpinch_coh,
    not_isTraceClassCPTP_neg_id.2.2, not_isTraceClassCPTP_two_smul_id.1,
    not_isTraceClassCPTP_two_smul_id.2.2⟩
  have htr := h2.2
  rw [real_smul_traceClassEnd, map_smul, hρ₀.2, smul_eq_mul, mul_one] at htr; norm_num at htr

end TraceClassCPTP

end PaperLib.OperatorIdeal
