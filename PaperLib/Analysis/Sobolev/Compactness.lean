module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Subcritical Rellich--Kondrachov Compactness Ladder and Ehrling--Lions Interpolation

This module establishes the full subcritical Rellich--Kondrachov compact embedding ladder,
critical-exponent non-compactness, and Ehrling--Lions compactness interpolation inequalities on the
homogeneous Dirichlet Sobolev space `W^{1,p}_0(Ω, μ)` (`TauCeti.W1p0`):

1. **Subcritical Rellich--Kondrachov compactness ladder and critical non-compactness**:
   on a bounded open set `Ω ⊆ E` in a positive-dimensional real inner product space `E` with an
   additive Haar measure `μ` (and zero boundary regularity assumptions), for `1 ≤ p < ∞` and
   `1 ≤ q < ∞` satisfying `p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹`, the canonical inclusion
   `W1p0.subcriticalEmbeddingL : W1p0 mu Omega p →L[ℝ] Lp ℝ q (mu.restrict Omega)` agrees almost
   everywhere with `W1p.value` (`W1p0.coeFn_subcriticalEmbeddingL`) and is an injective compact
   operator (`W1p0.subcriticalEmbeddingL_injective`, `W1p0.isCompactOperator_subcriticalEmbeddingL`,
   `W1p0.exists_isCompactOperator_subcritical`). Conversely, at the critical Sobolev exponent
   `p⋆⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹` with `p⋆ ≠ ∞`, the canonical critical embedding
   `W1p0.sobolevEmbeddingL` fails to be compact on every nonempty open set `Ω`, bounded or
   unbounded (`W1p0.not_isCompactOperator_sobolevEmbeddingL_of_fact`,
   `W1p0.not_isCompactOperator_sobolevEmbeddingL`).
2. **Ehrling--Lions compactness interpolation on `W^{1,p}_0(Ω, μ)`**:
   combining subcritical Rellich--Kondrachov compactness with Ehrling's inequality yields, for
   every injective continuous linear map `j : Lp ℝ q (mu.restrict Omega) →L[ℝ] Z` and every
   `ε > 0`, a constant `C ≥ 0` bounding `‖ι_{p,q}(u)‖_{L^q}` by
   `ε ‖u‖_{W^{1,p}} + C ‖j(ι_{p,q}(u))‖_Z`
   (`W1p0.exists_norm_subcriticalEmbeddingL_le_add`, concretely specialized to `L¹(Ω, μ)` in
   `W1p0.exists_norm_subcriticalEmbeddingL_le_add_norm_LpToL1`).

Parabolic Aubin--Lions--Simon compactness in Gelfand evolution spaces is developed in
`PaperLib.Analysis.Sobolev.AubinLions`.

## Main declarations

- `TauCeti.W1p0.exists_eLpNorm_value_le_of_subcritical`,
  `TauCeti.W1p0.memLp_value_of_subcritical`
- `TauCeti.W1p0.subcriticalEmbeddingL`, `TauCeti.W1p0.subcriticalEmbeddingL_def`,
  `TauCeti.W1p0.coeFn_subcriticalEmbeddingL`,
  `TauCeti.W1p0.subcriticalEmbeddingL_injective`,
  `TauCeti.W1p0.isCompactOperator_subcriticalEmbeddingL`,
  `TauCeti.W1p0.exists_isCompactOperator_subcritical`
- `TauCeti.W1p0.not_isCompactOperator_sobolevEmbeddingL_of_fact`,
  `TauCeti.W1p0.not_isCompactOperator_sobolevEmbeddingL`
- `TauCeti.W1p0.exists_norm_subcriticalEmbeddingL_le_add`,
  `TauCeti.W1p0.exists_norm_subcriticalEmbeddingL_le_add_norm_LpToL1`
- `TauCeti.W1p0.exists_nontrivial_subcriticalEmbeddingL_Ioo`,
  `TauCeti.W1p0.not_isCompactOperator_sobolevEmbeddingL_euclideanSpace_fin_three`

## References

* Xian Xu, Baoxia Qin, *Solutions for Strongly Monotone Operator Equations in Riesz Spaces*,
  arXiv:2607.03743 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Subcritical Rellich--Kondrachov ladder on `W^{1,p}_0(Ω)` -/

section SubcriticalLadder

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Uniform `L^q(Ω)` control of `W^{1,p}_0(Ω)` values across the full subcritical range
`p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹` on any bounded open set `Ω`, combining Hölder's inequality for
`q ≤ p` with the finite-measure Riesz-potential Sobolev inequality for `p ≤ q < ∞`. -/
theorem W1p0.exists_eLpNorm_value_le_of_subcritical [Nontrivial E] (_hp : p ≠ ∞)
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) :
    ∃ C : ℝ≥0, ∀ u : W1p0 mu Omega p,
      eLpNorm (W1p.value (u : W1p mu Omega p)) q (mu.restrict Omega) ≤ C * ‖u‖ₑ := by
  have hfin : mu Omega ≠ ∞ := hOmega.measure_lt_top.ne
  rcases le_total q p with hqp | hpq'
  · exact exists_eLpNorm_le_mul_enorm_of_eLpNorm_le
      (by rwa [Measure.restrict_apply_univ]) hqp (K := 1) fun u ↦ by
        rw [ENNReal.coe_one, one_mul, ← Lp.eNorm_def]
        exact W1p.enorm_value_le (u : W1p mu Omega p)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hpq')).ne'
    have hn0 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    have hgap : p.toReal⁻¹ - q.toReal⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
      have h := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.2 hp0)
        (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hq0, ENNReal.inv_ne_top.2 hn0⟩)).2 hpq
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq0) (ENNReal.inv_ne_top.2 hn0)] at h
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
      linarith
    lift q to ℝ≥0 using hq
    rw [ENNReal.coe_toReal] at hgap
    set δ : ℝ := p.toReal⁻¹ - (q : ℝ)⁻¹
    set A : ℝ≥0∞ := ENNReal.ofReal ((finrank ℝ E : ℝ)⁻¹ *
      mu.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
      ((1 - δ) / ((finrank ℝ E : ℝ)⁻¹ - δ)) ^ (1 - δ)) *
      mu Omega ^ ((finrank ℝ E : ℝ)⁻¹ - δ)
    have hAf : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hgap.le) hfin)
    refine ⟨A.toNNReal, fun u ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hAf]
    calc eLpNorm (W1p.value (u : W1p mu Omega p)) q (mu.restrict Omega)
        ≤ A * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ :=
          W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
            hfin hpq' rfl hgap ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.property)
      _ ≤ A * ‖u‖ₑ := by
          gcongr
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le (u : W1p mu Omega p))

/-- Every element of `W^{1,p}_0(Ω)` on a bounded open set `Ω` belongs to `L^q(Ω)` for every finite
subcritical exponent `q` satisfying `p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹`. -/
theorem W1p0.memLp_value_of_subcritical [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) (u : W1p0 mu Omega p) :
    MemLp (W1p.value (u : W1p mu Omega p)) q (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict Omega) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  obtain ⟨C, hC⟩ := W1p0.exists_eLpNorm_value_le_of_subcritical (mu := mu) hp hq hpq hOmega
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt (by finiteness))

private def W1p0.subcriticalEmbeddingₗ [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) :
    W1p0 mu Omega p →ₗ[ℝ] Lp ℝ q (mu.restrict Omega) where
  toFun u := (W1p0.memLp_value_of_subcritical hp hq hpq hOmega u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    simp only [Submodule.coe_add, map_add]
    exact Lp.coeFn_add _ _
  map_smul' c u := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    simp only [RingHom.id_apply, Submodule.coe_smul, map_smul]
    exact Lp.coeFn_smul _ _

/-- The continuous linear subcritical Sobolev embedding `W^{1,p}_0(Ω) →L[ℝ] L^q(Ω)` on a bounded
open set `Ω` for `1 ≤ p < ∞`, `1 ≤ q < ∞`, and `p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹`. -/
def W1p0.subcriticalEmbeddingL [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) :
    W1p0 mu Omega p →L[ℝ] Lp ℝ q (mu.restrict Omega) :=
  let hbound := W1p0.exists_eLpNorm_value_le_of_subcritical (mu := mu) hp hq hpq hOmega
  (W1p0.subcriticalEmbeddingₗ hp hq hpq hOmega).mkContinuous (hbound.choose : ℝ) fun u ↦ by
    change ‖(W1p0.memLp_value_of_subcritical hp hq hpq hOmega u).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (by finiteness : (hbound.choose : ℝ≥0∞) * ‖u‖ₑ ≠ ∞)
        (hbound.choose_spec u)

/-- Unfolding characterization of `W1p0.subcriticalEmbeddingL` on representatives. -/
theorem W1p0.subcriticalEmbeddingL_def [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) (u : W1p0 mu Omega p) :
    W1p0.subcriticalEmbeddingL hp hq hpq hOmega u =
      (W1p0.memLp_value_of_subcritical hp hq hpq hOmega u).toLp
        (W1p.value (u : W1p mu Omega p)) := by
  rfl

/-- `W1p0.subcriticalEmbeddingL` preserves underlying functions `mu.restrict Omega`-almost
everywhere. -/
theorem W1p0.coeFn_subcriticalEmbeddingL [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) (u : W1p0 mu Omega p) :
    W1p0.subcriticalEmbeddingL hp hq hpq hOmega u =ᵐ[mu.restrict Omega]
      W1p.value (u : W1p mu Omega p) := by
  rw [W1p0.subcriticalEmbeddingL_def]
  exact (W1p0.memLp_value_of_subcritical hp hq hpq hOmega u).coeFn_toLp

/-- The subcritical Sobolev embedding `W^{1,p}_0(Ω) →L[ℝ] L^q(Ω)` is injective. -/
theorem W1p0.subcriticalEmbeddingL_injective [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) :
    Function.Injective
      (W1p0.subcriticalEmbeddingL (mu := mu) (Omega := Omega) hp hq hpq hOmega) := by
  intro u v huv
  apply Subtype.ext
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega u,
    W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega v] with x hu hv
  rw [← hu, ← hv, huv]

/-- **Subcritical Rellich--Kondrachov compactness ladder on `W^{1,p}_0(Ω)`.** On any bounded open
set `Ω ⊆ E` in positive dimension without boundary regularity assumptions, for `1 ≤ p < ∞` and
`1 ≤ q < ∞` with `p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹`, the embedding `W1p0.subcriticalEmbeddingL` into
`L^q(Ω, μ)` is a compact operator. -/
theorem W1p0.isCompactOperator_subcriticalEmbeddingL [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) :
    IsCompactOperator (W1p0.subcriticalEmbeddingL (mu := mu) hp hq hpq hOmega) := by
  have hK := W1p0.isCompactOperator_valueL (mu := mu) (Omega := Omega) hp hOmega
  have hS₀ (u : W1p0 mu Omega p) :
      ⇑(W1p0.subcriticalEmbeddingL hp hq hpq hOmega u) =ᵐ[mu.restrict Omega]
        ⇑(W1p0.valueL u) := by
    rw [W1p0.valueL_apply]
    exact W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega u
  rcases le_total q p with hqp | hpq'
  · have : IsFiniteMeasure (mu.restrict Omega) :=
      isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
    exact hK.of_forall_ae_eq_of_le hqp hS₀
  · obtain ⟨s, θ, hs₁, hs, hps, hθ0, hθ1, hrel⟩ :=
      exists_inv_eq_of_inv_lt_inv_add Fact.out hq hpq' hpq
    have : Fact (1 ≤ s) := ⟨hs₁⟩
    let T := W1p0.subcriticalEmbeddingL (mu := mu) (q := s) hp hs hps hOmega
    exact hK.of_forall_ae_eq_of_interpolation T hθ0 hθ1 hrel hS₀ fun u ↦
      (W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega u).trans
        (W1p0.coeFn_subcriticalEmbeddingL hp hs hps hOmega u).symm

/-- Existential form of the subcritical Rellich--Kondrachov compactness ladder on `W^{1,p}_0(Ω)`:
there exists a compact continuous linear embedding `W^{1,p}_0(Ω) →L[ℝ] L^q(Ω)` agreeing almost
everywhere with `W1p.value`. -/
theorem W1p0.exists_isCompactOperator_subcritical [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) :
    ∃ ι : W1p0 mu Omega p →L[ℝ] Lp ℝ q (mu.restrict Omega),
      IsCompactOperator ι ∧
        ∀ u : W1p0 mu Omega p, ι u =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega p) :=
  ⟨W1p0.subcriticalEmbeddingL hp hq hpq hOmega,
    W1p0.isCompactOperator_subcriticalEmbeddingL hp hq hpq hOmega,
    W1p0.coeFn_subcriticalEmbeddingL hp hq hpq hOmega⟩

end SubcriticalLadder

/-! ### Failure of compactness at the critical Sobolev exponent -/

section CriticalNonCompactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

local instance instIsAddRightInvariantRestrictTop :
    (mu.restrict (⊤ : Opens E)).IsAddRightInvariant := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (inferInstance : mu.IsAddRightInvariant)

/-- **Failure of compactness at the critical Sobolev exponent (`Fact` binder form).** When
`1 ≤ p`, `p⋆ ≠ ∞`, `p⋆⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, and `Ω ⊆ E` is nonempty (bounded or unbounded),
the canonical critical Sobolev embedding `W1p0.sobolevEmbeddingL : W^{1,p}_0(Ω) →L[ℝ] L^{p⋆}(Ω)`
is not a compact operator. -/
theorem W1p0.not_isCompactOperator_sobolevEmbeddingL_of_fact [Fact (1 ≤ pstar)]
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hOmega : (Omega : Set E).Nonempty) :
    ¬ IsCompactOperator
        (W1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) (p := p) hpstar hexp) := by
  intro hcomp
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hn0 : finrank ℝ E ≠ 0 := ne_zero_of_inv_add_inv_eq_inv hp0 hexp
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn0)
  have hexpR : (finrank ℝ E : ℝ) / pstar.toReal + 1 = (finrank ℝ E : ℝ) / p.toReal :=
    natCast_div_toReal_add_one_of_inv_add_inv_eq_inv hp0 hexp
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨R, hR, hballΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx₀)
  have hR4 : 0 < R / 4 := by linarith
  have hR42 : R / 4 < R / 2 := by linarith
  let b : ContDiffBump (0 : E) := ⟨R / 4, R / 2, hR4, hR42⟩
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hψ_pos : 0 < ‖testFunctionLp (mu := mu) pstar ψ‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hzeroTest : testFunctionLp (mu := mu) (Omega := (⊤ : Opens E)) pstar
        (0 : 𝓓((⊤ : Opens E), ℝ)) = 0 := by
      apply Lp.ext
      filter_upwards [testFunctionLp_apply_ae (mu := mu) pstar (0 : 𝓓((⊤ : Opens E), ℝ)),
        Lp.coeFn_zero ℝ pstar (mu.restrict (⊤ : Opens E))] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hψ0 : ψ = 0 := testFunctionLp_injective pstar (hzero.trans hzeroTest.symm)
    have hb0 : (b : E → ℝ) 0 = 0 := congrArg (fun q : 𝓓((⊤ : Opens E), ℝ) ↦ q 0) hψ0
    have hb1 : (b : E → ℝ) 0 = 1 :=
      b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by rw [norm_zero]; exact hR4.le))
    linarith
  have htop {f : E → E} : MapsTo f (⊤ : Opens E) (⊤ : Opens E) := fun _ _ ↦ trivial
  let lam : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hlam_pos (k : ℕ) : 0 < lam k := inv_pos.mpr (by positivity)
  have hlam_le (k : ℕ) : lam k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
  let n : ℝ := (finrank ℝ E : ℝ)
  let φtop : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
    (lam k) ^ (-(n / pstar.toReal)) •
      translateTestFunction (Omega := ⊤) (h := x₀) htop
        (dilateTestFunction (hlam_pos k).ne' htop ψ)
  have hsupp_k (k : ℕ) : tsupport (φtop k : E → ℝ) ⊆ Omega := by
    refine (closure_minimal ?_ isClosed_closedBall).trans hballΩ
    intro x hx
    rw [Function.mem_support] at hx
    have hbx : (b : E → ℝ) ((lam k)⁻¹ • (x - x₀)) ≠ 0 := by
      intro h0
      apply hx
      simp [φtop, ψ, h0]
    have hmem : (lam k)⁻¹ • (x - x₀) ∈ ball (0 : E) (R / 2) := by
      have hsupp_b : Function.support (b : E → ℝ) = ball (0 : E) (R / 2) := b.support_eq
      exact hsupp_b ▸ hbx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hlam_pos k), inv_mul_lt_iff₀ (hlam_pos k)] at hmem
    rw [mem_closedBall, dist_eq_norm]
    nlinarith [hlam_le k, hR]
  let φ : ℕ → 𝓓(Omega, ℝ) := fun k ↦
    ⟨φtop k, (φtop k).contDiff, (φtop k).hasCompactSupport, hsupp_k k⟩
  let u : ℕ → W1p0 mu Omega p := fun k ↦
    ⟨W1p.ofTestFunctionₗ mu Omega p (φ k), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩
  have hnorm_val (q : ℝ≥0∞) [Fact (1 ≤ q)] (k : ℕ) :
      ‖testFunctionLp (mu := mu) q (φ k)‖ = ‖testFunctionLp (mu := mu) q (φtop k)‖ := by
    rw [← toReal_eNorm, ← toReal_eNorm, enorm_testFunctionLp_eq_eLpNorm,
      enorm_testFunctionLp_eq_eLpNorm]
    rfl
  have hnorm_grad (k : ℕ) :
      ‖gradientTestFunctionLp (mu := mu) p (φ k)‖ =
        ‖gradientTestFunctionLp (mu := mu) p (φtop k)‖ := by
    rw [← toReal_eNorm, ← toReal_eNorm, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv,
      enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
    rfl
  have hval_q (q : ℝ≥0∞) [Fact (1 ≤ q)] (k : ℕ) :
      ‖testFunctionLp (mu := mu) q (φ k)‖ =
        (lam k) ^ (n / q.toReal - n / pstar.toReal) * ‖testFunctionLp (mu := mu) q ψ‖ := by
    rw [hnorm_val]
    dsimp only [φtop]
    rw [testFunctionLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (hlam_pos k) _)]
    have htr : translateTestFunction (Omega := ⊤) (h := x₀) htop
        (dilateTestFunction (hlam_pos k).ne' htop ψ) =
      translateTestFunction (Omega := ⊤) (h := -(-x₀)) htop
        (dilateTestFunction (hlam_pos k).ne' htop ψ) := by
      ext y; simp
    rw [htr, testFunctionLp_translateTestFunction, LinearIsometryEquiv.norm_map,
      testFunctionLp_dilateTestFunction (hlam_pos k), norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (hlam_pos k) _), LinearIsometryEquiv.norm_map,
      ← mul_assoc, ← Real.rpow_add (hlam_pos k)]
    congr 2
    ring
  have hgrad_p (k : ℕ) :
      ‖gradientTestFunctionLp (mu := mu) p (φ k)‖ =
        ‖gradientTestFunctionLp (mu := mu) p ψ‖ := by
    rw [hnorm_grad]
    dsimp only [φtop]
    rw [gradientTestFunctionLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (hlam_pos k) _)]
    have htr : translateTestFunction (Omega := ⊤) (h := x₀) htop
        (dilateTestFunction (hlam_pos k).ne' htop ψ) =
      translateTestFunction (Omega := ⊤) (h := -(-x₀)) htop
        (dilateTestFunction (hlam_pos k).ne' htop ψ) := by
      ext y; simp
    rw [htr, gradientTestFunctionLp_translateTestFunction, LinearIsometryEquiv.norm_map,
      gradientTestFunctionLp_dilateTestFunction (hlam_pos k), norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (hlam_pos k) _), LinearIsometryEquiv.norm_map,
      ← mul_assoc, ← Real.rpow_add (hlam_pos k)]
    have hexp0 : -(n / pstar.toReal) + (n / p.toReal - 1) = 0 := by
      dsimp only [n]
      linarith [hexpR]
    rw [hexp0, Real.rpow_zero, one_mul]
  have hu_val_p (k : ℕ) :
      ‖W1p0.valueL (u k)‖ = lam k * ‖testFunctionLp (mu := mu) p ψ‖ := by
    rw [W1p0.valueL_apply, W1p.value_ofTestFunctionₗ, hval_q p k]
    have hexp1 : n / p.toReal - n / pstar.toReal = 1 := by
      dsimp only [n]
      linarith [hexpR]
    rw [hexp1, Real.rpow_one]
  have hu_bdd (k : ℕ) :
      ‖u k‖ ≤ ‖testFunctionLp (mu := mu) p ψ‖ + ‖gradientTestFunctionLp (mu := mu) p ψ‖ := by
    calc ‖u k‖ = ‖(u k : W1p mu Omega p)‖ := rfl
      _ ≤ ‖W1p.value (u k : W1p mu Omega p)‖ + ‖W1p.gradient (u k : W1p mu Omega p)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ = lam k * ‖testFunctionLp (mu := mu) p ψ‖ + ‖gradientTestFunctionLp (mu := mu) p ψ‖ := by
          rw [← W1p0.valueL_apply, hu_val_p k, W1p.gradient_ofTestFunctionₗ, hgrad_p k]
      _ ≤ 1 * ‖testFunctionLp (mu := mu) p ψ‖ + ‖gradientTestFunctionLp (mu := mu) p ψ‖ := by
          gcongr; exact hlam_le k
      _ = _ := by ring
  have hu_pstar (k : ℕ) :
      ‖W1p0.sobolevEmbeddingL hpstar hexp (u k)‖ = ‖testFunctionLp (mu := mu) pstar ψ‖ := by
    have heq :
        W1p0.sobolevEmbeddingL hpstar hexp (u k) = testFunctionLp (mu := mu) pstar (φ k) := by
      apply Lp.ext
      filter_upwards [W1p0.coeFn_sobolevEmbeddingL hpstar hexp (u k),
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) (φ k),
        testFunctionLp_apply_ae (mu := mu) pstar (φ k)] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    rw [heq, hval_q pstar k, sub_self, Real.rpow_zero, one_mul]
  obtain ⟨g, ns, hns, hg⟩ := hcomp.exists_subseq_tendsto hu_bdd
  have hg_norm : ‖g‖ = ‖testFunctionLp (mu := mu) pstar ψ‖ :=
    tendsto_nhds_unique hg.norm (tendsto_const_nhds.congr fun i ↦ (hu_pstar (ns i)).symm)
  have hval_tendsto : Tendsto (fun k ↦ W1p0.valueL (u k)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, hu_val_p]
    have hlam0 : Tendsto lam atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hlam0.mul_const ‖testFunctionLp (mu := mu) p ψ‖
  obtain ⟨ms1, hms1, hae1⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  obtain ⟨ms2, hms2, hae2⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hval_tendsto.comp (hns.comp hms1).tendsto_atTop)).exists_seq_tendsto_ae
  have hg0 : g = 0 := by
    apply Lp.ext
    filter_upwards [hae1, hae2,
      ae_all_iff.mpr fun j ↦ W1p0.coeFn_sobolevEmbeddingL hpstar hexp (u (ns (ms1 (ms2 j)))),
      Lp.coeFn_zero ℝ pstar (mu.restrict Omega),
      Lp.coeFn_zero ℝ p (mu.restrict Omega)] with x hx1 hx2 hx_eq hx0_pstar hx0_p
    rw [hx0_pstar]
    have hx1' : Tendsto (fun j ↦ W1p.value (u (ns (ms1 (ms2 j))) : W1p mu Omega p) x)
        atTop (𝓝 (g x)) :=
      (hx1.comp hms2.tendsto_atTop).congr hx_eq
    have hx2' : Tendsto (fun j ↦ W1p.value (u (ns (ms1 (ms2 j))) : W1p mu Omega p) x)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_apply, W1p0.valueL_apply, hx0_p, Pi.zero_apply] using hx2
    exact tendsto_nhds_unique hx1' hx2'
  rw [hg0, norm_zero] at hg_norm
  linarith [hψ_pos]

/-- **Failure of compactness at the critical Sobolev exponent.** Without requiring an external
`Fact (1 ≤ p⋆)` instance (since `1 ≤ p⋆` is automatic from `1 ≤ p` and `p⋆⁻¹ + n⁻¹ = p⁻¹`), on
any nonempty open set `Ω ⊆ E` (bounded or unbounded), the critical Sobolev embedding
`W1p0.sobolevEmbeddingL : W^{1,p}_0(Ω) →L[ℝ] L^{p⋆}(Ω)` is not compact. -/
theorem W1p0.not_isCompactOperator_sobolevEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (hOmega : (Omega : Set E).Nonempty) :
    have _ : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
    ¬ IsCompactOperator
        (W1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) (p := p) hpstar hexp) := by
  have : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  exact W1p0.not_isCompactOperator_sobolevEmbeddingL_of_fact hpstar hexp hOmega

end CriticalNonCompactness

/-! ### Ehrling--Lions compactness interpolation on `W^{1,p}_0(Ω)` -/

section EhrlingInterpolation

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Ehrling--Lions compactness interpolation on `W^{1,p}_0(Ω)`.** Under the subcritical Rellich
hypotheses (`1 ≤ p < ∞`, `1 ≤ q < ∞`, `p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹`, bounded open `Ω`), for any
real normed space `Z`, any injective continuous linear map `j : Lp ℝ q (mu.restrict Omega) →L[ℝ] Z`,
and any `ε > 0`, there exists `C ≥ 0` such that
`‖ι_{p,q}(u)‖_{L^q} ≤ ε ‖u‖_{W^{1,p}} + C ‖j(ι_{p,q}(u))‖_Z` for all `u ∈ W^{1,p}_0(Ω)`. -/
theorem W1p0.exists_norm_subcriticalEmbeddingL_le_add [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {j : Lp ℝ q (mu.restrict Omega) →L[ℝ] Z} (hj : Function.Injective j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p0 mu Omega p,
      ‖W1p0.subcriticalEmbeddingL hp hq hpq hOmega u‖ ≤
        ε * ‖u‖ + C * ‖j (W1p0.subcriticalEmbeddingL hp hq hpq hOmega u)‖ :=
  (W1p0.isCompactOperator_subcriticalEmbeddingL (mu := mu) hp hq hpq hOmega)
    |>.exists_norm_le_mul_norm_add_mul_norm
      (i := (W1p0.subcriticalEmbeddingL hp hq hpq hOmega).toLinearMap) hj hε

/-- Concrete `L¹(Ω)` specialization of Ehrling--Lions interpolation on `W^{1,p}_0(Ω)`: on a
bounded open set `Ω`, the subcritical `L^q(Ω)` norm is bounded by `ε ‖u‖_{W^{1,p}}` plus a
constant multiple of the `L¹(Ω)` norm
`‖Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ q) (ι_{p,q}(u))‖`. -/
theorem W1p0.exists_norm_subcriticalEmbeddingL_le_add_norm_LpToL1 [Nontrivial E] (hp : p ≠ ∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : IsBounded (Omega : Set E)) {ε : ℝ} (hε : 0 < ε) :
    have _ : IsFiniteMeasure (mu.restrict Omega) :=
      isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p0 mu Omega p,
      ‖W1p0.subcriticalEmbeddingL hp hq hpq hOmega u‖ ≤
        ε * ‖u‖ +
          C * ‖Lp.ofExponentLEL (ν := mu.restrict Omega) ℝ ℝ (Fact.out : 1 ≤ q)
            (W1p0.subcriticalEmbeddingL hp hq hpq hOmega u)‖ := by
  have : IsFiniteMeasure (mu.restrict Omega) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  exact W1p0.exists_norm_subcriticalEmbeddingL_le_add hp hq hpq hOmega
    (Lp.ofExponentLEL_injective (ν := mu.restrict Omega) (𝕜 := ℝ) (F := ℝ) (Fact.out : 1 ≤ q)) hε

end EhrlingInterpolation

/-! ### Ground-type non-vacuity and critical non-compactness witnesses -/

section Witnesses

/-- Active ground-type witness for subcritical Rellich--Kondrachov compactness on `(0, 1) ⊆ ℝ`
(`p = q = 2`): the subcritical embedding is compact and takes a strictly positive `L²((0, 1))`
norm on a nonzero element of `W^{1,2}_0((0, 1))`. -/
theorem W1p0.exists_nontrivial_subcriticalEmbeddingL_Ioo :
    let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    ∃ hpq : (2 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ + (finrank ℝ ℝ : ℝ≥0∞)⁻¹,
      IsCompactOperator
        (W1p0.subcriticalEmbeddingL (mu := volume) (Omega := Ω)
          ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hpq (Metric.isBounded_Ioo 0 1)) ∧
      ∃ u : W1p0 volume Ω 2,
        0 < ‖W1p0.subcriticalEmbeddingL (mu := volume) (Omega := Ω)
          ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hpq (Metric.isBounded_Ioo 0 1) u‖ := by
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have hpq : (2 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ + (finrank ℝ ℝ : ℝ≥0∞)⁻¹ := by
    rw [Module.finrank_self, Nat.cast_one, inv_one]
    exact ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr two_ne_zero) one_ne_zero
  refine ⟨hpq, W1p0.isCompactOperator_subcriticalEmbeddingL
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hpq (Metric.isBounded_Ioo 0 1), ?_⟩
  obtain ⟨u, hu⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2)
    ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨u, norm_pos_iff.mpr fun h0 ↦ hu ?_⟩
  rw [← h0]
  exact (Lp.ext (W1p0.coeFn_subcriticalEmbeddingL
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hpq (Metric.isBounded_Ioo 0 1) u)).symm

/-- Concrete three-dimensional critical non-compactness witness on `EuclideanSpace ℝ (Fin 3)` at
`p = 2` and critical exponent `p⋆ = 6` (`6⁻¹ + 3⁻¹ = 2⁻¹`): the critical Sobolev embedding
`W^{1,2}_0(ℝ³) →L[ℝ] L⁶(ℝ³)` is not compact. -/
theorem W1p0.not_isCompactOperator_sobolevEmbeddingL_euclideanSpace_fin_three :
    ∃ hexp : (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹,
      have _ : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
      ¬ IsCompactOperator
        (W1p0.sobolevEmbeddingL (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
          (Omega := ⊤) (p := 2) ENNReal.ofNat_ne_top hexp) := by
  have hexp : (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
      ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    congr 1
    norm_num
  have : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact ⟨hexp, W1p0.not_isCompactOperator_sobolevEmbeddingL_of_fact
    ENNReal.ofNat_ne_top hexp ⟨0, trivial⟩⟩

end Witnesses

end TauCeti

end
