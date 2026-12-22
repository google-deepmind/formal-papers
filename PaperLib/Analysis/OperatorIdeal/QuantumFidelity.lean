module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.Analysis.PositiveTrace

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Quantum Fidelity, Trace-Distance Testing, and the Fuchs--van de Graaf Inequality

Reusable quantum-information operator inequalities on real and complex Hilbert spaces (`[RCLike 𝕜]`,
`[CompleteSpace H]`), building on `ContinuousLinearMap.IsDensityOperator` (bridged at `𝕜 = ℂ` to
`PaperLib.OperatorIdeal.IsDensityState` on `PaperLib.OperatorIdeal.TraceClassEnd H`),
`ContinuousLinearMap.quantumFidelity`, `ContinuousLinearMap.posSqrt`,
`ContinuousLinearMap.nuclearENorm`, and `ContinuousLinearMap.operatorTrace`:

1. **Density operators and quantum fidelity**: `ContinuousLinearMap.IsDensityOperator`
   ($\rho \ge 0$, $\rho \in \mathcal{S}_1(\mathcal{H})$, $\mathrm{Re}\,\mathrm{tr}(\rho) = 1$),
   canonical complex bridge to `PaperLib.OperatorIdeal.IsDensityState`,
   `ContinuousLinearMap.quantumFidelity` $F(\rho, \sigma) = \|\rho^{1/2}\sigma^{1/2}\|_1$,
   `ContinuousLinearMap.squaredQuantumFidelity` $F_{\mathrm{sq}}(\rho, \sigma) = F(\rho, \sigma)^2$,
   symmetry, unitarity invariance, pure-state rank-one formula
   $F(|u\rangle\langle u|, |v\rangle\langle v|) = |\langle u, v\rangle|$, and the unit bound
   $0 \le F(\rho, \sigma) \le 1$.
2. **Operational trace-distance testing bound**: for any density operators $\rho, \sigma$ and any
   quantum effect $0 \le \Pi \le I$,
   $\mathrm{Re}\,\mathrm{tr}(\Pi\rho) - \mathrm{Re}\,\mathrm{tr}(\Pi\sigma)
   \le \frac{1}{2}\|\rho - \sigma\|_1$.
3. **Purification trace-norm and fidelity bounds**: for any Hilbert--Schmidt operators
   $X, Y \in \mathcal{S}_2(\mathcal{H})$ with $X X^\dagger = \rho$ and $Y Y^\dagger = \sigma$,
   $\|X\|_{\mathrm{HS}} = \|Y\|_{\mathrm{HS}} = 1$,
   $\frac{1}{2}\|\rho - \sigma\|_1 \le \sqrt{1 - (\mathrm{Re}\,\mathrm{tr}(X^\dagger Y))^2}$, and
   $|\mathrm{Re}\,\mathrm{tr}(X^\dagger Y)| \le F(\rho, \sigma)$.
4. **Fuchs--van de Graaf inequality**: for any density operators $\rho, \sigma$,
   $\frac{1}{2}\|\rho - \sigma\|_1 \le \sqrt{1 - F_{\mathrm{sq}}(\rho, \sigma)}$ and
   $F_{\mathrm{sq}}(\rho, \sigma) \le 1 - \bigl(\frac{1}{2}\|\rho - \sigma\|_1\bigr)^2$.
5. **Two-dimensional pure and mixed witnesses**: exact pure-state equality on $\mathbb{C}^2$
   ($F(\rho, \sigma_\theta) = |\cos\theta|$, $\frac{1}{2}\|\rho - \sigma_\theta\|_1 = |\sin\theta|$)
   and strict mixed-state inequality against the maximally mixed state $\frac{1}{2} I$.

## Main declarations

- `ContinuousLinearMap.IsDensityOperator`, `ContinuousLinearMap.isDensityOperator_def`,
  `ContinuousLinearMap.isDensityOperator_iff`, `ContinuousLinearMap.isDensityOperator_conj`,
  `ContinuousLinearMap.isDensityOperator_rankOne`: density-operator predicate and closure API.
- `ContinuousLinearMap.isDensityOperator_toContinuousLinearMap_iff_isDensityState`,
  `ContinuousLinearMap.isDensityOperator_of_isDensityState`,
  `ContinuousLinearMap.isDensityOperator_iff_exists_isDensityState`,
  `ContinuousLinearMap.IsDensityOperator.isDensityState`: canonical bridges between
  `ContinuousLinearMap.IsDensityOperator` over `ℂ` and `PaperLib.OperatorIdeal.IsDensityState`.
- `ContinuousLinearMap.quantumFidelity`, `ContinuousLinearMap.squaredQuantumFidelity`,
  `ContinuousLinearMap.quantumFidelity_comm`, `ContinuousLinearMap.quantumFidelity_le_one`,
  `ContinuousLinearMap.squaredQuantumFidelity_le_one`,
  `ContinuousLinearMap.quantumFidelity_rankOne_eq_norm_inner`: quantum fidelity definitions and
  core properties.
- `ContinuousLinearMap.re_operatorTrace_comp_sub_le_half_nuclearENorm`: binary-test
  distinguishability bound $\mathrm{Re}\,\mathrm{tr}(\Pi\rho) - \mathrm{Re}\,\mathrm{tr}(\Pi\sigma)
  \le \frac{1}{2}\|\rho - \sigma\|_1$.
- `ContinuousLinearMap.half_nuclearENorm_sub_le_sqrt_one_sub_sq_re_operatorTrace`,
  `ContinuousLinearMap.abs_re_operatorTrace_adjoint_comp_le_quantumFidelity`: Hilbert--Schmidt
  purification trace-distance and fidelity bounds.
- `ContinuousLinearMap.half_nuclearENorm_sub_le_sqrt_one_sub_squaredQuantumFidelity`,
  `ContinuousLinearMap.squaredQuantumFidelity_le_one_sub_sq_half_nuclearENorm`: Fuchs--van de
  Graaf trace-distance and squared-fidelity bounds.

## References

* Gökhan Elmas, Janis Nötzel, *Deterministic Multi-User Identification over Bosonic Channels*,
  arXiv:2604.22804 (2026) (source licensed under CC BY 4.0). -/

public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### 1. Density Operators and Quantum Fidelity -/

section DensityAndFidelity

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bounded endomorphism `ρ : H →L[𝕜] H` is a **density operator** if it is positive in the
Loewner order (`0 ≤ ρ`), belongs to the trace-class ideal, and has canonical trace with real part
equal to `1`. -/
@[expose]
def IsDensityOperator (ρ : H →L[𝕜] H) : Prop :=
  0 ≤ ρ ∧
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule ∧
    RCLike.re ρ.operatorTrace = 1

/-- Definitional characterization of `ContinuousLinearMap.IsDensityOperator`. -/
theorem isDensityOperator_def (ρ : H →L[𝕜] H) :
    IsDensityOperator ρ =
      (0 ≤ ρ ∧
        ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule ∧
        RCLike.re ρ.operatorTrace = 1) :=
  rfl

/-- Equivalence characterization of `ContinuousLinearMap.IsDensityOperator`. -/
@[grind =]
theorem isDensityOperator_iff (ρ : H →L[𝕜] H) :
    IsDensityOperator ρ ↔
      0 ≤ ρ ∧
        ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule ∧
        RCLike.re ρ.operatorTrace = 1 :=
  Iff.rfl

/-- A density operator is nonnegative in the Loewner order. -/
theorem IsDensityOperator.nonneg {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) : 0 ≤ ρ := hρ.1

/-- A density operator is positive in the sense of `ContinuousLinearMap.IsPositive`. -/
theorem IsDensityOperator.isPositive {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) : ρ.IsPositive :=
  nonneg_iff_isPositive.mp hρ.1

/-- A density operator is self-adjoint. -/
theorem IsDensityOperator.isSelfAdjoint {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    IsSelfAdjoint ρ :=
  hρ.isPositive.isSelfAdjoint

/-- A density operator belongs to the trace-class ideal. -/
theorem IsDensityOperator.mem_traceClass {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
  hρ.2.1

/-- A density operator has finite singular-value nuclear gauge. -/
theorem IsDensityOperator.nuclearENorm_lt_top {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.nuclearENorm < ∞ := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] using hρ.mem_traceClass

/-- The real part of the canonical trace of a density operator equals `1`. -/
theorem IsDensityOperator.re_operatorTrace_eq_one {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    RCLike.re ρ.operatorTrace = 1 :=
  hρ.2.2

/-- The canonical trace of a density operator equals `1`. -/
theorem IsDensityOperator.operatorTrace_eq_one {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.operatorTrace = 1 := by
  rw [hρ.isPositive.operatorTrace_eq_ofReal_re, hρ.re_operatorTrace_eq_one, RCLike.ofReal_one]

/-- The real-valued trace norm `ρ.nuclearENorm.toReal` of a density operator equals `1`. -/
theorem IsDensityOperator.nuclearENorm_toReal_eq_one {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.nuclearENorm.toReal = 1 := by
  rw [← hρ.isPositive.re_operatorTrace_eq_nuclearENorm_toReal hρ.mem_traceClass,
    hρ.re_operatorTrace_eq_one]

/-- The extended-real trace norm `ρ.nuclearENorm` of a density operator equals `1`. -/
theorem IsDensityOperator.nuclearENorm_eq_one {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.nuclearENorm = 1 := by
  rw [← ENNReal.ofReal_toReal hρ.nuclearENorm_lt_top.ne, hρ.nuclearENorm_toReal_eq_one,
    ENNReal.ofReal_one]

/-- The positive square root `ρ.posSqrt` of a density operator is Hilbert--Schmidt. -/
theorem IsDensityOperator.isHilbertSchmidt_posSqrt {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.posSqrt.IsHilbertSchmidt :=
  hρ.isPositive.isHilbertSchmidt_posSqrt hρ.mem_traceClass

/-- The squared Hilbert--Schmidt norm of `ρ.posSqrt` for a density operator `ρ` equals `1`. -/
theorem IsDensityOperator.hilbertSchmidtNorm_posSqrt_sq {ρ : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) :
    ρ.posSqrt.hilbertSchmidtNorm ^ 2 = 1 := by
  rw [hρ.isPositive.hilbertSchmidtNorm_posSqrt_sq hρ.mem_traceClass, hρ.re_operatorTrace_eq_one]

/-- The Hilbert--Schmidt norm of `ρ.posSqrt` for a density operator `ρ` equals `1`. -/
theorem IsDensityOperator.hilbertSchmidtNorm_posSqrt {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.posSqrt.hilbertSchmidtNorm = 1 := by
  nlinarith [hρ.hilbertSchmidtNorm_posSqrt_sq, ρ.posSqrt.hilbertSchmidtNorm_nonneg]

/-- Conjugation by a linear isometric equivalence preserves density operators. -/
theorem isDensityOperator_conj {H' : Type w} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    IsDensityOperator ((e : H →L[𝕜] H') ∘L ρ ∘L (e.symm : H' →L[𝕜] H)) := by
  let eL : H →L[𝕜] H' := (e : H →L[𝕜] H')
  let esL : H' →L[𝕜] H := (e.symm : H' →L[𝕜] H)
  have hpos : 0 ≤ eL ∘L ρ ∘L esL := by
    rw [nonneg_iff_isPositive]
    simpa only [eL, esL, LinearIsometryEquiv.adjoint_eq_symm] using
      hρ.isPositive.conj_adjoint eL
  have htc : eL ∘L ρ ∘L esL ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H' H').finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    refine (nuclearENorm_comp_comp_le eL ρ esL).trans_lt ?_
    have he1 : ‖eL‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr
        (LinearIsometry.norm_toContinuousLinearMap_le e.toLinearIsometry)
    have hes1 : ‖esL‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr
        (LinearIsometry.norm_toContinuousLinearMap_le e.symm.toLinearIsometry)
    calc ‖eL‖ₑ * ρ.nuclearENorm * ‖esL‖ₑ
        ≤ 1 * ρ.nuclearENorm * 1 := by gcongr
      _ = ρ.nuclearENorm := by simp
      _ < ∞ := hρ.nuclearENorm_lt_top
  have htr : (eL ∘L ρ ∘L esL).operatorTrace = ρ.operatorTrace := by
    have h1 : (ρ ∘L esL).nuclearENorm < ∞ := by
      have hid_l : ρ ∘L esL = ContinuousLinearMap.id 𝕜 H ∘L ρ ∘L esL := by ext x; simp
      rw [hid_l]
      exact (nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 H) ρ esL).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hρ.nuclearENorm_lt_top) eNorm_lt_top)
    rw [operatorTrace_comp_comm h1 eL, comp_assoc]
    have hid : esL ∘L eL = ContinuousLinearMap.id 𝕜 H := by
      ext x; simp [eL, esL]
    rw [hid, comp_id]
  exact ⟨hpos, htc, by rw [htr, hρ.re_operatorTrace_eq_one]⟩

/-- A rank-one projector `rankOne 𝕜 v v` onto a unit vector `v` (`‖v‖ = 1`) is a density
operator. -/
theorem isDensityOperator_rankOne {v : H} (hv : ‖v‖ = 1) :
    IsDensityOperator (rankOne 𝕜 v v) := by
  refine ⟨nonneg_iff_isPositive.mpr (isPositive_rankOne_self v), rankOne_mem_traceClass v v, ?_⟩
  rw [operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hv]
  simp

/-- The **quantum fidelity**
$F(\rho, \sigma) \coloneqq \|\rho^{1/2}\,\sigma^{1/2}\|_1 \in [0, \infty)$ of two bounded operators
on a complete Hilbert space. -/
@[expose]
noncomputable def quantumFidelity (ρ σ : H →L[𝕜] H) : ℝ :=
  (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm.toReal

/-- Definitional characterization of `ContinuousLinearMap.quantumFidelity`. -/
theorem quantumFidelity_def (ρ σ : H →L[𝕜] H) :
    quantumFidelity ρ σ = (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm.toReal :=
  rfl

/-- The **squared quantum fidelity** $F_{\mathrm{sq}}(\rho, \sigma) \coloneqq F(\rho, \sigma)^2$. -/
@[expose]
noncomputable def squaredQuantumFidelity (ρ σ : H →L[𝕜] H) : ℝ :=
  quantumFidelity ρ σ ^ 2

/-- Definitional characterization of `ContinuousLinearMap.squaredQuantumFidelity`. -/
theorem squaredQuantumFidelity_def (ρ σ : H →L[𝕜] H) :
    squaredQuantumFidelity ρ σ = quantumFidelity ρ σ ^ 2 :=
  rfl

/-- Quantum fidelity is nonnegative. -/
theorem quantumFidelity_nonneg (ρ σ : H →L[𝕜] H) : 0 ≤ quantumFidelity ρ σ :=
  ENNReal.toReal_nonneg

/-- Squared quantum fidelity is nonnegative. -/
theorem squaredQuantumFidelity_nonneg (ρ σ : H →L[𝕜] H) : 0 ≤ squaredQuantumFidelity ρ σ :=
  sq_nonneg _

/-- Quantum fidelity is symmetric: `F(ρ, σ) = F(σ, ρ)`. -/
theorem quantumFidelity_comm (ρ σ : H →L[𝕜] H) :
    quantumFidelity ρ σ = quantumFidelity σ ρ := by
  rw [quantumFidelity_def, quantumFidelity_def,
    ← nuclearENorm_adjoint (ρ.posSqrt ∘L σ.posSqrt), adjoint_comp, adjoint_posSqrt,
    adjoint_posSqrt]

/-- Squared quantum fidelity is symmetric: `F_sq(ρ, σ) = F_sq(σ, ρ)`. -/
theorem squaredQuantumFidelity_comm (ρ σ : H →L[𝕜] H) :
    squaredQuantumFidelity ρ σ = squaredQuantumFidelity σ ρ := by
  rw [squaredQuantumFidelity_def, squaredQuantumFidelity_def, quantumFidelity_comm]

/-- A density operator has unit fidelity with itself: `F(ρ, ρ) = 1`. -/
theorem quantumFidelity_self {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    quantumFidelity ρ ρ = 1 := by
  rw [quantumFidelity_def, posSqrt_comp_posSqrt hρ.nonneg, hρ.nuclearENorm_toReal_eq_one]

/-- A density operator has unit squared fidelity with itself: `F_sq(ρ, ρ) = 1`. -/
theorem squaredQuantumFidelity_self {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    squaredQuantumFidelity ρ ρ = 1 := by
  rw [squaredQuantumFidelity_def, quantumFidelity_self hρ, one_pow]

/-- Unitary conjugation invariance of quantum fidelity on positive operators. -/
theorem quantumFidelity_conj {H' : Type w} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ρ σ : H →L[𝕜] H} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    quantumFidelity ((e : H →L[𝕜] H') ∘L ρ ∘L (e.symm : H' →L[𝕜] H))
      ((e : H →L[𝕜] H') ∘L σ ∘L (e.symm : H' →L[𝕜] H)) =
      quantumFidelity ρ σ := by
  let eL : H →L[𝕜] H' := (e : H →L[𝕜] H')
  let esL : H' →L[𝕜] H := (e.symm : H' →L[𝕜] H)
  have he1 : ‖eL‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr
      (LinearIsometry.norm_toContinuousLinearMap_le e.toLinearIsometry)
  have hes1 : ‖esL‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr
      (LinearIsometry.norm_toContinuousLinearMap_le e.symm.toLinearIsometry)
  have hcomp :
      ((eL ∘L ρ ∘L esL).posSqrt ∘L (eL ∘L σ ∘L esL).posSqrt) =
        eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL := by
    rw [posSqrt_conj e hρ, posSqrt_conj e hσ]
    ext x
    simp [eL, esL]
  have hback : ρ.posSqrt ∘L σ.posSqrt =
      esL ∘L (eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL) ∘L eL := by
    ext x
    simp [eL, esL]
  have hnorm_eq :
      (eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL).nuclearENorm =
        (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm := by
    refine le_antisymm ?_ ?_
    · calc (eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL).nuclearENorm
          ≤ ‖eL‖ₑ * (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm * ‖esL‖ₑ :=
            nuclearENorm_comp_comp_le _ _ _
        _ ≤ 1 * (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm * 1 := by gcongr
        _ = (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm := by simp
    · nth_rw 1 [hback]
      calc (esL ∘L (eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL) ∘L eL).nuclearENorm
          ≤ ‖esL‖ₑ * (eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL).nuclearENorm * ‖eL‖ₑ :=
            nuclearENorm_comp_comp_le _ _ _
        _ ≤ 1 * (eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL).nuclearENorm * 1 := by gcongr
        _ = (eL ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L esL).nuclearENorm := by simp
  rw [quantumFidelity_def, quantumFidelity_def, hcomp, hnorm_eq]

/-- Unitary conjugation invariance of squared quantum fidelity on positive operators. -/
theorem squaredQuantumFidelity_conj {H' : Type w} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ρ σ : H →L[𝕜] H} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    squaredQuantumFidelity ((e : H →L[𝕜] H') ∘L ρ ∘L (e.symm : H' →L[𝕜] H))
      ((e : H →L[𝕜] H') ∘L σ ∘L (e.symm : H' →L[𝕜] H)) =
      squaredQuantumFidelity ρ σ := by
  rw [squaredQuantumFidelity_def, squaredQuantumFidelity_def, quantumFidelity_conj e hρ hσ]

/-- The positive square root of a unit-vector rank-one projector `rankOne 𝕜 u u` equals itself. -/
theorem posSqrt_rankOne_of_norm_eq_one {u : H} (hu : ‖u‖ = 1) :
    (rankOne 𝕜 u u).posSqrt = rankOne 𝕜 u u := by
  refine posSqrt_of_isStarProjection ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext x
    change (rankOne 𝕜 u u) ((rankOne 𝕜 u u) x) = rankOne 𝕜 u u x
    simp [rankOne_apply, inner_self_eq_norm_sq_to_K, hu]
  · rw [isSelfAdjoint_iff']
    ext x
    refine ext_inner_left 𝕜 fun y ↦ ?_
    rw [adjoint_inner_right, rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm y u]
    exact mul_comm _ _

/-- For unit vectors `u, v : H`, the quantum fidelity between pure states `rankOne 𝕜 u u` and
`rankOne 𝕜 v v` equals `‖⟪u, v⟫_𝕜‖`. -/
theorem quantumFidelity_rankOne_eq_norm_inner {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    quantumFidelity (rankOne 𝕜 u u) (rankOne 𝕜 v v) = ‖⟪u, v⟫_𝕜‖ := by
  have hcomp : rankOne 𝕜 u u ∘L rankOne 𝕜 v v = ⟪u, v⟫_𝕜 • rankOne 𝕜 u v := by
    ext x
    simp only [comp_apply, smul_apply, rankOne_apply, inner_smul_right, smul_smul, mul_comm]
  rw [quantumFidelity_def, posSqrt_rankOne_of_norm_eq_one hu, posSqrt_rankOne_of_norm_eq_one hv,
    hcomp, nuclearENorm_smul, nuclearENorm_rankOne, ← ofReal_norm u, ← ofReal_norm v, hu, hv,
    ENNReal.ofReal_one, mul_one, mul_one, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- For unit vectors `u, v : H`, the squared quantum fidelity between pure states `rankOne 𝕜 u u`
and `rankOne 𝕜 v v` equals `‖⟪u, v⟫_𝕜‖ ^ 2`. -/
theorem squaredQuantumFidelity_rankOne_eq_norm_inner_sq {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    squaredQuantumFidelity (rankOne 𝕜 u u) (rankOne 𝕜 v v) = ‖⟪u, v⟫_𝕜‖ ^ 2 := by
  rw [squaredQuantumFidelity_def, quantumFidelity_rankOne_eq_norm_inner hu hv]

end DensityAndFidelity

section DensityStateBridge

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A complex trace-class endomorphism `ρ : PaperLib.OperatorIdeal.TraceClassEnd H` is a
canonical `PaperLib.OperatorIdeal.IsDensityState` if and only if its underlying bounded operator
`ρ.toContinuousLinearMap` satisfies `ContinuousLinearMap.IsDensityOperator`. -/
theorem isDensityOperator_toContinuousLinearMap_iff_isDensityState
    (ρ : PaperLib.OperatorIdeal.TraceClassEnd H) :
    IsDensityOperator ρ.toContinuousLinearMap ↔ PaperLib.OperatorIdeal.IsDensityState ρ := by
  rw [isDensityOperator_iff, PaperLib.OperatorIdeal.isDensityState_iff,
    PaperLib.OperatorIdeal.isTraceClassPositive_iff_nonneg]
  refine ⟨fun ⟨hpos, _, htr⟩ ↦ ⟨hpos, ?_⟩, fun ⟨hpos, htr⟩ ↦
    ⟨hpos, ρ.mem_finiteSubmodule, ?_⟩⟩
  · rw [TauCeti.traceClassTraceCLM_apply,
      (nonneg_iff_isPositive.mp hpos).operatorTrace_eq_ofReal_re, htr, RCLike.ofReal_one]
  · rw [← TauCeti.traceClassTraceCLM_apply (H := H) ρ, htr, RCLike.one_re]

/-- Transport from canonical `PaperLib.OperatorIdeal.IsDensityState` to
`ContinuousLinearMap.IsDensityOperator`. -/
theorem isDensityOperator_of_isDensityState {ρ : PaperLib.OperatorIdeal.TraceClassEnd H}
    (hρ : PaperLib.OperatorIdeal.IsDensityState ρ) :
    IsDensityOperator ρ.toContinuousLinearMap :=
  (isDensityOperator_toContinuousLinearMap_iff_isDensityState ρ).2 hρ

/-- Equivalence between `ContinuousLinearMap.IsDensityOperator` on `H →L[ℂ] H` and lifting into
the canonical trace-class carrier `PaperLib.OperatorIdeal.TraceClassEnd H` as a
`PaperLib.OperatorIdeal.IsDensityState`. -/
theorem isDensityOperator_iff_exists_isDensityState (ρ : H →L[ℂ] H) :
    IsDensityOperator ρ ↔
      ∃ hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule,
        PaperLib.OperatorIdeal.IsDensityState (⟨ρ, hρ⟩ : PaperLib.OperatorIdeal.TraceClassEnd H) :=
  ⟨fun hρ ↦ ⟨hρ.mem_traceClass,
    (isDensityOperator_toContinuousLinearMap_iff_isDensityState ⟨ρ, hρ.mem_traceClass⟩).1 hρ⟩,
   fun ⟨_, hst⟩ ↦ isDensityOperator_of_isDensityState hst⟩

/-- Any complex `ContinuousLinearMap.IsDensityOperator` lifts to a canonical
`PaperLib.OperatorIdeal.IsDensityState` in `PaperLib.OperatorIdeal.TraceClassEnd H`. -/
theorem IsDensityOperator.isDensityState {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    PaperLib.OperatorIdeal.IsDensityState
      (⟨ρ, hρ.mem_traceClass⟩ : PaperLib.OperatorIdeal.TraceClassEnd H) :=
  (isDensityOperator_toContinuousLinearMap_iff_isDensityState ⟨ρ, hρ.mem_traceClass⟩).1 hρ

end DensityStateBridge

/-! ### 2. Binary-Test Distinguishability Bound and Fuchs--van de Graaf Inequality -/

section FuchsVanDeGraaf

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Operational trace-distance testing bound.** For any density operators `ρ, σ` and any quantum
effect `0 ≤ P ≤ 1`,
`RCLike.re (P ∘L ρ).operatorTrace - RCLike.re (P ∘L σ).operatorTrace
≤ (1 / 2) * (ρ - σ).nuclearENorm.toReal`. -/
theorem re_operatorTrace_comp_sub_le_half_nuclearENorm {ρ σ P : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1) :
    RCLike.re (P ∘L ρ).operatorTrace - RCLike.re (P ∘L σ).operatorTrace ≤
      (1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal := by
  let Δ : H →L[𝕜] H := ρ - σ
  have hΔ_sa : IsSelfAdjoint Δ := hρ.isSelfAdjoint.sub hσ.isSelfAdjoint
  have hΔ_tc : Δ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    Submodule.sub_mem _ hρ.mem_traceClass hσ.mem_traceClass
  have hΔ_fin : Δ.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using hΔ_tc
  have hΔ_comp : IsCompactOperator Δ := Δ.isCompactOperator_of_nuclearENorm_ne_top hΔ_fin
  obtain ⟨s, b, nu, hb, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hΔ_comp hΔ_sa.isSymmetric
  have hΔb (i : s) : Δ (b i) = nu i • b i := by
    rw [hb]
    exact (hev i).apply_eq_smul
  have hnu_eq_re (i : s) : ((RCLike.re (nu i) : ℝ) : 𝕜) = nu i :=
    RCLike.conj_eq_iff_re.mp
      (hΔ_sa.isSymmetric.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))
  have hdiag (i : s) : ⟪b i, Δ (b i)⟫_𝕜 = nu i := by
    rw [hΔb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hnorm_Δb (i : s) : ‖Δ (b i)‖ = |RCLike.re (nu i)| := by
    rw [hΔb i, norm_smul, b.orthonormal.1 i, mul_one]
    conv_lhs => rw [← hnu_eq_re i, RCLike.norm_ofReal]
  have hpair : Pairwise fun i j : s ↦ ⟪Δ (b i), Δ (b j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [hΔb i, hΔb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnull : Tendsto (fun i : s ↦ ‖Δ (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hΔ_comp
  have hnull_abs : Tendsto (fun i : s ↦ |RCLike.re (nu i)|) cofinite (𝓝 0) := by
    simpa only [hnorm_Δb] using hnull
  have hsing_coe (n : ℕ) :
      (Δ.singularValue n : ℝ) =
        TauCeti.decreasingRearrangement (fun i : s ↦ |RCLike.re (nu i)|) n := by
    rw [b.singularValue_eq_decreasingRearrangement hpair n]
    congr 1
    ext i
    exact hnorm_Δb i
  have hsum_sing : Summable fun n : ℕ ↦ (Δ.singularValue n : ℝ) :=
    NNReal.summable_coe.2 ((Δ.nuclearENorm_ne_top_iff_summable).1 hΔ_fin)
  have hsum_abs : Summable fun i : s ↦ |RCLike.re (nu i)| :=
    (TauCeti.summable_decreasingRearrangement_iff (fun _ ↦ abs_nonneg _) hnull_abs).1 <| by
      simpa only [hsing_coe] using hsum_sing
  have htsum_abs : (∑' i : s, |RCLike.re (nu i)|) = Δ.nuclearENorm.toReal := by
    rw [← TauCeti.tsum_decreasingRearrangement (fun _ ↦ abs_nonneg _) hnull_abs]
    simp_rw [← hsing_coe]
    rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    rfl
  have hsum_nu : Summable fun i : s ↦ RCLike.re (nu i) :=
    (summable_re_inner_of_mem_traceClass hΔ_tc b).congr fun i ↦ by rw [hdiag i]
  have htsum_nu : (∑' i : s, RCLike.re (nu i)) = 0 := by
    have h1 := tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hΔ_tc b
    have h2 : Δ.operatorTrace = ρ.operatorTrace - σ.operatorTrace := by
      have hadd := operatorTrace_add_of_mem_traceClass hΔ_tc hσ.mem_traceClass
      have hsub : Δ + σ = ρ := sub_add_cancel ρ σ
      rw [hsub] at hadd
      exact eq_sub_of_add_eq hadd.symm
    have h3 : (∑' i : s, RCLike.re (nu i)) = RCLike.re Δ.operatorTrace := by
      rw [← h1]
      exact tsum_congr fun i ↦ by rw [hdiag i]
    rw [h3, h2, map_sub, hρ.re_operatorTrace_eq_one, hσ.re_operatorTrace_eq_one, sub_self]
  have hPρ_tc := comp_left_mem_traceClass_of_nuclearENorm_lt_top hρ.nuclearENorm_lt_top P
  have hPσ_tc := comp_left_mem_traceClass_of_nuclearENorm_lt_top hσ.nuclearENorm_lt_top P
  have hPΔ_tc := comp_left_mem_traceClass_of_nuclearENorm_lt_top hΔ_fin.lt_top P
  have htr_diff :
      RCLike.re (P ∘L ρ).operatorTrace - RCLike.re (P ∘L σ).operatorTrace =
        RCLike.re (P ∘L Δ).operatorTrace := by
    have hcomp_add : P ∘L Δ + P ∘L σ = P ∘L ρ := by
      ext x
      simp [Δ]
    have hadd := operatorTrace_add_of_mem_traceClass hPΔ_tc hPσ_tc
    rw [hcomp_add] at hadd
    have hsub : (P ∘L Δ).operatorTrace = (P ∘L ρ).operatorTrace - (P ∘L σ).operatorTrace :=
      eq_sub_of_add_eq hadd.symm
    rw [hsub, map_sub]
  rw [htr_diff, ← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hPΔ_tc b]
  have hterm (i : s) :
      RCLike.re ⟪b i, (P ∘L Δ) (b i)⟫_𝕜 ≤
        (1 / 2 : ℝ) * (|RCLike.re (nu i)| + RCLike.re (nu i)) := by
    have hinner : RCLike.re ⟪b i, (P ∘L Δ) (b i)⟫_𝕜 =
        RCLike.re (nu i) * RCLike.re ⟪b i, P (b i)⟫_𝕜 := by
      conv_lhs =>
        rw [comp_apply, hΔb i, map_smul, inner_smul_right, ← hnu_eq_re i, RCLike.re_ofReal_mul]
    have hc0 : 0 ≤ RCLike.re ⟪b i, P (b i)⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hP₀).re_inner_self_nonneg (b i)
    have hc1 : RCLike.re ⟪b i, P (b i)⟫_𝕜 ≤ 1 := by
      have hpos : 0 ≤ RCLike.re ⟪b i, (1 - P) (b i)⟫_𝕜 :=
        (nonneg_iff_isPositive.mp (sub_nonneg.mpr hP₁)).re_inner_self_nonneg (b i)
      have hsub1 : (1 - P) (b i) = b i - P (b i) := rfl
      rw [hsub1, inner_sub_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at hpos
      simp only [RCLike.ofReal_one, one_pow, map_sub, RCLike.one_re, sub_nonneg] at hpos
      exact hpos
    rw [hinner]
    rcases le_total 0 (RCLike.re (nu i)) with hnn | hnp
    · rw [abs_of_nonneg hnn]
      nlinarith
    · rw [abs_of_nonpos hnp]
      nlinarith
  have hsum_lhs : Summable fun i : s ↦ RCLike.re ⟪b i, (P ∘L Δ) (b i)⟫_𝕜 :=
    summable_re_inner_of_mem_traceClass hPΔ_tc b
  have hsum_rhs : Summable fun i : s ↦ (1 / 2 : ℝ) * (|RCLike.re (nu i)| + RCLike.re (nu i)) :=
    (hsum_abs.add hsum_nu).mul_left (1 / 2 : ℝ)
  calc ∑' i : s, RCLike.re ⟪b i, (P ∘L Δ) (b i)⟫_𝕜
      ≤ ∑' i : s, (1 / 2 : ℝ) * (|RCLike.re (nu i)| + RCLike.re (nu i)) :=
        hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = (1 / 2 : ℝ) * ((∑' i : s, |RCLike.re (nu i)|) + ∑' i : s, RCLike.re (nu i)) := by
        rw [tsum_mul_left, hsum_abs.tsum_add hsum_nu]
    _ = (1 / 2 : ℝ) * Δ.nuclearENorm.toReal := by rw [htsum_abs, htsum_nu, add_zero]

/-- **Unit upper bound on quantum fidelity.** For any density operators `ρ, σ`,
`quantumFidelity ρ σ ≤ 1`. -/
theorem quantumFidelity_le_one {ρ σ : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    quantumFidelity ρ σ ≤ 1 := by
  have hle := hρ.isHilbertSchmidt_posSqrt.nuclearENorm_comp_le_ofReal hσ.isHilbertSchmidt_posSqrt
  rw [hρ.hilbertSchmidtNorm_posSqrt, hσ.hilbertSchmidtNorm_posSqrt, mul_one, ENNReal.ofReal_one]
    at hle
  simpa [quantumFidelity_def] using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- **Unit upper bound on squared quantum fidelity.** For any density operators `ρ, σ`,
`squaredQuantumFidelity ρ σ ≤ 1`. -/
theorem squaredQuantumFidelity_le_one {ρ σ : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    squaredQuantumFidelity ρ σ ≤ 1 := by
  rw [squaredQuantumFidelity_def]
  exact (sq_le_one_iff₀ (quantumFidelity_nonneg ρ σ)).mpr (quantumFidelity_le_one hρ hσ)

private lemma re_operatorTrace_adjoint_comp_self {X : H →L[𝕜] H} (hX : X.IsHilbertSchmidt) :
    RCLike.re (adjoint X ∘L X).operatorTrace = X.hilbertSchmidtNorm ^ 2 := by
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  rw [← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass
    (hX.adjoint.comp_mem_traceClass hX) b₀, ← hX.tsum_norm_sq_apply b₀]
  refine tsum_congr fun i ↦ ?_
  rw [comp_apply, ← adjoint_inner_left, adjoint_adjoint, inner_self_eq_norm_sq]

/-- Any Hilbert--Schmidt purification `X` of a density operator `ρ` (`X ∘L adjoint X = ρ`) has
unit squared Hilbert--Schmidt norm `X.hilbertSchmidtNorm ^ 2 = 1`. -/
theorem IsDensityOperator.hilbertSchmidtNorm_sq_eq_one_of_comp_adjoint {ρ X : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hX : X.IsHilbertSchmidt) (hXρ : X ∘L adjoint X = ρ) :
    X.hilbertSchmidtNorm ^ 2 = 1 := by
  rw [← re_operatorTrace_adjoint_comp_self hX,
    hX.adjoint.operatorTrace_comp_comm hX, hXρ, hρ.re_operatorTrace_eq_one]

/-- Any Hilbert--Schmidt purification `X` of a density operator `ρ` (`X ∘L adjoint X = ρ`) has
unit Hilbert--Schmidt norm `X.hilbertSchmidtNorm = 1`. -/
theorem IsDensityOperator.hilbertSchmidtNorm_eq_one_of_comp_adjoint {ρ X : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hX : X.IsHilbertSchmidt) (hXρ : X ∘L adjoint X = ρ) :
    X.hilbertSchmidtNorm = 1 := by
  nlinarith [hρ.hilbertSchmidtNorm_sq_eq_one_of_comp_adjoint hX hXρ, X.hilbertSchmidtNorm_nonneg]

/-- **Purification trace-distance bound.** For density operators `ρ, σ` and Hilbert--Schmidt
operators `X, Y` with `X ∘L adjoint X = ρ` and `Y ∘L adjoint Y = σ`,
`(1 / 2) * (ρ - σ).nuclearENorm.toReal ≤
Real.sqrt (1 - RCLike.re (adjoint X ∘L Y).operatorTrace ^ 2)`. -/
theorem half_nuclearENorm_sub_le_sqrt_one_sub_sq_re_operatorTrace {ρ σ X Y : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (hX : X.IsHilbertSchmidt) (hY : Y.IsHilbertSchmidt)
    (hXρ : X ∘L adjoint X = ρ) (hYσ : Y ∘L adjoint Y = σ) :
    (1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal ≤
      Real.sqrt (1 - RCLike.re (adjoint X ∘L Y).operatorTrace ^ 2) := by
  have hsplit : ρ - σ =
      ((1 / 2 : ℝ) : 𝕜) • ((X - Y) ∘L adjoint (X + Y) + (X + Y) ∘L adjoint (X - Y)) := by
    rw [← hXρ, ← hYσ]
    ext v
    simp only [sub_apply, smul_apply, add_apply, comp_apply, map_add, map_sub]
    module
  have h1 := (hX.sub hY).nuclearENorm_comp_le_ofReal (hX.add hY).adjoint
  have h2 := (hX.add hY).nuclearENorm_comp_le_ofReal (hX.sub hY).adjoint
  rw [hilbertSchmidtNorm_adjoint] at h1 h2
  have hnuc_le : (ρ - σ).nuclearENorm ≤
      ENNReal.ofReal ((X - Y).hilbertSchmidtNorm * (X + Y).hilbertSchmidtNorm) := by
    rw [hsplit, nuclearENorm_smul, ← ofReal_norm, RCLike.norm_ofReal,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    calc ENNReal.ofReal (1 / 2) *
            ((X - Y) ∘L adjoint (X + Y) + (X + Y) ∘L adjoint (X - Y)).nuclearENorm
        ≤ ENNReal.ofReal (1 / 2) *
            (((X - Y) ∘L adjoint (X + Y)).nuclearENorm +
              ((X + Y) ∘L adjoint (X - Y)).nuclearENorm) := by
          gcongr
          exact nuclearENorm_add_le _ _
      _ ≤ ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal ((X - Y).hilbertSchmidtNorm * (X + Y).hilbertSchmidtNorm) +
              ENNReal.ofReal ((X + Y).hilbertSchmidtNorm * (X - Y).hilbertSchmidtNorm)) := by
          gcongr
      _ = ENNReal.ofReal ((X - Y).hilbertSchmidtNorm * (X + Y).hilbertSchmidtNorm) := by
          rw [mul_comm (X + Y).hilbertSchmidtNorm, ← two_mul,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
          congr 1
          ring
  have hreal_le : (ρ - σ).nuclearENorm.toReal ≤
      (X - Y).hilbertSchmidtNorm * (X + Y).hilbertSchmidtNorm := by
    simpa [ENNReal.toReal_ofReal (mul_nonneg (hilbertSchmidtNorm_nonneg _)
      (hilbertSchmidtNorm_nonneg _))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hnuc_le
  have hXY_tr : (adjoint Y ∘L X).operatorTrace = star (adjoint X ∘L Y).operatorTrace := by
    rw [← operatorTrace_adjoint, adjoint_comp, adjoint_adjoint]
  have hXX_tr : RCLike.re (adjoint X ∘L X).operatorTrace = 1 := by
    rw [hX.adjoint.operatorTrace_comp_comm hX, hXρ, hρ.re_operatorTrace_eq_one]
  have hYY_tr : RCLike.re (adjoint Y ∘L Y).operatorTrace = 1 := by
    rw [hY.adjoint.operatorTrace_comp_comm hY, hYσ, hσ.re_operatorTrace_eq_one]
  have hsub_tr : adjoint (X - Y) ∘L (X - Y) =
      adjoint X ∘L X - adjoint X ∘L Y - adjoint Y ∘L X + adjoint Y ∘L Y := by
    ext v
    simp only [comp_apply, map_sub, sub_apply, add_apply]
    abel
  have hadd_tr : adjoint (X + Y) ∘L (X + Y) =
      adjoint X ∘L X + adjoint X ∘L Y + adjoint Y ∘L X + adjoint Y ∘L Y := by
    ext v
    simp only [comp_apply, map_add, add_apply]
    abel
  have hsub_sq : (X - Y).hilbertSchmidtNorm ^ 2 =
      2 - 2 * RCLike.re (adjoint X ∘L Y).operatorTrace := by
    rw [← re_operatorTrace_adjoint_comp_self (hX.sub hY), hsub_tr]
    have htc1 : (adjoint X ∘L X - adjoint X ∘L Y).operatorTrace =
        (adjoint X ∘L X).operatorTrace - (adjoint X ∘L Y).operatorTrace := by
      have h := operatorTrace_add_of_mem_traceClass
        (Submodule.sub_mem _ (hX.adjoint.comp_mem_traceClass hX)
          (hX.adjoint.comp_mem_traceClass hY))
        (hX.adjoint.comp_mem_traceClass hY)
      simpa only [sub_add_cancel] using eq_sub_of_add_eq h.symm
    have htc2 : (adjoint X ∘L X - adjoint X ∘L Y - adjoint Y ∘L X).operatorTrace =
        (adjoint X ∘L X - adjoint X ∘L Y).operatorTrace - (adjoint Y ∘L X).operatorTrace := by
      have h := operatorTrace_add_of_mem_traceClass
        (Submodule.sub_mem _
          (Submodule.sub_mem _ (hX.adjoint.comp_mem_traceClass hX)
            (hX.adjoint.comp_mem_traceClass hY))
          (hY.adjoint.comp_mem_traceClass hX))
        (hY.adjoint.comp_mem_traceClass hX)
      simpa only [sub_add_cancel] using eq_sub_of_add_eq h.symm
    have htc3 := operatorTrace_add_of_mem_traceClass
      (Submodule.sub_mem _
        (Submodule.sub_mem _ (hX.adjoint.comp_mem_traceClass hX)
          (hX.adjoint.comp_mem_traceClass hY))
        (hY.adjoint.comp_mem_traceClass hX))
      (hY.adjoint.comp_mem_traceClass hY)
    rw [htc3, htc2, htc1, hXY_tr, map_add, map_sub, map_sub, RCLike.star_def, RCLike.conj_re,
      hXX_tr, hYY_tr]
    ring
  have hadd_sq : (X + Y).hilbertSchmidtNorm ^ 2 =
      2 + 2 * RCLike.re (adjoint X ∘L Y).operatorTrace := by
    rw [← re_operatorTrace_adjoint_comp_self (hX.add hY), hadd_tr]
    have htc1 := operatorTrace_add_of_mem_traceClass
      (hX.adjoint.comp_mem_traceClass hX) (hX.adjoint.comp_mem_traceClass hY)
    have htc2 := operatorTrace_add_of_mem_traceClass
      (Submodule.add_mem _ (hX.adjoint.comp_mem_traceClass hX)
        (hX.adjoint.comp_mem_traceClass hY))
      (hY.adjoint.comp_mem_traceClass hX)
    have htc3 := operatorTrace_add_of_mem_traceClass
      (Submodule.add_mem _
        (Submodule.add_mem _ (hX.adjoint.comp_mem_traceClass hX)
          (hX.adjoint.comp_mem_traceClass hY))
        (hY.adjoint.comp_mem_traceClass hX))
      (hY.adjoint.comp_mem_traceClass hY)
    rw [htc3, htc2, htc1, hXY_tr, map_add, map_add, map_add, RCLike.star_def, RCLike.conj_re,
      hXX_tr, hYY_tr]
    ring
  have hsq_le : ((1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal) ^ 2 ≤
      1 - RCLike.re (adjoint X ∘L Y).operatorTrace ^ 2 := by
    have hmul_sq : ((1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal) ^ 2 ≤
        (1 / 4 : ℝ) * ((X - Y).hilbertSchmidtNorm ^ 2 * (X + Y).hilbertSchmidtNorm ^ 2) := by
      have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal_le 2
      rw [mul_pow] at h1 ⊢
      linarith
    rw [hsub_sq, hadd_sq] at hmul_sq
    linarith
  calc (1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal
      = Real.sqrt (((1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (by positivity) ENNReal.toReal_nonneg)).symm
    _ ≤ Real.sqrt (1 - RCLike.re (adjoint X ∘L Y).operatorTrace ^ 2) :=
        Real.sqrt_le_sqrt hsq_le

private lemma norm_polarFactor_le_one (T : H →L[𝕜] H) : ‖T.polarFactor‖ ≤ 1 := by
  refine opNorm_le_bound T.polarFactor zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hv : v = T.kerᗮ.starProjection v + T.ker.starProjection v := by
    rw [add_comm]
    exact (T.ker.starProjection_add_starProjection_orthogonal v).symm
  have hker : T.polarFactor (T.ker.starProjection v) = 0 :=
    T.polarFactor_apply_of_mem_ker (T.ker.starProjection_apply_mem v)
  calc ‖T.polarFactor v‖
      = ‖T.polarFactor (T.kerᗮ.starProjection v + T.ker.starProjection v)‖ := by rw [← hv]
    _ = ‖T.polarFactor (T.kerᗮ.starProjection v)‖ := by rw [map_add, hker, add_zero]
    _ = ‖T.kerᗮ.starProjection v‖ := T.norm_polarFactor_apply (T.kerᗮ.starProjection_apply_mem v)
    _ = ‖T.kerᗮ.orthogonalProjectionOnto v‖ := by
        rw [← Submodule.coe_orthogonalProjectionOnto_apply]
        rfl
    _ ≤ ‖v‖ := T.kerᗮ.norm_orthogonalProjectionOnto_apply_le v

/-- **Purification fidelity upper bound.** If `X, Y : H →L[𝕜] H` satisfy `X ∘L adjoint X = ρ` and
`Y ∘L adjoint Y = σ` for density operators `ρ, σ`, then
`|RCLike.re (adjoint X ∘L Y).operatorTrace| ≤ quantumFidelity ρ σ`. -/
theorem abs_re_operatorTrace_adjoint_comp_le_quantumFidelity {ρ σ X Y : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (hXρ : X ∘L adjoint X = ρ) (hYσ : Y ∘L adjoint Y = σ) :
    |RCLike.re (adjoint X ∘L Y).operatorTrace| ≤ quantumFidelity ρ σ := by
  have hmodX : ρ.posSqrt = (adjoint X).modulus :=
    eq_modulus_iff.mpr ⟨nonneg_iff_isPositive.mp (posSqrt_nonneg ρ), by
      rw [posSqrt_comp_posSqrt hρ.nonneg, adjoint_adjoint, hXρ]⟩
  have hmodY : σ.posSqrt = (adjoint Y).modulus :=
    eq_modulus_iff.mpr ⟨nonneg_iff_isPositive.mp (posSqrt_nonneg σ), by
      rw [posSqrt_comp_posSqrt hσ.nonneg, adjoint_adjoint, hYσ]⟩
  let V₁ : H →L[𝕜] H := (adjoint X).polarFactor
  let V₂ : H →L[𝕜] H := (adjoint Y).polarFactor
  have hV₁_eq : V₁ ∘L ρ.posSqrt = adjoint X := by
    rw [hmodX]
    exact (adjoint X).polarFactor_comp_modulus
  have hV₂_eq : V₂ ∘L σ.posSqrt = adjoint Y := by
    rw [hmodY]
    exact (adjoint Y).polarFactor_comp_modulus
  have hY_eq : Y = σ.posSqrt ∘L adjoint V₂ := by
    have hadj := congrArg ContinuousLinearMap.adjoint hV₂_eq
    simpa only [adjoint_comp, adjoint_posSqrt, adjoint_adjoint] using hadj.symm
  have hcomp_eq : adjoint X ∘L Y = V₁ ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L adjoint V₂ := by
    rw [← hV₁_eq, hY_eq]
    ext v
    simp
  have hV₁_e : ‖V₁‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (norm_polarFactor_le_one (adjoint X))
  have hV₂_e : ‖adjoint V₂‖ₑ ≤ 1 := by
    rw [← ofReal_norm, adjoint.norm_map]
    exact ENNReal.ofReal_le_one.mpr (norm_polarFactor_le_one (adjoint Y))
  have hK_lt : (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm < ∞ :=
    hρ.isHilbertSchmidt_posSqrt.nuclearENorm_comp_lt_top hσ.isHilbertSchmidt_posSqrt
  have hnuc_le : (adjoint X ∘L Y).nuclearENorm ≤ (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm := by
    rw [hcomp_eq]
    calc (V₁ ∘L (ρ.posSqrt ∘L σ.posSqrt) ∘L adjoint V₂).nuclearENorm
        ≤ ‖V₁‖ₑ * (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm * ‖adjoint V₂‖ₑ :=
          nuclearENorm_comp_comp_le _ _ _
      _ ≤ 1 * (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm * 1 := by gcongr
      _ = (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm := by simp
  have hXY_tc : adjoint X ∘L Y ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact hnuc_le.trans_lt hK_lt
  calc |RCLike.re (adjoint X ∘L Y).operatorTrace|
      ≤ ‖(adjoint X ∘L Y).operatorTrace‖ := RCLike.abs_re_le_norm _
    _ ≤ (adjoint X ∘L Y).nuclearENorm.toReal := norm_operatorTrace_le_nuclearENorm hXY_tc
    _ ≤ (ρ.posSqrt ∘L σ.posSqrt).nuclearENorm.toReal := ENNReal.toReal_mono hK_lt.ne hnuc_le

private noncomputable def combineOrthogonalIsometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K L : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (φ₀ : K ≃ₗᵢ[𝕜] L) (φ₁ : Kᗮ ≃ₗᵢ[𝕜] Lᗮ) : E ≃ₗᵢ[𝕜] E where
  toFun x := (φ₀ (K.orthogonalProjectionOnto x) : E) + (φ₁ (Kᗮ.orthogonalProjectionOnto x) : E)
  invFun y := (φ₀.symm (L.orthogonalProjectionOnto y) : E) +
    (φ₁.symm (Lᗮ.orthogonalProjectionOnto y) : E)
  map_add' x y := by
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' c x := by
    simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add]
  left_inv x := by
    let u : K := K.orthogonalProjectionOnto x
    let w : Kᗮ := Kᗮ.orthogonalProjectionOnto x
    have hp1 : L.orthogonalProjectionOnto ((φ₀ u : E) + (φ₁ w : E)) = φ₀ u := by
      rw [map_add, L.orthogonalProjectionOnto_mem_subspace_eq_self (φ₀ u),
        L.orthogonalProjectionOnto_apply_of_mem_orthogonal (φ₁ w).property, add_zero]
    have hp2 : Lᗮ.orthogonalProjectionOnto ((φ₀ u : E) + (φ₁ w : E)) = φ₁ w := by
      rw [map_add, Lᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (L.le_orthogonal_orthogonal (φ₀ u).property), zero_add,
        Lᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (φ₁ w)]
    change (φ₀.symm (L.orthogonalProjectionOnto ((φ₀ u : E) + (φ₁ w : E))) : E) +
      (φ₁.symm (Lᗮ.orthogonalProjectionOnto ((φ₀ u : E) + (φ₁ w : E))) : E) = x
    rw [hp1, hp2, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    dsimp [u, w]
    exact K.starProjection_add_starProjection_orthogonal x
  right_inv y := by
    let u : L := L.orthogonalProjectionOnto y
    let w : Lᗮ := Lᗮ.orthogonalProjectionOnto y
    have hp1 : K.orthogonalProjectionOnto ((φ₀.symm u : E) + (φ₁.symm w : E)) = φ₀.symm u := by
      rw [map_add, K.orthogonalProjectionOnto_mem_subspace_eq_self (φ₀.symm u),
        K.orthogonalProjectionOnto_apply_of_mem_orthogonal (φ₁.symm w).property, add_zero]
    have hp2 : Kᗮ.orthogonalProjectionOnto ((φ₀.symm u : E) + (φ₁.symm w : E)) = φ₁.symm w := by
      rw [map_add, Kᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (K.le_orthogonal_orthogonal (φ₀.symm u).property), zero_add,
        Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (φ₁.symm w)]
    change (φ₀ (K.orthogonalProjectionOnto ((φ₀.symm u : E) + (φ₁.symm w : E))) : E) +
      (φ₁ (Kᗮ.orthogonalProjectionOnto ((φ₀.symm u : E) + (φ₁.symm w : E))) : E) = y
    rw [hp1, hp2, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    dsimp [u, w]
    exact L.starProjection_add_starProjection_orthogonal y
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    let u : K := K.orthogonalProjectionOnto x
    let w : Kᗮ := Kᗮ.orthogonalProjectionOnto x
    have horth1 : ⟪(φ₀ u : E), (φ₁ w : E)⟫_𝕜 = 0 :=
      (L.mem_orthogonal (φ₁ w : E)).mp (φ₁ w).property (φ₀ u : E) (φ₀ u).property
    have horth2 : ⟪(u : E), (w : E)⟫_𝕜 = 0 :=
      (K.mem_orthogonal (w : E)).mp w.property (u : E) u.property
    have hx_split : x = (u : E) + (w : E) := by
      dsimp [u, w]
      exact (K.starProjection_add_starProjection_orthogonal x).symm
    have hφ₀_norm : ‖(φ₀ u : E)‖ = ‖(u : E)‖ := φ₀.norm_map u
    have hφ₁_norm : ‖(φ₁ w : E)‖ = ‖(w : E)‖ := φ₁.norm_map w
    change ‖(φ₀ u : E) + (φ₁ w : E)‖ ^ 2 = ‖x‖ ^ 2
    conv_rhs => rw [hx_split]
    rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth1,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2, hφ₀_norm, hφ₁_norm]

private lemma combineOrthogonalIsometry_apply_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K L : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (φ₀ : K ≃ₗᵢ[𝕜] L) (φ₁ : Kᗮ ≃ₗᵢ[𝕜] Lᗮ) (u : K) :
    combineOrthogonalIsometry K L φ₀ φ₁ (u : E) = (φ₀ u : E) := by
  change (φ₀ (K.orthogonalProjectionOnto (u : E)) : E) +
    (φ₁ (Kᗮ.orthogonalProjectionOnto (u : E)) : E) = (φ₀ u : E)
  rw [K.orthogonalProjectionOnto_mem_subspace_eq_self u,
    Kᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (K.le_orthogonal_orthogonal u.property),
    map_zero, Submodule.coe_zero, add_zero]

omit [CompleteSpace H] in
private theorem exists_unitary_map_finset {ι : Type*} {u e : ι → H}
    (hu : Orthonormal 𝕜 u) (he : Orthonormal 𝕜 e) (F : Finset ι) :
    ∃ W : H ≃ₗᵢ[𝕜] H, ∀ r ∈ F, W (u r) = e r := by
  classical
  let V : Submodule 𝕜 H := Submodule.span 𝕜 ((u '' (F : Set ι)) ∪ (e '' (F : Set ι)))
  have : FiniteDimensional 𝕜 V :=
    FiniteDimensional.span_of_finite 𝕜 ((F.finite_toSet.image u).union (F.finite_toSet.image e))
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let uV : F → V :=
      fun r ↦ ⟨u r.val, Submodule.subset_span (Set.mem_union_left _ ⟨r.val, r.property, rfl⟩)⟩
  let eV : F → V :=
      fun r ↦ ⟨e r.val, Submodule.subset_span (Set.mem_union_right _ ⟨r.val, r.property, rfl⟩)⟩
  let U_sub : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range uV)
  let E_sub : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range eV)
  let uU : F → U_sub := fun r ↦ ⟨uV r, Submodule.subset_span ⟨r, rfl⟩⟩
  let eE : F → E_sub := fun r ↦ ⟨eV r, Submodule.subset_span ⟨r, rfl⟩⟩
  have huU : Orthonormal 𝕜 uU := by
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hne ↦ ?_⟩
    · change ‖u r.val‖ = 1
      exact hu.1 r.val
    · change ⟪u r₁.val, u r₂.val⟫_𝕜 = 0
      exact hu.2 fun h ↦ hne (Subtype.ext h)
  have heE : Orthonormal 𝕜 eE := by
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hne ↦ ?_⟩
    · change ‖e r.val‖ = 1
      exact he.1 r.val
    · change ⟪e r₁.val, e r₂.val⟫_𝕜 = 0
      exact he.2 fun h ↦ hne (Subtype.ext h)
  have hspanU : ⊤ ≤ Submodule.span 𝕜 (Set.range uU) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.map U_sub.subtype (Submodule.span 𝕜 (Set.range uU)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hx
    rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  have hspanE : ⊤ ≤ Submodule.span 𝕜 (Set.range eE) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.map E_sub.subtype (Submodule.span 𝕜 (Set.range eE)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hx
    rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  let bU : OrthonormalBasis F 𝕜 U_sub := OrthonormalBasis.mk huU hspanU
  let bE : OrthonormalBasis F 𝕜 E_sub := OrthonormalBasis.mk heE hspanE
  let φ₀ : U_sub ≃ₗᵢ[𝕜] E_sub := bU.repr.trans bE.repr.symm
  have hφ₀_map : ∀ r : F, φ₀ (uU r) = eE r := fun r ↦ by
    have hbUr : bU r = uU r := congrFun (OrthonormalBasis.coe_mk huU hspanU) r
    have hbEr : bE r = eE r := congrFun (OrthonormalBasis.coe_mk heE hspanE) r
    calc φ₀ (uU r) = φ₀ (bU r) := by rw [hbUr]
      _ = bE.repr.symm (bU.repr (bU r)) := rfl
      _ = bE.repr.symm (EuclideanSpace.single r 1) := by rw [bU.repr_self]
      _ = bE r := bE.repr_symm_single r
      _ = eE r := hbEr
  have hfin_U : Module.finrank 𝕜 U_sub = Fintype.card F := Module.finrank_eq_card_basis bU.toBasis
  have hfin_E : Module.finrank 𝕜 E_sub = Fintype.card F := Module.finrank_eq_card_basis bE.toBasis
  have hfin_perp : Module.finrank 𝕜 U_subᗮ = Module.finrank 𝕜 E_subᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal U_sub
    have h2 := Submodule.finrank_add_finrank_orthogonal E_sub
    omega
  let φ_perp : U_subᗮ ≃ₗᵢ[𝕜] E_subᗮ :=
    (stdOrthonormalBasis 𝕜 U_subᗮ).repr.trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (finCongr hfin_perp)).trans
        (stdOrthonormalBasis 𝕜 E_subᗮ).repr.symm)
  let φ : V ≃ₗᵢ[𝕜] V := combineOrthogonalIsometry U_sub E_sub φ₀ φ_perp
  let W : H ≃ₗᵢ[𝕜] H := combineOrthogonalIsometry V V φ (LinearIsometryEquiv.refl 𝕜 Vᗮ)
  refine ⟨W, fun r hr ↦ ?_⟩
  let rv : F := ⟨r, hr⟩
  have h1 : W (u r) = (φ (uV rv) : H) :=
    combineOrthogonalIsometry_apply_coe V V φ (LinearIsometryEquiv.refl 𝕜 Vᗮ) (uV rv)
  have h2 : φ (uV rv) = (φ₀ (uU rv) : V) :=
    combineOrthogonalIsometry_apply_coe U_sub E_sub φ₀ φ_perp (uU rv)
  rw [h1, h2, hφ₀_map rv]

/-- **Fuchs--van de Graaf trace-distance upper bound.** For any density operators `ρ, σ`,
`(1 / 2) * (ρ - σ).nuclearENorm.toReal ≤ Real.sqrt (1 - squaredQuantumFidelity ρ σ)`. -/
theorem half_nuclearENorm_sub_le_sqrt_one_sub_squaredQuantumFidelity {ρ σ : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal ≤
      Real.sqrt (1 - squaredQuantumFidelity ρ σ) := by
  classical
  rcases eq_or_lt_of_le (quantumFidelity_nonneg ρ σ) with hq0 | hq_pos
  · have hq0' : quantumFidelity ρ σ = 0 := hq0.symm
    rw [squaredQuantumFidelity_def, hq0']
    norm_num
    have hnuc : (ρ - σ).nuclearENorm ≤ 2 := by
      calc (ρ - σ).nuclearENorm = (ρ + (-1 : 𝕜) • σ).nuclearENorm := by
            congr 1; ext x; simp [sub_eq_add_neg]
        _ ≤ ρ.nuclearENorm + ((-1 : 𝕜) • σ).nuclearENorm := nuclearENorm_add_le _ _
        _ = 1 + 1 := by
            rw [hρ.nuclearENorm_eq_one, nuclearENorm_smul, ← ofReal_norm, norm_neg, norm_one,
              ENNReal.ofReal_one, one_mul, hσ.nuclearENorm_eq_one]
        _ = 2 := by norm_num
    have htoReal : (ρ - σ).nuclearENorm.toReal ≤ 2 := by
      simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hnuc
    linarith
  let K : H →L[𝕜] H := ρ.posSqrt ∘L σ.posSqrt
  have hK_lt : K.nuclearENorm < ∞ :=
    hρ.isHilbertSchmidt_posSqrt.nuclearENorm_comp_lt_top hσ.isHilbertSchmidt_posSqrt
  have hK_fin : K.nuclearENorm ≠ ∞ := hK_lt.ne
  have hK_comp : IsCompactOperator K := K.isCompactOperator_of_nuclearENorm_ne_top hK_fin
  obtain ⟨ι, e, u, s, _, he, hu, hs_pos, hs_null, hsum, hsing⟩ :=
    hK_comp.exists_orthonormal_hasSum_rankOne
  have hs₀ (i : ι) : 0 ≤ s i := (hs_pos i).le
  have hs_sum : Summable s :=
    (TauCeti.summable_decreasingRearrangement_iff hs₀ hs_null).1 <| by
      simpa only [hsing] using NNReal.summable_coe.2 ((K.nuclearENorm_ne_top_iff_summable).1 hK_fin)
  have htsum_s : (∑' i, s i) = quantumFidelity ρ σ := by
    rw [quantumFidelity_def, ← TauCeti.tsum_decreasingRearrangement hs₀ hs_null]
    simp_rw [← hsing]
    rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    rfl
  have hu_inj : Function.Injective u := hu.linearIndependent.injective
  have hrange : Orthonormal 𝕜 ((↑) : Set.range u → H) :=
    (orthonormal_subtype_range hu_inj).mpr hu
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun r ↦ ⟨u r, hB_sub ⟨r, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hu_inj (congrArg Subtype.val h)
  have hb_emb (r : ι) : b (emb r) = u r := by rw [hb_coe]
  have hstep : ∀ F : Finset ι, 0 ≤ 2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ →
      (1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal ≤
        Real.sqrt (1 - (2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ) ^ 2) := fun F hnn ↦ by
    obtain ⟨W, hW⟩ := exists_unitary_map_finset hu he F
    let WL : H →L[𝕜] H := (W : H →L[𝕜] H)
    let X : H →L[𝕜] H := ρ.posSqrt
    let Y : H →L[𝕜] H := σ.posSqrt ∘L WL
    have hX_hs : X.IsHilbertSchmidt := hρ.isHilbertSchmidt_posSqrt
    have hY_hs : Y.IsHilbertSchmidt := hσ.isHilbertSchmidt_posSqrt.comp_right WL
    have hXρ : X ∘L adjoint X = ρ := by
      rw [adjoint_posSqrt, posSqrt_comp_posSqrt hρ.nonneg]
    have hYσ : Y ∘L adjoint Y = σ := by
      have hWW : WL ∘L adjoint WL = ContinuousLinearMap.id 𝕜 H := by
        ext x
        simp [WL, LinearIsometryEquiv.adjoint_eq_symm]
      calc (σ.posSqrt ∘L WL) ∘L adjoint (σ.posSqrt ∘L WL)
          = σ.posSqrt ∘L (WL ∘L adjoint WL) ∘L σ.posSqrt := by
            rw [adjoint_comp, adjoint_posSqrt]
            ext x; simp
        _ = σ.posSqrt ∘L σ.posSqrt := by rw [hWW, id_comp]
        _ = σ := posSqrt_comp_posSqrt hσ.nonneg
    have hXY_eq : adjoint X ∘L Y = K ∘L WL := by
      simp only [X, Y, K, adjoint_posSqrt]
      ext x; simp
    have hXY_tc : adjoint X ∘L Y ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      hX_hs.adjoint.comp_mem_traceClass hY_hs
    have hdiag_emb (r : ι) :
        RCLike.re ⟪b (emb r), (adjoint X ∘L Y) (b (emb r))⟫_𝕜 =
          s r * RCLike.re ⟪e r, W (u r)⟫_𝕜 := by
      rw [hb_emb r, hXY_eq, comp_apply]
      have h1 := (hsum.mapL (ContinuousLinearMap.apply 𝕜 H (W (u r)))).mapL (innerSL 𝕜 (u r))
      have h2 : HasSum (fun r' : ι ↦ if r' = r then (s r : 𝕜) * ⟪e r, W (u r)⟫_𝕜 else 0)
          ((s r : 𝕜) * ⟪e r, W (u r)⟫_𝕜) := by
        simpa [eq_comm] using hasSum_ite_eq r ((s r : 𝕜) * ⟪e r, W (u r)⟫_𝕜)
      have h3 : HasSum (fun r' : ι ↦ if r' = r then (s r : 𝕜) * ⟪e r, W (u r)⟫_𝕜 else 0)
          ⟪u r, K (WL (u r))⟫_𝕜 := by
        refine h1.congr_fun fun r' ↦ ?_
        change (if r' = r then (s r : 𝕜) * ⟪e r, W (u r)⟫_𝕜 else 0) =
          ⟪u r, ((s r' : 𝕜) • rankOne 𝕜 (u r') (e r')) (W (u r))⟫_𝕜
        rw [smul_apply, rankOne_apply, inner_smul_right, inner_smul_right]
        by_cases hrr' : r' = r
        · subst hrr'
          simp [hu.1 r']
        · simp [hrr', hu.2 (Ne.symm hrr')]
      rw [h3.unique h2, RCLike.re_ofReal_mul]
    have hsupp : Function.support (fun β : B ↦ RCLike.re ⟪b β, (adjoint X ∘L Y) (b β)⟫_𝕜) ⊆
        Set.range emb := by
      intro β hβ
      rw [Function.mem_support] at hβ
      by_contra hnot
      have hzero : HasSum (fun _ : ι ↦ (0 : 𝕜)) ⟪b β, K (WL (b β))⟫_𝕜 := by
        refine ((hsum.mapL (ContinuousLinearMap.apply 𝕜 H (WL (b β)))).mapL
          (innerSL 𝕜 (b β))).congr_fun fun r ↦ ?_
        have hne : emb r ≠ β := fun h ↦ hnot ⟨r, h⟩
        have horth : ⟪b β, u r⟫_𝕜 = 0 := by
          rw [← hb_emb r]
          exact b.orthonormal.2 hne.symm
        simp [rankOne_apply, horth]
      rw [hXY_eq, comp_apply, hzero.unique hasSum_zero, map_zero] at hβ
      exact hβ rfl
    let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
    have htr_re :
        RCLike.re (adjoint X ∘L Y).operatorTrace =
          ∑' r : ι, s r * RCLike.re ⟪e r, W (u r)⟫_𝕜 := by
      rw [← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hXY_tc b,
        ← tsum_subtype_eq_of_support_subset hsupp, ← e_range.tsum_eq]
      exact tsum_congr hdiag_emb
    have hterm_ge (r : ι) :
        (if r ∈ F then s r else -s r) ≤ s r * RCLike.re ⟪e r, W (u r)⟫_𝕜 := by
      split_ifs with hr
      · rw [hW r hr, inner_self_eq_norm_sq_to_K, he.1 r]
        simp
      · have habs : |RCLike.re ⟪e r, W (u r)⟫_𝕜| ≤ 1 := by
          calc |RCLike.re ⟪e r, W (u r)⟫_𝕜|
              ≤ ‖⟪e r, W (u r)⟫_𝕜‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖e r‖ * ‖W (u r)‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [he.1 r, W.norm_map, hu.1 r, mul_one]
        have hge : -1 ≤ RCLike.re ⟪e r, W (u r)⟫_𝕜 := (abs_le.mp habs).1
        nlinarith [hs₀ r]
    have hsum_ite : Summable fun r : ι ↦ if r ∈ F then s r else -s r := by
      have heq : (fun r : ι ↦ if r ∈ F then s r else -s r) =
          fun r : ι ↦ (if r ∈ F then 2 * s r else 0) - s r := by
        ext r
        by_cases hr : r ∈ F <;> simp [hr]
        ring
      rw [heq]
      exact (summable_of_ne_finset_zero (s := F) fun r hr ↦ by simp [hr]).sub hs_sum
    have hsum_rhs : Summable fun r : ι ↦ s r * RCLike.re ⟪e r, W (u r)⟫_𝕜 :=
      ((summable_re_inner_of_mem_traceClass hXY_tc b).comp_injective hemb_inj).congr hdiag_emb
    have htsum_ite : (∑' r : ι, if r ∈ F then s r else -s r) =
        2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ := by
      have heq : (fun r : ι ↦ if r ∈ F then s r else -s r) =
          fun r : ι ↦ (if r ∈ F then 2 * s r else 0) - s r := by
        ext r
        by_cases hr : r ∈ F <;> simp [hr]
        ring
      rw [heq, (summable_of_ne_finset_zero (s := F) fun r hr ↦ by simp [hr]).tsum_sub hs_sum,
        tsum_eq_sum (s := F) fun r hr ↦ by simp [hr]]
      simp [Finset.mul_sum, htsum_s]
    have htr_ge : 2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ ≤
        RCLike.re (adjoint X ∘L Y).operatorTrace := by
      rw [htr_re, ← htsum_ite]
      exact hsum_ite.tsum_le_tsum hterm_ge hsum_rhs
    have hbound := half_nuclearENorm_sub_le_sqrt_one_sub_sq_re_operatorTrace
      hρ hσ hX_hs hY_hs hXρ hYσ
    have hsq_le : (2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ) ^ 2 ≤
        RCLike.re (adjoint X ∘L Y).operatorTrace ^ 2 :=
      pow_le_pow_left₀ hnn htr_ge 2
    exact hbound.trans (Real.sqrt_le_sqrt (by linarith))
  have hsum_tend : Tendsto (fun F : Finset ι ↦ ∑ r ∈ F, s r) atTop (𝓝 (quantumFidelity ρ σ)) :=
    htsum_s ▸ hs_sum.hasSum
  have hev_nn : ∀ᶠ F : Finset ι in atTop, 0 ≤ 2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ := by
    have ht : Tendsto (fun F : Finset ι ↦ 2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ)
        atTop (𝓝 (2 * quantumFidelity ρ σ - quantumFidelity ρ σ)) :=
      (tendsto_const_nhds.mul hsum_tend).sub tendsto_const_nhds
    have hlim_pos : 0 < 2 * quantumFidelity ρ σ - quantumFidelity ρ σ := by linarith
    exact (ht.eventually (lt_mem_nhds hlim_pos)).mono fun _ h ↦ h.le
  have hlim : Tendsto (fun F : Finset ι ↦
      Real.sqrt (1 - (2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ) ^ 2))
      atTop (𝓝 (Real.sqrt (1 - (2 * quantumFidelity ρ σ - quantumFidelity ρ σ) ^ 2))) := by
    have hcont : Continuous fun x : ℝ ↦ Real.sqrt (1 - (2 * x - quantumFidelity ρ σ) ^ 2) := by
      fun_prop
    exact (hcont.tendsto _).comp hsum_tend
  have hlim' : Tendsto (fun F : Finset ι ↦
      Real.sqrt (1 - (2 * (∑ r ∈ F, s r) - quantumFidelity ρ σ) ^ 2))
      atTop (𝓝 (Real.sqrt (1 - squaredQuantumFidelity ρ σ))) := by
    simpa [squaredQuantumFidelity_def, two_mul] using hlim
  exact ge_of_tendsto hlim' (hev_nn.mono hstep)

/-- **Fuchs--van de Graaf squared-fidelity upper bound.** For any density operators `ρ, σ`,
`squaredQuantumFidelity ρ σ ≤ 1 - ((1 / 2) * (ρ - σ).nuclearENorm.toReal) ^ 2`. -/
theorem squaredQuantumFidelity_le_one_sub_sq_half_nuclearENorm {ρ σ : H →L[𝕜] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    squaredQuantumFidelity ρ σ ≤ 1 - ((1 / 2 : ℝ) * (ρ - σ).nuclearENorm.toReal) ^ 2 := by
  have h := half_nuclearENorm_sub_le_sqrt_one_sub_squaredQuantumFidelity hρ hσ
  have hsq1 : 0 ≤ 1 - squaredQuantumFidelity ρ σ :=
    sub_nonneg.mpr (squaredQuantumFidelity_le_one hρ hσ)
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) ENNReal.toReal_nonneg) h 2
  rw [Real.sq_sqrt hsq1] at hpow
  linarith

end FuchsVanDeGraaf

/-! ### 3. Two-Dimensional Pure and Mixed Fidelity Witnesses -/

section Witnesses

private theorem nuclearENorm_toReal_eq_tsum_norm_of_pairwise_inner_eq_zero
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {ι : Type*} {T : H →L[𝕜] H} (hT : T.nuclearENorm ≠ ∞)
    (b : HilbertBasis ι 𝕜 H) (hpair : Pairwise fun i j : ι ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) :
    T.nuclearENorm.toReal = ∑' i : ι, ‖T (b i)‖ := by
  have hcomp : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hT
  have hnull : Tendsto (fun i : ι ↦ ‖T (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hcomp
  have hsing_coe (n : ℕ) :
      (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement (fun i : ι ↦ ‖T (b i)‖) n :=
    b.singularValue_eq_decreasingRearrangement hpair n
  rw [← TauCeti.tsum_decreasingRearrangement (fun _ ↦ norm_nonneg _) hnull]
  simp_rw [← hsing_coe]
  rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
  rfl

private lemma inner_linComb2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e₀ e₁ : E} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0)
    (a₁ b₁ a₂ b₂ : ℂ) :
    ⟪a₁ • e₀ + b₁ • e₁, a₂ • e₀ + b₂ • e₁⟫_ℂ = star a₁ * a₂ + star b₁ * b₂ := by
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hn0 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h0]; simp
  have hn1 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, hn0, hn1, h01, h10]
  simp only [RCLike.star_def, mul_one, mul_zero, add_zero, zero_add]

private lemma norm_realLinComb2_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e₀ e₁ : E} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(a : ℂ) • e₀ + (b : ℂ) • e₁‖ = 1 := by
  have hc : ⟪(a : ℂ) • e₀ + (b : ℂ) • e₁, (a : ℂ) • e₀ + (b : ℂ) • e₁⟫_ℂ = 1 := by
    rw [inner_linComb2 h0 h1 h01]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    exact_mod_cast (by linarith [sq a, sq b] : a * a + b * b = 1)
  rw [inner_self_eq_norm_sq_to_K] at hc
  have hsq : ‖(a : ℂ) • e₀ + (b : ℂ) • e₁‖ ^ 2 = 1 :=
    Complex.ofReal_injective (by simpa using hc)
  nlinarith [norm_nonneg ((a : ℂ) • e₀ + (b : ℂ) • e₁)]

/-- **Two-dimensional pure and mixed fidelity witnesses.** On `EuclideanSpace ℂ (Fin 2)` with
standard basis vectors `e₀ = EuclideanSpace.single 0 1`, `e₁ = EuclideanSpace.single 1 1`, and
`ψ θ = (Real.cos θ : ℂ) • e₀ + (Real.sin θ : ℂ) • e₁`:
1. The pure states `ρ = rankOne ℂ e₀ e₀` and `σ θ = rankOne ℂ (ψ θ) (ψ θ)` are density operators
   with `quantumFidelity ρ (σ θ) = |Real.cos θ|`,
   `(1 / 2) * (ρ - σ θ).nuclearENorm.toReal = |Real.sin θ|`, attaining equality in the
   Fuchs--van de Graaf inequality `(1 / 2) * ‖ρ - σ θ‖₁ = √(1 - F_sq(ρ, σ θ))`.
2. Against the maximally mixed state `halfId = ((1 / 2 : ℝ) : ℂ) • id`, `ρ` satisfies
   `quantumFidelity ρ halfId = 1 / Real.sqrt 2` and
   `(1 / 2) * (ρ - halfId).nuclearENorm.toReal = 1 / 2`,
   giving strict inequality `(1 / 2) * ‖ρ - halfId‖₁ < √(1 - F_sq(ρ, halfId))`. -/
private theorem exists_quantumFidelity_witnesses :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let ψ : ℝ → EuclideanSpace ℂ (Fin 2) :=
      fun θ ↦ (Real.cos θ : ℂ) • e₀ + (Real.sin θ : ℂ) • e₁
    let ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e₀ e₀
    let σ : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun θ ↦ rankOne ℂ (ψ θ) (ψ θ)
    let halfId : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
    IsDensityOperator ρ ∧
      (∀ θ : ℝ,
        IsDensityOperator (σ θ) ∧
        quantumFidelity ρ (σ θ) = |Real.cos θ| ∧
        (1 / 2 : ℝ) * (ρ - σ θ).nuclearENorm.toReal = |Real.sin θ| ∧
        (1 / 2 : ℝ) * (ρ - σ θ).nuclearENorm.toReal =
          Real.sqrt (1 - squaredQuantumFidelity ρ (σ θ))) ∧
      IsDensityOperator halfId ∧
      quantumFidelity ρ halfId = 1 / Real.sqrt 2 ∧
      (1 / 2 : ℝ) * (ρ - halfId).nuclearENorm.toReal = 1 / 2 ∧
      (1 / 2 : ℝ) * (ρ - halfId).nuclearENorm.toReal <
        Real.sqrt (1 - squaredQuantumFidelity ρ halfId) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let ψ : ℝ → EuclideanSpace ℂ (Fin 2) :=
    fun θ ↦ (Real.cos θ : ℂ) • e₀ + (Real.sin θ : ℂ) • e₁
  let ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e₀ e₀
  let σ : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun θ ↦ rankOne ℂ (ψ θ) (ψ θ)
  let halfId : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₀, e₁]
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, he₀₁, map_zero]
  have he₀_lin : e₀ = (1 : ℂ) • e₀ + (0 : ℂ) • e₁ := by simp
  have hρ_dens : IsDensityOperator ρ := isDensityOperator_rankOne he₀_norm
  have hψ_norm : ∀ θ : ℝ, ‖ψ θ‖ = 1 := fun θ ↦
    norm_realLinComb2_eq_one he₀_norm he₁_norm he₀₁ (Real.cos_sq_add_sin_sq θ)
  have hpure : ∀ θ : ℝ,
      IsDensityOperator (σ θ) ∧
      quantumFidelity ρ (σ θ) = |Real.cos θ| ∧
      (1 / 2 : ℝ) * (ρ - σ θ).nuclearENorm.toReal = |Real.sin θ| ∧
      (1 / 2 : ℝ) * (ρ - σ θ).nuclearENorm.toReal =
        Real.sqrt (1 - squaredQuantumFidelity ρ (σ θ)) := fun θ ↦ by
    have hσ_dens : IsDensityOperator (σ θ) := isDensityOperator_rankOne (hψ_norm θ)
    have hfid : quantumFidelity ρ (σ θ) = |Real.cos θ| := by
      rw [quantumFidelity_rankOne_eq_norm_inner he₀_norm (hψ_norm θ)]
      have hip : ⟪e₀, ψ θ⟫_ℂ = (Real.cos θ : ℂ) := by
        rw [he₀_lin, inner_linComb2 he₀_norm he₁_norm he₀₁]
        simp
      rw [hip, Complex.norm_real, Real.norm_eq_abs]
    let c : ℝ := Real.cos θ
    let s : ℝ := Real.sin θ
    let sgn : ℝ := if 0 ≤ s then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by
      dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_s : sgn * s = |s| := by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    have h_abs_sgn : |s| * sgn = s := by
      rw [← hsgn_s, mul_comm sgn s, mul_assoc, ← sq, hsgn_sq, mul_one]
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    let N : ℝ := Real.sqrt (2 * (1 + |s|))
    have hN_pos : 0 < N := Real.sqrt_pos.mpr (by positivity)
    have hN_sq : N ^ 2 = 2 * (1 + |s|) := Real.sq_sqrt (by positivity)
    let a₀ : ℝ := N⁻¹ * (1 + |s|)
    let b₀ : ℝ := -(N⁻¹ * (sgn * c))
    let a₁ : ℝ := N⁻¹ * (sgn * c)
    let b₁ : ℝ := N⁻¹ * (1 + |s|)
    let u₀ : EuclideanSpace ℂ (Fin 2) := (a₀ : ℂ) • e₀ + (b₀ : ℂ) • e₁
    let u₁ : EuclideanSpace ℂ (Fin 2) := (a₁ : ℂ) • e₀ + (b₁ : ℂ) • e₁
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![u₀, u₁]
    have hnorm_id : (N⁻¹ * (1 + |s|)) ^ 2 + (N⁻¹ * (sgn * c)) ^ 2 = 1 := by
      have hid : (1 + |s|) ^ 2 + (sgn * c) ^ 2 = 2 * (1 + |s|) := by
        have : (sgn * c) ^ 2 = sgn ^ 2 * c ^ 2 := by ring
        rw [this, hsgn_sq, one_mul]
        nlinarith [sq_abs s]
      calc (N⁻¹ * (1 + |s|)) ^ 2 + (N⁻¹ * (sgn * c)) ^ 2
          = (N ^ 2)⁻¹ * ((1 + |s|) ^ 2 + (sgn * c) ^ 2) := by ring
        _ = (2 * (1 + |s|))⁻¹ * (2 * (1 + |s|)) := by rw [hN_sq, hid]
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hu₀_norm : ‖u₀‖ = 1 :=
      norm_realLinComb2_eq_one he₀_norm he₁_norm he₀₁ (by simpa [a₀, b₀] using hnorm_id)
    have hu₁_norm : ‖u₁‖ = 1 :=
      norm_realLinComb2_eq_one he₀_norm he₁_norm he₀₁ (by simpa [a₁, b₁, add_comm] using hnorm_id)
    have hu₀₁ : ⟪u₀, u₁⟫_ℂ = 0 := by
      rw [inner_linComb2 he₀_norm he₁_norm he₀₁]
      simp only [RCLike.star_def, Complex.conj_ofReal]
      exact_mod_cast (show a₀ * a₁ + b₀ * b₁ = 0 by dsimp [a₀, b₀, a₁, b₁]; ring)
    have hu_ortho : Orthonormal ℂ u := by
      refine ⟨?_, ?_⟩
      · rw [Fin.forall_fin_two]
        exact ⟨hu₀_norm, hu₁_norm⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hu₀₁
        · rw [← inner_conj_symm]
          simp [u, hu₀₁]
        · exact absurd rfl hij
    have hcard : Fintype.card (Fin 2) = Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) := by simp
    let b_u : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      ((basisOfOrthonormalOfCardEqFinrank hu_ortho hcard).toOrthonormalBasis
        (by simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using hu_ortho)).toHilbertBasis
    have hb_u0 : b_u 0 = u₀ := by simp [b_u, OrthonormalBasis.coe_toHilbertBasis, u]
    have hb_u1 : b_u 1 = u₁ := by simp [b_u, OrthonormalBasis.coe_toHilbertBasis, u]
    have he₀_u₀ : ⟪e₀, u₀⟫_ℂ = (a₀ : ℂ) := by
      rw [he₀_lin, inner_linComb2 he₀_norm he₁_norm he₀₁]; simp
    have he₀_u₁ : ⟪e₀, u₁⟫_ℂ = (a₁ : ℂ) := by
      rw [he₀_lin, inner_linComb2 he₀_norm he₁_norm he₀₁]; simp
    have hψ_u₀ : ⟪ψ θ, u₀⟫_ℂ = ((c * a₀ + s * b₀ : ℝ) : ℂ) := by
      rw [inner_linComb2 he₀_norm he₁_norm he₀₁]
      simp only [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul, c, s]
    have hψ_u₁ : ⟪ψ θ, u₁⟫_ℂ = ((c * a₁ + s * b₁ : ℝ) : ℂ) := by
      rw [inner_linComb2 he₀_norm he₁_norm he₀₁]
      simp only [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul, c, s]
    have hΔ_u₀ : (ρ - σ θ) u₀ = ((|s| : ℝ) : ℂ) • u₀ := by
      have h1 : (ρ - σ θ) u₀ =
          ((a₀ - (c * a₀ + s * b₀) * c : ℝ) : ℂ) • e₀ +
            ((-(c * a₀ + s * b₀) * s : ℝ) : ℂ) • e₁ := by
        change rankOne ℂ e₀ e₀ u₀ - rankOne ℂ (ψ θ) (ψ θ) u₀ = _
        rw [rankOne_apply, rankOne_apply, he₀_u₀, hψ_u₀]
        dsimp only [ψ]
        change (a₀ : ℂ) • e₀ - ((c * a₀ + s * b₀ : ℝ) : ℂ) • ((c : ℂ) • e₀ + (s : ℂ) • e₁) = _
        push_cast
        module
      have h2 : ((|s| : ℝ) : ℂ) • u₀ = ((|s| * a₀ : ℝ) : ℂ) • e₀ + ((|s| * b₀ : ℝ) : ℂ) • e₁ := by
        dsimp only [u₀]
        rw [smul_add, smul_smul, smul_smul]
        push_cast
        rfl
      rw [h1, h2]
      congr 2
      · congr 1
        dsimp [a₀, b₀]
        calc N⁻¹ * (1 + |s|) - (c * (N⁻¹ * (1 + |s|)) + s * -(N⁻¹ * (sgn * c))) * c
            = N⁻¹ * ((1 + |s|) * (1 - c ^ 2) + (s * sgn) * c ^ 2) := by ring
          _ = N⁻¹ * ((1 + |s|) * s ^ 2 + |s| * (1 - s ^ 2)) := by
              rw [show 1 - c ^ 2 = s ^ 2 by linarith, show c ^ 2 = 1 - s ^ 2 by linarith,
                mul_comm s sgn, hsgn_s]
          _ = |s| * (N⁻¹ * (1 + |s|)) := by rw [← sq_abs s]; ring
      · congr 1
        dsimp [a₀, b₀]
        calc -(c * (N⁻¹ * (1 + |s|)) + s * -(N⁻¹ * (sgn * c))) * s
            = -(N⁻¹ * c * (s + s * |s| - s ^ 2 * sgn)) := by ring
          _ = -(N⁻¹ * c * (s + s * |s| - |s| ^ 2 * sgn)) := by rw [sq_abs]
          _ = -(N⁻¹ * c * (s + s * |s| - |s| * (|s| * sgn))) := by ring
          _ = -(N⁻¹ * c * (s + s * |s| - |s| * s)) := by rw [h_abs_sgn]
          _ = -(N⁻¹ * c * s) := by ring
          _ = -(N⁻¹ * c * (|s| * sgn)) := by rw [h_abs_sgn]
          _ = |s| * -(N⁻¹ * (sgn * c)) := by ring
    have hΔ_u₁ : (ρ - σ θ) u₁ = ((-|s| : ℝ) : ℂ) • u₁ := by
      have h1 : (ρ - σ θ) u₁ =
          ((a₁ - (c * a₁ + s * b₁) * c : ℝ) : ℂ) • e₀ +
            ((-(c * a₁ + s * b₁) * s : ℝ) : ℂ) • e₁ := by
        change rankOne ℂ e₀ e₀ u₁ - rankOne ℂ (ψ θ) (ψ θ) u₁ = _
        rw [rankOne_apply, rankOne_apply, he₀_u₁, hψ_u₁]
        dsimp only [ψ]
        change (a₁ : ℂ) • e₀ - ((c * a₁ + s * b₁ : ℝ) : ℂ) • ((c : ℂ) • e₀ + (s : ℂ) • e₁) = _
        push_cast
        module
      have h2 : ((-|s| : ℝ) : ℂ) • u₁ =
          (((-|s|) * a₁ : ℝ) : ℂ) • e₀ + (((-|s|) * b₁ : ℝ) : ℂ) • e₁ := by
        dsimp only [u₁]
        rw [smul_add, smul_smul, smul_smul]
        push_cast
        rfl
      rw [h1, h2]
      congr 2
      · congr 1
        dsimp [a₁, b₁]
        calc N⁻¹ * (sgn * c) - (c * (N⁻¹ * (sgn * c)) + s * (N⁻¹ * (1 + |s|))) * c
            = N⁻¹ * c * (sgn * (1 - c ^ 2) - s * (1 + |s|)) := by ring
          _ = N⁻¹ * c * (sgn * s ^ 2 - s * (1 + |s|)) := by
              rw [show 1 - c ^ 2 = s ^ 2 by linarith]
          _ = N⁻¹ * c * ((sgn * s) * s - s - s * |s|) := by ring
          _ = N⁻¹ * c * (|s| * s - s - s * |s|) := by rw [hsgn_s]
          _ = -(N⁻¹ * c * s) := by ring
          _ = -(N⁻¹ * c * (|s| * sgn)) := by rw [h_abs_sgn]
          _ = -|s| * (N⁻¹ * (sgn * c)) := by ring
      · congr 1
        dsimp [a₁, b₁]
        calc -(c * (N⁻¹ * (sgn * c)) + s * (N⁻¹ * (1 + |s|))) * s
            = -(N⁻¹ * ((s * sgn) * c ^ 2 + s ^ 2 * (1 + |s|))) := by ring
          _ = -(N⁻¹ * (|s| * (1 - s ^ 2) + s ^ 2 * (1 + |s|))) := by
              rw [mul_comm s sgn, hsgn_s, show c ^ 2 = 1 - s ^ 2 by linarith]
          _ = -|s| * (N⁻¹ * (1 + |s|)) := by rw [← sq_abs s]; ring
    have hΔ_tc : (ρ - σ θ) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).finiteSubmodule :=
      Submodule.sub_mem _ hρ_dens.mem_traceClass hσ_dens.mem_traceClass
    have hΔ_fin : (ρ - σ θ).nuclearENorm ≠ ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using hΔ_tc
    have hpair : Pairwise fun i j : Fin 2 ↦ ⟪(ρ - σ θ) (b_u i), (ρ - σ θ) (b_u j)⟫_ℂ = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change ⟪(ρ - σ θ) (b_u 0), (ρ - σ θ) (b_u 1)⟫_ℂ = 0
        rw [hb_u0, hb_u1, hΔ_u₀, hΔ_u₁, inner_smul_left, inner_smul_right, hu₀₁, mul_zero,
          mul_zero]
      · change ⟪(ρ - σ θ) (b_u 1), (ρ - σ θ) (b_u 0)⟫_ℂ = 0
        rw [hb_u0, hb_u1, hΔ_u₀, hΔ_u₁, inner_smul_left, inner_smul_right,
          ← inner_conj_symm u₁ u₀, hu₀₁, map_zero, mul_zero, mul_zero]
      · exact absurd rfl hij
    have htr_norm : (1 / 2 : ℝ) * (ρ - σ θ).nuclearENorm.toReal = |s| := by
      rw [nuclearENorm_toReal_eq_tsum_norm_of_pairwise_inner_eq_zero hΔ_fin b_u hpair,
        tsum_fintype, Fin.sum_univ_two, hb_u0, hb_u1, hΔ_u₀, hΔ_u₁,
        norm_smul, norm_smul, hu₀_norm, hu₁_norm, mul_one, mul_one]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_abs, abs_neg]
      ring
    have heq : (1 / 2 : ℝ) * (ρ - σ θ).nuclearENorm.toReal =
        Real.sqrt (1 - squaredQuantumFidelity ρ (σ θ)) := by
      rw [htr_norm, squaredQuantumFidelity_def, hfid, sq_abs,
        show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.cos_sq_add_sin_sq θ],
        Real.sqrt_sq_eq_abs]
    exact ⟨hσ_dens, hfid, htr_norm, heq⟩
  let b_std : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  have hb_std0 : b_std 0 = e₀ := by simp [b_std, e₀, EuclideanSpace.basisFun_apply]
  have hb_std1 : b_std 1 = e₁ := by simp [b_std, e₁, EuclideanSpace.basisFun_apply]
  have hnonneg_smul_id : ∀ {r : ℝ}, 0 ≤ r →
      0 ≤ ((r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    intro r hr
    rw [nonneg_iff_isPositive]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪((r : ℝ) : ℂ) • x, y⟫_ℂ = ⟪x, ((r : ℝ) : ℂ) • y⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    · have h1 := (isPositive_one (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))).2 x
      rw [reApplyInnerSelf_apply] at h1 ⊢
      change 0 ≤ Complex.re ⟪((r : ℝ) : ℂ) • x, x⟫_ℂ
      rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hr h1
  have hhalf_pos : 0 ≤ halfId := hnonneg_smul_id (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hhalf_tc : halfId ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using
      (isHilbertSchmidt_of_finiteDimensional halfId).nuclearENorm_comp_lt_top
        (isHilbertSchmidt_of_finiteDimensional
          (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))))
  have hhalf_tr : RCLike.re halfId.operatorTrace = 1 := by
    rw [← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hhalf_tc b_std, tsum_fintype,
      Fin.sum_univ_two, hb_std0, hb_std1]
    have he₀_ip : RCLike.re ⟪e₀, halfId e₀⟫_ℂ = 1 / 2 := by
      change RCLike.re ⟪e₀, ((1 / 2 : ℝ) : ℂ) • e₀⟫_ℂ = 1 / 2
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]; simp
    have he₁_ip : RCLike.re ⟪e₁, halfId e₁⟫_ℂ = 1 / 2 := by
      change RCLike.re ⟪e₁, ((1 / 2 : ℝ) : ℂ) • e₁⟫_ℂ = 1 / 2
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he₁_norm]; simp
    rw [he₀_ip, he₁_ip]; norm_num
  have hhalf_dens : IsDensityOperator halfId := ⟨hhalf_pos, hhalf_tc, hhalf_tr⟩
  let invSqrt2 : ℝ := 1 / Real.sqrt 2
  have hhalf_sqrt : halfId.posSqrt = ((invSqrt2 : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    refine ((eq_posSqrt_iff hhalf_pos).mpr
      ⟨hnonneg_smul_id (by positivity : 0 ≤ invSqrt2), ?_⟩).symm
    have hc_real : invSqrt2 * invSqrt2 = 1 / 2 := by
      dsimp [invSqrt2]
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
    have hc : ((invSqrt2 : ℝ) : ℂ) * ((invSqrt2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast hc_real
    ext x i
    simp only [halfId, comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hc]
  have hfid_half : quantumFidelity ρ halfId = 1 / Real.sqrt 2 := by
    rw [quantumFidelity_def, posSqrt_rankOne_of_norm_eq_one he₀_norm, hhalf_sqrt]
    have hcomp : ρ ∘L (((invSqrt2 : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) =
        ((invSqrt2 : ℝ) : ℂ) • rankOne ℂ e₀ e₀ := by ext x; simp [ρ]
    rw [hcomp, nuclearENorm_smul, nuclearENorm_rankOne, ← ofReal_norm e₀, he₀_norm,
      ENNReal.ofReal_one, mul_one, mul_one, toReal_eNorm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < invSqrt2)]
  have hdiff_half0 : (ρ - halfId) e₀ = ((1 / 2 : ℝ) : ℂ) • e₀ := by
    ext i; simp [ρ, halfId, rankOne_apply, inner_self_eq_norm_sq_to_K, he₀_norm]; ring
  have hdiff_half1 : (ρ - halfId) e₁ = ((-(1 / 2 : ℝ) : ℝ) : ℂ) • e₁ := by
    ext i; simp [ρ, halfId, rankOne_apply, he₀₁]
  have hdiff_tc : (ρ - halfId) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).finiteSubmodule :=
    Submodule.sub_mem _ hρ_dens.mem_traceClass hhalf_dens.mem_traceClass
  have hdiff_fin : (ρ - halfId).nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using hdiff_tc
  have hpair_half :
      Pairwise fun i j : Fin 2 ↦ ⟪(ρ - halfId) (b_std i), (ρ - halfId) (b_std j)⟫_ℂ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ⟪(ρ - halfId) (b_std 0), (ρ - halfId) (b_std 1)⟫_ℂ = 0
      rw [hb_std0, hb_std1, hdiff_half0, hdiff_half1, inner_smul_left, inner_smul_right,
        he₀₁, mul_zero, mul_zero]
    · change ⟪(ρ - halfId) (b_std 1), (ρ - halfId) (b_std 0)⟫_ℂ = 0
      rw [hb_std0, hb_std1, hdiff_half0, hdiff_half1, inner_smul_left, inner_smul_right,
        he₁₀, mul_zero, mul_zero]
    · exact absurd rfl hij
  have htr_half : (1 / 2 : ℝ) * (ρ - halfId).nuclearENorm.toReal = 1 / 2 := by
    rw [nuclearENorm_toReal_eq_tsum_norm_of_pairwise_inner_eq_zero hdiff_fin b_std hpair_half,
      tsum_fintype, Fin.sum_univ_two, hb_std0, hb_std1, hdiff_half0, hdiff_half1,
      norm_smul, norm_smul, he₀_norm, he₁_norm, mul_one, mul_one]
    simp only [Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hstrict : (1 / 2 : ℝ) * (ρ - halfId).nuclearENorm.toReal <
      Real.sqrt (1 - squaredQuantumFidelity ρ halfId) := by
    rw [htr_half, squaredQuantumFidelity_def, hfid_half]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have h1 : 1 - (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]; norm_num
    rw [h1]
    have hlt : (1 / 2 : ℝ) ^ 2 < 1 / 2 := by norm_num
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (1 / 2) := Real.sqrt_lt_sqrt (by positivity) hlt
  exact ⟨hρ_dens, hpure, hhalf_dens, hfid_half, htr_half, hstrict⟩

end Witnesses
end ContinuousLinearMap
