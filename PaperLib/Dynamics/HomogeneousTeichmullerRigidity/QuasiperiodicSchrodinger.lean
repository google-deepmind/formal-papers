module

public import PaperLib.Analysis.Spectral.AlmostReducible
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
public import PaperLib.Analysis.Spectral.JacobiPurity
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.Spectral.TransferCocycle.Convexity
public import PaperLib.Analysis.Spectral.TransferCocycle.Defs
public import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Perfect
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Analytic Quasiperiodic Schrödinger Operators, IDS Measure, and Spectral Witnesses

Foundations (under standard Lean axioms) for analytic one-frequency quasiperiodic Schrödinger
operators on $\ell^2(\mathbb{Z}; \mathbb{C})$ built on `TransferCocycle`, `AlmostReducible`,
`JacobiOperator`, `LebesgueDecomposition`, and `JacobiPurity`.

## Main declarations (`PaperLib.Dynamics`)

- Potentials, operators & cocycles: `IsAnalyticPotential`, `almostMathieuPotentialFun`,
  `qpPotential`, `qpSchrodingerOp`, `almostMathieuOperator`, `qpSchrodingerCocycle`,
  `almostMathieuCocycle` (and `transferStepSL`/`transferProd` bridges).
- Spectrum & IDS: `qpSchrodingerSpectrum`, `almostMathieuSpectrum`,
  `spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum`, `idsMeasure`,
  `isProbabilityMeasure_idsMeasure`, `almostMathieuIDSMeasure`, `idsCDF`.
- Spectral types, arithmetic & capacity: `acSpectrum`, `IsExponentiallyDecayingEigenvec`,
  `HasAndersonLocalization`, `IsCantorSet`, `IsDiophantineFrequency`, `IsNonResonantPhase`,
  `IsPiecewiseAffineTwoPiInt`, `subcriticalEnergySet`,
  `continuousWithinAt_Ici_acceleration_of_isAnalyticCocycle`, `HasFiniteLogEnergy`,
  `logarithmicEnergy`, `logarithmicCapacity`.
- Witnesses: `oscillatingRotationCocycle`, `antiPeriodicRotationLift`, `constQuarterTurnCocycle`,
  `spectrum_discreteSchrodinger_zero`, `not_isCantorSet_almostMathieuSpectrum_zero`,
  `not_hasAndersonLocalization_discreteSchrodinger_zero`,
  `isPurelyAbsolutelyContinuousOn_discreteSchrodinger_zero`,
  `hasAndersonLocalization_jacobiOperator_zero_one`,
  `not_isPurelyAbsolutelyContinuousOn_jacobiOperator_zero_one`.

## References

- A. Avila, *Global theory of one-frequency Schrödinger operators*, Acta Math. (2015),
  doi:10.1007/s11511-015-0128-7.
- S. Ya. Jitomirskaya, *Metal-Insulator Transition for the Almost Mathieu Operator*, Ann. of Math.
  (1999), doi:10.2307/121066.
- D. Damanik, J. Fillman, *One-Dimensional Ergodic Schrödinger Operators: I*, AMS (2022),
  doi:10.1090/gsm/221.
- L. Pastur, A. Figotin, *Spectra of Random and Almost-Periodic Operators*, Springer (1992),
  doi:10.1007/978-3-642-74346-7.
- R. Carmona, J. Lacroix, *Spectral Theory of Random Schrödinger Operators*, Birkhäuser (1990),
  doi:10.1007/978-1-4612-4488-2.
- T. Ransford, *Potential Theory in the Complex Plane*, CUP (1995), doi:10.1017/cbo9780511623776.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace PaperLib.Dynamics

/-! ### 1. Analytic 1-Periodic Potentials, Quasiperiodic Schrödinger Operators, and Cocycles -/

/-- Analytic $1$-periodic real potential on the strip $S_{\delta_0}$ ($\delta_0 > 0$). -/
def IsAnalyticPotential (δ₀ : ℝ) (v : ℂ → ℂ) : Prop :=
  0 < δ₀ ∧ DifferentiableOn ℂ v (TransferCocycle.horizontalStrip δ₀) ∧
    (∀ z ∈ TransferCocycle.horizontalStrip δ₀, v (z + 1) = v z) ∧ ∀ x : ℝ, (v x).im = 0
lemma isAnalyticPotential_def (δ₀ : ℝ) (v : ℂ → ℂ) : IsAnalyticPotential δ₀ v =
    (0 < δ₀ ∧ DifferentiableOn ℂ v (TransferCocycle.horizontalStrip δ₀) ∧
      (∀ z ∈ TransferCocycle.horizontalStrip δ₀, v (z + 1) = v z) ∧ ∀ x : ℝ, (v x).im = 0) := by
  rfl
@[grind =]
lemma isAnalyticPotential_iff {δ₀ : ℝ} {v : ℂ → ℂ} : IsAnalyticPotential δ₀ v ↔
    0 < δ₀ ∧ DifferentiableOn ℂ v (TransferCocycle.horizontalStrip δ₀) ∧
      (∀ z ∈ TransferCocycle.horizontalStrip δ₀, v (z + 1) = v z) ∧ ∀ x : ℝ, (v x).im = 0 := by
  rfl

private lemma IsAnalyticPotential.continuous_real {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) : Continuous (fun x : ℝ ↦ v x) :=
  hv.2.1.continuousOn.comp_continuous Complex.continuous_ofReal fun _ ↦ by
    simpa [TransferCocycle.mem_horizontalStrip] using hv.1
private lemma IsAnalyticPotential.periodic_real {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) : Function.Periodic (fun x : ℝ ↦ v x) 1 := fun x ↦ by
  simpa using hv.2.2.1 x (by simpa [TransferCocycle.mem_horizontalStrip] using hv.1)
private lemma IsAnalyticPotential.uniformContinuous_real {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) : UniformContinuous (fun x : ℝ ↦ v x) :=
  Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hspec⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
        hv.continuous_real.continuousOn) ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {x y} hxy ↦ ?_⟩
    have hlt1 := abs_lt.mp (lt_of_lt_of_le (by simpa [Real.dist_eq] using hxy) (min_le_right δ 1))
    have hsh : ∀ t : ℝ, v ((t - (⌊x⌋ : ℝ) : ℝ) : ℂ) = v t := fun t ↦ by
      simpa [sub_eq_add_neg] using hv.periodic_real.int_mul (-⌊x⌋) t
    rw [← hsh x, ← hsh y]
    exact hspec _ ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
      _ ⟨by linarith [Int.floor_le x, hlt1.1], by linarith [Int.lt_floor_add_one x, hlt1.2]⟩
      (by simpa [Real.dist_eq, sub_sub_sub_cancel_right] using lt_of_lt_of_le hxy (min_le_left δ 1))
private lemma IsAnalyticPotential.exists_norm_le {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) : ∃ M ≥ 0, ∀ x : ℝ, ‖v x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hv.continuous_real.continuousOn
  exact ⟨max 0 M, le_max_left _ _, fun x ↦ by
    rw [show v x = v ((Int.fract x : ℝ) : ℂ) by
      simpa [Int.fract_add_floor] using hv.periodic_real.int_mul ⌊x⌋ (Int.fract x)]
    exact (hM _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_right _ _)⟩

/-- The Almost Mathieu potential $v_\lambda(z) = 2\lambda \cos(2\pi z)$. -/
noncomputable def almostMathieuPotentialFun (lam : ℝ) (z : ℂ) : ℂ :=
  (2 * lam : ℂ) * Complex.cos (2 * Real.pi * z)
@[grind =]
lemma almostMathieuPotentialFun_apply (lam : ℝ) (z : ℂ) :
    almostMathieuPotentialFun lam z = (2 * lam : ℂ) * Complex.cos (2 * Real.pi * z) := by rfl

/-- `almostMathieuPotentialFun lam` is an analytic $1$-periodic real potential on $S_{\delta_0}$. -/
theorem isAnalyticPotential_almostMathieuPotentialFun {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (lam : ℝ) :
    IsAnalyticPotential δ₀ (almostMathieuPotentialFun lam) :=
  isAnalyticPotential_iff.mpr ⟨hδ₀,
    ((Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id)).const_mul
      _).differentiableOn,
    fun z _ ↦ by
      simp only [almostMathieuPotentialFun_apply]
      rw [show 2 * (Real.pi : ℂ) * (z + 1) = 2 * Real.pi * z + 2 * Real.pi by ring,
        Complex.cos_add_two_pi],
    fun x ↦ by
      simpa [almostMathieuPotentialFun_apply, Complex.ofReal_cos] using
        Complex.ofReal_im (2 * lam * Real.cos (2 * Real.pi * x))⟩

/-- Bounded real potential sequence $V_{\alpha, v, x}(n) = \mathrm{Re}\,v(x + n\alpha)$ in
$\ell^\infty(\mathbb{Z}; \mathbb{R})$ (defaulting to $0$ when unbounded). -/
noncomputable def qpPotential (α : ℝ) (v : ℂ → ℂ) (x : ℝ) : lp (fun _ : ℤ ↦ ℝ) ⊤ := by
  classical exact if h : Memℓp (fun n : ℤ ↦ (v ((x + (n : ℝ) * α : ℝ) : ℂ)).re) ⊤ then ⟨_, h⟩
    else 0
lemma qpPotential_def (α : ℝ) (v : ℂ → ℂ) (x : ℝ) : qpPotential α v x = (by
    classical exact if h : Memℓp (fun n : ℤ ↦ (v ((x + (n : ℝ) * α : ℝ) : ℂ)).re) ⊤ then ⟨_, h⟩
      else 0) := by rfl

/-- Pointwise evaluation of `qpPotential α v x` for any analytic $1$-periodic potential $v$. -/
theorem qpPotential_apply {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α x : ℝ) (n : ℤ) : qpPotential α v x n = (v ((x + (n : ℝ) * α : ℝ) : ℂ)).re := by
  obtain ⟨M, _, hM⟩ := hv.exists_norm_le
  have h : Memℓp (fun k : ℤ ↦ (v ((x + (k : ℝ) * α : ℝ) : ℂ)).re) ⊤ := memℓp_infty ⟨M, by
    rintro _ ⟨k, rfl⟩; exact (Complex.abs_re_le_norm _).trans (hM _)⟩
  classical simp only [qpPotential_def, h, ↓reduceDIte, lp.coe_mk]

/-- Integer periodicity $V_{\alpha, v, x + m} = V_{\alpha, v, x}$ ($m \in \mathbb{Z}$). -/
theorem qpPotential_add_int {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α x : ℝ) (m : ℤ) : qpPotential α v (x + (m : ℝ)) = qpPotential α v x := by
  ext n; rw [qpPotential_apply hv, qpPotential_apply hv,
    show x + (m : ℝ) + (n : ℝ) * α = (x + (n : ℝ) * α) + (m : ℝ) by ring]
  simpa [mul_one] using congrArg Complex.re (hv.periodic_real.int_mul m (x + (n : ℝ) * α))

/-- Norm continuity of $x \mapsto V_{\alpha, v, x}$ into $\ell^\infty(\mathbb{Z}; \mathbb{R})$. -/
theorem continuous_qpPotential {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v) (α : ℝ) :
    Continuous (qpPotential α v) := Metric.continuous_iff.mpr fun x ε hε ↦ by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hv.uniformContinuous_real _ (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩; rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun n ↦ ?_).trans_lt (half_lt_self hε)
  rw [FunLike.coe_sub, Pi.sub_apply, qpPotential_apply hv, qpPotential_apply hv, Real.norm_eq_abs,
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (le_of_lt (by
    simpa [dist_eq_norm] using huc (by simpa [Real.dist_eq] using hy :
      dist (y + (n : ℝ) * α) (x + (n : ℝ) * α) < δ)))

/-- The quasiperiodic discrete Schrödinger operator $H_{\alpha, v, x}$. -/
noncomputable def qpSchrodingerOp (α : ℝ) (v : ℂ → ℂ) (x : ℝ) : ℓ²ℤ →L[ℂ] ℓ²ℤ :=
  JacobiOperator.discreteSchrodinger (qpPotential α v x)
lemma qpSchrodingerOp_def (α : ℝ) (v : ℂ → ℂ) (x : ℝ) :
    qpSchrodingerOp α v x = JacobiOperator.discreteSchrodinger (qpPotential α v x) := by rfl

/-- Self-adjointness of `qpSchrodingerOp α v x`. -/
theorem isSelfAdjoint_qpSchrodingerOp (α : ℝ) (v : ℂ → ℂ) (x : ℝ) :
    IsSelfAdjoint (qpSchrodingerOp α v x) := by
  rw [qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isSelfAdjoint_jacobiOperator 1 (qpPotential α v x)

/-- Norm continuity of $x \mapsto H_{\alpha, v, x}$ in operator norm. -/
theorem continuous_qpSchrodingerOp {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v) (α : ℝ) :
    Continuous (qpSchrodingerOp α v) := Metric.continuous_iff.mpr fun x ε hε ↦ by
  obtain ⟨δ, hδ, hpot⟩ := Metric.continuous_iff.mp (continuous_qpPotential hv α) x ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, show qpSchrodingerOp α v y - qpSchrodingerOp α v x =
      JacobiOperator.jacobiOperator 0 (qpPotential α v y - qpPotential α v x) by
    ext ψ n; simp [qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_apply,
      JacobiOperator.jacobiOperator_apply]; ring]
  exact (JacobiOperator.norm_jacobiOperator_le 0 _).trans_lt
    (by simpa [dist_eq_norm] using hpot y hy)

/-- Integer phase periodicity $H_{\alpha, v, x + m} = H_{\alpha, v, x}$ ($m \in \mathbb{Z}$). -/
theorem qpSchrodingerOp_add_int {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α x : ℝ) (m : ℤ) : qpSchrodingerOp α v (x + (m : ℝ)) = qpSchrodingerOp α v x := by
  rw [qpSchrodingerOp_def, qpSchrodingerOp_def, qpPotential_add_int hv]

/-- Unitary bilateral-shift covariance $S H_{\alpha, v, x} S^{-1} = H_{\alpha, v, x + \alpha}$. -/
theorem conj_bilateralShift_qpSchrodingerOp {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α x : ℝ) :
    JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap * qpSchrodingerOp α v x *
        JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap =
      qpSchrodingerOp α v (x + α) := by
  ext ψ n
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    JacobiOperator.bilateralShift_apply, JacobiOperator.bilateralShift_symm_apply,
    qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_apply, qpPotential_apply hv,
    add_sub_cancel_right]
  rw [show x + ((n + 1 : ℤ) : ℝ) * α = x + α + (n : ℝ) * α by push_cast; ring]

/-- The Almost Mathieu operator $H_{\lambda, \alpha, x}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
noncomputable def almostMathieuOperator (lam α x : ℝ) : ℓ²ℤ →L[ℂ] ℓ²ℤ :=
  qpSchrodingerOp α (almostMathieuPotentialFun lam) x
lemma almostMathieuOperator_def (lam α x : ℝ) :
    almostMathieuOperator lam α x = qpSchrodingerOp α (almostMathieuPotentialFun lam) x := by rfl

/-- At coupling $\lambda = 0$, the Almost Mathieu operator reduces to `discreteSchrodinger 0`. -/
theorem almostMathieuOperator_zero (α x : ℝ) :
    almostMathieuOperator 0 α x = JacobiOperator.discreteSchrodinger 0 := by
  rw [almostMathieuOperator_def, qpSchrodingerOp_def, show qpPotential α
    (almostMathieuPotentialFun 0) x = 0 by
      ext n; simp [qpPotential_apply (isAnalyticPotential_almostMathieuPotentialFun zero_lt_one 0),
        almostMathieuPotentialFun_apply]]

/-- The Schrödinger $\mathrm{SL}(2, \mathbb{C})$ transfer cocycle $A^{(E, v)}(z)$. -/
def qpSchrodingerCocycle (E : ℂ) (v : ℂ → ℂ) (z : ℂ) : SL2ℂ :=
  ⟨Matrix.of ![![E - v z, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
@[simp, grind =] lemma coe_qpSchrodingerCocycle (E : ℂ) (v : ℂ → ℂ) (z : ℂ) :
    (qpSchrodingerCocycle E v z : Mat2ℂ) = Matrix.of ![![E - v z, -1], ![1, 0]] := by rfl

/-- The Almost Mathieu $\mathrm{SL}(2, \mathbb{C})$ transfer cocycle $A_{\lambda, E}$. -/
noncomputable def almostMathieuCocycle (lam : ℝ) (E : ℂ) : ℂ → SL2ℂ :=
  qpSchrodingerCocycle E (almostMathieuPotentialFun lam)
lemma almostMathieuCocycle_def (lam : ℝ) (E : ℂ) :
    almostMathieuCocycle lam E = qpSchrodingerCocycle E (almostMathieuPotentialFun lam) := by rfl

/-- Every analytic $1$-periodic potential $v$ yields an analytic $1$-periodic cocycle. -/
theorem isAnalyticCocycle_qpSchrodingerCocycle {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (E : ℂ) :
    TransferCocycle.IsAnalyticCocycle δ₀ (qpSchrodingerCocycle E v) :=
  TransferCocycle.isAnalyticCocycle_iff.mpr ⟨hv.1,
    TransferCocycle.differentiableOn_matrix_of_entry fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [coe_qpSchrodingerCocycle, Matrix.of_apply] <;>
        first | exact (differentiableOn_const E).sub hv.2.1 | exact differentiableOn_const _,
    fun z hz ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [hv.2.2.1 z hz]⟩

/-- At any real energy $E \in \mathbb{R}$, `qpSchrodingerCocycle (E : ℂ) v` has a real slice. -/
theorem hasRealSlice_qpSchrodingerCocycle {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (E : ℝ) :
    TransferCocycle.HasRealSlice (qpSchrodingerCocycle (E : ℂ) v) :=
  TransferCocycle.hasRealSlice_iff.mpr fun x i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hv.2.2.2 x]

/-- Exact one-step bridge matching `qpSchrodingerCocycle E v` with `transferStepSL`. -/
theorem qpSchrodingerCocycle_eq_transferStepSL {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (E : ℂ) (α x : ℝ) (n : ℤ) :
    qpSchrodingerCocycle E v ((x + (n : ℝ) * α : ℝ) : ℂ) =
      JacobiOperator.transferStepSL (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x)
        (fun _ ↦ one_ne_zero) E n := by
  ext i j
  have hvreal : ((qpPotential α v x n : ℝ) : ℂ) = v ((x + (n : ℝ) * α : ℝ) : ℂ) := by
    rw [qpPotential_apply hv]; exact Complex.ext rfl (hv.2.2.2 _).symm
  fin_cases i <;> fin_cases j <;> simp [hvreal]

/-- Exact $N$-step bridge equating the real-slice cocycle iterate with `transferProd`. -/
theorem qpIterate_qpSchrodingerCocycle_eq_transferProd {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (E : ℂ) (α x : ℝ) (N : ℕ) :
    (TransferCocycle.qpIterate α (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle E v) 0)
        (N : ℤ) x : Mat2ℂ) =
      JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) E N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul, ih,
      JacobiOperator.transferProd_succ, TransferCocycle.complexifiedSlice_zero_apply]
    simpa using congrArg (fun M : SL2ℂ ↦ (M : Mat2ℂ) *
      JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) E N)
      (qpSchrodingerCocycle_eq_transferStepSL hv E α x (N : ℤ))

/-! ### 2. Phase-Independent Deterministic Spectrum and Integrated Density of States (IDS) -/

/-- Deterministic spectrum $\Sigma_{\alpha, v} = \mathrm{spec}_{\mathbb{R}}(H_{\alpha, v, 0})$. -/
noncomputable def qpSchrodingerSpectrum (α : ℝ) (v : ℂ → ℂ) : Set ℝ :=
  spectrum ℝ (qpSchrodingerOp α v 0)
lemma qpSchrodingerSpectrum_def (α : ℝ) (v : ℂ → ℂ) :
    qpSchrodingerSpectrum α v = spectrum ℝ (qpSchrodingerOp α v 0) := by rfl

/-- Deterministic spectrum $\Sigma_{\lambda, \alpha}$ of the Almost Mathieu operator family. -/
noncomputable def almostMathieuSpectrum (lam α : ℝ) : Set ℝ :=
  qpSchrodingerSpectrum α (almostMathieuPotentialFun lam)
lemma almostMathieuSpectrum_def (lam α : ℝ) :
    almostMathieuSpectrum lam α = qpSchrodingerSpectrum α (almostMathieuPotentialFun lam) := by rfl

/-- Compactness of `qpSchrodingerSpectrum α v`. -/
theorem isCompact_qpSchrodingerSpectrum (α : ℝ) (v : ℂ → ℂ) :
    IsCompact (qpSchrodingerSpectrum α v) := by
  rw [qpSchrodingerSpectrum_def, qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isCompact_spectrum_real_jacobiOperator 1 (qpPotential α v 0)

/-- Nonemptiness of `qpSchrodingerSpectrum α v`. -/
theorem nonempty_qpSchrodingerSpectrum (α : ℝ) (v : ℂ → ℂ) :
    (qpSchrodingerSpectrum α v).Nonempty := by
  rw [qpSchrodingerSpectrum_def, qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.spectrum_real_jacobiOperator_nonempty 1 (qpPotential α v 0)

/-- Deterministic phase-independence of the spectrum for irrational $\alpha$ and analytic $v$. -/
theorem spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) {α : ℝ} (hα : Irrational α) (x : ℝ) :
    spectrum ℝ (qpSchrodingerOp α v x) = qpSchrodingerSpectrum α v := by
  have hadd : ∀ y : ℝ,
      spectrum ℝ (qpSchrodingerOp α v (y + α)) = spectrum ℝ (qpSchrodingerOp α v y) := fun y ↦ by
    rw [← conj_bilateralShift_qpSchrodingerOp hv α y]
    let S := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
    let Si := JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
    have h1 : S * Si = 1 := by ext ψ n; simp [S, Si]
    have h2 : Si * S = 1 := by ext ψ n; simp [S, Si]
    let u : (ℓ²ℤ →L[ℂ] ℓ²ℤ)ˣ := ⟨S, Si, h1, h2⟩
    have hconj : ∀ A : ℓ²ℤ →L[ℂ] ℓ²ℤ, IsUnit (S * A * Si) ↔ IsUnit A := fun A ↦
      ⟨fun h ↦ by
        have h' := ((u⁻¹).isUnit.mul h).mul u.isUnit
        rwa [show (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * (S * A * Si) * u = A by
          rw [show (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * (S * A * Si) * u = (Si * S) * A * (Si * S) by
            change Si * (S * A * Si) * S = _; simp only [mul_assoc], h2, one_mul, mul_one]] at h',
       fun h ↦ (u.isUnit.mul h).mul (u⁻¹).isUnit⟩
    ext E; simp only [spectrum.mem_iff, not_iff_not]
    rw [show algebraMap ℝ _ E - S * qpSchrodingerOp α v y * Si =
        S * (algebraMap ℝ _ E - qpSchrodingerOp α v y) * Si by
      rw [mul_sub, sub_mul, ← Algebra.commutes E S, mul_assoc _ S Si, h1, mul_one], hconj]
  have hshift : ∀ (y : ℝ) (k : ℤ),
      spectrum ℝ (qpSchrodingerOp α v (y + (k : ℝ) * α)) = spectrum ℝ (qpSchrodingerOp α v y) :=
    fun y k ↦ Int.induction_on k (by simp)
      (fun n ih ↦ by
        rw [show y + (((n : ℤ) + 1 : ℤ) : ℝ) * α = y + ((n : ℤ) : ℝ) * α + α by push_cast; ring,
          hadd, ih])
      (fun n ih ↦ (hadd _).symm.trans <| by
        rwa [show y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α + α = y + ((-(n : ℤ) : ℤ) : ℝ) * α by
          push_cast; ring])
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hdense : DenseRange (fun k : ℤ ↦ k • (α : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]; simpa [div_one] using hα
  have hsub : ∀ y z : ℝ, spectrum ℝ (qpSchrodingerOp α v y) ⊆
      spectrum ℝ (qpSchrodingerOp α v z) := fun y z E hEy ↦ by
    by_contra hEz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (Units.isOpen.preimage (continuous_const.sub (continuous_qpSchrodingerOp hv α))) z
      (not_not.mp hEz)
    obtain ⟨k, t, ht, htk⟩ := hdense.exists_mem_open
      (QuotientAddGroup.isOpenMap_coe _ isOpen_ball) ⟨_, ⟨z - y, mem_ball_self hr, rfl⟩⟩
    obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp
      (show (QuotientAddGroup.mk ((k : ℝ) * α) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk t by
        simpa [zsmul_eq_mul] using htk.symm)
    have hpt : y + (k : ℝ) * α + (n : ℝ) = y + t := by
      have : (n : ℝ) * 1 = -((k : ℝ) * α) + t := by simpa [zsmul_eq_mul] using hn
      linarith
    have hu : IsUnit (algebraMap ℝ _ E - qpSchrodingerOp α v (y + (k : ℝ) * α + (n : ℝ))) :=
      hball (by rw [hpt, Metric.mem_ball, Real.dist_eq]; rw [Metric.mem_ball, Real.dist_eq] at ht
                rwa [show y + t - z = t - (z - y) by ring])
    rw [qpSchrodingerOp_add_int hv] at hu; exact (hshift y k ▸ hEy) hu
  exact Subset.antisymm (hsub x 0) (hsub 0 x)

private noncomputable def originBasisVec : ℓ²ℤ := lp.single 2 (0 : ℤ) (1 : ℂ)
private noncomputable def qpDiagFunctional (α : ℝ) (v : ℂ → ℂ) (x : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (⟪originBasisVec, cfc φ (qpSchrodingerOp α v x) originBasisVec⟫_ℂ).re
private lemma spectrum_qpSchrodingerOp_subset_Icc {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, ‖v t‖ ≤ M) (α x : ℝ) :
    spectrum ℝ (qpSchrodingerOp α v x) ⊆ Icc (-(2 + M)) (2 + M) := by
  have hpot : ‖qpPotential α v x‖ ≤ M := lp.norm_le_of_forall_le hM0 fun n ↦ by
    rw [qpPotential_apply hv, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hM _)
  rw [qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_def]
  exact (JacobiOperator.spectrum_real_jacobiOperator_subset_Icc 1 _).trans
    (by rw [norm_one]; exact Icc_subset_Icc (by linarith) (by linarith))
private noncomputable def idsPositiveLinearMap (α : ℝ) (v : ℂ → ℂ) :
    CompactlySupportedContinuousMap ℝ ℝ →ₚ[ℝ] ℝ := by classical
  exact if hint : ∀ φ : CompactlySupportedContinuousMap ℝ ℝ,
      IntegrableOn (fun x : ℝ ↦ qpDiagFunctional α v x φ) (Ioc 0 1) volume then
    PositiveLinearMap.mk₀
      { toFun := fun φ ↦ ∫ x in Ioc (0 : ℝ) 1, qpDiagFunctional α v x φ
        map_add' := fun φ₁ φ₂ ↦ (setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
            have := isSelfAdjoint_qpSchrodingerOp α v x
            rw [qpDiagFunctional, qpDiagFunctional, qpDiagFunctional,
              CompactlySupportedContinuousMap.coe_add, Pi.add_def,
              cfc_add (f := (φ₁ : ℝ → ℝ)) (g := (φ₂ : ℝ → ℝ)) (a := qpSchrodingerOp α v x)
                φ₁.continuous.continuousOn φ₂.continuous.continuousOn,
              add_apply, inner_add_right, Complex.add_re]).trans (integral_add (hint φ₁) (hint φ₂))
        map_smul' := fun r φ ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          have := isSelfAdjoint_qpSchrodingerOp α v x
          rw [qpDiagFunctional, qpDiagFunctional, CompactlySupportedContinuousMap.coe_smul,
            Pi.smul_def, cfc_smul r (φ : ℝ → ℝ) (qpSchrodingerOp α v x) φ.continuous.continuousOn,
            smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; simp }
      (fun φ hφ ↦ integral_nonneg fun x ↦ by
        let H := qpSchrodingerOp α v x; have := isSelfAdjoint_qpSchrodingerOp α v x
        let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (φ t)
        have hcfc : cfc (φ : ℝ → ℝ) H = cfc ψ H * cfc ψ H := by
          rw [show (φ : ℝ → ℝ) = fun t ↦ ψ t * ψ t from
            funext fun t ↦ (Real.mul_self_sqrt (hφ t)).symm]
          exact cfc_mul ψ ψ H φ.continuous.sqrt.continuousOn φ.continuous.sqrt.continuousOn
        have heq : ⟪originBasisVec, cfc ψ H (cfc ψ H originBasisVec)⟫_ℂ =
            ⟪cfc ψ H originBasisVec, cfc ψ H originBasisVec⟫_ℂ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (cfc_predicate ψ H) originBasisVec _).symm
        rw [qpDiagFunctional, hcfc, mul_apply_eq_comp, heq, inner_self_eq_norm_sq_to_K]
        exact_mod_cast sq_nonneg ‖cfc ψ H originBasisVec‖)
  else 0
private lemma idsPositiveLinearMap_apply {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    idsPositiveLinearMap α v φ = ∫ x in Ioc (0 : ℝ) 1, qpDiagFunctional α v x φ := by
  obtain ⟨M, hM0, hM⟩ := hv.exists_norm_le
  have hint : ∀ ψ : CompactlySupportedContinuousMap ℝ ℝ,
      IntegrableOn (fun x : ℝ ↦ qpDiagFunctional α v x ψ) (Ioc 0 1) volume := fun ψ ↦
    ((Complex.continuous_re.comp ((continuous_const (y := originBasisVec)).inner
      ((ContinuousLinearMap.apply ℂ _ originBasisVec).continuous.comp
        (Continuous.cfc (s := fun _ : ℝ ↦ Icc (-(2 + M)) (2 + M)) (ψ : ℝ → ℝ)
          (continuous_qpSchrodingerOp hv α) (fun _ ↦ isCompact_Icc)
          (fun _ ↦ Eventually.of_forall fun x ↦ spectrum_qpSchrodingerOp_subset_Icc hv hM0 hM α x)
          (fun _ ↦ ψ.continuous.continuousOn) (fun x ↦ isSelfAdjoint_qpSchrodingerOp α v x))))
      ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  dsimp only [idsPositiveLinearMap]; classical rw [dite_eq_left_of_eq_true (eq_true hint)]; rfl

/-- The Integrated Density of States (IDS) Borel measure $dN_{\alpha, v}$ on $\mathbb{R}$. -/
noncomputable def idsMeasure (α : ℝ) (v : ℂ → ℂ) : Measure ℝ :=
  RealRMK.rieszMeasure (idsPositiveLinearMap α v)

/-- The Integrated Density of States measure $dN_{\lambda, \alpha}$ of the Almost Mathieu family. -/
noncomputable def almostMathieuIDSMeasure (lam α : ℝ) : Measure ℝ :=
  idsMeasure α (almostMathieuPotentialFun lam)
lemma almostMathieuIDSMeasure_def (lam α : ℝ) :
    almostMathieuIDSMeasure lam α = idsMeasure α (almostMathieuPotentialFun lam) := by rfl

/-- The IDS cumulative distribution function $N_{\alpha, v}(E) = dN_{\alpha, v}((-\infty, E])$. -/
noncomputable def idsCDF (α : ℝ) (v : ℂ → ℂ) (E : ℝ) : ℝ := (idsMeasure α v).real (Iic E)
lemma idsCDF_def (α : ℝ) (v : ℂ → ℂ) (E : ℝ) :
    idsCDF α v E = (idsMeasure α v).real (Iic E) := by rfl
private noncomputable def trapezoidCutoff (a b δ : ℝ) : CompactlySupportedContinuousMap ℝ ℝ where
  toFun t := max 0 (min 1 (min (max 1 δ * (t - a) + 1) (max 1 δ * (b - t) + 1)))
  continuous_toFun := by fun_prop
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a - (max 1 δ)⁻¹) (b := b + (max 1 δ)⁻¹)) fun t ht ↦ by
      let s := max 1 δ; have hs : 0 < s := zero_lt_one.trans_le (le_max_left 1 δ)
      simp only [Function.mem_support, ne_eq, max_eq_left_iff, not_le, lt_min_iff] at ht
      have h1 := mul_pos (inv_pos.mpr hs) ht.2.1; have h2 := mul_pos (inv_pos.mpr hs) ht.2.2
      rw [show s⁻¹ * (max 1 δ * (t - a) + 1) = t - a + s⁻¹ by dsimp [s]; field_simp [hs.ne']] at h1
      rw [show s⁻¹ * (max 1 δ * (b - t) + 1) = b - t + s⁻¹ by dsimp [s]; field_simp [hs.ne']] at h2
      exact ⟨by linarith, by linarith⟩
private lemma trapezoidCutoff_eq_one {a b δ t : ℝ} (ht : t ∈ Icc a b) :
    trapezoidCutoff a b δ t = 1 := by
  have hs : 0 ≤ max 1 δ := zero_le_one.trans (le_max_left 1 δ)
  change max 0 (min 1 (min (max 1 δ * (t - a) + 1) (max 1 δ * (b - t) + 1))) = 1
  rw [min_eq_left (le_min (le_add_of_nonneg_left (mul_nonneg hs (sub_nonneg.mpr ht.1)))
    (le_add_of_nonneg_left (mul_nonneg hs (sub_nonneg.mpr ht.2)))), max_eq_right zero_le_one]
private lemma support_idsMeasure_subset_of_closed {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) {K : Set ℝ} (hKc : IsClosed K)
    (hspec : ∀ x : ℝ, spectrum ℝ (qpSchrodingerOp α v x) ⊆ K) : (idsMeasure α v).support ⊆ K := by
  intro t₀ ht₀; by_contra hnot
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hKc.isOpen_compl t₀ hnot
  let δ : ℝ := max 1 (4 / r); have hδ1 : 1 ≤ δ := le_max_left _ _
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ1
  have hδinv : δ⁻¹ ≤ r / 4 := by
    simpa [inv_div] using inv_anti₀ (div_pos (by norm_num) hr) (le_max_right 1 (4 / r))
  have hinv : δ * (-δ⁻¹) = -1 := by field_simp [hδ0.ne']
  let φ := trapezoidCutoff (t₀ - r / 4) (t₀ + r / 4) δ
  have hφ0 : EqOn (φ : ℝ → ℝ) 0 K := fun s hs ↦ by
    have hns : r ≤ |s - t₀| := not_lt.mp fun hlt ↦ hball (by simpa [Real.dist_eq] using hlt) hs
    change max 0 (min 1 (min (max 1 δ * (s - (t₀ - r / 4)) + 1)
      (max 1 δ * (t₀ + r / 4 - s) + 1))) = 0; rw [max_eq_right hδ1]
    rcases le_or_gt (s - t₀) 0 with hle | hgt
    · rw [abs_of_nonpos hle] at hns
      have := mul_le_mul_of_nonneg_left (show s - (t₀ - r / 4) ≤ -δ⁻¹ by linarith) hδ0.le
      exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    · rw [abs_of_pos hgt] at hns
      have := mul_le_mul_of_nonneg_left (show t₀ + r / 4 - s ≤ -δ⁻¹ by linarith) hδ0.le
      exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  have hmap0 : idsPositiveLinearMap α v φ = 0 := by
    rw [idsPositiveLinearMap_apply hv]
    simp [fun x ↦ show qpDiagFunctional α v x φ = 0 by
      simp [qpDiagFunctional, (cfc_congr (hφ0.mono (hspec x))).trans (cfc_zero ℝ _)]]
  have hnull : idsMeasure α v (Ioo (t₀ - r / 4) (t₀ + r / 4)) = 0 :=
    measure_mono_null Ioo_subset_Icc_self (le_bot_iff.mp (by
      simpa [idsMeasure, hmap0] using RealRMK.rieszMeasure_le_of_eq_one (idsPositiveLinearMap α v)
        (f := φ) (fun _ ↦ le_max_left 0 _) isCompact_Icc (fun _ ht ↦ trapezoidCutoff_eq_one ht)))
  obtain ⟨u, hu, hpos⟩ := Filter.frequently_smallSets.mp (Measure.mem_support_iff.mp ht₀) _
    (Ioo_mem_nhds (a := t₀ - r / 4) (b := t₀ + r / 4) (by linarith) (by linarith))
  exact lt_irrefl 0 (measure_mono_null hu hnull ▸ hpos)

/-- For irrational $\alpha$ and analytic $v$, $\mathrm{supp}(dN_{\alpha, v}) \subseteq
\Sigma_{\alpha, v}$. -/
theorem support_idsMeasure_subset_qpSchrodingerSpectrum {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) {α : ℝ} (hα : Irrational α) :
    (idsMeasure α v).support ⊆ qpSchrodingerSpectrum α v :=
  support_idsMeasure_subset_of_closed hv α (spectrum.isClosed ℝ _) fun x ↦
    (spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv hα x).subset

/-- For irrational $\alpha$ and analytic $v$, `idsMeasure α v` vanishes outside the spectrum. -/
theorem idsMeasure_compl_qpSchrodingerSpectrum_eq_zero {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) {α : ℝ} (hα : Irrational α) :
    idsMeasure α v (qpSchrodingerSpectrum α v)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr
    (support_idsMeasure_subset_qpSchrodingerSpectrum hv hα)) Measure.measure_compl_support
private lemma idsMeasure_compl_Icc_eq_zero {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, ‖v t‖ ≤ M) (α : ℝ) :
    idsMeasure α v (Icc (-(2 + M)) (2 + M))ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (support_idsMeasure_subset_of_closed hv α isClosed_Icc
    (spectrum_qpSchrodingerOp_subset_Icc hv hM0 hM α))) Measure.measure_compl_support

/-- Riesz integral identity $\int \varphi\, dN_{\alpha, v} =
\int_0^1 \mathrm{Re}\,\langle \delta_0, \varphi(H_{\alpha, v, x})\delta_0 \rangle\, dx$. -/
theorem integral_idsMeasure_of_continuous {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t, φ t ∂(idsMeasure α v) = ∫ x in Icc (0 : ℝ) 1,
      (⟪lp.single 2 (0 : ℤ) (1 : ℂ),
        cfc φ (qpSchrodingerOp α v x) (lp.single 2 (0 : ℤ) (1 : ℂ))⟫_ℂ).re := by
  obtain ⟨M, hM0, hM⟩ := hv.exists_norm_le; let R : ℝ := 2 + M
  let ψ : CompactlySupportedContinuousMap ℝ ℝ :=
    ⟨⟨fun t ↦ φ t * trapezoidCutoff (-R) R 1 t, hφ.mul (trapezoidCutoff (-R) R 1).continuous⟩,
      (trapezoidCutoff (-R) R 1).hasCompactSupport.mul_left⟩
  have hψ : ∀ t ∈ Icc (-R) R, (ψ : ℝ → ℝ) t = φ t := fun t ht ↦ by
    change φ t * trapezoidCutoff (-R) R 1 t = φ t; rw [trapezoidCutoff_eq_one ht, mul_one]
  rw [integral_congr_ae (ae_iff.mpr <| measure_mono_null (t := (Icc (-R) R)ᶜ)
      (fun t ht hmem ↦ ht (hψ t hmem).symm) (idsMeasure_compl_Icc_eq_zero hv hM0 hM α)),
    idsMeasure, RealRMK.integral_rieszMeasure, idsPositiveLinearMap_apply hv,
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
    simp only [qpDiagFunctional, originBasisVec, cfc_congr (fun t ht ↦
      hψ t (spectrum_qpSchrodingerOp_subset_Icc hv hM0 hM α x ht))]

/-- For every analytic $1$-periodic potential $v$, `idsMeasure α v` is a probability measure. -/
theorem isProbabilityMeasure_idsMeasure {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) : IsProbabilityMeasure (idsMeasure α v) := by
  obtain ⟨M, hM0, hM⟩ := hv.exists_norm_le; let R : ℝ := 2 + M
  have : IsFiniteMeasure (idsMeasure α v) := ⟨lt_of_le_of_lt
    (measure_univ_le_add_compl (s := Icc (-R) R)) (by
      rw [idsMeasure_compl_Icc_eq_zero hv hM0 hM α, add_zero]
      exact lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one (idsPositiveLinearMap α v)
        (f := trapezoidCutoff (-R) R 1) (fun _ ↦ le_max_left 0 _) isCompact_Icc
        (fun _ ht ↦ trapezoidCutoff_eq_one ht)) ENNReal.ofReal_lt_top)⟩
  have hone := integral_idsMeasure_of_continuous hv α (continuous_const (y := (1 : ℝ)))
  have hdiag : ∀ x : ℝ, (⟪lp.single 2 (0 : ℤ) (1 : ℂ),
      cfc (fun _ : ℝ ↦ (1 : ℝ)) (qpSchrodingerOp α v x) (lp.single 2 (0 : ℤ) (1 : ℂ))⟫_ℂ).re =
      1 := fun x ↦ by
    have := isSelfAdjoint_qpSchrodingerOp α v x
    rw [show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl, cfc_one ℝ _, one_apply_eq_self]; simp
  simp only [hdiag, integral_const, smul_eq_mul, mul_one, Measure.real_def,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one] at hone
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp hone⟩

/-- For an analytic potential $v$, `idsCDF α v E ∈ [0, 1]`. -/
theorem idsCDF_mem_Icc {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v) (α E : ℝ) :
    idsCDF α v E ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_idsMeasure hv α
  exact ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real_def])⟩

/-- Monotonicity of $E \mapsto N_{\alpha, v}(E)$. -/
theorem monotone_idsCDF {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v) (α : ℝ) :
    Monotone (idsCDF α v) := by
  have := isProbabilityMeasure_idsMeasure hv α
  exact fun _ _ hle ↦ measureReal_mono (Iic_subset_Iic.mpr hle)

/-! ### 3. AC Spectrum, Anderson Localization, Cantor Sets, Arithmetic, and Capacity -/

/-- The absolutely continuous spectrum $\Sigma^{\mathrm{ac}}(T)$ of a bounded self-adjoint operator
$T$, defined via `(T.realSpectralPVM hT).acProjection`. -/
noncomputable def acSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : Set ℝ :=
  closure (⋃ ψ : H, ((T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ)).support)
lemma acSpectrum_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : acSpectrum T hT =
    closure (⋃ ψ : H, ((T.realSpectralPVM hT).diag
      ((T.realSpectralPVM hT).acProjection ψ)).support) := by rfl
private lemma realSpectralPVM_diag_compl_spectrum_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) :
    (T.realSpectralPVM hT).diag φ (spectrum ℝ T)ᶜ = 0 := by
  have := hT.isStarNormal
  rw [T.realSpectralPVM_diag hT φ, Measure.map_apply
    (by fun_prop : Measurable fun z : spectrum ℂ T ↦ (z : ℂ).re)
    (spectrum.isClosed ℝ T).measurableSet.compl,
    show (fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' (spectrum ℝ T)ᶜ = ∅ by
      ext ⟨z, hz⟩; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      obtain ⟨r, hr, rfl⟩ := hT.spectrumRestricts.algebraMap_image ▸ hz; simpa using hr,
    measure_empty]

/-- For every bounded self-adjoint operator $T$, $\Sigma^{\mathrm{ac}}(T) \subseteq
\mathrm{spec}_{\mathbb{R}}(T)$. -/
theorem acSpectrum_subset_spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : acSpectrum T hT ⊆ spectrum ℝ T :=
  closure_minimal (iUnion_subset fun _ _ hx ↦ by
    by_contra hnot
    obtain ⟨u, hu, hpos⟩ := Filter.frequently_smallSets.mp (Measure.mem_support_iff.mp hx) _
      ((spectrum.isClosed ℝ T).isOpen_compl.mem_nhds hnot)
    exact lt_irrefl 0
      (measure_mono_null hu (realSpectralPVM_diag_compl_spectrum_eq_zero T hT _) ▸ hpos))
    (spectrum.isClosed ℝ T)

/-- If $\mathrm{spec}_{\mathbb{R}}(T)$ has Lebesgue measure zero, then
$\Sigma^{\mathrm{ac}}(T) = \emptyset$. -/
theorem acSpectrum_eq_empty_of_volume_spectrum_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hvol : volume (spectrum ℝ T) = 0) : acSpectrum T hT = ∅ := by
  have hall : ∀ ψ : H, ((T.realSpectralPVM hT).diag
      ((T.realSpectralPVM hT).acProjection ψ)).support = ∅ := fun ψ ↦ by
    rw [show (T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ) = 0 from
      Measure.measure_univ_eq_zero.mp <| nonpos_iff_eq_zero.mp <|
        (measure_univ_le_add_compl (s := spectrum ℝ T)).trans_eq (by
          rw [(T.realSpectralPVM hT).diag_acProjection_absolutelyContinuous ψ hvol,
            realSpectralPVM_diag_compl_spectrum_eq_zero T hT _, add_zero]), Measure.support_zero]
  rw [acSpectrum_def]; simp only [hall, iUnion_empty, closure_empty]

/-- Exponentially decaying $\ell^2(\mathbb{Z}; \mathbb{C})$ eigenvector of $T$ at $E$. -/
def IsExponentiallyDecayingEigenvec (T : ℓ²ℤ →L[ℂ] ℓ²ℤ) (E : ℝ) (ψ : ℓ²ℤ) : Prop :=
  ψ ≠ 0 ∧ T ψ = (E : ℂ) • ψ ∧ ∃ C > 0, ∃ γ > 0, ∀ n : ℤ, ‖ψ n‖ ≤ C * Real.exp (-γ * |(n : ℝ)|)
@[grind =]
lemma isExponentiallyDecayingEigenvec_iff {T : ℓ²ℤ →L[ℂ] ℓ²ℤ} {E : ℝ} {ψ : ℓ²ℤ} :
    IsExponentiallyDecayingEigenvec T E ψ ↔
      ψ ≠ 0 ∧ T ψ = (E : ℂ) • ψ ∧
        ∃ C > 0, ∃ γ > 0, ∀ n : ℤ, ‖ψ n‖ ≤ C * Real.exp (-γ * |(n : ℝ)|) := by rfl

/-- Anderson localization: self-adjointness and density of exponentially decaying eigenvectors. -/
def HasAndersonLocalization (T : ℓ²ℤ →L[ℂ] ℓ²ℤ) : Prop :=
  IsSelfAdjoint T ∧
    (Submodule.span ℂ {ψ : ℓ²ℤ | ∃ E : ℝ, IsExponentiallyDecayingEigenvec T E ψ}).topologicalClosure
      = ⊤
@[grind =]
lemma hasAndersonLocalization_iff {T : ℓ²ℤ →L[ℂ] ℓ²ℤ} :
    HasAndersonLocalization T ↔ IsSelfAdjoint T ∧
      (Submodule.span ℂ {ψ : ℓ²ℤ |
        ∃ E : ℝ, IsExponentiallyDecayingEigenvec T E ψ}).topologicalClosure = ⊤ := by rfl

/-- Cantor set in $\mathbb{R}$: nonempty, compact, perfect, and totally disconnected. -/
def IsCantorSet (K : Set ℝ) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Perfect K ∧ IsTotallyDisconnected K
@[grind =]
lemma isCantorSet_iff {K : Set ℝ} :
    IsCantorSet K ↔ K.Nonempty ∧ IsCompact K ∧ Perfect K ∧ IsTotallyDisconnected K := by rfl

/-- Positive witness: the classical ternary Cantor set `cantorSet` satisfies `IsCantorSet`. -/
theorem isCantorSet_cantorSet : IsCantorSet cantorSet := by
  let e := cantorSetHomeomorphNatToBool
  refine ⟨⟨0, zero_mem_cantorSet⟩, isCompact_cantorSet,
    ⟨isClosed_cantorSet, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩,
    totallyDisconnectedSpace_subtype_iff.mp e.symm.totallyDisconnectedSpace⟩
  let f : ℕ → Bool := e ⟨x, hx⟩
  have htend : Tendsto (fun k : ℕ ↦ (e.symm (Function.update f k (!f k)) : ℝ)) atTop (𝓝 x) := by
    rw [show x = (e.symm f : ℝ) by simp [f]]
    exact (continuous_subtypeVal.comp e.symm.continuous).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i + 1,
        fun k hk ↦ (Function.update_of_ne (by omega) (!f k) f).symm⟩))
  obtain ⟨k, hkU⟩ := (htend.eventually hU).exists
  exact ⟨(e.symm (Function.update f k (!f k))).val, ⟨hkU, (e.symm _).property⟩, fun heq ↦
    Bool.not_ne_self (f k) (by simpa [f] using congrFun (congrArg e
      (Subtype.ext heq : e.symm (Function.update f k (!f k)) = ⟨x, hx⟩)) k)⟩

/-- Negative witness: the unit interval $[0, 1]$ fails `IsCantorSet`. -/
theorem not_isCantorSet_Icc_zero_one : ¬ IsCantorSet (Icc (0 : ℝ) 1) := fun h ↦
  zero_ne_one (h.2.2.2 _ Subset.rfl isPreconnected_Icc (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one))

/-- Diophantine frequency: $\exists c > 0, \tau \ge 1, \forall q \ne 0, p \in \mathbb{Z},
|q\alpha - p| \ge c |q|^{-\tau}$. -/
def IsDiophantineFrequency (α : ℝ) : Prop :=
  ∃ c > 0, ∃ τ ≥ (1 : ℝ), ∀ q : ℤ, q ≠ 0 → ∀ p : ℤ, c * |(q : ℝ)| ^ (-τ) ≤ |(q : ℝ) * α - (p : ℝ)|
@[grind =]
lemma isDiophantineFrequency_iff {α : ℝ} :
    IsDiophantineFrequency α ↔ ∃ c > 0, ∃ τ ≥ (1 : ℝ), ∀ q : ℤ, q ≠ 0 → ∀ p : ℤ,
      c * |(q : ℝ)| ^ (-τ) ≤ |(q : ℝ) * α - (p : ℝ)| := by rfl

/-- Positive witness: $\sqrt{2}$ is a Diophantine frequency ($c = 1/4$, $\tau = 1$). -/
theorem isDiophantineFrequency_sqrt_two : IsDiophantineFrequency (Real.sqrt 2) := by
  refine ⟨1 / 4, by norm_num, 1, le_rfl, fun q hq p ↦ ?_⟩
  have hq_pos : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  rw [Real.rpow_neg_one]
  rcases le_or_gt 1 |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| with hge1 | hlt1
  · linarith [inv_le_one_of_one_le₀ hq_pos]
  · have hne_int : 2 * q ^ 2 - p ^ 2 ≠ 0 := fun heq ↦ by
      have hsq : (Real.sqrt 2 * (q : ℝ)) ^ 2 = (p : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        linarith [show (2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = 0 by exact_mod_cast heq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact irrational_sqrt_two ⟨(p : ℚ) / (q : ℚ), by
          push_cast; exact (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hq) h).symm⟩
      · exact irrational_sqrt_two ⟨-(p : ℚ) / (q : ℚ), by
          push_cast; exact (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hq) h).symm⟩
    have h1_le : (1 : ℝ) ≤ |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| *
        |(q : ℝ) * Real.sqrt 2 + (p : ℝ)| := by
      rw [← abs_mul, show ((q : ℝ) * Real.sqrt 2 - (p : ℝ)) * ((q : ℝ) * Real.sqrt 2 + (p : ℝ)) =
        2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 by linear_combination (q : ℝ) ^ 2 * Real.sq_sqrt zero_le_two]
      exact_mod_cast Int.one_le_abs hne_int
    have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    have h2 : |2 * ((q : ℝ) * Real.sqrt 2)| = 2 * |(q : ℝ)| * Real.sqrt 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (Real.sqrt_nonneg 2)]; ring
    have htri := abs_sub (2 * ((q : ℝ) * Real.sqrt 2)) ((q : ℝ) * Real.sqrt 2 - (p : ℝ))
    rw [show 2 * ((q : ℝ) * Real.sqrt 2) - ((q : ℝ) * Real.sqrt 2 - (p : ℝ)) =
      (q : ℝ) * Real.sqrt 2 + (p : ℝ) by ring, h2] at htri
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * |(q : ℝ)|)).mpr
      (h1_le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)))
    linarith [show 1 / 4 * |(q : ℝ)|⁻¹ = 1 / (4 * |(q : ℝ)|) by ring]

/-- Negative witness: $1/2$ fails `IsDiophantineFrequency`. -/
theorem not_isDiophantineFrequency_half : ¬ IsDiophantineFrequency (1 / 2) := by
  rintro ⟨c, hc, τ, _, hbound⟩; have h2 := hbound 2 (by norm_num) 1
  have := mul_pos hc (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-τ))
  norm_num at h2; linarith

/-- Jitomirskaya's Diophantine non-resonant phase condition: there exist $c > 0$ and $\tau \ge 1$
such that $|2x + k\alpha - m| \ge c (1 + |k|)^{-\tau}$ for all $k, m \in \mathbb{Z}$. -/
def IsNonResonantPhase (α x : ℝ) : Prop :=
  ∃ c > 0, ∃ τ ≥ (1 : ℝ), ∀ k m : ℤ,
    c * (1 + |(k : ℝ)|) ^ (-τ) ≤ |2 * x + (k : ℝ) * α - (m : ℝ)|
@[grind =]
lemma isNonResonantPhase_iff {α x : ℝ} :
    IsNonResonantPhase α x ↔
      ∃ c > 0, ∃ τ ≥ (1 : ℝ), ∀ k m : ℤ,
        c * (1 + |(k : ℝ)|) ^ (-τ) ≤ |2 * x + (k : ℝ) * α - (m : ℝ)| := by rfl

/-- Piecewise affinity of $f : \mathbb{R} \to \mathbb{R}$ on $(-\delta_0, \delta_0)$ with slopes
in $2\pi \mathbb{Z}$. -/
def IsPiecewiseAffineTwoPiInt (δ₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, -δ₀ < a → a < b → b < δ₀ →
    ∃ m : ℕ, 1 ≤ m ∧ ∃ (pts : Fin (m + 1) → ℝ) (slopes : Fin m → ℤ),
      StrictMono pts ∧ pts 0 = a ∧ pts (Fin.last m) = b ∧
      ∀ (i : Fin m) (t : ℝ), t ∈ Icc (pts (Fin.castSucc i)) (pts i.succ) →
        f t = f (pts (Fin.castSucc i)) + 2 * Real.pi * (slopes i : ℝ) * (t - pts (Fin.castSucc i))
@[grind =]
lemma isPiecewiseAffineTwoPiInt_iff {δ₀ : ℝ} {f : ℝ → ℝ} :
    IsPiecewiseAffineTwoPiInt δ₀ f ↔
      ∀ a b : ℝ, -δ₀ < a → a < b → b < δ₀ →
        ∃ m : ℕ, 1 ≤ m ∧ ∃ (pts : Fin (m + 1) → ℝ) (slopes : Fin m → ℤ),
          StrictMono pts ∧ pts 0 = a ∧ pts (Fin.last m) = b ∧
          ∀ (i : Fin m) (t : ℝ), t ∈ Icc (pts (Fin.castSucc i)) (pts i.succ) → f t =
            f (pts (Fin.castSucc i)) + 2 * Real.pi * (slopes i : ℝ) * (t - pts (Fin.castSucc i)) :=
  by rfl

/-- Subcritical energy locus $\mathcal{U}_{\mathrm{sub}}$. -/
def subcriticalEnergySet (δ₀ α : ℝ) (v : ℂ → ℂ) : Set ℝ :=
  {E : ℝ | E ∈ qpSchrodingerSpectrum α v ∧
    TransferCocycle.IsSubcritical δ₀ α (qpSchrodingerCocycle (E : ℂ) v)}
@[grind =]
lemma mem_subcriticalEnergySet_iff {δ₀ α : ℝ} {v : ℂ → ℂ} {E : ℝ} :
    E ∈ subcriticalEnergySet δ₀ α v ↔ E ∈ qpSchrodingerSpectrum α v ∧
      TransferCocycle.IsSubcritical δ₀ α (qpSchrodingerCocycle (E : ℂ) v) := by rfl
private lemma div_two_pi_mul_le {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a / b ≤ c / d) :
    a / (2 * Real.pi * b) ≤ c / (2 * Real.pi * d) := by
  have hpi := Real.two_pi_pos
  rw [show a / (2 * Real.pi * b) = (a / b) / (2 * Real.pi) by field_simp [hpi.ne', hb],
    show c / (2 * Real.pi * d) = (c / d) / (2 * Real.pi) by field_simp [hpi.ne', hd]]
  exact div_le_div_of_nonneg_right h hpi.le

/-- Unconditional right-continuity of Avila's acceleration on $(-\delta_0, \delta_0)$. -/
theorem continuousWithinAt_Ici_acceleration_of_isAnalyticCocycle {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo (-δ₀) δ₀) :
    ContinuousWithinAt (TransferCocycle.acceleration α A) (Ici ε₀) ε₀ := by
  let f := TransferCocycle.complexifiedLyapunov α A; let ω := TransferCocycle.acceleration α A
  refine Metric.continuousWithinAt_iff.mpr fun η hη ↦ ?_
  obtain ⟨h, hslope0, hh_pos, hh_lt⟩ := (((hA.tendsto_acceleration α hε₀).eventually
    (gt_mem_nhds (by linarith : ω ε₀ < ω ε₀ + η / 2))).and
    (Ioo_mem_nhdsGT (sub_pos.mpr hε₀.2))).exists
  have hsec_cont : ContinuousAt (fun ε : ℝ ↦ (f (ε₀ + h) - f ε) / (2 * Real.pi * (ε₀ + h - ε)))
      ε₀ := (continuousAt_const.sub ((hA.continuousOn_complexifiedLyapunov α).continuousAt
      (Ioo_mem_nhds hε₀.1 hε₀.2))).div
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    (mul_ne_zero Real.two_pi_pos.ne' (by linarith))
  obtain ⟨r, hr_pos, hr_spec⟩ := Metric.eventually_nhds_iff.mp (hsec_cont.eventually (gt_mem_nhds
    (by rw [show ε₀ + h - ε₀ = h by ring]; linarith :
      (f (ε₀ + h) - f ε₀) / (2 * Real.pi * (ε₀ + h - ε₀)) < ω ε₀ + η)))
  refine ⟨min r (h / 2), lt_min hr_pos (half_pos hh_pos), fun ε hε_Ici hε_dist ↦ ?_⟩
  have hε_lt_h : ε < ε₀ + h := by
    have hlt := lt_of_lt_of_le hε_dist (min_le_right r (h / 2))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hε_Ici)] at hlt; linarith
  have hε_Ioo : ε ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hε₀.1, mem_Ici.mp hε_Ici], by linarith⟩
  have hlow : ω ε₀ ≤ ω ε := hA.monotoneOn_acceleration α hε₀ hε_Ioo hε_Ici
  have hhigh : ω ε ≤ (f (ε₀ + h) - f ε) / (2 * Real.pi * (ε₀ + h - ε)) :=
    le_of_tendsto (hA.tendsto_acceleration α hε_Ioo) <| by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hε_lt_h)] with t ht
      exact div_two_pi_mul_le ht.1.ne' (sub_pos.mpr hε_lt_h).ne' (by
        have hmid := (hA.convexOn_complexifiedLyapunov α).secant_mono (a := ε) (x := ε + t)
          (y := ε₀ + h) hε_Ioo ⟨by linarith [hε_Ioo.1, ht.1], by linarith [ht.2]⟩
          ⟨by linarith [hε₀.1, hh_pos], by linarith⟩ (by linarith [ht.1]) (by linarith)
          (by linarith [ht.2])
        dsimp only [f]; rwa [add_sub_cancel_left] at hmid)
  have := hr_spec (lt_of_lt_of_le hε_dist (min_le_left r (h / 2)))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Every subcritical analytic cocycle has $L(\alpha, A_0) = 0$ and $\omega(\alpha, A_0) = 0$. -/
theorem isSubcritical_imp_lyapunov_zero_and_accel_zero {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hsub : TransferCocycle.IsSubcritical δ₀ α A) :
    TransferCocycle.complexifiedLyapunov α A 0 = 0 ∧ TransferCocycle.acceleration α A 0 = 0 := by
  obtain ⟨hA, _, _, η, hη, hzero⟩ := TransferCocycle.isSubcritical_iff.mp hsub
  have hL0 : TransferCocycle.complexifiedLyapunov α A 0 = 0 := hzero 0 ⟨neg_lt_zero.mpr hη.1, hη.1⟩
  refine ⟨hL0, tendsto_nhds_unique (hA.tendsto_acceleration α ⟨neg_lt_zero.mpr hA.1, hA.1⟩)
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [Ioo_mem_nhdsGT hη.1] with h hh
  rw [zero_add, hzero h ⟨by linarith [hh.1, hη.1], hh.2⟩, hL0, sub_self, zero_div]

/-- Sufficient slope criterion for criticality: $L = 0$ and $\omega > 0$ imply `IsCritical`. -/
theorem isCritical_of_lyapunov_zero_and_accel_pos {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (hreal : TransferCocycle.HasRealSlice A)
    (hnh : ¬ TransferCocycle.IsUniformlyHyperbolic α (TransferCocycle.complexifiedSlice A 0))
    (hL0 : TransferCocycle.complexifiedLyapunov α A 0 = 0)
    (hω : 0 < TransferCocycle.acceleration α A 0) : TransferCocycle.IsCritical δ₀ α A :=
  TransferCocycle.isCritical_iff.mpr ⟨hA, hreal, hnh, hL0, fun ε hε hne ↦ by
    let t : ℝ := |ε|; have ht_pos : 0 < t := abs_pos.mpr hne
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hA.1, hA.1⟩
    have hle : TransferCocycle.acceleration α A 0 ≤
        TransferCocycle.complexifiedLyapunov α A t / (2 * Real.pi * t) :=
      le_of_tendsto (hA.tendsto_acceleration α h0_mem) <| by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with h hh
        have hsec := (hA.convexOn_complexifiedLyapunov α).secant_mono h0_mem
          ⟨by linarith [hA.1, hh.1], hh.2.trans (abs_lt.mpr hε)⟩
          ⟨lt_trans (neg_lt_zero.mpr hA.1) ht_pos, abs_lt.mpr hε⟩ hh.1.ne' ht_pos.ne' hh.2.le
        rw [sub_zero, sub_zero, hL0, sub_zero, sub_zero] at hsec
        rw [zero_add, hL0, sub_zero]; exact div_two_pi_mul_le hh.1.ne' ht_pos.ne' hsec
    have hft := lt_of_lt_of_le (mul_pos hω (mul_pos Real.two_pi_pos ht_pos))
      ((le_div_iff₀ (mul_pos Real.two_pi_pos ht_pos)).mp hle)
    rcases le_or_gt 0 ε with hge | hlt
    · simpa [t, abs_of_nonneg hge] using hft
    · rwa [show t = -ε from abs_of_neg hlt, hA.complexifiedLyapunov_neg α hreal hε] at hft⟩

/-- Finite logarithmic energy predicate for a Borel measure $\mu$ on $\mathbb{R}$. -/
def HasFiniteLogEnergy (μ : Measure ℝ) : Prop :=
  (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 ∧
    Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ)
@[grind =]
lemma hasFiniteLogEnergy_iff {μ : Measure ℝ} :
    HasFiniteLogEnergy μ ↔ (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 ∧
      Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ) := by rfl

/-- Logarithmic energy $I_{\log}(\mu) = \iint \log |E_1 - E_2|\, d\mu(E_1)\, d\mu(E_2)$. -/
noncomputable def logarithmicEnergy (μ : Measure ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μ.prod μ)
lemma logarithmicEnergy_def (μ : Measure ℝ) :
    logarithmicEnergy μ = ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μ.prod μ) := by rfl

/-- Logarithmic capacity $\mathrm{cap}(K) = \sup_{\mu \in \mathcal{P}(K)} \exp(I_{\log}(\mu))$. -/
noncomputable def logarithmicCapacity (K : Set ℝ) : ℝ := by
  classical exact sSup ((fun μ : Measure ℝ ↦ if HasFiniteLogEnergy μ then
    Real.exp (logarithmicEnergy μ) else 0) '' {μ | IsProbabilityMeasure μ ∧ μ Kᶜ = 0})
lemma logarithmicCapacity_def (K : Set ℝ) : logarithmicCapacity K = (by
    classical exact sSup ((fun μ : Measure ℝ ↦ if HasFiniteLogEnergy μ then
      Real.exp (logarithmicEnergy μ) else 0) '' {μ | IsProbabilityMeasure μ ∧ μ Kᶜ = 0})) := by rfl

/-- Positive witness: Lebesgue measure restricted to $[0, 1]$ has finite logarithmic energy. -/
theorem hasFiniteLogEnergy_volume_restrict_Icc_zero_one :
    HasFiniteLogEnergy (volume.restrict (Icc (0 : ℝ) 1)) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  refine ⟨by rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
             exact (lintegral_congr fun x ↦ by
               rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm]]
               exact le_bot_iff.mp ((Measure.restrict_apply_le _ {x}).trans_eq
                 Real.volume_singleton)).trans lintegral_zero, ?_⟩
  have hmeas : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| :=
    continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)
  refine ⟨hmeas.log.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hmeas.log.norm.ennreal_ofReal.aemeasurable]
  have hmul_log : ∀ u : ℝ, 0 ≤ u → -1 ≤ u * Real.log u := fun u hu ↦ hu.eq_or_lt.elim
    (fun h ↦ by subst h; norm_num) fun hpos ↦ by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left (show 1 - u⁻¹ ≤ Real.log u by linarith) hpos.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne'] at h2; linarith
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)).trans_lt
    (by simp [μ, Real.volume_Icc] : ∫⁻ _ : ℝ, ENNReal.ofReal 3 ∂μ < ⊤)
  have hint_norm : Integrable (fun y : ℝ ↦ ‖Real.log |x - y|‖) μ := by
    have h1 : Integrable (fun y : ℝ ↦ Real.log |x - y|) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hlog := (intervalIntegral.intervalIntegrable_log' (a := x - 1) (b := x)).comp_sub_left x
      simpa [IntegrableOn, Real.log_abs, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        using hlog.symm
    rw [restrict_Ioc_eq_restrict_Icc] at h1; exact h1.norm
  rw [← ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hneg : EqOn (fun y : ℝ ↦ ‖Real.log |x - y|‖) (fun y : ℝ ↦ -Real.log (x - y))
      (Icc (0 : ℝ) 1) := fun y hy ↦ by
    have hnp : Real.log |x - y| ≤ 0 := (eq_or_ne |x - y| 0).elim (fun h0 ↦ by simp [h0]) fun _ ↦
      Real.log_nonpos (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
    dsimp only [Real.norm_eq_abs]; rw [abs_of_nonpos hnp, Real.log_abs]
  have hint_eq : ∫ y : ℝ, ‖Real.log |x - y|‖ ∂μ = -(∫ t in x - 1..x, Real.log t) := by
    dsimp only [μ]; rw [setIntegral_congr_fun measurableSet_Icc hneg, integral_neg,
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [sub_zero, neg_inj] using congrArg Neg.neg
      (intervalIntegral.integral_comp_sub_left Real.log x (a := 0) (b := 1))
  rw [hint_eq, integral_log, show Real.log (x - 1) = Real.log (1 - x) by
    rw [show x - 1 = -(1 - x) by ring, Real.log_neg_eq_log]]
  linarith [hmul_log x hx.1, hmul_log (1 - x) (sub_nonneg.mpr hx.2)]

/-- Negative witness: the Dirac mass $\delta_0$ fails `HasFiniteLogEnergy`. -/
theorem not_hasFiniteLogEnergy_dirac_zero : ¬ HasFiniteLogEnergy (Measure.dirac (0 : ℝ)) := fun h ↦
  zero_ne_one <| h.1 ▸ (by
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _
      (measurableSet_eq_fun measurable_fst measurable_snd)]; simp :
    ((Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))) {p : ℝ × ℝ | p.1 = p.2} = 1)

/-! ### 4. standard Lean axioms Cocycle and Operator Base-Case and Sharpness Witnesses -/

private noncomputable def rotSL2 (c z : ℂ) : SL2ℂ :=
  ⟨Matrix.of ![![Complex.cos (c * z), -Complex.sin (c * z)],
    ![Complex.sin (c * z), Complex.cos (c * z)]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination Complex.cos_sq_add_sin_sq (c * z)⟩
private lemma differentiableOn_rotSL2 (c : ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (rotSL2 c z : Mat2ℂ)) s :=
  TransferCocycle.differentiableOn_matrix_of_entry fun i j ↦ by
    have hm : Differentiable ℂ (fun z : ℂ ↦ c * z) := (differentiable_const c).mul differentiable_id
    fin_cases i <;> fin_cases j <;> simp only [rotSL2, Matrix.of_apply] <;>
      first | exact (Complex.differentiable_cos.comp hm).differentiableOn
            | exact (Complex.differentiable_sin.comp hm).neg.differentiableOn
            | exact (Complex.differentiable_sin.comp hm).differentiableOn

/-- The oscillating rotation cocycle $R_{\mathrm{osc}}(z) = R(2\pi z)$. -/
noncomputable def oscillatingRotationCocycle (z : ℂ) : SL2ℂ := rotSL2 (2 * Real.pi) z
@[simp, grind =]
lemma coe_oscillatingRotationCocycle (z : ℂ) :
    (oscillatingRotationCocycle z : Mat2ℂ) =
      Matrix.of ![![Complex.cos (2 * Real.pi * z), -Complex.sin (2 * Real.pi * z)],
        ![Complex.sin (2 * Real.pi * z), Complex.cos (2 * Real.pi * z)]] := by rfl

/-- `oscillatingRotationCocycle` is an analytic $1$-periodic cocycle on every strip $S_{\delta_0}$.
-/
theorem isAnalyticCocycle_oscillatingRotationCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    TransferCocycle.IsAnalyticCocycle δ₀ oscillatingRotationCocycle :=
  TransferCocycle.isAnalyticCocycle_iff.mpr ⟨hδ₀, differentiableOn_rotSL2 _ _, fun z _ ↦ by
    ext i j; have harg : 2 * (Real.pi : ℂ) * (z + 1) = 2 * Real.pi * z + 2 * Real.pi := by ring
    fin_cases i <;> fin_cases j <;> simp [harg, Complex.cos_add_two_pi, Complex.sin_add_two_pi]⟩

/-- `oscillatingRotationCocycle` satisfies `HasRealSlice`. -/
theorem hasRealSlice_oscillatingRotationCocycle :
    TransferCocycle.HasRealSlice oscillatingRotationCocycle :=
  TransferCocycle.hasRealSlice_iff.mpr fun x i j ↦ by
    have hc : (Complex.cos (2 * (Real.pi : ℂ) * (x : ℂ))).im = 0 := by
      simpa [Complex.ofReal_cos] using Complex.ofReal_im (Real.cos (2 * Real.pi * x))
    have hs : (Complex.sin (2 * (Real.pi : ℂ) * (x : ℂ))).im = 0 := by
      simpa [Complex.ofReal_sin] using Complex.ofReal_im (Real.sin (2 * Real.pi * x))
    fin_cases i <;> fin_cases j <;> simp [hc, hs]
private lemma l2_opNorm_oscillatingRotationCocycle (z : ℂ) :
    ‖(oscillatingRotationCocycle z : Mat2ℂ)‖ = Real.exp (2 * Real.pi * |z.im|) := by
  obtain ⟨s, hs_sq, hs_conj⟩ : ∃ s : ℂ, s ^ 2 = (2 : ℂ)⁻¹ ∧ starRingEnd ℂ s = s :=
    ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹, by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; simp, by simp⟩
  let Um : Mat2ℂ := Matrix.of ![![s, s], ![-Complex.I * s, Complex.I * s]]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Um, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Um, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_def, map_neg,
        map_mul, Complex.conj_I, hs_conj, Fin.reduceEq, ↓reduceIte]; ring_nf)
    all_goals (simp only [Complex.I_sq, hs_sq]; ring)⟩
  let a := Complex.exp (2 * Real.pi * z * Complex.I)
  let b := Complex.exp (-(2 * Real.pi * z * Complex.I))
  have hdiag : (star U : Mat2ℂ) * (oscillatingRotationCocycle z : Mat2ℂ) * (U : Mat2ℂ) =
      Matrix.diagonal ![a, b] := by
    have he1 := Complex.exp_mul_I (2 * Real.pi * z)
    have he2 : b = Complex.cos (2 * Real.pi * z) - Complex.sin (2 * Real.pi * z) * Complex.I := by
      rw [show b = Complex.exp (-(2 * Real.pi * z) * Complex.I) by dsimp [b]; congr 1; ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [U, Um, Matrix.star_eq_conjTranspose, Matrix.diagonal_apply,
        coe_oscillatingRotationCocycle, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_def,
        map_neg, map_mul, Complex.conj_I, hs_conj, a, he1, he2]; ring_nf)
    all_goals (simp only [Complex.I_sq, hs_sq]; ring)
  rw [← CStarRing.norm_coe_unitary_mul (star U) (oscillatingRotationCocycle z : Mat2ℂ),
    ← CStarRing.norm_mul_coe_unitary _ U, Unitary.coe_star, hdiag, Matrix.l2_opNorm_diagonal,
    show ‖(![a, b] : Fin 2 → ℂ)‖ = max ‖a‖ ‖b‖ from le_antisymm
      ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))).mpr fun i ↦ by
        fin_cases i <;> simp) (max_le (norm_le_pi_norm ![a, b] 0) (norm_le_pi_norm ![a, b] 1)),
    Complex.norm_exp, Complex.norm_exp,
    show (2 * (Real.pi : ℂ) * z * Complex.I).re = -(2 * Real.pi * z.im) by simp,
    show (-(2 * (Real.pi : ℂ) * z * Complex.I)).re = 2 * Real.pi * z.im by simp,
    ← Real.exp_monotone.map_max, max_comm,
    show max (2 * Real.pi * z.im) (-(2 * Real.pi * z.im)) = |2 * Real.pi * z.im| from rfl,
    abs_mul, abs_of_pos Real.two_pi_pos]

/-- Exact complexified Lyapunov exponent $L(\alpha, R_{\mathrm{osc}, \varepsilon}) =
2\pi |\varepsilon|$. -/
theorem complexifiedLyapunov_oscillatingRotationCocycle (α ε : ℝ) :
    TransferCocycle.complexifiedLyapunov α oscillatingRotationCocycle ε = 2 * Real.pi * |ε| := by
  have hA := isAnalyticCocycle_oscillatingRotationCocycle (δ₀ := |ε| + 1) (by positivity)
  have hε : ε ∈ Ioo (-(|ε| + 1)) (|ε| + 1) := abs_lt.mp (lt_add_one |ε|)
  have hadd : ∀ w₁ w₂ : ℂ, oscillatingRotationCocycle (w₁ + w₂) =
      oscillatingRotationCocycle w₁ * oscillatingRotationCocycle w₂ := fun w₁ w₂ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_add, Complex.cos_add, Complex.sin_add] <;> ring
  refine tendsto_nhds_unique (TransferCocycle.tendsto_qpLyapunov α
    (hA.continuous_complexifiedSlice hε) (hA.periodic_complexifiedSlice hε))
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  have hiter : ∀ (m : ℕ) (x : ℝ), ∃ r : ℝ, TransferCocycle.qpIterate α
      (TransferCocycle.complexifiedSlice oscillatingRotationCocycle ε) (m : ℤ) x =
      oscillatingRotationCocycle ((m : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I) + r) := fun m x ↦ by
    induction m with
    | zero => exact ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih; refine ⟨r + (k : ℝ) * α, ?_⟩
      rw [TransferCocycle.qpIterate_succ_natCast, hr, TransferCocycle.complexifiedSlice_apply,
        ← hadd]; congr 1; push_cast; ring
  have hfun : ∀ x : ℝ, Real.log ‖(TransferCocycle.ergodicIterate (fun y ↦ y + α)
      (TransferCocycle.complexifiedSlice oscillatingRotationCocycle ε) n x : Mat2ℂ)‖ =
      (n : ℝ) * (2 * Real.pi * |ε|) := fun x ↦ by
    obtain ⟨r, hr⟩ := hiter n x
    rw [← TransferCocycle.qpIterate_natCast, hr, l2_opNorm_oscillatingRotationCocycle, Real.log_exp,
      show ((n : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I) + (r : ℂ)).im = (n : ℝ) * ε by simp,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]; ring
  simp [hfun, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

/-- Exact acceleration $\omega(\alpha, R_{\mathrm{osc}, 0}) = 1$ at $\varepsilon = 0$. -/
theorem acceleration_oscillatingRotationCocycle_zero (α : ℝ) :
    TransferCocycle.acceleration α oscillatingRotationCocycle 0 = 1 := by
  refine tendsto_nhds_unique ((isAnalyticCocycle_oscillatingRotationCocycle
    zero_lt_one).tendsto_acceleration α ⟨by norm_num, by norm_num⟩) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [zero_add, complexifiedLyapunov_oscillatingRotationCocycle,
    complexifiedLyapunov_oscillatingRotationCocycle, abs_zero, mul_zero, sub_zero, abs_of_pos hh]
  field_simp [Real.two_pi_pos.ne', hh.ne']

/-- `oscillatingRotationCocycle` lies in Avila's critical regime on every strip $S_{\delta_0}$. -/
theorem isCritical_oscillatingRotationCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (α : ℝ) :
    TransferCocycle.IsCritical δ₀ α oscillatingRotationCocycle := by
  have hA := isAnalyticCocycle_oscillatingRotationCocycle hδ₀
  have hL0 : TransferCocycle.complexifiedLyapunov α oscillatingRotationCocycle 0 = 0 := by
    rw [complexifiedLyapunov_oscillatingRotationCocycle, abs_zero, mul_zero]
  have h0 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
  exact isCritical_of_lyapunov_zero_and_accel_pos hA hasRealSlice_oscillatingRotationCocycle
    (fun huh ↦ by
      have := huh.qpLyapunov_pos (hA.continuous_complexifiedSlice h0)
        (hA.periodic_complexifiedSlice h0)
      rw [TransferCocycle.complexifiedLyapunov_apply] at hL0; linarith)
    hL0 (by rw [acceleration_oscillatingRotationCocycle_zero]; exact zero_lt_one)

/-- `oscillatingRotationCocycle` is not subcritical. -/
theorem not_isSubcritical_oscillatingRotationCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (α : ℝ) :
    ¬ TransferCocycle.IsSubcritical δ₀ α oscillatingRotationCocycle := fun hsub ↦
  TransferCocycle.not_isSubcritical_and_isCritical
    ⟨hsub, isCritical_oscillatingRotationCocycle hδ₀ α⟩

/-- `oscillatingRotationCocycle` is not almost reducible on any strip $S_{\delta_0}$. -/
theorem not_isAlmostReducible_oscillatingRotationCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (α : ℝ) :
    ¬ TransferCocycle.IsAlmostReducible δ₀ α oscillatingRotationCocycle := fun har ↦
  not_isSubcritical_oscillatingRotationCocycle hδ₀ α (har.isSubcritical
    (isAnalyticCocycle_oscillatingRotationCocycle hδ₀) hasRealSlice_oscillatingRotationCocycle
    (isCritical_oscillatingRotationCocycle hδ₀ α).2.2.1)

/-- Anti-periodic analytic $\mathrm{PSL}(2, \mathbb{C})$ strip conjugacy $B(z) = R(\pi z)$. -/
noncomputable def antiPeriodicRotationLift (z : ℂ) : SL2ℂ := rotSL2 Real.pi z
@[simp, grind =]
lemma coe_antiPeriodicRotationLift (z : ℂ) :
    (antiPeriodicRotationLift z : Mat2ℂ) =
      Matrix.of ![![Complex.cos (Real.pi * z), -Complex.sin (Real.pi * z)],
        ![Complex.sin (Real.pi * z), Complex.cos (Real.pi * z)]] := by rfl

/-- `antiPeriodicRotationLift` is a holomorphic strip conjugacy realizing $\sigma = -1$. -/
theorem isStripConjugacy_antiPeriodicRotationLift {η : ℝ} (hη : 0 < η) :
    TransferCocycle.IsStripConjugacy η antiPeriodicRotationLift :=
  TransferCocycle.isStripConjugacy_iff.mpr ⟨hη, differentiableOn_rotSL2 _ _, -1, Or.inr rfl,
    fun z _ ↦ by
      ext i j; have harg : (Real.pi : ℂ) * (z + 1) = (Real.pi : ℂ) * z + Real.pi := by ring
      fin_cases i <;> fin_cases j <;> simp [harg, Complex.cos_add_pi, Complex.sin_add_pi]⟩

/-- Constant quarter-turn elliptic cocycle `![![0, -1], ![1, 0]]`. -/
def constQuarterTurnCocycle (_ : ℂ) : SL2ℂ :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
@[simp, grind =]
lemma coe_constQuarterTurnCocycle (z : ℂ) :
    (constQuarterTurnCocycle z : Mat2ℂ) = Matrix.of ![![0, -1], ![1, 0]] := by rfl

/-- `constQuarterTurnCocycle` is almost reducible on every strip $S_{\delta_0}$. -/
theorem isAlmostReducible_constQuarterTurnCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (α : ℝ) :
    TransferCocycle.IsAlmostReducible δ₀ α constQuarterTurnCocycle :=
  TransferCocycle.isAlmostReducible_iff.mpr ⟨δ₀ / 2, constQuarterTurnCocycle 0,
    TransferCocycle.isAlmostReducibleOn_const (half_pos hδ₀) (half_lt_self hδ₀) α _⟩

/-- `constQuarterTurnCocycle` lies in Avila's subcritical regime on every strip $S_{\delta_0}$. -/
theorem isSubcritical_constQuarterTurnCocycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (α : ℝ) :
    TransferCocycle.IsSubcritical δ₀ α constQuarterTurnCocycle := by
  have hA : TransferCocycle.IsAnalyticCocycle δ₀ constQuarterTurnCocycle :=
    TransferCocycle.isAnalyticCocycle_iff.mpr ⟨hδ₀, differentiableOn_const _, fun _ _ ↦ rfl⟩
  have har := TransferCocycle.isAlmostReducibleOn_const (half_pos hδ₀) (half_lt_self hδ₀) α
    (constQuarterTurnCocycle 0)
  exact har.isSubcritical hA
    (TransferCocycle.hasRealSlice_iff.mpr fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (by rw [har.isUniformlyHyperbolic_iff_trace hA]; simp [Matrix.trace_fin_two])

/-! #### Free Discrete Laplacian (`discreteSchrodinger 0`) and Identity Operator Witnesses -/

section FreeLaplacianAndDiagonal

private local instance instFactZeroLtOneFreeLaplacian : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
local notation "𝕋₁" => AddCircle (1 : ℝ)
local notation "μ𝕋" => (@AddCircle.haarAddCircle (1 : ℝ) _)
local notation "L²𝕋" => Lp ℂ 2 μ𝕋

private noncomputable abbrev fourierU : L²𝕋 ≃ₗᵢ[ℂ] ℓ²ℤ := (AddCircle.fourierBasis (T :=
    (1 : ℝ))).repr
private noncomputable def freeCosSymbol : C(𝕋₁, ℝ) :=
  ⟨fun z ↦ (AddCircle.fourier (T := (1 : ℝ)) 1 z + AddCircle.fourier (T :=
      (1 : ℝ)) (-1) z).re, by fun_prop⟩
private noncomputable def freeCosComplex : C(𝕋₁, ℂ) :=
  ⟨fun z ↦ (freeCosSymbol z : ℂ), Complex.continuous_ofReal.comp freeCosSymbol.continuous⟩
private lemma ofReal_freeCosSymbol_coe (t : ℝ) :
    AddCircle.fourier (T := (1 : ℝ)) 1 (t : 𝕋₁) + AddCircle.fourier (T := (1 : ℝ)) (-1) (t : 𝕋₁) =
      ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by
  simp only [AddCircle.fourier_coe_apply, Int.cast_one, Int.cast_neg]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 * (t : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * -1 * (t : ℂ) / ((1 : ℝ) : ℂ) =
      -((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
private lemma freeCosSymbol_coe (t : ℝ) :
    freeCosSymbol (t : 𝕋₁) = 2 * Real.cos (2 * Real.pi * t) := by
  change (AddCircle.fourier (T := (1 : ℝ)) 1 (t : 𝕋₁) + AddCircle.fourier (T :=
      (1 : ℝ)) (-1) (t : 𝕋₁)).re = _
  rw [ofReal_freeCosSymbol_coe, Complex.ofReal_re]
private lemma memLp_mul_cont (f : C(𝕋₁, ℂ)) (g : L²𝕋) : MemLp (fun z ↦ f z * g z) 2 μ𝕋 :=
  (Lp.memLp g).of_le_mul (c := ‖f‖)
    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (norm_nonneg _))
private noncomputable def circleMulCLM (f : C(𝕋₁, ℂ)) : L²𝕋 →L[ℂ] L²𝕋 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mul_cont f g).toLp _
      map_add' := fun g₁ g₂ ↦ (MemLp.toLp_congr _ _ ((Lp.coeFn_add g₁ g₂).mono fun z hz ↦ by
        dsimp only [Pi.add_apply] at hz ⊢; rw [hz, mul_add])).trans
        (MemLp.toLp_add (memLp_mul_cont f g₁) (memLp_mul_cont f g₂))
      map_smul' := fun c g ↦ (MemLp.toLp_congr _ _ ((Lp.coeFn_smul c g).mono fun z hz ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul] at hz ⊢; rw [hz]; ring)).trans
        (MemLp.toLp_const_smul c (memLp_mul_cont f g)) }
    ‖f‖ fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp, Lp.norm_def]
      simpa [ENNReal.toReal_mul, ENNReal.smul_def] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp g).eLpNorm_ne_top)
        (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖f‖₊) (g := (g : 𝕋₁ → ℂ))
          (memLp_mul_cont f g).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
            rw [← NNReal.coe_le_coe]; push_cast; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (norm_nonneg _)) 2)
private lemma circleMulCLM_coeFn (f : C(𝕋₁, ℂ)) (g : L²𝕋) :
    circleMulCLM f g =ᵐ[μ𝕋] fun z ↦ f z * g z := MemLp.coeFn_toLp (memLp_mul_cont f g)
private lemma circleMulCLM_eq_of_ae {f : C(𝕋₁, ℂ)} {g h : L²𝕋}
    (heq : (fun z ↦ f z * g z) =ᵐ[μ𝕋] h) : circleMulCLM f g = h :=
  Lp.ext_iff.mpr ((circleMulCLM_coeFn f g).trans heq)
private noncomputable def fourierMul : C(𝕋₁, ℂ) →⋆ₐ[ℂ] (ℓ²ℤ →L[ℂ] ℓ²ℤ) where
  toFun f := fourierU.toLinearIsometry.toContinuousLinearMap ∘L
    (circleMulCLM f ∘L fourierU.symm.toLinearIsometry.toContinuousLinearMap)
  map_one' := by
    ext1 ψ; change fourierU (circleMulCLM 1 (fourierU.symm ψ)) = ψ
    rw [circleMulCLM_eq_of_ae (Eventually.of_forall fun _ ↦ one_mul _), fourierU.apply_symm_apply]
  map_mul' f₁ f₂ := by
    ext1 ψ; change fourierU (circleMulCLM (f₁ * f₂) (fourierU.symm ψ)) =
      fourierU (circleMulCLM f₁ (fourierU.symm (fourierU (circleMulCLM f₂ (fourierU.symm ψ)))))
    rw [fourierU.symm_apply_apply]; congr 1
    exact circleMulCLM_eq_of_ae (by
      filter_upwards [circleMulCLM_coeFn f₁ _, circleMulCLM_coeFn f₂ (fourierU.symm ψ)] with z h1 h2
      rw [h1, h2]; simp [mul_assoc])
  map_zero' := by
    ext1 ψ; change fourierU (circleMulCLM 0 (fourierU.symm ψ)) = 0
    rw [circleMulCLM_eq_of_ae (h := 0) ((Lp.coeFn_zero ℂ 2 μ𝕋).mono fun _ _ ↦ by simp), map_zero]
  map_add' f₁ f₂ := by
    ext1 ψ; change fourierU (circleMulCLM (f₁ + f₂) (fourierU.symm ψ)) =
      fourierU (circleMulCLM f₁ (fourierU.symm ψ)) + fourierU (circleMulCLM f₂ (fourierU.symm ψ))
    rw [← map_add]; congr 1
    exact circleMulCLM_eq_of_ae (by
      filter_upwards [Lp.coeFn_add (circleMulCLM f₁ _) _, circleMulCLM_coeFn f₁ (fourierU.symm ψ),
        circleMulCLM_coeFn f₂ (fourierU.symm ψ)] with z ha h1 h2
      rw [ha, Pi.add_apply, h1, h2]; simp [add_mul])
  commutes' c := by
    ext1 ψ; change fourierU (circleMulCLM (algebraMap ℂ C(𝕋₁, ℂ) c) (fourierU.symm ψ)) = c • ψ
    rw [circleMulCLM_eq_of_ae ((Lp.coeFn_smul c (fourierU.symm ψ)).mono fun _ h ↦ h.symm),
      map_smul, fourierU.apply_symm_apply]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_
    change ⟪fourierU (circleMulCLM (star f) (fourierU.symm u)), v⟫_ℂ =
      ⟪u, fourierU (circleMulCLM f (fourierU.symm v))⟫_ℂ
    rw [← fourierU.symm.inner_map_map (fourierU _), ← fourierU.symm.inner_map_map u,
      fourierU.symm_apply_apply, fourierU.symm_apply_apply, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [circleMulCLM_coeFn (star f) (fourierU.symm u),
      circleMulCLM_coeFn f (fourierU.symm v)] with z h1 h2
    rw [h1, h2]; simp only [RCLike.inner_apply, ContinuousMap.star_apply, RCLike.star_def,
      map_mul, Complex.conj_conj]; ring
private lemma fourierBasis_repr_symm_single (k : ℤ) :
    fourierU.symm (lp.single 2 k (1 : ℂ)) = AddCircle.fourierBasis (T := (1 : ℝ)) k :=
  fourierU.injective (by rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self])
private lemma discreteSchrodinger_zero_eq_fourierMul :
    JacobiOperator.discreteSchrodinger 0 = fourierMul freeCosComplex := by
  have hsingle : ∀ k : ℤ, JacobiOperator.discreteSchrodinger 0 (lp.single 2 k (1 : ℂ)) =
      fourierMul freeCosComplex (lp.single 2 k (1 : ℂ)) := fun k ↦ by
    change _ = fourierU (circleMulCLM freeCosComplex (fourierU.symm (lp.single 2 k (1 : ℂ))))
    rw [fourierBasis_repr_symm_single k,
      circleMulCLM_eq_of_ae (h := AddCircle.fourierBasis (T := (1 : ℝ)) (k + 1) +
        AddCircle.fourierBasis (T := (1 : ℝ)) (k - 1)) (by
      filter_upwards [Lp.coeFn_add (AddCircle.fourierBasis (T := (1 : ℝ)) (k + 1)) _,
        AddCircle.coeFn_fourierLp (T := (1 : ℝ)) 2 k, AddCircle.coeFn_fourierLp (T :=
            (1 : ℝ)) 2 (k + 1),
        AddCircle.coeFn_fourierLp (T := (1 : ℝ)) 2 (k - 1)] with z hadd hk hkp hkm
      rw [hadd, Pi.add_apply, AddCircle.coe_fourierBasis, hk, hkp, hkm]
      have hcos : freeCosComplex z =
          AddCircle.fourier (T := (1 : ℝ)) 1 z + AddCircle.fourier (T := (1 : ℝ)) (-1) z := by
        induction z using QuotientAddGroup.induction_on with
        | H t => change (freeCosSymbol (t : 𝕋₁) : ℂ) = _
                 rw [freeCosSymbol_coe, ofReal_freeCosSymbol_coe]
      rw [hcos, add_mul, show (k + 1 : ℤ) = 1 + k by omega, show (k - 1 : ℤ) = -1 + k by omega,
        AddCircle.fourier_add, AddCircle.fourier_add]), map_add]
    ext n; rw [JacobiOperator.discreteSchrodinger_apply, FunLike.coe_add, Pi.add_apply,
      (AddCircle.fourierBasis (T := (1 : ℝ))).repr_self, (AddCircle.fourierBasis (T :=
          (1 : ℝ))).repr_self]
    simp only [lp.single_apply, Pi.single_apply, FunLike.coe_zero, Pi.zero_apply,
      Complex.ofReal_zero, zero_mul, add_zero]; split_ifs <;> first | omega | norm_num
  ext1 ψ; have hsum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ψ
  refine (hsum.map _ (JacobiOperator.discreteSchrodinger 0).continuous).unique ?_
  rw [show (JacobiOperator.discreteSchrodinger 0 ∘ fun i ↦ lp.single 2 i (ψ i)) =
      (fourierMul freeCosComplex ∘ fun i ↦ lp.single 2 i (ψ i)) from funext fun k ↦ by
    have hsc : lp.single 2 k (ψ k) = ψ k • (lp.single 2 k (1 : ℂ) : ℓ²ℤ) := by
      ext n; by_cases h : n = k <;> simp [lp.single_apply, h]
    simp only [Function.comp_apply, hsc, map_smul, hsingle k]]
  exact hsum.map _ (fourierMul freeCosComplex).continuous

/-- Exact spectrum $\mathrm{spec}_{\mathbb{R}}(H_0) = [-2, 2]$ of the free discrete Laplacian. -/
theorem spectrum_discreteSchrodinger_zero :
    spectrum ℝ (JacobiOperator.discreteSchrodinger 0) = Icc (-2 : ℝ) 2 := by
  refine Subset.antisymm (by simpa [JacobiOperator.discreteSchrodinger_def] using
      JacobiOperator.spectrum_real_jacobiOperator_subset_Icc 1 0) fun E hE ↦ ?_
  by_contra hnot; obtain ⟨u, hu⟩ := not_not.mp hnot
  let Tinv : ℓ²ℤ →L[ℂ] ℓ²ℤ := u.inv
  let hE_fn : C(𝕋₁, ℂ) := algebraMap ℂ C(𝕋₁, ℂ) (E : ℂ) - freeCosComplex
  have hsub : (u : ℓ²ℤ →L[ℂ] ℓ²ℤ) = fourierMul hE_fn := by
    rw [hu, discreteSchrodinger_zero_eq_fourierMul, map_sub, AlgHomClass.commutes]; rfl
  have hlb : ∀ g : L²𝕋, ‖g‖ ≤ ‖Tinv‖ * ‖circleMulCLM hE_fn g‖ := fun g ↦ by
    have hmul : (u : ℓ²ℤ →L[ℂ] ℓ²ℤ) (fourierU g) = fourierU (circleMulCLM hE_fn g) := by
      rw [hsub]; change fourierU (circleMulCLM hE_fn (fourierU.symm (fourierU g))) = _
      rw [fourierU.symm_apply_apply]
    have hback : Tinv ((u : ℓ²ℤ →L[ℂ] ℓ²ℤ) (fourierU g)) = fourierU g :=
      congrArg (fun f : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ f (fourierU g)) u.inv_val
    calc ‖g‖ = ‖Tinv ((u : ℓ²ℤ →L[ℂ] ℓ²ℤ) (fourierU g))‖ := by rw [hback, fourierU.norm_map]
      _ ≤ ‖Tinv‖ * ‖circleMulCLM hE_fn g‖ := by
        simpa [hmul, fourierU.norm_map] using
          ContinuousLinearMap.le_opNorm Tinv ((u : ℓ²ℤ →L[ℂ] ℓ²ℤ) (fourierU g))
  let C : ℝ := ‖Tinv‖ + 1; let θ₀ : ℝ := Real.arccos (E / 2) / (2 * Real.pi)
  have hcos_θ₀ : freeCosSymbol (θ₀ : 𝕋₁) = E := by
    rw [freeCosSymbol_coe, show 2 * Real.pi * θ₀ = Real.arccos (E / 2) by
      dsimp [θ₀]; field_simp [Real.two_pi_pos.ne'],
      Real.cos_arccos (by linarith [hE.1]) (by linarith [hE.2])]; ring
  let W : Set 𝕋₁ := {z | |freeCosSymbol z - E| < (2 * C)⁻¹}
  have hW_open : IsOpen W := isOpen_lt
    (continuous_abs.comp (freeCosSymbol.continuous.sub continuous_const)) continuous_const
  have hW_pos := hW_open.measure_pos μ𝕋 ⟨(θ₀ : 𝕋₁), by
    simp only [W, mem_ofPred_eq, hcos_θ₀, sub_self, abs_zero]; positivity⟩
  have hW_nm := hW_open.measurableSet.nullMeasurableSet (μ := μ𝕋)
  let g : L²𝕋 := (memLp_indicator_const 2 hW_nm (1 : ℂ) (Or.inr (measure_ne_top _ W))).toLp _
  have hg_pos : 0 < ‖g‖ := by
    rw [Lp.norm_toLp, eLpNorm_indicator_const (p := 2) hW_nm (by norm_num) (by norm_num)]
    simp only [eNorm_one, one_mul, ENNReal.toReal_ofNat]
    exact ENNReal.toReal_pos (ENNReal.rpow_pos hW_pos (measure_ne_top _ W)).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ W))
  have hmul_le : ‖circleMulCLM hE_fn g‖ ≤ (2 * C)⁻¹ * ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have hnorm : ‖(2 * C)⁻¹‖ = (2 * C)⁻¹ := Real.norm_of_nonneg (by positivity)
    simpa [ENNReal.toReal_mul, ENNReal.smul_def, abs_of_pos (by positivity : (0 : ℝ) < C)] using
      ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp g).eLpNorm_ne_top)
      (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖(2 * C)⁻¹‖₊) (g := (g : 𝕋₁ → ℂ))
        (Lp.aestronglyMeasurable _) (by
          filter_upwards [circleMulCLM_coeFn hE_fn g, MemLp.coeFn_toLp (memLp_indicator_const 2
            hW_nm (1 : ℂ) (Or.inr (measure_ne_top _ W)))] with z h1 h2
          rw [h1, h2, ← NNReal.coe_le_coe]; push_cast; rw [hnorm]
          by_cases hz : z ∈ W
          · change ‖((E : ℂ) - (freeCosSymbol z : ℂ)) * W.indicator (fun _ ↦ (1 : ℂ)) z‖ ≤ _
            simp only [indicator_of_mem hz, mul_one, norm_one]
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            exact (hz : |freeCosSymbol z - E| < (2 * C)⁻¹).le
          · simp [indicator_of_notMem hz]) 2)
  have hstrict : ‖Tinv‖ * (2 * C)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity : (0 : ℝ) < 2 * C)]
    dsimp [C]; linarith [norm_nonneg Tinv]
  nlinarith [(hlb g).trans (mul_le_mul_of_nonneg_left hmul_le (norm_nonneg _)),
    mul_lt_mul_of_pos_right hstrict hg_pos]

/-- Sharpness witness: at $\lambda = 0$, the Almost Mathieu spectrum $[-2, 2]$ is not Cantor. -/
theorem not_isCantorSet_almostMathieuSpectrum_zero (α : ℝ) :
    ¬ IsCantorSet (almostMathieuSpectrum 0 α) := by
  rw [almostMathieuSpectrum_def, qpSchrodingerSpectrum_def, ← almostMathieuOperator_def,
    almostMathieuOperator_zero, spectrum_discreteSchrodinger_zero]
  exact fun h ↦ (by norm_num : (-2 : ℝ) ≠ 2) (h.2.2.2 _ Subset.rfl isPreconnected_Icc
    (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)))

private lemma haarAddCircle_preimage_freeCosSymbol_eq_zero {B : Set ℝ} (hB : MeasurableSet B)
    (hB0 : volume B = 0) : μ𝕋 (freeCosSymbol ⁻¹' B) = 0 := by
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.cos (2 * Real.pi * t)
  have hmeas_φ : Measurable φ := by fun_prop
  rw [show μ𝕋 = volume by simpa using (@AddCircle.volume_eq_smul_haarAddCircle (1 : ℝ) _).symm,
    ← lintegral_indicator_one (freeCosSymbol.continuous.measurable hB),
    ← AddCircle.lintegral_preimage (T := (1 : ℝ)) 0,
    show (fun t : ℝ ↦ (freeCosSymbol ⁻¹' B).indicator (1 : 𝕋₁ → ℝ≥0∞) (t : 𝕋₁)) =
        (φ ⁻¹' B).indicator 1 from funext fun t ↦ by
      by_cases h : φ t ∈ B <;> simp [Set.indicator, freeCosSymbol_coe, φ, h],
    zero_add, lintegral_indicator_one (hmeas_φ hB), Measure.restrict_apply (hmeas_φ hB)]
  let s₁ := φ ⁻¹' B ∩ Ioo (0 : ℝ) (1 / 2)
  have hs₁ : MeasurableSet s₁ := (hmeas_φ hB).inter measurableSet_Ioo
  have hs₁_zero : volume s₁ = 0 := by
    have hint0 : ∫⁻ x in s₁, ENNReal.ofReal (4 * Real.pi * Real.sin (2 * Real.pi * x)) = 0 := by
      have h := MeasureTheory.lintegral_deriv_eq_volume_image_of_antitoneOn
        (f' := fun x ↦ -(4 * Real.pi * Real.sin (2 * Real.pi * x))) hs₁
        (fun x _ ↦ (((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul 2).hasDerivWithinAt.congr_deriv
            (by ring))
        (fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi
          (by nlinarith [hx.2.1, Real.pi_pos]) (by nlinarith [hy.2.2, Real.pi_pos])
          (by nlinarith [Real.pi_pos])) zero_le_two)
      simpa only [neg_neg] using h.trans (measure_mono_null (image_subset_iff.mpr fun _ hx ↦ hx.1)
        hB0)
    exact measure_mono_null
      (t := {x : ℝ | x ∈ s₁ ∧ ENNReal.ofReal (4 * Real.pi * Real.sin (2 * Real.pi * x)) ≠ 0})
      (fun x hx ↦ ⟨hx, (ENNReal.ofReal_pos.mpr (mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.2.1, Real.pi_pos])
          (by nlinarith [hx.2.2, Real.pi_pos])))).ne'⟩)
      (by simpa [ae_iff] using (ae_restrict_iff' hs₁).mp ((lintegral_eq_zero_iff (by fun_prop)).mp
        hint0))
  have hs₂_zero : volume (φ ⁻¹' B ∩ Ioo (1 / 2 : ℝ) 1) = 0 := by
    rw [show φ ⁻¹' B ∩ Ioo (1 / 2 : ℝ) 1 = (fun t : ℝ ↦ 1 - t) ⁻¹' s₁ by
      ext t; simp only [s₁, mem_preimage, mem_inter_iff, mem_Ioo, show φ (1 - t) = φ t by
        dsimp [φ]; rw [mul_sub, mul_one, Real.cos_two_pi_sub]]
      exact ⟨fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩,
      (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage hs₁.nullMeasurableSet,
      hs₁_zero]
  exact measure_mono_null (by
    rintro t ⟨htB, ht0, ht1⟩; rcases lt_trichotomy t (1 / 2) with h | rfl | h
    · exact Or.inl (Or.inl ⟨htB, ht0, h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact ht1.eq_or_lt.elim (fun e ↦ Or.inr (Or.inr e)) (fun h1 ↦ Or.inl (Or.inr ⟨htB, h, h1⟩)) :
    φ ⁻¹' B ∩ Ioc 0 1 ⊆ s₁ ∪ (φ ⁻¹' B ∩ Ioo (1 / 2) 1) ∪ ({1 / 2, 1} : Set ℝ))
    (measure_union_null (measure_union_null hs₁_zero hs₂_zero)
      ((Set.toFinite _).measure_zero volume))

/-- Negative witness: `JacobiOperator.discreteSchrodinger 0` fails `HasAndersonLocalization`. -/
theorem not_hasAndersonLocalization_discreteSchrodinger_zero :
    ¬ HasAndersonLocalization (JacobiOperator.discreteSchrodinger 0) := fun hloc ↦ by
  have hno_eig : {ψ : ℓ²ℤ |
      ∃ E : ℝ, IsExponentiallyDecayingEigenvec (JacobiOperator.discreteSchrodinger 0) E ψ} = ∅ := by
    ext ψ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨E, hne, heig, _⟩
    let g := fourierU.symm ψ
    have hg_eig : circleMulCLM freeCosComplex g = (E : ℂ) • g := by
      have h := congrArg fourierU.symm heig
      rw [discreteSchrodinger_zero_eq_fourierMul, map_smul] at h; simpa [fourierMul, g] using h
    have hae_mul : ∀ᵐ z ∂μ𝕋, ((freeCosSymbol z - E : ℝ) : ℂ) * g z = 0 := by
      filter_upwards [circleMulCLM_coeFn freeCosComplex g, Lp.coeFn_smul (E : ℂ) g] with z h1 h2
      have h3 : (freeCosSymbol z : ℂ) * g z = (E : ℂ) * g z :=
        (show ((E : ℂ) • g) z = (freeCosSymbol z : ℂ) * g z from hg_eig ▸ h1).symm.trans h2
      push_cast; linear_combination h3
    have hae_ne : ∀ᵐ z ∂μ𝕋, freeCosSymbol z ≠ E := ae_iff.mpr <| by
      simpa only [not_not, show {a : 𝕋₁ | freeCosSymbol a = E} = freeCosSymbol ⁻¹' {E} from rfl]
        using haarAddCircle_preimage_freeCosSymbol_eq_zero (measurableSet_singleton E)
          Real.volume_singleton
    have hg0 : g = 0 := Lp.ext_iff.mpr <| EventuallyEq.trans (by
      filter_upwards [hae_mul, hae_ne] with z hmul hnz
      exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hnz)))
      (Lp.coeFn_zero ℂ 2 _).symm
    exact hne (by rw [← fourierU.apply_symm_apply ψ]; change fourierU g = 0; rw [hg0, map_zero])
  have htop := hloc.2
  rw [hno_eig, Submodule.span_empty, IsClosed.submodule_topologicalClosure_eq isClosed_singleton]
    at htop
  have h0 : originBasisVec 0 = 0 := by
    rw [(Submodule.mem_bot ℂ).mp (show originBasisVec ∈ (⊥ : Submodule ℂ ℓ²ℤ) from
      htop.symm ▸ Submodule.mem_top)]; rfl
  simp [originBasisVec] at h0

/-- Positive witness: `JacobiOperator.discreteSchrodinger 0` has purely AC spectrum on $\mathbb{R}$.
-/
theorem isPurelyAbsolutelyContinuousOn_discreteSchrodinger_zero :
    (PaperLib.JacobiOperator.schrodingerSpectralPVM 0).IsPurelyAbsolutelyContinuousOn univ := by
  let H₀ := JacobiOperator.jacobiOperator 1 0
  have hH₀ := JacobiOperator.isSelfAdjoint_jacobiOperator 1 0; have := hH₀.isStarNormal
  have hmem_spec : ∀ z : 𝕋₁, (freeCosSymbol z : ℂ) ∈ spectrum ℂ H₀ := fun z ↦ by
    rw [JacobiOperator.spectrum_complex_jacobiOperator_eq_image_real,
      ← JacobiOperator.discreteSchrodinger_def, spectrum_discreteSchrodinger_zero]
    refine ⟨freeCosSymbol z, ?_, rfl⟩
    induction z using QuotientAddGroup.induction_on with
    | H t => rw [freeCosSymbol_coe]; exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * t)],
        by linarith [Real.cos_le_one (2 * Real.pi * t)]⟩
  let κ : C(𝕋₁, spectrum ℂ H₀) := ⟨fun z ↦ ⟨(freeCosSymbol z : ℂ), hmem_spec z⟩,
    (Complex.continuous_ofReal.comp freeCosSymbol.continuous).subtype_mk hmem_spec⟩
  let Φ : C(spectrum ℂ H₀, ℂ) →⋆ₐ[ℂ] (ℓ²ℤ →L[ℂ] ℓ²ℤ) :=
    fourierMul.comp (ContinuousMap.compStarAlgHom' ℂ ℂ κ)
  have hcontΦ : Continuous Φ := Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hd ↦ by
    rw [dist_eq_norm, ← map_sub]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (g - f)) fun ψ ↦ ?_).trans_lt
      (by rwa [← dist_eq_norm])
    change ‖fourierU (circleMulCLM ((g - f).comp κ) (fourierU.symm ψ))‖ ≤ _
    rw [fourierU.norm_map]; refine ((circleMulCLM _).le_opNorm (fourierU.symm ψ)).trans ?_
    rw [fourierU.symm.norm_map]
    exact mul_le_mul_of_nonneg_right ((LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans
      ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ (g - f).norm_coe_le_norm (κ z)))
      (norm_nonneg ψ)⟩
  have hcfc : ∀ f : C(spectrum ℂ H₀, ℂ), cfcHom (a := H₀) hH₀.isStarNormal f = Φ f := fun f ↦
    DFunLike.congr_fun (ContinuousMap.UniqueHom.eq_of_continuous_of_map_id (spectrum ℂ H₀)
      (cfcHom (a := H₀) hH₀.isStarNormal) Φ (cfcHom_continuous _) hcontΦ
      ((cfcHom_id _).trans ((congrArg fourierMul (ContinuousMap.ext fun _ ↦ rfl)).trans
        (discreteSchrodinger_zero_eq_fourierMul.symm.trans
          (JacobiOperator.discreteSchrodinger_def 0))).symm)) f
  have hsingle_ac : ∀ k : ℤ,
      (PaperLib.JacobiOperator.schrodingerScalarMeasure 0 (lp.single 2 k (1 : ℂ))).restrict univ ≪
        volume := fun k ↦ by
    rw [Measure.restrict_univ]
    have : IsFiniteMeasure (Measure.map κ μ𝕋) := Measure.isFiniteMeasure_map μ𝕋 κ
    have hdiag_eq : Measure.map κ μ𝕋 = H₀.diagMeasure (lp.single 2 k (1 : ℂ)) :=
      (H₀.eq_diagMeasure_iff (lp.single 2 k (1 : ℂ)) (Measure.map κ μ𝕋)).mpr fun f ↦ by
        rw [hcfc f]; let e_k : ℓ²ℤ := lp.single 2 k (1 : ℂ)
        change ∫ w, f w ∂(Measure.map κ μ𝕋) =
          ⟪e_k, fourierU (circleMulCLM (f.comp κ) (fourierU.symm e_k))⟫_ℂ
        rw [← fourierU.symm.inner_map_map e_k, fourierU.symm_apply_apply,
          fourierBasis_repr_symm_single k, L2.inner_def,
          integral_map κ.continuous.aemeasurable f.continuous.aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [circleMulCLM_coeFn (f.comp κ) (AddCircle.fourierBasis (T := (1 : ℝ)) k),
          AddCircle.coeFn_fourierLp (T := (1 : ℝ)) 2 k] with z hz hk
        rw [hz, AddCircle.coe_fourierBasis, hk, RCLike.inner_apply, ContinuousMap.comp_apply,
          mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, AddCircle.fourier_apply,
          Circle.norm_coe, one_pow, Complex.ofReal_one, mul_one]
    have hmeas_eq : PaperLib.JacobiOperator.schrodingerScalarMeasure 0 (lp.single 2 k (1 : ℂ)) =
        Measure.map freeCosSymbol μ𝕋 := by
      rw [PaperLib.JacobiOperator.schrodingerScalarMeasure_def,
        PaperLib.JacobiOperator.jacobiScalarMeasure_def,
        PaperLib.JacobiOperator.jacobiSpectralPVM_def]
      change (H₀.realSpectralPVM hH₀).diag _ = _
      rw [H₀.realSpectralPVM_diag hH₀ _, ← hdiag_eq,
        Measure.map_map (by fun_prop : Measurable fun z : spectrum ℂ H₀ ↦ (z : ℂ).re)
          κ.continuous.measurable]; rfl
    exact hmeas_eq ▸ Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
      rw [Measure.map_apply freeCosSymbol.continuous.measurable hs]
      exact haarAddCircle_preimage_freeCosSymbol_eq_zero hs hs0
  exact (PaperLib.JacobiOperator.isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_iff 0
    MeasurableSet.univ).mpr ⟨hsingle_ac 0, hsingle_ac 1⟩

/-- Positive witness: `JacobiOperator.jacobiOperator 0 1` satisfies `HasAndersonLocalization`. -/
theorem hasAndersonLocalization_jacobiOperator_zero_one :
    HasAndersonLocalization (JacobiOperator.jacobiOperator 0 1) := by
  refine hasAndersonLocalization_iff.mpr ⟨JacobiOperator.isSelfAdjoint_jacobiOperator 0 1,
    eq_top_iff.mpr fun ψ _ ↦ mem_closure_of_tendsto
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ψ)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun k _ ↦ ?_)⟩
  rw [show lp.single 2 k (ψ k) = ψ k • (lp.single 2 k (1 : ℂ) : ℓ²ℤ) by
    ext n; by_cases h : n = k <;> simp [lp.single_apply, h]]
  exact Submodule.smul_mem _ _ <| Submodule.subset_span ⟨1,
    fun h0 ↦ by simpa [lp.single_apply] using congrArg (fun f : ℓ²ℤ ↦ f k) h0,
    by ext n; simp [JacobiOperator.jacobiOperator_apply],
    Real.exp |(k : ℝ)|, Real.exp_pos _, 1, zero_lt_one, fun n ↦ by
      by_cases h : n = k
      · subst h; simp [lp.single_apply, ← Real.exp_add]
      · simp only [lp.single_apply, Pi.single_eq_of_ne h, norm_zero]; positivity⟩

/-- Negative witness: `JacobiOperator.jacobiOperator 0 1` is not purely AC on $\mathbb{R}$. -/
theorem not_isPurelyAbsolutelyContinuousOn_jacobiOperator_zero_one :
    ¬ (PaperLib.JacobiOperator.jacobiSpectralPVM 0 1).IsPurelyAbsolutelyContinuousOn univ :=
  fun hac ↦ by
  let P := PaperLib.JacobiOperator.jacobiSpectralPVM 0 1
  let T := JacobiOperator.jacobiOperator 0 1
  have hT := JacobiOperator.isSelfAdjoint_jacobiOperator 0 1; have := hT.isStarNormal
  have h0 : P.diag originBasisVec {1} = 0 := by
    have h := (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp hac originBasisVec
    rw [Measure.restrict_univ] at h; exact h Real.volume_singleton
  have hker : P.diag originBasisVec ({1} : Set ℝ)ᶜ = 0 := by
    rw [← P.proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton 1),
      ← P.mem_range_proj_iff (measurableSet_singleton 1)]
    dsimp only [P]; rw [PaperLib.JacobiOperator.jacobiSpectralPVM_def,
      ← T.ker_sub_smul_eq_range_realSpectralPVM_singleton hT 1]
    ext n; simp [T, JacobiOperator.jacobiOperator_apply, originBasisVec]
  have huniv1 : P.diag originBasisVec univ = 1 := by
    dsimp only [P]; rw [PaperLib.JacobiOperator.jacobiSpectralPVM_def,
      T.realSpectralPVM_diag hT _,
      Measure.map_apply (by fun_prop : Measurable fun z : spectrum ℂ T ↦ (z : ℂ).re) .univ,
      preimage_univ, T.diagMeasure_univ originBasisVec, ← ofReal_norm,
      show ‖originBasisVec‖ = 1 by simp [originBasisVec]]; simp
  exact zero_ne_one <| (nonpos_iff_eq_zero.mp <|
    (measure_univ_le_add_compl (s := ({1} : Set ℝ))).trans_eq
      (by rw [h0, hker, add_zero])).symm.trans huniv1
end FreeLaplacianAndDiagonal
end PaperLib.Dynamics
