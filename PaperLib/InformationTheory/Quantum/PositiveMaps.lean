module

public import PaperLib.InformationTheory.QuantumChannel.Defs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Positive Matrix Maps, Russo–Dye Contractivity, and Complex Matrix Powers

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (and over `ℂ`), this
module extends `PaperLib.InformationTheory.QuantumEntropy.QuantumChannels` and
`PaperLib.InformationTheory.QuantumChannel.Defs` with composition and identity closure for
`Matrix.IsPositiveMap`, unital linear maps (`Matrix.IsUnitalMap`), positivity, trace-preservation,
and unitality of standard channels (`Matrix.unitaryChannel`, `Matrix.kroneckerRightLM`,
`Matrix.partialTraceRightCLM`, `Matrix.partialTraceLeftCLM`), duality equivalences for
`Matrix.adjointMap`, Russo–Dye `ℓ²` operator-norm contractivity for 1-positive unital maps
(`Matrix.l2_opNorm_map_le_of_isPositiveMap_isUnitalMap`), positive-semidefinite trace duality
(`Matrix.norm_trace_mul_map_posSemidef_le`), and complex powers of positive definite matrices
(`Matrix.PosDef.cpow`).

## Main declarations

- `Matrix.IsPositiveMap.id`, `Matrix.IsPositiveMap.comp`,
  `Matrix.IsDensityMatrix.map_of_isPositiveMap`, and `Matrix.IsUnitalMap` (with `isUnitalMap_def`,
  `isUnitalMap_iff`, `IsUnitalMap.map_one`, `IsUnitalMap.id`, `IsUnitalMap.comp`).
- `Matrix.isPositiveMap_unitaryChannel`, `Matrix.isTracePreservingMap_unitaryChannel`,
  `Matrix.isUnitalMap_unitaryChannel`, `Matrix.isUnitalMap_unitaryChannel_of_mem_unitaryGroup`,
  `Matrix.kroneckerRightLM`, `Matrix.partialTraceRightCLM`, and `Matrix.partialTraceLeftCLM`.
- `Matrix.isPositiveMap_adjointMap_iff` and `Matrix.isUnitalMap_adjointMap_iff`.
- `Matrix.l2_opNorm_map_le_of_isPositiveMap_isUnitalMap` and
  `Matrix.norm_trace_mul_map_posSemidef_le`.
- `Matrix.PosDef.cpow` with `cpow_def`, `cpow_zero`, `cpow_one`, `cpow_add`,
  `cpow_ofReal_eq_rpow`, `posDef_cpow_ofReal`, `conjTranspose_cpow`, `conj_cpow_ofReal`,
  `mem_unitaryGroup_cpow_pure_imag`, `differentiable_cpow`, and `norm_cpow_le_on_strip`.

## References

* Alain Joye, Marco Merkli, *The contact temperature of arbitrary quantum states*,
  arXiv:2606.31969 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### Section 1: Positive, Trace-Preserving, and Unital Map API -/

section PositiveMaps

variable {𝕜 m n k : Type*}

/-- The identity linear map on square matrices is positive. -/
theorem IsPositiveMap.id [RCLike 𝕜] :
    IsPositiveMap (LinearMap.id : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :=
  fun _ hX ↦ hX

/-- Composition of positive linear maps is positive. -/
theorem IsPositiveMap.comp [RCLike 𝕜] {Ψ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜}
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΨ : IsPositiveMap Ψ) (hΦ : IsPositiveMap Φ) : IsPositiveMap (Ψ.comp Φ) :=
  fun _ hX ↦ hΨ (hΦ hX)

/-- A positive, trace-preserving map sends density matrices to density matrices. -/
theorem IsDensityMatrix.map_of_isPositiveMap [RCLike 𝕜] [Fintype m] [Fintype n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hΦp hρ.posSemidef, (hΦt ρ).trans hρ.trace⟩

/-- A `𝕜`-linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` is *unital* if `Φ 1 = 1`. -/
def IsUnitalMap [Semiring 𝕜] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : Prop :=
  Φ 1 = 1

/-- Definitional expansion of `Matrix.IsUnitalMap`. -/
theorem isUnitalMap_def [Semiring 𝕜] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : IsUnitalMap Φ = (Φ 1 = 1) := by rfl

/-- Characterization of `Matrix.IsUnitalMap`. -/
@[simp, grind =]
theorem isUnitalMap_iff [Semiring 𝕜] [DecidableEq m] [DecidableEq n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} : IsUnitalMap Φ ↔ Φ 1 = 1 := by rfl

/-- Extracting `Φ 1 = 1` from `Matrix.IsUnitalMap Φ`. -/
theorem IsUnitalMap.map_one [Semiring 𝕜] [DecidableEq m] [DecidableEq n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsUnitalMap Φ) : Φ 1 = 1 :=
  hΦ

/-- The identity linear map on square matrices is unital. -/
theorem IsUnitalMap.id [Semiring 𝕜] [DecidableEq m] :
    IsUnitalMap (LinearMap.id : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :=
  isUnitalMap_iff.mpr rfl

/-- Composition of unital linear maps is unital. -/
theorem IsUnitalMap.comp [Semiring 𝕜] [DecidableEq m] [DecidableEq n] [DecidableEq k]
    {Ψ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜} {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΨ : IsUnitalMap Ψ) (hΦ : IsUnitalMap Φ) : IsUnitalMap (Ψ.comp Φ) := by
  simp [isUnitalMap_iff, hΦ.map_one, hΨ.map_one]

end PositiveMaps

/-! ### Standard Quantum Channels and Hilbert–Schmidt Duality -/

section ChannelsAndAdjoint

/-- Conjugation `unitaryChannel U : X ↦ U * X * Uᴴ` is positive for every `U : Matrix n m 𝕜`. -/
theorem isPositiveMap_unitaryChannel {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (U : Matrix n m 𝕜) : IsPositiveMap (unitaryChannel U) :=
  fun _ hX ↦ hX.mul_mul_conjTranspose_same U

/-- Conjugation `unitaryChannel U` is trace-preserving whenever `Uᴴ * U = 1`. -/
theorem isTracePreservingMap_unitaryChannel {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1) :
    IsTracePreservingMap (unitaryChannel U) :=
  fun X ↦ trace_conj_of_conjTranspose_mul_self hU X

/-- Conjugation `unitaryChannel U` is unital whenever `U * Uᴴ = 1`. -/
theorem isUnitalMap_unitaryChannel {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [DecidableEq n] {U : Matrix n m 𝕜} (hU : U * Uᴴ = 1) :
    IsUnitalMap (unitaryChannel U) := by
  simp only [isUnitalMap_iff, unitaryChannel_apply, Matrix.mul_one, hU]

/-- Conjugation `unitaryChannel U` by a unitary matrix `U ∈ unitaryGroup n 𝕜` is unital. -/
theorem isUnitalMap_unitaryChannel_of_mem_unitaryGroup {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    IsUnitalMap (unitaryChannel U) :=
  isUnitalMap_unitaryChannel
    (by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU)

/-- Appending an ancilla state `X ↦ X ⊗ₖ τ` as a `𝕜`-linear matrix map. -/
def kroneckerRightLM {𝕜 m k : Type*} [CommSemiring 𝕜] (τ : Matrix k k 𝕜) :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix (m × k) (m × k) 𝕜 where
  toFun X := X ⊗ₖ τ
  map_add' X Y := add_kronecker X Y τ
  map_smul' c X := smul_kronecker c X τ

/-- Definitional expansion of `Matrix.kroneckerRightLM`. -/
theorem kroneckerRightLM_def {𝕜 m k : Type*} [CommSemiring 𝕜] (τ : Matrix k k 𝕜) :
    (kroneckerRightLM τ : Matrix m m 𝕜 →ₗ[𝕜] Matrix (m × k) (m × k) 𝕜) =
      { toFun := fun X ↦ X ⊗ₖ τ
        map_add' := fun X Y ↦ add_kronecker X Y τ
        map_smul' := fun c X ↦ smul_kronecker c X τ } := by rfl

/-- Evaluation of `Matrix.kroneckerRightLM`. -/
@[simp, grind =]
theorem kroneckerRightLM_apply {𝕜 m k : Type*} [CommSemiring 𝕜] (τ : Matrix k k 𝕜)
    (X : Matrix m m 𝕜) : kroneckerRightLM τ X = X ⊗ₖ τ := by rfl

/-- Appending a positive semidefinite ancilla `τ` defines a positive linear map. -/
theorem isPositiveMap_kroneckerRightLM {𝕜 m k : Type*} [RCLike 𝕜]
    {τ : Matrix k k 𝕜} (hτ : τ.PosSemidef) :
    IsPositiveMap (kroneckerRightLM τ : Matrix m m 𝕜 →ₗ[𝕜] Matrix (m × k) (m × k) 𝕜) :=
  fun _ hX ↦ hX.kronecker hτ

/-- Appending a unit-trace ancilla `τ` defines a trace-preserving linear map. -/
theorem isTracePreservingMap_kroneckerRightLM {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    {τ : Matrix k k 𝕜} (hτ : τ.trace = 1) :
    IsTracePreservingMap (kroneckerRightLM τ : Matrix m m 𝕜 →ₗ[𝕜] Matrix (m × k) (m × k) 𝕜) :=
  fun X ↦ by simp [trace_kronecker, hτ]

/-- Partial trace over the second tensor factor bundled as a continuous `𝕜`-linear map. -/
def partialTraceRightCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] :
    Matrix (m × n) (m × n) 𝕜 →L[𝕜] Matrix m m 𝕜 where
  toFun := partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' c Y := partialTraceRight_smul c Y
  cont := continuous_matrix fun i j ↦ by simp only [partialTraceRight_apply]; fun_prop

/-- Definitional expansion of `Matrix.partialTraceRightCLM`. -/
theorem partialTraceRightCLM_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] :
    (partialTraceRightCLM : Matrix (m × n) (m × n) 𝕜 →L[𝕜] Matrix m m 𝕜) =
      { toFun := partialTraceRight
        map_add' := partialTraceRight_add
        map_smul' := fun c Y ↦ partialTraceRight_smul c Y
        cont := continuous_matrix fun i j ↦ by
          simp only [partialTraceRight_apply]; fun_prop } := by rfl

/-- Evaluation of `Matrix.partialTraceRightCLM`. -/
@[simp, grind =]
theorem partialTraceRightCLM_apply {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    (Y : Matrix (m × n) (m × n) 𝕜) :
    partialTraceRightCLM Y = partialTraceRight Y := by rfl

/-- Right partial trace `partialTraceRightCLM` is a positive linear map. -/
theorem isPositiveMap_partialTraceRightCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] :
    IsPositiveMap (partialTraceRightCLM (𝕜 := 𝕜) (m := m) (n := n)).toLinearMap :=
  fun _ hY ↦ hY.partialTraceRight

/-- Right partial trace `partialTraceRightCLM` is a trace-preserving linear map. -/
theorem isTracePreservingMap_partialTraceRightCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] :
    IsTracePreservingMap (partialTraceRightCLM (𝕜 := 𝕜) (m := m) (n := n)).toLinearMap :=
  fun Y ↦ trace_partialTraceRight Y

/-- Partial trace over the first tensor factor bundled as a continuous `𝕜`-linear map. -/
def partialTraceLeftCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] :
    Matrix (m × n) (m × n) 𝕜 →L[𝕜] Matrix n n 𝕜 where
  toFun := partialTraceLeft
  map_add' := partialTraceLeft_add
  map_smul' c Y := partialTraceLeft_smul c Y
  cont := continuous_matrix fun i j ↦ by simp only [partialTraceLeft_apply]; fun_prop

/-- Definitional expansion of `Matrix.partialTraceLeftCLM`. -/
theorem partialTraceLeftCLM_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] :
    (partialTraceLeftCLM : Matrix (m × n) (m × n) 𝕜 →L[𝕜] Matrix n n 𝕜) =
      { toFun := partialTraceLeft
        map_add' := partialTraceLeft_add
        map_smul' := fun c Y ↦ partialTraceLeft_smul c Y
        cont := continuous_matrix fun i j ↦ by
          simp only [partialTraceLeft_apply]; fun_prop } := by rfl

/-- Evaluation of `Matrix.partialTraceLeftCLM`. -/
@[simp, grind =]
theorem partialTraceLeftCLM_apply {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (Y : Matrix (m × n) (m × n) 𝕜) :
    partialTraceLeftCLM Y = partialTraceLeft Y := by rfl

/-- Left partial trace `partialTraceLeftCLM` is a positive linear map. -/
theorem isPositiveMap_partialTraceLeftCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] :
    IsPositiveMap (partialTraceLeftCLM (𝕜 := 𝕜) (m := m) (n := n)).toLinearMap :=
  fun _ hY ↦ hY.partialTraceLeft

/-- Left partial trace `partialTraceLeftCLM` is a trace-preserving linear map. -/
theorem isTracePreservingMap_partialTraceLeftCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] :
    IsTracePreservingMap (partialTraceLeftCLM (𝕜 := 𝕜) (m := m) (n := n)).toLinearMap :=
  fun Y ↦ trace_partialTraceLeft Y

end ChannelsAndAdjoint

section AdjointProps

/-- Over `ℂ`, the Hilbert–Schmidt adjoint `adjointMap Φ` is positive if and only if `Φ` is
positive. -/
theorem isPositiveMap_adjointMap_iff {m n : Type*} [Finite m] [DecidableEq m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsPositiveMap (adjointMap Φ) ↔ IsPositiveMap Φ := by
  classical
  have := Fintype.ofFinite m
  refine ⟨fun h ↦ ?_, IsPositiveMap.adjointMap⟩
  rw [← adjointMap_adjointMap Φ]
  exact h.adjointMap

/-- The Hilbert–Schmidt adjoint `adjointMap Φ` is unital if and only if `Φ` is
trace-preserving. -/
theorem isUnitalMap_adjointMap_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    IsUnitalMap (adjointMap Φ) ↔ IsTracePreservingMap Φ := by
  constructor
  · intro hU X
    conv_lhs => rw [← Matrix.one_mul (Φ X)]
    conv_rhs => rw [← Matrix.one_mul X]
    rw [← hU.map_one, trace_mul_adjointMap_eq]
  · intro hTP
    rw [isUnitalMap_iff]
    exact hTP.adjointMap_one

end AdjointProps

/-! ### Section 2: Russo–Dye Norm Contractivity & Positive-Semidefinite Trace Duality -/

section RussoDye

open scoped Matrix.Norms.L2Operator

private lemma posSemidef_norm_inner_sq_le {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) (u v : EuclideanSpace ℂ m) :
    ‖⟪u, M.toEuclideanLin v⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪u, M.toEuclideanLin u⟫_ℂ * RCLike.re ⟪v, M.toEuclideanLin v⟫_ℂ := by
  have hinner_eq (x y : EuclideanSpace ℂ m) :
      ⟪x, M.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hnn (x : EuclideanSpace ℂ m) : 0 ≤ RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ := by
    rw [hinner_eq]; exact hM.re_dotProduct_nonneg x.ofLp
  have hsym : ⟪v, M.toEuclideanLin u⟫_ℂ = star ⟪u, M.toEuclideanLin v⟫_ℂ := by
    have hsym' := (isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian) (x := u) (y := v)
    rw [← inner_conj_symm v (M.toEuclideanLin u), hsym']
    rfl
  set z : ℂ := ⟪u, M.toEuclideanLin v⟫_ℂ
  set a : ℝ := RCLike.re ⟪u, M.toEuclideanLin u⟫_ℂ
  set b : ℝ := RCLike.re ⟪v, M.toEuclideanLin v⟫_ℂ
  have ha : 0 ≤ a := hnn u
  have hb : 0 ≤ b := hnn v
  let ω : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)
  have hω_unit : star ω * ω = 1 := by
    by_cases hz : z = 0
    · simp [ω, hz]
    · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      simp only [ω, hz, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [Complex.conj_conj, div_mul_div_comm, mul_comm z, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hnz]
  have hω_re : RCLike.re (ω * z) = ‖z‖ := by
    by_cases hz : z = 0
    · simp [ω, hz]
    · simp only [ω, hz, ↓reduceIte, Complex.star_def]
      rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        sq, ← Complex.ofReal_div, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz),
        RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hω_re' : RCLike.re (star ω * star z) = ‖z‖ := by
    rw [← star_mul, RCLike.re_eq_complex_re, Complex.star_def, Complex.conj_re,
      ← RCLike.re_eq_complex_re, mul_comm]
    exact hω_re
  have hquad (r : ℝ) : 0 ≤ a * r ^ 2 - 2 * ‖z‖ * r + b := by
    have h0 := hnn ((r : ℂ) • u - ω • v)
    have hexp : ⟪(r : ℂ) • u - ω • v, M.toEuclideanLin ((r : ℂ) • u - ω • v)⟫_ℂ =
        ((r ^ 2 : ℝ) : ℂ) * ⟪u, M.toEuclideanLin u⟫_ℂ -
          (r : ℂ) * (ω * z + star ω * star z) +
          (star ω * ω) * ⟪v, M.toEuclideanLin v⟫_ℂ := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, Complex.star_def, Complex.conj_ofReal, hsym, Complex.ofReal_pow]
      ring
    rw [hexp, hω_unit, one_mul, map_add, map_sub, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re] at h0
    change 0 ≤ r ^ 2 * a - r * ((ω * z).re + (star ω * star z).re) + b at h0
    have hre1 : (ω * z).re = ‖z‖ := hω_re
    have hre2 : (star ω * star z).re = ‖z‖ := hω_re'
    rw [hre1, hre2] at h0
    linarith
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · by_cases hz : ‖z‖ = 0
    · rw [← ha0, zero_mul, hz]; norm_num
    · have h1 := hquad ((b + 1) / (2 * ‖z‖))
      rw [← ha0, zero_mul, zero_sub, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hz)] at h1
      linarith
  · rw [← sub_nonneg]
    have hid : a * b - ‖z‖ ^ 2 = a * (a * (‖z‖ / a) ^ 2 - 2 * ‖z‖ * (‖z‖ / a) + b) := by
      field_simp [hapos.ne']
      ring
    rw [hid]
    exact mul_nonneg ha (hquad (‖z‖ / a))

private lemma l2_opNorm_le_of_norm_inner_le {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : EuclideanSpace ℂ m, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖⟪u, M.toEuclideanLin v⟫_ℂ‖ ≤ C) : ‖M‖ ≤ C := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  change ‖M.toEuclideanLin v‖ ≤ C * ‖v‖
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : EuclideanSpace ℂ m := (‖v‖⁻¹ : ℂ) • v
    have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, inv_mul_cancel₀ hvpos.ne']
    have hvw : (‖v‖ : ℂ) • w = v := by
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvpos.ne'), one_smul]
    rcases eq_or_ne (M.toEuclideanLin w) 0 with hMw | hMw
    · have hMv : M.toEuclideanLin v = 0 := by rw [← hvw, map_smul, hMw, smul_zero]
      rw [hMv, norm_zero]
      positivity
    · have hMwpos : 0 < ‖M.toEuclideanLin w‖ := norm_pos_iff.mpr hMw
      let u : EuclideanSpace ℂ m := (‖M.toEuclideanLin w‖⁻¹ : ℂ) • M.toEuclideanLin w
      have hu : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hMwpos.ne']
      have hinner : ‖⟪u, M.toEuclideanLin w⟫_ℂ‖ = ‖M.toEuclideanLin w‖ := by
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
        simp only [norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,
          RCLike.norm_ofReal, Real.norm_eq_abs, abs_of_pos hMwpos, sq]
        rw [← mul_assoc, inv_mul_cancel₀ hMwpos.ne', one_mul]
      have hbound : ‖M.toEuclideanLin w‖ ≤ C := by
        rw [← hinner]
        exact h u w hu hw
      conv_lhs => rw [← hvw]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvpos, mul_comm]
      exact mul_le_mul_of_nonneg_right hbound hvpos.le

private lemma l2_opNorm_unitary_map_le_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦp : IsPositiveMap Φ) (hΦu : IsUnitalMap Φ) (W : unitaryGroup n ℂ) :
    ‖Φ (W : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty m with hm | hm
  · have h0 : Φ (W : Matrix n n ℂ) = 0 := Matrix.ext fun i ↦ hm.elim i
    rw [h0, norm_zero]
    exact zero_le_one
  rcases isEmpty_or_nonempty n with hn | hn
  · have hW1 : (W : Matrix n n ℂ) = 1 := Matrix.ext fun i ↦ hn.elim i
    rw [hW1, hΦu.map_one]
    exact l2_opNorm_one_le
  have hnormW : IsStarNormal (W : Matrix n n ℂ) :=
    ⟨by
      rw [commute_iff_eq]
      exact (Unitary.coe_star_mul_self W).trans (Unitary.coe_mul_star_self W).symm⟩
  obtain ⟨U, hU, d, hd⟩ :=
    Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (W : Matrix n n ℂ)
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hW_eq : (W : Matrix n n ℂ) = U * diagonal d * star U := by
    calc (W : Matrix n n ℂ) = (U * star U) * (W : Matrix n n ℂ) * (U * star U) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * (W : Matrix n n ℂ) * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * diagonal d * star U := by rw [hd]
  have hd_norm (k : n) : ‖d k‖ = 1 := by
    have hdiag_u : diagonal d ∈ unitaryGroup n ℂ := by
      rw [mem_unitaryGroup_iff, ← hd]
      simp only [star_mul, star_star, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ U, hUU, Matrix.mul_one,
        Matrix.mul_assoc (star U) (W : Matrix n n ℂ) (star (W : Matrix n n ℂ)),
        Unitary.mul_star_self_of_mem W.property, Matrix.mul_one, Unitary.star_mul_self_of_mem hU]
    have h1 : (star (diagonal d) * diagonal d) k k = (1 : Matrix n n ℂ) k k := by
      rw [Unitary.star_mul_self_of_mem hdiag_u]
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, Pi.star_apply, Complex.star_def, Matrix.one_apply_eq] at h1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      Complex.ofReal_inj] at h1
    nlinarith [norm_nonneg (d k)]
  let P : n → Matrix n n ℂ := fun k ↦ U * Matrix.single k k 1 * star U
  have hP_psd (k : n) : (P k).PosSemidef := by
    have hsingle : Matrix.single k k (1 : ℂ) = diagonal (Pi.single k 1) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases hak : k = a
        · subst hak; simp
        · simp [hak, eq_comm]
      · simp only [Matrix.single_apply, diagonal_apply_ne _ hab, ite_eq_right_iff, and_imp]
        intro hka hkb
        exact False.elim (hab (hka.symm.trans hkb))
    have hdiag_psd : (diagonal (Pi.single k (1 : ℂ))).PosSemidef :=
      PosSemidef.diagonal fun j ↦ by by_cases hj : j = k <;> simp [hj]
    simpa only [P, hsingle, star_eq_conjTranspose] using hdiag_psd.mul_mul_conjTranspose_same U
  have hP_sum : ∑ k : n, P k = 1 := by
    simp only [P, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ k : n, Matrix.single k k (1 : ℂ) = 1 := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, show ∀ k : n, ¬(k = a ∧ k = b) from fun k ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
    rw [h1, Matrix.mul_one, hUU]
  have hW_sum : (W : Matrix n n ℂ) = ∑ k : n, d k • P k := by
    have hdiag_sum : diagonal d = ∑ k : n, d k • Matrix.single k k (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, show ∀ k : n, ¬(k = a ∧ k = b) from fun k ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
    rw [hW_eq, hdiag_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [P, Matrix.mul_smul, Matrix.smul_mul]
  refine l2_opNorm_le_of_norm_inner_le (Φ (W : Matrix n n ℂ)) zero_le_one fun u v hu hw ↦ ?_
  have hΦW : Φ (W : Matrix n n ℂ) = ∑ k : n, d k • Φ (P k) := by
    rw [hW_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul Φ (d k) (P k)
  have hinner_sum : ⟪u, (Φ (W : Matrix n n ℂ)).toEuclideanLin v⟫_ℂ =
      ∑ k : n, d k * ⟪u, (Φ (P k)).toEuclideanLin v⟫_ℂ := by
    rw [hΦW, map_sum (toEuclideanLin (𝕜 := ℂ) (m := m) (n := m))]
    simp only [LinearMap.sum_apply, inner_sum, map_smul, LinearMap.smul_apply, inner_smul_right]
  have hre_nn (x : EuclideanSpace ℂ m) (k : n) :
      0 ≤ RCLike.re ⟪x, (Φ (P k)).toEuclideanLin x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (hΦp (hP_psd k)).re_dotProduct_nonneg x.ofLp
  rw [hinner_sum]
  calc ‖∑ k : n, d k * ⟪u, (Φ (P k)).toEuclideanLin v⟫_ℂ‖
      ≤ ∑ k : n, ‖d k * ⟪u, (Φ (P k)).toEuclideanLin v⟫_ℂ‖ := norm_sum_le _ _
    _ = ∑ k : n, ‖⟪u, (Φ (P k)).toEuclideanLin v⟫_ℂ‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, hd_norm k, one_mul]
    _ ≤ ∑ k : n, Real.sqrt (RCLike.re ⟪u, (Φ (P k)).toEuclideanLin u⟫_ℂ) *
          Real.sqrt (RCLike.re ⟪v, (Φ (P k)).toEuclideanLin v⟫_ℂ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt (posSemidef_norm_inner_sq_le (hΦp (hP_psd k)) u v)).trans_eq
          (Real.sqrt_mul (hre_nn u k) _)
    _ ≤ Real.sqrt (∑ k : n, RCLike.re ⟪u, (Φ (P k)).toEuclideanLin u⟫_ℂ) *
          Real.sqrt (∑ k : n, RCLike.re ⟪v, (Φ (P k)).toEuclideanLin v⟫_ℂ) := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun k ↦ Real.sqrt (RCLike.re ⟪u, (Φ (P k)).toEuclideanLin u⟫_ℂ))
          (fun k ↦ Real.sqrt (RCLike.re ⟪v, (Φ (P k)).toEuclideanLin v⟫_ℂ))
        have hsq_u : (∑ k : n, Real.sqrt (RCLike.re ⟪u, (Φ (P k)).toEuclideanLin u⟫_ℂ) ^ 2) =
            ∑ k : n, RCLike.re ⟪u, (Φ (P k)).toEuclideanLin u⟫_ℂ :=
          Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hre_nn u k)
        have hsq_v : (∑ k : n, Real.sqrt (RCLike.re ⟪v, (Φ (P k)).toEuclideanLin v⟫_ℂ) ^ 2) =
            ∑ k : n, RCLike.re ⟪v, (Φ (P k)).toEuclideanLin v⟫_ℂ :=
          Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hre_nn v k)
        rwa [hsq_u, hsq_v] at hcs
    _ ≤ 1 := by
        have hsum_quad (x : EuclideanSpace ℂ m) (hx : ‖x‖ ≤ 1) :
            ∑ k : n, RCLike.re ⟪x, (Φ (P k)).toEuclideanLin x⟫_ℂ ≤ 1 := by
          have hlin_sum : (∑ k : n, (Φ (P k)).toEuclideanLin) =
              (∑ k : n, Φ (P k)).toEuclideanLin :=
            (map_sum (toEuclideanLin (𝕜 := ℂ) (m := m) (n := m)) (fun k ↦ Φ (P k))
              Finset.univ).symm
          have hsum_eq : ∑ k : n, RCLike.re ⟪x, (Φ (P k)).toEuclideanLin x⟫_ℂ =
              RCLike.re ⟪x, (Φ 1).toEuclideanLin x⟫_ℂ := by
            rw [← map_sum, ← inner_sum, ← LinearMap.sum_apply, hlin_sum, ← map_sum, hP_sum]
          rw [hsum_eq, hΦu.map_one]
          have h1 : (1 : Matrix m m ℂ).toEuclideanLin x = x := by ext i; simp
          have hnorm_sq : RCLike.re ((‖x‖ : ℂ) ^ 2) = ‖x‖ ^ 2 := by
            rw [← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re]
          rw [h1, inner_self_eq_norm_sq_to_K]
          change RCLike.re ((‖x‖ : ℂ) ^ 2) ≤ 1
          rw [hnorm_sq]
          nlinarith [norm_nonneg x]
        calc Real.sqrt (∑ k : n, RCLike.re ⟪u, (Φ (P k)).toEuclideanLin u⟫_ℂ) *
              Real.sqrt (∑ k : n, RCLike.re ⟪v, (Φ (P k)).toEuclideanLin v⟫_ℂ)
            ≤ Real.sqrt 1 * Real.sqrt 1 :=
              mul_le_mul (Real.sqrt_le_sqrt (hsum_quad u hu))
                (Real.sqrt_le_sqrt (hsum_quad v hw)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = 1 := by simp

private lemma l2_opNorm_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (Y : Matrix n n ℂ) :
    ‖Y.submatrix e.symm e.symm‖ = ‖Y‖ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  have hconj : toEuclideanCLM (n := m) (𝕜 := ℂ) (Y.submatrix e.symm e.symm) =
      (U.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
        ((toEuclideanCLM (n := n) (𝕜 := ℂ) Y).comp
          (U.toContinuousLinearEquiv : _ →L[ℂ] _)) := by
    ext v p
    simp only [ContinuousLinearMap.comp_apply, U, LinearIsometryEquiv.piLpCongrLeft_symm,
      ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, submatrix_apply]
    change ∑ x, Y (e.symm p) (e.symm x) * v.ofLp x = ∑ σ, Y (e.symm p) σ * v.ofLp (e σ)
    simpa using Equiv.sum_comp e.symm fun σ ↦ Y (e.symm p) σ * v.ofLp (e σ)
  rw [← l2_opNorm_toEuclideanCLM, ← l2_opNorm_toEuclideanCLM, hconj,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- **Russo–Dye norm contractivity for 1-positive unital maps**: any positive unital `ℂ`-linear
map `Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` is a contraction for the Euclidean `ℓ²` operator norm,
`‖Φ Y‖ ≤ ‖Y‖`. -/
theorem l2_opNorm_map_le_of_isPositiveMap_isUnitalMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦp : IsPositiveMap Φ) (hΦu : IsUnitalMap Φ) (Y : Matrix n n ℂ) :
    ‖Φ Y‖ ≤ ‖Y‖ := by
  have hunit (Z : Matrix n n ℂ) (hZ : ‖Z‖ ≤ 1) : ‖Φ Z‖ ≤ 1 := by
    let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let Z₀ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Z.submatrix e.symm e.symm
    have hZ₀_norm : ‖Z₀‖ ≤ 1 := (l2_opNorm_submatrix_equiv e Z).le.trans hZ
    obtain ⟨U₀, V₀, hZ₀⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Z₀
    let s : Fin (Fintype.card n) → ℝ := fun i ↦ (toEuclideanLin Z₀).singularValues i
    have hs_norm (i : Fin (Fintype.card n)) : |s i| ≤ 1 := by
      have hdiag_eq : diagonal (fun i ↦ (s i : ℂ)) =
          star (U₀ : Matrix _ _ ℂ) * Z₀ * star (V₀ : Matrix _ _ ℂ) := by
        have hZ₀' : Z₀ = (U₀ : Matrix _ _ ℂ) * diagonal (fun i ↦ (s i : ℂ)) *
            (V₀ : Matrix _ _ ℂ) := hZ₀
        have hassoc : (star (U₀ : Matrix _ _ ℂ) *
            (((U₀ : Matrix _ _ ℂ) * diagonal (fun i ↦ (s i : ℂ))) * (V₀ : Matrix _ _ ℂ))) *
            star (V₀ : Matrix _ _ ℂ) =
            (star (U₀ : Matrix _ _ ℂ) * (U₀ : Matrix _ _ ℂ)) * diagonal (fun i ↦ (s i : ℂ)) *
            ((V₀ : Matrix _ _ ℂ) * star (V₀ : Matrix _ _ ℂ)) := by
          simp only [Matrix.mul_assoc]
        rw [hZ₀', hassoc, Unitary.coe_star_mul_self, Unitary.mul_star_self_of_mem V₀.property,
          Matrix.one_mul, Matrix.mul_one]
      have hdiag_norm : ‖diagonal (fun i ↦ (s i : ℂ))‖ ≤ 1 := by
        rw [hdiag_eq, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem V₀.property),
          CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U₀.property)]
        exact hZ₀_norm
      rw [Matrix.l2_opNorm_diagonal] at hdiag_norm
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (norm_le_pi_norm (fun j ↦ (s j : ℂ)) i).trans hdiag_norm
    have hs_sq (i : Fin (Fintype.card n)) : 0 ≤ 1 - s i ^ 2 := by
      have h1 : s i ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hs_norm i)]
      linarith
    have hd_unit (σ : ℝ) (hσ : σ ^ 2 = 1) :
        diagonal (fun i ↦ (s i : ℂ) + σ * Complex.I * Real.sqrt (1 - s i ^ 2)) ∈
          unitaryGroup (Fin (Fintype.card n)) ℂ := by
      rw [mem_unitaryGroup_iff]
      have hstar : star (diagonal fun i ↦ (s i : ℂ) + σ * Complex.I * Real.sqrt (1 - s i ^ 2)) =
          diagonal fun i ↦ (s i : ℂ) - σ * Complex.I * Real.sqrt (1 - s i ^ 2) := by
        rw [star_eq_conjTranspose, diagonal_conjTranspose]
        congr 1
        ext i
        simp only [Pi.star_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      rw [hstar, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.one_apply_eq]
        have hsq : (Real.sqrt (1 - s i ^ 2) : ℂ) ^ 2 = ((1 - s i ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (hs_sq i)]
        calc ((s i : ℂ) + (σ : ℂ) * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
              ((s i : ℂ) - (σ : ℂ) * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ))
            = (s i : ℂ) ^ 2 - (σ : ℂ) ^ 2 * (Complex.I * Complex.I) *
                (Real.sqrt (1 - s i ^ 2) : ℂ) ^ 2 := by ring
          _ = ((s i ^ 2 + σ ^ 2 * (1 - s i ^ 2) : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, hsq]; push_cast; ring
          _ = 1 := by rw [hσ]; push_cast; ring
      · rw [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    let Dpos : unitaryGroup (Fin (Fintype.card n)) ℂ := ⟨_, hd_unit 1 (by norm_num)⟩
    let Dneg : unitaryGroup (Fin (Fintype.card n)) ℂ := ⟨_, hd_unit (-1) (by norm_num)⟩
    let Wpos0 : unitaryGroup (Fin (Fintype.card n)) ℂ := U₀ * Dpos * V₀
    let Wneg0 : unitaryGroup (Fin (Fintype.card n)) ℂ := U₀ * Dneg * V₀
    let Wpos : unitaryGroup n ℂ :=
      ⟨(Wpos0 : Matrix _ _ ℂ).submatrix e e, submatrix_equiv_mem_unitary.mpr Wpos0.property⟩
    let Wneg : unitaryGroup n ℂ :=
      ⟨(Wneg0 : Matrix _ _ ℂ).submatrix e e, submatrix_equiv_mem_unitary.mpr Wneg0.property⟩
    have hdiag_mid : diagonal (fun i ↦ (s i : ℂ)) =
        (2⁻¹ : ℂ) • (Dpos : Matrix _ _ ℂ) + (2⁻¹ : ℂ) • (Dneg : Matrix _ _ ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Dpos, Dneg, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
        push_cast
        ring
      · simp [Dpos, Dneg, hij]
    have hZ₀_mid : Z₀ =
        (2⁻¹ : ℂ) • (Wpos0 : Matrix _ _ ℂ) + (2⁻¹ : ℂ) • (Wneg0 : Matrix _ _ ℂ) := by
      have hZ₀' : Z₀ = (U₀ : Matrix _ _ ℂ) * diagonal (fun i ↦ (s i : ℂ)) *
          (V₀ : Matrix _ _ ℂ) := hZ₀
      simp only [Wpos0, Wneg0, Submonoid.coe_mul]
      rw [hZ₀', hdiag_mid, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hZ_mid : Z = (2⁻¹ : ℂ) • (Wpos : Matrix n n ℂ) + (2⁻¹ : ℂ) • (Wneg : Matrix n n ℂ) := by
      have hZ_sub : Z₀.submatrix e e = Z := by
        ext i j; simp [Z₀, e]
      rw [← hZ_sub, hZ₀_mid]
      ext i j
      simp [Wpos, Wneg]
    rw [hZ_mid, map_add, map_smul, map_smul]
    calc ‖(2⁻¹ : ℂ) • Φ (Wpos : Matrix n n ℂ) + (2⁻¹ : ℂ) • Φ (Wneg : Matrix n n ℂ)‖
        ≤ ‖(2⁻¹ : ℂ) • Φ (Wpos : Matrix n n ℂ)‖ + ‖(2⁻¹ : ℂ) • Φ (Wneg : Matrix n n ℂ)‖ :=
          norm_add_le _ _
      _ = (2⁻¹ : ℝ) * ‖Φ (Wpos : Matrix n n ℂ)‖ + (2⁻¹ : ℝ) * ‖Φ (Wneg : Matrix n n ℂ)‖ := by
          simp [norm_smul]
      _ ≤ (2⁻¹ : ℝ) * 1 + (2⁻¹ : ℝ) * 1 := by
          gcongr
          · exact l2_opNorm_unitary_map_le_one hΦp hΦu Wpos
          · exact l2_opNorm_unitary_map_le_one hΦp hΦu Wneg
      _ = 1 := by norm_num
  rcases eq_or_ne ‖Y‖ 0 with hY0 | hY0
  · have hY : Y = 0 := norm_eq_zero.mp hY0
    simp [hY]
  · have hYpos : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg Y) (Ne.symm hY0)
    have hZ : ‖(‖Y‖⁻¹ : ℂ) • Y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos,
        inv_mul_cancel₀ hYpos.ne']
    have h1 := hunit ((‖Y‖⁻¹ : ℂ) • Y) hZ
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hYpos] at h1
    exact (inv_mul_le_iff₀ hYpos).mp h1 |>.trans_eq (mul_one _)

private lemma norm_trace_mul_posSemidef_le {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix m m ℂ) {P : Matrix m m ℂ} (hP : P.PosSemidef) :
    ‖(Z * P).trace‖ ≤ ‖Z‖ * RCLike.re P.trace := by
  let U : Matrix m m ℂ := hP.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitary (Matrix m m ℂ) := hP.isHermitian.eigenvectorUnitary.property
  have hP_eq : P = U * diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hP.isHermitian.spectral_theorem
  have htr_eq : (Z * P).trace =
      ∑ i : m, (Uᴴ * Z * U) i i * (hP.isHermitian.eigenvalues i : ℂ) := by
    conv_lhs => rw [hP_eq]
    have hassoc : Z * (U * diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) * Uᴴ) =
        (Z * U * diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, trace_mul_cycle, ← Matrix.mul_assoc Uᴴ Z U]
    simp [Matrix.trace, Matrix.mul_diagonal]
  calc ‖(Z * P).trace‖
      = ‖∑ i : m, (Uᴴ * Z * U) i i * (hP.isHermitian.eigenvalues i : ℂ)‖ := by rw [htr_eq]
    _ ≤ ∑ i : m, ‖(Uᴴ * Z * U) i i * (hP.isHermitian.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : m, ‖Z‖ * hP.isHermitian.eigenvalues i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hP.eigenvalues_nonneg i)]
        refine mul_le_mul_of_nonneg_right ?_ (hP.eigenvalues_nonneg i)
        calc ‖(Uᴴ * Z * U) i i‖ ≤ ‖Uᴴ * Z * U‖ := norm_apply_le_l2_opNorm _ i i
          _ = ‖Z‖ := by
              rw [CStarRing.norm_mul_mem_unitary _ hU,
                CStarRing.norm_mem_unitary_mul _
                  (by simpa [star_eq_conjTranspose] using Unitary.star_mem hU)]
    _ = ‖Z‖ * RCLike.re P.trace := by
        rw [← Finset.mul_sum, hP.isHermitian.trace_eq_sum_eigenvalues, map_sum]
        simp only [RCLike.ofReal_re]

/-- **Positive trace-preserving trace-norm duality**: if `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` is
positive and trace-preserving, `Y : Matrix n n ℂ`, and `P : Matrix m m ℂ` is positive
semidefinite, then `‖(Y * Φ P).trace‖ ≤ ‖Y‖ * RCLike.re P.trace`. -/
theorem norm_trace_mul_map_posSemidef_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    (Y : Matrix n n ℂ) {P : Matrix m m ℂ} (hP : P.PosSemidef) :
    ‖(Y * Φ P).trace‖ ≤ ‖Y‖ * RCLike.re P.trace := by
  classical
  rw [← trace_mul_adjointMap_eq Φ Y P]
  have hAdjNorm : ‖adjointMap Φ Y‖ ≤ ‖Y‖ :=
    l2_opNorm_map_le_of_isPositiveMap_isUnitalMap hΦp.adjointMap
      (isUnitalMap_adjointMap_iff.mpr hΦt) Y
  have hP_tr : 0 ≤ RCLike.re P.trace := by
    rw [hP.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hP.eigenvalues_nonneg i
  exact (norm_trace_mul_posSemidef_le (adjointMap Φ Y) hP).trans
    (mul_le_mul_of_nonneg_right hAdjNorm hP_tr)

end RussoDye

/-! ### Section 3: Complex Powers of Positive Definite Matrices (`Matrix.PosDef.cpow`) -/

section ComplexPower

/-- Complex power `M ^ z` of a positive definite matrix `M : Matrix m m ℂ` defined via its
unitary spectral diagonalization: `U * diagonal (fun i ↦ (λᵢ : ℂ) ^ z) * Uᴴ`. -/
def PosDef.cpow {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (z : ℂ) : Matrix m m ℂ :=
  (hM.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
    diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i : ℂ) ^ z)) *
    star (hM.isHermitian.eigenvectorUnitary : Matrix m m ℂ)

/-- Definitional expansion of `Matrix.PosDef.cpow`. -/
theorem PosDef.cpow_def {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (z : ℂ) :
    hM.cpow z = (hM.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i : ℂ) ^ z)) *
      star (hM.isHermitian.eigenvectorUnitary : Matrix m m ℂ) := by rfl

/-- Zero complex power `M ^ 0 = 1`. -/
@[simp, grind =]
theorem PosDef.cpow_zero {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) : hM.cpow 0 = 1 := by
  simp only [PosDef.cpow_def, Complex.cpow_zero, diagonal_one, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary

/-- First complex power `M ^ 1 = M`. -/
@[simp, grind =]
theorem PosDef.cpow_one {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) : hM.cpow 1 = M := by
  have hdiag : (fun i : m ↦ ((hM.isHermitian.eigenvalues i : ℂ) ^ (1 : ℂ))) =
      RCLike.ofReal ∘ hM.isHermitian.eigenvalues := by
    ext i; simp
  rw [PosDef.cpow_def, hdiag]
  exact hM.isHermitian.spectral_theorem.symm

/-- Multiplicative law `M ^ (w + z) = M ^ w * M ^ z` for complex powers of a positive definite
matrix. -/
theorem PosDef.cpow_add {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (w z : ℂ) :
    hM.cpow (w + z) = hM.cpow w * hM.cpow z := by
  let U : Matrix m m ℂ := hM.isHermitian.eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hdiag : (fun i : m ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ (w + z)) =
      fun i : m ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ w *
        (hM.isHermitian.eigenvalues i : ℂ) ^ z := by
    ext i
    exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hM.eigenvalues_pos i).ne')
  simp only [PosDef.cpow_def]
  change U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ (w + z)) * star U =
    (U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ w) * star U) *
      (U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ z) * star U)
  have hassoc : (U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ w) * star U) *
      (U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ z) * star U) =
      U * (diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ w) * (star U * U) *
        diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ z)) * star U := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hUU, Matrix.mul_one, diagonal_mul_diagonal, hdiag]

/-- Compatibility of `PosDef.cpow` at real exponents with `CFC.rpow` (`M ^ r`). -/
theorem PosDef.cpow_ofReal_eq_rpow {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (r : ℝ) :
    hM.cpow (r : ℂ) = M ^ r := by
  have hdiag : (fun i : m ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ (r : ℂ)) =
      RCLike.ofReal ∘ (fun x : ℝ ↦ x ^ r) ∘ hM.isHermitian.eigenvalues := by
    ext i
    simp only [Function.comp_apply]
    exact (Complex.ofReal_cpow (hM.eigenvalues_pos i).le r).symm
  rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, hM.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, PosDef.cpow_def, hdiag]

/-- Real powers of positive definite matrices remain positive definite. -/
theorem PosDef.posDef_cpow_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (r : ℝ) :
    (hM.cpow (r : ℂ)).PosDef := by
  have hdiag_fn : (fun i : m ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ (r : ℂ)) =
      fun i : m ↦ ((hM.isHermitian.eigenvalues i ^ r : ℝ) : ℂ) := by
    ext i; exact (Complex.ofReal_cpow (hM.eigenvalues_pos i).le r).symm
  have hdiag : (diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i ^ r : ℝ) : ℂ))).PosDef :=
    PosDef.diagonal fun i ↦ by
      simpa [Complex.pos_iff] using Real.rpow_pos_of_pos (hM.eigenvalues_pos i) r
  rw [PosDef.cpow_def, hdiag_fn]
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe |>.mpr hdiag

/-- Conjugate transpose of complex powers: `(M ^ z)ᴴ = M ^ (star z)`. -/
@[simp]
theorem PosDef.conjTranspose_cpow {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (z : ℂ) :
    (hM.cpow z)ᴴ = hM.cpow (star z) := by
  rw [PosDef.cpow_def, PosDef.cpow_def, conjTranspose_mul, conjTranspose_mul,
    ← star_eq_conjTranspose, star_star, diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i
  simp only [diagonal_apply, Pi.star_apply, Complex.star_def]
  split_ifs with hij
  · subst hij
    have harg : (hM.isHermitian.eigenvalues i : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (hM.eigenvalues_pos i).le]
      exact Real.pi_ne_zero.symm
    have hc := Complex.conj_cpow (hM.isHermitian.eigenvalues i : ℂ) z harg
    rw [Complex.conj_ofReal] at hc
    have hc' := congrArg (starRingEnd ℂ) hc
    rwa [Complex.conj_conj] at hc'
  · simp

/-- Congruence of positive definite `A` by real power `B ^ r` remains positive definite. -/
theorem PosDef.conj_cpow_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) (r : ℝ) :
    (hB.cpow (r : ℂ) * A * hB.cpow (r : ℂ)).PosDef := by
  have hunit : IsUnit (hB.cpow (r : ℂ)) :=
    ⟨⟨hB.cpow (r : ℂ), hB.cpow (-r : ℂ),
      by rw [← hB.cpow_add, add_neg_cancel, hB.cpow_zero],
      by rw [← hB.cpow_add, neg_add_cancel, hB.cpow_zero]⟩, rfl⟩
  have hstar : star (hB.cpow (r : ℂ)) = hB.cpow (r : ℂ) := by
    rw [star_eq_conjTranspose, hB.conjTranspose_cpow, Complex.star_def, Complex.conj_ofReal]
  have hres := Matrix.IsUnit.posDef_star_right_conjugate_iff hunit |>.mpr hA
  rwa [hstar] at hres

/-- Purely imaginary powers `M ^ (I * t)` of positive definite matrices are unitary. -/
theorem PosDef.mem_unitaryGroup_cpow_pure_imag {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (t : ℝ) :
    hM.cpow (Complex.I * t) ∈ Matrix.unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hM.conjTranspose_cpow, ← hM.cpow_add]
  have hzero : Complex.I * (t : ℂ) + star (Complex.I * (t : ℂ)) = 0 := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hzero, hM.cpow_zero]

/-- Complex powers `z ↦ M ^ z` of a positive definite matrix are entire. -/
theorem PosDef.differentiable_cpow {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) :
    open scoped Matrix.Norms.L2Operator in Differentiable ℂ (fun z : ℂ ↦ hM.cpow z) := by
  open scoped Matrix.Norms.L2Operator in
  let U : Matrix m m ℂ := hM.isHermitian.eigenvectorUnitary
  have hsum (z : ℂ) : hM.cpow z =
      ∑ i : m, ((hM.isHermitian.eigenvalues i : ℂ) ^ z) • (U * Matrix.single i i 1 * star U) := by
    have hdiag : diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i : ℂ) ^ z)) =
        ∑ i : m, ((hM.isHermitian.eigenvalues i : ℂ) ^ z) • Matrix.single i i (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, show ∀ i : m, ¬(i = a ∧ i = b) from fun i ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
    rw [PosDef.cpow_def]
    change U * diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i : ℂ) ^ z)) * star U = _
    rw [hdiag, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hsum]
  refine Differentiable.fun_sum fun i _ ↦ ?_
  exact (differentiable_id.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr (hM.eigenvalues_pos i).ne'))).smul_const _

/-- Vertical-strip `ℓ²` operator-norm bound `‖M ^ z‖ ≤ max ‖M ^ a‖ ‖M ^ b‖` for
`a ≤ z.re ≤ b`. -/
theorem PosDef.norm_cpow_le_on_strip {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) {a b : ℝ} {z : ℂ} (hz : z.re ∈ Set.Icc a b) :
    open scoped Matrix.Norms.L2Operator in
    ‖hM.cpow z‖ ≤ max ‖hM.cpow (a : ℂ)‖ ‖hM.cpow (b : ℂ)‖ := by
  open scoped Matrix.Norms.L2Operator in
  let U : Matrix m m ℂ := hM.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitary (Matrix m m ℂ) := hM.isHermitian.eigenvectorUnitary.property
  have hnorm (w : ℂ) : ‖hM.cpow w‖ = ‖fun i : m ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ w‖ := by
    rw [PosDef.cpow_def]
    change ‖U * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ) ^ w) * star U‖ = _
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
      CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal]
  rw [hnorm z, hnorm a, hnorm b]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i ↦ ?_
  have hpos : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
  calc ‖(hM.isHermitian.eigenvalues i : ℂ) ^ z‖
      = hM.isHermitian.eigenvalues i ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos hpos z
    _ ≤ max ‖fun j : m ↦ (hM.isHermitian.eigenvalues j : ℂ) ^ (a : ℂ)‖
          ‖fun j : m ↦ (hM.isHermitian.eigenvalues j : ℂ) ^ (b : ℂ)‖ := by
        rcases le_total 1 (hM.isHermitian.eigenvalues i) with hle1 | hge1
        · have hstep : hM.isHermitian.eigenvalues i ^ z.re ≤ hM.isHermitian.eigenvalues i ^ b :=
            Real.rpow_le_rpow_of_exponent_le hle1 hz.2
          have hnorm_b : hM.isHermitian.eigenvalues i ^ b ≤
              ‖fun j : m ↦ (hM.isHermitian.eigenvalues j : ℂ) ^ (b : ℂ)‖ := by
            have hnb := norm_le_pi_norm (fun j : m ↦ (hM.isHermitian.eigenvalues j : ℂ) ^ (b : ℂ)) i
            rwa [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re] at hnb
          exact (hstep.trans hnorm_b).trans (le_max_right _ _)
        · have hstep : hM.isHermitian.eigenvalues i ^ z.re ≤ hM.isHermitian.eigenvalues i ^ a :=
            Real.rpow_le_rpow_of_exponent_ge hpos hge1 hz.1
          have hnorm_a : hM.isHermitian.eigenvalues i ^ a ≤
              ‖fun j : m ↦ (hM.isHermitian.eigenvalues j : ℂ) ^ (a : ℂ)‖ := by
            have hna := norm_le_pi_norm (fun j : m ↦ (hM.isHermitian.eigenvalues j : ℂ) ^ (a : ℂ)) i
            rwa [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re] at hna
          exact (hstep.trans hnorm_a).trans (le_max_left _ _)

end ComplexPower

end Matrix
